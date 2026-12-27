import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2573549 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 11745452175) (lf 14832803989) (lf 15369175064)) (node (lf 1187857) (lf 66524816023607) (lf 4722803383716721393696) (lf 113262180548666)) (node (lf 102814874558611) (lf 516143) (lf 7449927727) (lf 102814874558611)) (node (lf 1466531) (lf 14832738445) (lf 1007727) (lf 1466531))) (node (node (lf 11208351879) (lf 16174817449) (lf 66526963769431) (lf 131951865233436)) (node (lf 10403111059) (lf 106115288604825) (lf 1089997568963535010) (lf 136352327729216)) (node (lf 8117414157133615939732) (lf 1876169) (lf 549502933931802674) (lf 8117414157133615939732)) (node (lf 30239724199943) (lf 53331750412365) (lf 8657838145) (lf 30239724199943))) (node (node (lf 13624254603) (lf 133603213598867) (lf 136904298930329) (lf 16644333688)) (node (lf 5838675991) (lf 846779546229620890) (lf 15504007367) (lf 123159664394326)) (node (lf 2214797329) (lf 1035941177416278150) (lf 2040023) (lf 2214797329)) (node (lf 15637881001) (lf 123709085556881) (lf 3318163) (lf 15637881001))) (node (node (lf 3154255887) (lf 279253966913945622) (lf 15101305045) (lf 11677958190)) (node (lf 84122774184073) (lf 103916399665309) (lf 15235375275) (lf 16242221170)) (node (lf 123705863938201) (lf 13893214411) (lf 1121530463204868280) (lf 123705863938201)) (node (lf 1417387) (lf 118211795902611) (lf 123154966773776) (lf 1417387)))) (node (node (node (lf 1204363) (lf 11745468561) (lf 423386749323591702) (lf 136349643374616)) (node (lf 14026940559) (lf 66524816023593) (lf 123709890961569) (lf 126456320278586)) (node (lf 12550643867) (lf 576496490592567328) (lf 4722875450107926216784) (lf 12550643867)) (node (lf 1384611) (lf 61028197523471) (lf 909375) (lf 1384611))) (node (node (lf 13356032135) (lf 1080959579624636560) (lf 123709622509781) (lf 11678277678)) (node (lf 14161240211) (lf 9150449853405433594024) (lf 1876195) (lf 15435874371)) (node (lf 2214813711) (lf 125358554317000) (lf 16309313747) (lf 2214813711)) (node (lf 100617059360903) (lf 62127843434513) (lf 3350935) (lf 100617059360903))) (node (node (lf 11476885643) (lf 8929061901273685835922) (lf 14832787611) (lf 102266258800686)) (node (lf 5838659591) (lf 102816283967642) (lf 1044962122311188646) (lf 131955757547606)) (node (lf 6509830161) (lf 14027399367) (lf 1990839) (lf 6509830161)) (node (lf 32438747488267) (lf 132505178546321) (lf 3252619) (lf 32438747488267))) (node (node (lf 3154239495) (lf 12416639143) (lf 14832738461) (lf 113261912113206)) (node (lf 119309428007061) (lf 864795044787683500) (lf 15839346858) (lf 133056342933606)) (node (lf 106113677861009) (lf 1695947) (lf 68727732084797) (lf 106113677861009)) (node (lf 1417357) (lf 14430134419) (lf 133050571571216) (lf 1417357)))) (node (node (node (lf 1543626759) (lf 16174669993) (lf 14564384979) (lf 100066027552796)) (node (lf 14026940553) (lf 136901614297269) (lf 1013430876934635680) (lf 12483264570)) (node (lf 1286173) (lf 12953526433) (lf 132507057856721) (lf 1286173)) (node (lf 1482921) (lf 4058707078016750108686) (lf 8658067569) (lf 1482921))) (node (node (lf 110511187370119) (lf 32439284424723) (lf 123709622509721) (lf 12886237248)) (node (lf 117108257235091) (lf 67624059232283) (lf 1892455) (lf 117661569302606)) (node (lf 423372451980984334) (lf 127007486189767) (lf 2007157) (lf 423372451980984334)) (node (lf 8486285992611741450374) (lf 114912858316945) (lf 3309863) (lf 8486285992611741450374))) (node (node (lf 86321394720907) (lf 16443154611) (lf 120960373571738) (lf 117659421818926)) (node (lf 100615582834823) (lf 68723570860085) (lf 132506789404873) (lf 15369764960)) (node (lf 35736342732817) (lf 14564335817) (lf 1117025763931635894) (lf 35736342732817)) (node (lf 102815948431499) (lf 8855378520966094717072) (lf 85771570872336) (lf 102815948431499))) (node (node (lf 96216999387271) (lf 12282290327) (lf 6510338135) (lf 15369420854)) (node (lf 7969822186296669536392) (lf 4362592311) (lf 16175177933) (lf 136355548954736)) (node (lf 864779649611399312) (lf 7315628109) (lf 4722929499901061333052) (lf 864779649611399312)) (node (lf 1433647) (lf 6241853525) (lf 10939990040) (lf 1433647)))) (node (node (node (lf 10134560903) (lf 12953428113) (lf 14430134423) (lf 117658213859356)) (node (lf 10134659219) (lf 101717107875993) (lf 1013430876934635680) (lf 15369502784)) (node (lf 121506572181645) (lf 811075) (lf 132506990739664) (lf 121506572181645)) (node (lf 1876149) (lf 114363102478478) (lf 8658034785) (lf 1876149))) (node (node (lf 900812294652559497) (lf 102816485367955) (lf 123709622493337) (lf 15033720928)) (node (lf 954848893111279762) (lf 4501284810151336165402) (lf 495452590436827174) (lf 131955220676686)) (node (lf 2214830105) (lf 127008023109831) (lf 1103514964915290292) (lf 2214830105)) (node (lf 1384615) (lf 132506252353743) (lf 3195205) (lf 1384615))) (node (node (lf 112710479126669) (lf 16443220149) (lf 1810525) (lf 126455514972206)) (node (lf 819738705199775878) (lf 68723839311901) (lf 9150634525732254580904) (lf 136354475212896)) (node (lf 53330676293657) (lf 14564270217) (lf 576527280542253112) (lf 53330676293657)) (node (lf 11745452171) (lf 1728595) (lf 102264245534736) (lf 11745452171))) (node (node (lf 113811198697607) (lf 31339772813337) (lf 778327) (lf 136351656640566)) (node (lf 1946378259) (lf 4228341807) (lf 7584211047) (lf 16644014200)) (node (lf 417827) (lf 14832771277) (lf 1056891) (lf 417827)) (node (lf 495430047025676326) (lf 14295916693) (lf 105563317338136) (lf 495430047025676326))))) (node (node (node (node (lf 1138823) (lf 11745419407) (lf 9003002018649834406036) (lf 126454038577176)) (node (lf 79724190736521) (lf 66524279136297) (lf 4722803383716721328160) (lf 117660227125306)) (node (lf 10537361555) (lf 1581121) (lf 7449731119) (lf 10537361555)) (node (lf 1859747) (lf 1695823) (lf 1007711) (lf 1859747))) (node (node (lf 13355835527) (lf 16174620817) (lf 53332287348761) (lf 133051376877596)) (node (lf 12013723795) (lf 136902151184553) (lf 827491) (lf 12885917760)) (node (lf 8117414157133615939724) (lf 1745101) (lf 549502383035138098) (lf 8117414157133615939724)) (node (lf 56628540203047) (lf 53331750412361) (lf 3162371) (lf 56628540203047))) (node (node (lf 10403045515) (lf 8929061901273753084066) (lf 136903761928345) (lf 1015843)) (node (lf 47832447000599) (lf 103366643826858) (lf 15504007335) (lf 14362124374)) (node (lf 4362346521) (lf 1035945575462789254) (lf 2039991) (lf 4362346521)) (node (lf 1400875) (lf 132505178579089) (lf 3342691) (lf 1400875))) (node (node (lf 5301739535) (lf 279253966913847318) (lf 15101305037) (lf 102266795671606)) (node (lf 101715094462613) (lf 103916399599773) (lf 15839543498) (lf 16644874360)) (node (lf 106113677893777) (lf 113813212455051) (lf 8389615731) (lf 106113677893777)) (node (lf 12684992683) (lf 16309199059) (lf 15369109520) (lf 12684992683)))) (node (node (node (lf 1335435) (lf 16174669997) (lf 423386749323493398) (lf 10201563160)) (node (lf 9731940489) (lf 66524816023577) (lf 123709890896033) (lf 131953878499386)) (node (lf 12550627475) (lf 576496490592534560) (lf 576522882093252712) (lf 12550627475)) (node (lf 1417379) (lf 4058707078566841499718) (lf 778303) (lf 1417379))) (node (node (lf 7305658333200028598407) (lf 1080969475229286544) (lf 119311441764505) (lf 12214255651)) (node (lf 14161436819) (lf 9150418326558640242840) (lf 1908965) (lf 16241279043)) (node (lf 279240770828025870) (lf 1630279) (lf 16309313715) (lf 279240770828025870)) (node (lf 127005875364007) (lf 62128917192721) (lf 3178789) (lf 127005875364007))) (node (node (lf 13624369291) (lf 12416622771) (lf 14832722075) (lf 105564793733166)) (node (lf 5838921751) (lf 1548349) (lf 1908841) (lf 133055269191766)) (node (lf 6510092321) (lf 14564270279) (lf 1892567) (lf 6510092321)) (node (lf 10994466657705893576714) (lf 132506252353681) (lf 3187075) (lf 10994466657705893576714))) (node (node (lf 5301985295) (lf 12416639127) (lf 123709890928797) (lf 117659958689846)) (node (lf 6789122479188201341064) (lf 851282596235411612) (lf 15168258218) (lf 136354877866086)) (node (lf 123705863905425) (lf 13893197963) (lf 68727732019293) (lf 123705863905425)) (node (lf 1941677) (lf 16309182611) (lf 136349106503696) (lf 1941677)))) (node (node (node (lf 2617368583) (lf 12953444497) (lf 14564384967) (lf 102265050841116)) (node (lf 14027071633) (lf 106115288719529) (lf 123709823844512) (lf 113262583201856)) (node (lf 121506840682651) (lf 106115490054304) (lf 16175177961) (lf 121506840682651)) (node (lf 1876137) (lf 114912858300615) (lf 8658067553) (lf 1876137))) (node (node (lf 92919001391241) (lf 63225878470707) (lf 119311441666201) (lf 13825761358)) (node (lf 99516339658901) (lf 67623924949019) (lf 495453140528414790) (lf 123159127523406)) (node (lf 423372451980951566) (lf 113812943986823) (lf 68727597867123) (lf 423372451980951566)) (node (lf 8486322021408760414342) (lf 123709085573321) (lf 3309867) (lf 8486322021408760414342))) (node (node (lf 95118293049483) (lf 12685090997) (lf 14765670554) (lf 123156980039726)) (node (lf 118207768879239) (lf 68723570860077) (lf 136905372803273) (lf 126458870415456)) (node (lf 53328528777233) (lf 15638077641) (lf 2039929) (lf 53328528777233)) (node (lf 12550774955) (lf 8855446076609906966672) (lf 10939924496) (lf 12550774955))) (node (node (lf 113809185431687) (lf 828762948696850582) (lf 6510338127) (lf 126456051843126)) (node (lf 7969822190145161576584) (lf 4362592303) (lf 16175177901) (lf 16107143280)) (node (lf 1008894837687255184) (lf 14027432139) (lf 4722929499901061201980) (lf 1008894837687255184)) (node (lf 61026049810471) (lf 14564368595) (lf 95667712540696) (lf 61026049810471)))) (node (node (node (lf 11208302727) (lf 16174817453) (lf 14430036119) (lf 123155772080156)) (node (lf 10403094675) (lf 106115288703129) (lf 1859683) (lf 126456722931776)) (node (lf 121508719730837) (lf 11953940565911115726914) (lf 1990771) (lf 121508719730837)) (node (lf 1026919682631073954) (lf 114363102445710) (lf 8658034753) (lf 1026919682631073954))) (node (node (lf 5033287691) (lf 133603213615283) (lf 136903762026649) (lf 15436374118)) (node (lf 954862087519248530) (lf 4501284809600976371738) (lf 15638257891) (lf 133054732320846)) (node (lf 2214830097) (lf 118211393151111) (lf 1117027413064843444) (lf 2214830097)) (node (lf 1515689) (lf 123709085573265) (lf 3227973) (lf 1515689))) (node (node (lf 112711552966797) (lf 9002857885867424759956) (lf 68725987057749) (lf 131953073193006)) (node (lf 963853893275631750) (lf 106115557187765) (lf 15906660555) (lf 15033401440)) (node (lf 53330676293649) (lf 8560262142083443769480) (lf 576527279736946744) (lf 53330676293649)) (node (lf 12550758539) (lf 63227757764691) (lf 105562780467216) (lf 12550758539))) (node (node (lf 783705509597364358) (lf 66524279136309) (lf 778319) (lf 12214829110)) (node (lf 3959660571) (lf 516155) (lf 7584211023) (lf 3959660571)) (node (lf 811043) (lf 15906513101) (lf 1056879) (lf 811043)) (node (lf 495430047025676302) (lf 14832836821) (lf 113259898847256) (lf 495430047025676302))))) (node (node (node (node (lf 1204359) (lf 96218677297294) (lf 1761367) (lf 131951596797976)) (node (lf 9731956877) (lf 66524279136281) (lf 4722803383716452892704) (lf 123157785346106)) (node (lf 102814874558603) (lf 576496490592567352) (lf 1974385) (lf 102814874558603)) (node (lf 368681) (lf 61028331806791) (lf 1007679) (lf 368681))) (node (node (lf 11208417415) (lf 16174817425) (lf 66526426882073) (lf 136349911810076)) (node (lf 14161207443) (lf 136902151184537) (lf 860261) (lf 13825065027)) (node (lf 8117414155484147122316) (lf 1876173) (lf 16443662547) (lf 8117414155484147122316)) (node (lf 88859811084653856798556166) (lf 62128917192783) (lf 3293443) (lf 88859811084653856798556166))) (node (node (lf 11476787339) (lf 8929043885775664726162) (lf 9150562459341049888920) (lf 1335420)) (node (lf 3691175955) (lf 103366643826842) (lf 127008828350631) (lf 15369683030)) (node (lf 6509830169) (lf 1646665) (lf 1990887) (lf 6509830169)) (node (lf 32438747504683) (lf 132506252353737) (lf 3211625) (lf 32438747504683))) (node (node (lf 43433863553039) (lf 279253416822489110) (lf 15101304989) (lf 105565330604086)) (node (lf 119307280507029) (lf 106115557138589) (lf 15839543466) (lf 1876092)) (node (lf 123705863938193) (lf 1679563) (lf 8389615675) (lf 123705863938193)) (node (lf 15906218155) (lf 14295916691) (lf 126453501706256) (lf 15906218155)))) (node (node (node (lf 1335443) (lf 12953444521) (lf 423386199232135190) (lf 10940022812)) (node (lf 114908697043081) (lf 106115288719541) (lf 123709622460577) (lf 133053390143546)) (node (lf 12550627467) (lf 12953559225) (lf 576522882093252688) (lf 12550627467)) (node (lf 1482915) (lf 4058707078566841499662) (lf 576527829895462974) (lf 1482915))) (node (node (lf 84122371432583) (lf 1466419) (lf 123709622509769) (lf 12215148598)) (node (lf 7748434236364146507923) (lf 9150449853405299277976) (lf 1941733) (lf 16643981379)) (node (lf 423355958903881742) (lf 56630687948871) (lf 133605898215603) (lf 423355958903881742)) (node (lf 127005338427527) (lf 123709085573325) (lf 3309861) (lf 127005338427527))) (node (node (lf 13624500363) (lf 12685058227) (lf 14161633435) (lf 11677491246)) (node (lf 100615582834835) (lf 35738222026781) (lf 66528037642343) (lf 136353804124246)) (node (lf 18143888220177) (lf 15638012103) (lf 1892535) (lf 18143888220177)) (node (lf 102816082665643) (lf 8855446076609906966728) (lf 3219847) (lf 102816082665643))) (node (node (lf 96216999387275) (lf 100617327796375) (lf 123709890863261) (lf 123157516910646)) (node (lf 7969714099905612644488) (lf 864795044384964764) (lf 1941613) (lf 15436054630)) (node (lf 123708011454617) (lf 13893197963) (lf 68727731888189) (lf 123708011454617)) (node (lf 12684992653) (lf 1089988771796639890) (lf 9664692240) (lf 12684992653)))) (node (node (node (lf 2617434119) (lf 16174817455) (lf 14430134471) (lf 105563585773596)) (node (lf 7674566190327676371080) (lf 106115288719513) (lf 123709823778976) (lf 117660629778496)) (node (lf 86322065875085) (lf 581699) (lf 16175177937) (lf 86322065875085)) (node (lf 1482925) (lf 114363102478534) (lf 8658067521) (lf 1482925))) (node (node (lf 110511187435657) (lf 92487031319405306755432466) (lf 136903762043033) (lf 14362001443)) (node (lf 117108525703317) (lf 4501284810151336230954) (lf 495453140528414758) (lf 15369617486)) (node (lf 423372451578298382) (lf 127008023060679) (lf 136905641074869) (lf 423372451578298382)) (node (lf 3825541159) (lf 132505178595529) (lf 3309875) (lf 3825541159))) (node (node (lf 112710479093899) (lf 12416622741) (lf 14765605018) (lf 11677769774)) (node (lf 118209782161559) (lf 68723570860061) (lf 9150666052579048063144) (lf 131956428636256)) (node (lf 53330676293661) (lf 14027399305) (lf 576527280542384216) (lf 53330676293661)) (node (lf 102816082649227) (lf 8855446076609906933904) (lf 95667175669776) (lf 102816082649227))) (node (node (lf 113811198713999) (lf 1515577) (lf 794719) (lf 131953610063926)) (node (lf 7969822190145161560200) (lf 532543) (lf 15906480301) (lf 136355683172466)) (node (lf 319523) (lf 14832738507) (lf 4722929499900524331068) (lf 319523)) (node (lf 61026049777679) (lf 14832804051) (lf 100065759117336) (lf 61026049777679)))) (node (node (node (lf 13355786375) (lf 16174653585) (lf 972895731106496662) (lf 15369207836)) (node (lf 12013707411) (lf 136902151184565) (lf 13060754226330580041762) (lf 131954281152576)) (node (lf 6936696433977169445004) (lf 1679561) (lf 549502933931933778) (lf 6936696433977169445004)) (node (lf 1368103) (lf 113813011087502) (lf 8657969249) (lf 1368103))) (node (node (lf 2885902347) (lf 102816619585683) (lf 136904298930377) (lf 16107462768)) (node (lf 1237015) (lf 103916399648923) (lf 128108608643271) (lf 136353267253326)) (node (lf 4362346525) (lf 127007486173319) (lf 2040051) (lf 4362346525)) (node (lf 1384585) (lf 132505178595473) (lf 3342661) (lf 1384585))) (node (node (lf 918828891648401546) (lf 1499191) (lf 68725987057741) (lf 133052584837166)) (node (lf 963870385950048390) (lf 106115557187757) (lf 15906660523) (lf 15436914790)) (node (lf 88521223381137) (lf 1663051) (lf 16712016089) (lf 88521223381137)) (node (lf 6862972516324592599178) (lf 12470512450370236071954) (lf 113259361976336) (lf 6862972516324592599178))) (node (node (lf 927820697673220230) (lf 35737953558569) (lf 1843297) (lf 105565599039546)) (node (lf 3959644179) (lf 4228309039) (lf 7584210991) (lf 3959644179)) (node (lf 1368227) (lf 14027432077) (lf 1056863) (lf 1368227)) (node (lf 495430047025643534) (lf 16443449557) (lf 117657945423896) (lf 495430047025643534))))) (node (node (node (node (lf 1335431) (lf 12953444525) (lf 423386749323591750) (lf 133051108442136)) (node (lf 10805715087) (lf 66524816023605) (lf 123709890961617) (lf 15369453626)) (node (lf 10537361547) (lf 4722659250934311747616) (lf 62129856946257) (lf 10537361547)) (node (lf 10773348927599370633250) (lf 61028331806735) (lf 909407) (lf 10773348927599370633250))) (node (node (lf 13355901063) (lf 864786797510852752) (lf 66526963769369) (lf 10469998620)) (node (lf 12013756563) (lf 136901614182553) (lf 893029) (lf 14362001475)) (node (lf 8117414157133615890572) (lf 1876181) (lf 16443662515) (lf 8117414157133615890572)) (node (lf 100617059377319) (lf 53331750412305) (lf 3326211) (lf 100617059377319))) (node (node (lf 13624270987) (lf 8929061900174174208146) (lf 14832787659) (lf 100067235512366)) (node (lf 5838659603) (lf 103366643761306) (lf 15503777959) (lf 126458199326806)) (node (lf 4362346513) (lf 7047159881) (lf 1990871) (lf 4362346513)) (node (lf 25841543503883) (lf 123709085524113) (lf 3244397) (lf 25841543503883))) (node (node (lf 3154239499) (lf 12416639155) (lf 14832803997) (lf 12214362166)) (node (lf 101715094462601) (lf 106115557073053) (lf 129757540335786) (lf 131956831289446)) (node (lf 123708011454621) (lf 13758980235) (lf 8255332411) (lf 123708011454621)) (node (lf 1548461) (lf 16309215443) (lf 131951059927056) (lf 1548461)))) (node (node (node (lf 89070240874630) (lf 11745435793) (lf 119311441748167) (lf 95667980976156)) (node (lf 14026940557) (lf 101717107974297) (lf 123709823844560) (lf 136351925076026)) (node (lf 837755303000948874) (lf 12953559201) (lf 576522882093219920) (lf 837755303000948874)) (node (lf 1417385) (lf 4058707078566841466894) (lf 8658067577) (lf 1417385))) (node (node (lf 92919001325703) (lf 32439284441139) (lf 136904298930391) (lf 12483584058)) (node (lf 86321931657363) (lf 1531963) (lf 2007269) (lf 1015875)) (node (lf 423372451980984342) (lf 118211393167559) (lf 1099011914909499570) (lf 423372451980984342)) (node (lf 6715398561535624495238) (lf 132505178595533) (lf 3326245) (lf 6715398561535624495238))) (node (node (lf 7453250302387237781643) (lf 12148170901) (lf 14765670602) (lf 113261375242286)) (node (lf 118207768879251) (lf 68723839311931) (lf 108807456308923179341512744) (lf 14362312790)) (node (lf 35736342732825) (lf 13490512009) (lf 1761463) (lf 35736342732825)) (node (lf 11745468587) (lf 8265082710607389065360) (lf 83572547584016) (lf 11745468587))) (node (node (lf 113809185431691) (lf 12282388647) (lf 1008927826794610844) (lf 12214640694)) (node (lf 7969822190145161576596) (lf 4362592315) (lf 13429788191944442740780) (lf 133057014022256)) (node (lf 123708011454609) (lf 1663115) (lf 4722929499901061333084) (lf 123708011454609)) (node (lf 15906349229) (lf 1744981) (lf 85772107743256) (lf 15906349229)))) (node (node (node (lf 9597689991) (lf 16174669969) (lf 118211661586583) (lf 113260167282716)) (node (lf 5570224147) (lf 136902151184567) (lf 123709555343520) (lf 123158187999296)) (node (lf 121508719763613) (lf 680003) (lf 16175145169) (lf 121508719763613)) (node (lf 1876141) (lf 936862535504150670) (lf 8658034801) (lf 1876141))) (node (node (lf 900812294115631238) (lf 102816619602099) (lf 136904298930389) (lf 14362632278)) (node (lf 810733705035423890) (lf 4501284810151336230938) (lf 495453140528185382) (lf 126457662455886)) (node (lf 1318945) (lf 118210990497927) (lf 1117027414004498644) (lf 1318945)) (node (lf 7046897705) (lf 114912858284177) (lf 3350935) (lf 7046897705))) (node (node (lf 95118293082253) (lf 12685058197) (lf 14094516378) (lf 15369355310)) (node (lf 118209782145159) (lf 35738221912093) (lf 8855486620552901755048) (lf 133055940280416)) (node (lf 53328528744465) (lf 15638143177) (lf 576527280542384184) (lf 53328528744465)) (node (lf 12550791339) (lf 8855446076609772716176) (lf 100065222246416) (lf 12550791339))) (node (node (lf 113811198697611) (lf 35737953558581) (lf 6376054863) (lf 133053121708086)) (node (lf 1269787) (lf 4228341815) (lf 1080994217999302828) (lf 16241361010)) (node (lf 352291) (lf 15906480331) (lf 4612235521360850026556) (lf 352291)) (node (lf 279249018239107086) (lf 16443416787) (lf 102264782405656) (lf 279249018239107086)))) (node (node (node (lf 10134610055) (lf 12953395345) (lf 1777753) (lf 126454307012636)) (node (lf 14161191059) (lf 136901614280857) (lf 16309346531) (lf 133053792796736)) (node (lf 8117288054694580748428) (lf 1745097) (lf 549502933931933746) (lf 8117288054694580748428)) (node (lf 30239724216359) (lf 1712209) (lf 8657969217) (lf 30239724216359))) (node (node (lf 10403029131) (lf 133603213631667) (lf 123709622395033) (lf 16241680498)) (node (lf 3691192343) (lf 103916399583387) (lf 15638257863) (lf 13825441870)) (node (lf 6509830173) (lf 1035945575865450695) (lf 2040039) (lf 6509830173)) (node (lf 1908905) (lf 132506252353741) (lf 3342675) (lf 1908905))) (node (node (lf 1171471) (lf 279253966913945638) (lf 68725987057693) (lf 136351119769646)) (node (lf 1253401) (lf 106115557187741) (lf 15906463915) (lf 16108003440)) (node (lf 106113677893785) (lf 13893214411) (lf 16711884985) (lf 106113677893785)) (node (lf 7315234859) (lf 14430150867) (lf 117657408552976) (lf 7315234859))) (node (node (lf 927837190347636870) (lf 35737953558553) (lf 4722803383716721393744) (lf 12482797626)) (node (lf 3959644171) (lf 516151) (lf 7449927759) (lf 3959644171)) (node (lf 1400995) (lf 15906611405) (lf 1056831) (lf 1400995)) (node (lf 4058562945234340462606) (lf 16443482325) (lf 123155503644696) (lf 4058562945234340462606))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1bee27c84fb0d6d 0xe6237ec3510651 0x196237fc39d0692 0x196a380c6e709fa) (w 0x1c0638084f90a02 0x180a381c06103f5 0x11403d4705884e 0x1c261d883988e0f)) (q (w 0x1c14369470b80ea 0x10cc19447058dd6 0x1c3e26685548e1b 0x1212388c28b0615) (w 0xbd4099471388ea 0x1c5e27c858c8e2b 0x1c66178828104bd 0x1bf238dc369089d))) (q (q (w 0x1c7e1cd871d86e6 0xca2390c15b0909 0x171a391c3b1076e 0xc6c27785bb0b92) (w 0x16ee0eb820489df 0x12120fcc1a303f1 0xb3431045c7873e 0xeac0ab84848b93)) (q (w 0xbe617c864a82af 0xe72392c2ff0cc9 0x1334287471f8e3e 0x52c0a385e08e4f) (w 0xbcc17786488e53 0x1cb621084848e57 0x1cbe0c08241001d 0xc12398c3bb0735)))) (q (q (q (w 0x13342ad4305859e 0x4ca39ac58f0e67 0xb3c1834737817e 0x1cee1b486168e73) (w 0x1c7239ec3b90a31 0x114c249849507e6 0xbd4184473f88aa 0x1a8c16f86908e83)) (q (w 0x1d1622080f48e87 0x125a3a3c43f092d 0x18dc00747498772 0x1d3617783088e97) (w 0x3a3a7c3c5092d 0x1b6a3a8c103020e 0x18bc3a847538b2a 0x191400747518212))) (q (q (w 0x18c6318800e8eab 0x3a3abc639001d 0xecc194462f8c5e 0x1d6e19c83948eb3) (w 0x1c323acc4630eb1 0xeb4194470d8856 0x1d7e34c86930ebb 0x1ac23b0c4790d9d)) (q (w 0x11e434a476388f2 0x1d8e23d87628ecb 0x1b323b3c62d001d 0x1da634a866b0502) (w 0x19b433584210cf1 0x1a5c14086d88ed7 0x8340cd476d8cda 0x1184194476f85b6))))) (q (q (q (q (w 0x18b43b786468ee3 0x18b60f386630ce2 0x1b1431b876f0ca1 0x66a3b7c1e70d06) (w 0x1b943228661040e 0x1dd62b185728ee7 0x1dce3b9820d0cc1 0x18de36286370335)) (q (w 0x191637286450335 0x16a60c385a90b5d 0xb1a2d7c0a508a5 0x11c42414777821a) (w 0x16542c786a08ef3 0x1d1615287448ef7 0x163c37882150cbd 0x163c36c477d8b22))) (q (q (w 0x1644302477f8b26 0x46c05d47818c16 0x19423c1c2570802 0x11c03d478588f2) (w 0x1b123c3c39b072a 0x2643c1478988f2 0x1e2e17d86488133 0x11ec327478d8602)) (q (w 0x1e460d582048f1f 0x1e4e16782cd0c4d 0x19823cac5630b19 0x1a4a3cbc60f05b2) (w 0x1e6e32587998a06 0x1e7617a83010c95 0x1b323cfc47b0d79 0x18a400747a188f2)))) (q (q (q (w 0x1ac427f86c68c53 0x18ce319800e8f47 0x1e9623c84750d81 0x7f23d3c469023d) (w 0x5f40d847a98602 0x1a2407d861e8363 0xb6c11b82c28f57 0x1ebe02584e88f5b)) (q (w 0x1ec632884210cbd 0x1ece256837b09ed 0x1ed618f832307ad 0xc1a3dbc5330ab1) (w 0x10942ac47b985b2 0x1ef611982b68f77 0xaa23dfc3df0839 0x10720c7c18f032a))) (q (q (w 0x8cc28f47c18e1a 0x1f1619d839c8f87 0x1ba23e3c3fb0839 0x1b2a3e4c54b0a8e) (w 0x1f263e486c70a8a 0x1f2e12582530589 0x168a3e6c1c303fd 0x61c00085ab0b96)) (q (w 0x16ae26585568b47 0x14cc2e5c53f0d99 0x1f3e3e486cf0d8e 0x1b323e8c359006d) (w 0x1f5637587d38a96 0x1f5e29f85410d8d 0x150436547d58faa 0x151c36647d98a7a)))))) (q (q (q (q (q (w 0x1b2a3edc7d90dea 0x19da3eec66b0a92 0x1f763ee854f0a8e 0xd0a3efc2d50ee9) (w 0x8cc3ed47e18692 0x1f8e1318265050a 0xad2290c5330a41 0xa1413147e58466)) (q (w 0xe743f083988fcf 0xc1a3f4c36b0fc3 0xfd423747eb826e 0x162c2be87388fdb) (w 0x9fc14086088fdf 0x191c140864a8fe3 0x1fd614285588fe7 0xca23fbc45f0ae5))) (q (q (w 0xe5427b87f9876a 0x115420a83df06fe 0x28400747fb88ae 0x68c0ff47fd803e) (w 0x200622c856e8fff 0x15ca401c415089e 0x12a4250480585aa 0x12c27548078306)) (q (w 0xda41ce48098092 0x1b6429986d69017 0x200a406c5410a8e 0x1b6c40685830afa) (w 0x1acc1b484e309da 0x11d42a3880708f6 0x113a401c7a50a96 0xed419483df0f8e)))) (q (q (q (w 0xe543fe837b0f66 0x138c0f28803073a 0x1acc404836909d6 0x152c2a3847b100e) (w 0x11d436886390f4a 0x138c0f287fa8c73 0x151c403836909d6 0x11ec35947c78a96)) (q (w 0x11d436886390f8e 0x11402384ea8c73 0x18e631c87a48ff7 0x97a3d2c2810615) (w 0x8cc29147fd8466 0x200e276850c8a47 0x203629f853d0941 0x203e2a4854d0941))) (q (q (w 0x204608583e908ad 0x204e2c585870ffd 0x98240ac1a303f9 0x20661428817817e) (w 0x206e38680cf0839 0x114a40ec23304c1 0xf8c227481f8216 0x208e1da839a9043)) (q (w 0x1afa412c2cb0611 0x11843ac48278a66 0x20a624984970eb3 0x115a415c3b9091d) (w 0x15f4185482d86d2 0x14c42ab482f8b16 0x20ce14286a09063 0x10a4216835f0651))))) (q (q (q (q (w 0x20de23d8692906b 0x115a41cc4750d2d 0xecc3af483b87ce 0x118c194475f8d26) (w 0x20fe231844e907b 0x155a420c2d50c29 0xfec1944843899a 0x211e1978394908b)) (q (w 0x8aa424c6930ebe 0x14cc402484b832a 0x14640df84d8900b 0x10a42168328909b) (w 0x214621e8328909f 0x1072429c5330a39 0xdd42294855909e 0x2166276856e90af))) (q (q (w 0x1c9c34e485b8a32 0x20de1b488368e4f 0x1a64194847b1091 0xdec2714849906e) (w 0x1044247880710bb 0x212441b83e70a96 0x1d9441b844f07be 0xfd442a48499072)) (q (w 0x18e41bc86990ebe 0x20dc34983951092 0x20f2424c76508f6 0x1d94197885f88c2) (w 0x212434c847b0d26 0x123c209876490c3 0x1d92209c84910c2 0x212441b844f082a)))) (q (q (q (w 0x10541bc8770882b 0x212434c84130692 0xdbc22b44139072 0x20de1b78454882b) (w 0x812285c4cd0a15 0xee4393483983b2 0x1a8431c85870afa 0xe7c2a5869b0a82)) (q (w 0x21261b483948e4f 0x106c23d86930e4e 0x1d72209c7650826 0x7ac3d9441b8766) (w 0x1d761dc83948e4f 0x168a2f8c5f1001d 0x14ea117c22f0462 0xb9c08e423184b2))) (q (q (w 0x624007405380a6 0xc4c0dd82aa8313 0x168e1e283288a77 0x1d9624b83790925) (w 0x218618e8323088a 0xb1a431c23f0591 0x79c189486585ba 0x12541a8849290cf)) (q (w 0x193c23b865090d3 0x164c2d086a290d7 0x21be1d5848490db 0x1202166c2cd0e99) (w 0x21c62c185790846 0x21ce32380610bad 0x4ba42bc85708ad 0x201a43ac4790182))))))) (q (q (q (q (q (q (w 0xf0424a4877898a 0x164c2c6487982de 0x151c2a584a090f7 0x1ee62ca87b88943) (w 0xf4243ec59b060d 0xc7c247849302ca 0x1384164487f8646 0x13ec1d2838c89c3)) (q (w 0x220e17d812e9103 0xca2442c15f0625 0x2142443c43f0872 0xefc2d14851886e) (w 0x94412c82c28b47 0x222e03181309113 0x223617d80fb025d 0x223e2e7813b0bdd))) (q (q (w 0x1e1a448c1b90409 0xe62449c39b0042 0x163244ac04b0086 0x1c042c648978a06) (w 0x226e1b784ea9133 0x4ca44ec0c30815 0x18c38a489f80c6 0x228e2c786609143)) (q (w 0x4ba452c0cb0815 0x218a453c2ff0196 0xe9c24248a983b6 0x22b622c84809157) (w 0x183a457c1b90361 0x117c24048b1827e 0x22d6307813f1167 0x196445bc4ff0b19)))) (q (q (q (w 0x22ee16f88849173 0x16322dec5bd0635 0xb407548bd8aca 0x119c4588480917f) (w 0xbfc32348b188b2 0x1c3e387865a9183 0x196c38084cd0965 0xbfc40b48c38cb2)) (q (w 0x12ce24d84b2902f 0x18c462c0cb0265 0x5ac0b685d50f3a 0x231e3278493026e) (w 0xe2a387c70f0cb1 0xa1413048c9865a 0x231e46385f29197 0x107c3d884250ca6))) (q (q (w 0x230c196864e919b 0xe6401183949187 0x23461cf847e919f 0xc4a469c3b9119d) (w 0x1ec445848d582da 0x113c23086530c72 0x231a458c53d0a8e 0x191a463c41f084a)) (q (w 0x19443d888d7914a 0x118446388d691b3 0x21ac19688d90ca6 0x197c45883690c9e) (w 0x151c29e86470ca2 0x22c62a286590a92 0x22c4451853d0cbd 0xe5446783429163))))) (q (q (q (q (w 0x17cc060840a91af 0x113a46dc41f0882 0x22c4194837f06ee 0xcb420348b18cae) (w 0xdfc1bd848e91bb 0x23860b585f291bf 0x1752471c3e30651 0x52c0a4864b044a)) (q (w 0x239e3d8848091cb 0x193c43588cd11b9 0xddc1bf837b11ae 0x233632f86510cb2) (w 0x1fcc142816d0be5 0x233447147f38c8e 0x151445883d90cae 0x14f42a385490c8e))) (q (q (w 0x233605f812e9163 0x106c46ec36111ad 0xd9441f48e98652 0x234646888d6907f) (w 0x53e145814f060d 0x23ae26685970aa9 0x1202476c0630719 0x43422b48ef883e)) (q (w 0x23ce0b6879c91e3 0x11c438d84610ca5 0xcb445248f58ca2 0x191c23088c711ef) (w 0x193c29e865f0a92 0x231e32c85470ca2 0x23e6227835d0715 0x23ee24a83fb092d)))) (q (q (q (w 0x231c47ec4610e35 0x23fe16f82c4918f 0x194429e832d11b1 0x23662a486590a8e) (w 0x1c6c1b4845911a1 0x194c3d888d90c9e 0x231e2a3853d118e 0x126c1bc88d71185)) (q (w 0x19641b284e3089e 0xde422748c38ca2 0xca4461884d06e6 0x151c4588657118e) (w 0x23a2461c53d0cbe 0x195c31c886b11ea 0x197c45185471186 0x1e72461c5450a7a))) (q (q (w 0x16442c648c782de 0x191c14b879c91a3 0x9fc18548d985fe 0x240e03185d49203) (w 0x6ba123c181048d 0x12bc29b41af82fa 0x14e625785388a6f 0x772122c1810489)) (q (w 0x5f40d941dd82fe 0x9260c082488367 0x1352121c1810485 0x12ac26b44d58956) (w 0x13de25684f689af 0x1dea26cc4ab09b1 0x60c406477d8efa 0x203e0c1880e901b)))))) (q (q (q (q (q (w 0x1282118c3ff0461 0x5dc0e544a18306 0x72e25284ce82ef 0xf720bcc1790469) (w 0x5d40d24235862e 0x5ee0bd849c834b 0x55a1eec16d0e89 0xbbc18241578b3a)) (q (w 0x12762ce886e860b 0x21fa17bc2f70fc5 0xbfc40c44a588d6 0x98617f8260899f) (w 0x12023a2c4710815 0x11ec44547e38b42 0x21be23a812e9033 0x4ca43fc47911b5))) (q (q (w 0x1e1409948db8f1e 0x16962d28000920b 0x61a000c5a70001 0x16e418d41878b5a) (w 0x17042d2431b8b9a 0x62db80008b4b 0x3a0bec17d001d 0x60c007418d831a)) (q (w 0x5fe0bf800e8307 0x3a0c0c181001d 0x18ec007418b8316 0x16b631f800e8b4f) (w 0x3a2dbc63d001d 0x190400745b98c1a 0x3e2e9800e8b83 0x66a003c0070335)))) (q (q (q (w 0x340cd400b8016 0x128c18c817a801b 0x66e257823082f7 0x229a118c5950609) (w 0x11cc440430588f2 0x12be02487ae8947 0x22922e6c1491031 0x195c47145d388f2)) (q (w 0xd94271460d9186 0x22c430685290c77 0x1c0c0463d9186 0xb3c3a6463f8016) (w 0x1ebe06582608c83 0xe32440c7970611 0x22961cf83cb1206 0x23b2453c7110be5))) (q (q (w 0x59424a48b18752 0x238e23683c11187 0x18a2476c2d90611 0x240e005800d000e) (w 0x114a483c28b0ab1 0x242620480f707b2 0x17ca485c13b1031 0xa142ab490d852a)) (q (w 0xa7415189028aaf 0x195c3b8490f8cae 0x102606084088ee3 0x244e2f98911884a) (w 0x2334323491582c2 0x584453864a922f 0x79427b48a782ce 0x246e27184eb1233))))) (q (q (q (q (w 0x1c3a48ec4fb0b19 0xa2c3db470f8a66 0x1982490c661123f 0x1152387c54d0e1e) (w 0x1094387492386d2 0x23cc2f9854f0ca2 0x18f432e84931182 0x153432c470f8ee2)) (q (w 0x14cc17f864711d6 0x249e29988ea924b 0x196c32f89250cb9 0x18f4387841f0cc2) (w 0xf64203470f8cbe 0x1944212832d11f2 0x23cc1cf85f30a9e 0x20ac249848f0c9e))) (q (q (w 0x23042a686590b12 0xee4464864e91f3 0x19642c48495073e 0x113c1ae88c10a9a) (w 0x4b6031812c9193 0x304096871b0c9d 0x232409b88c70baa 0x194422985f301ee)) (q (w 0x23e421483f30872 0x1dc432b83290e1e 0x4dc476470f8cbe 0x192c30788c78cc2) (w 0x10942f9816d02c2 0x17cc2a789169193 0x4dc24783d102d6 0x3dc38d87710926)))) (q (q (q (w 0x195c19483df08a6 0x242443a48f98ee2 0xf440b585f30182 0x23e432888c9026e) (w 0x24263b88493091e 0x183c0b688c70c95 0x231e38d83d9122a 0xf6446384090be5)) (q (w 0x194446489090e36 0x10263b8849311f2 0x113444a88cf0c51 0x1c3c204865e918f) (w 0x175409b888a8813 0x193c22980f70796 0x1dc424784931056 0x23260b689129117))) (q (q (w 0x23e62f984251241 0x19642a687f30f71 0x4dc2b1858d09fe 0x18f432e88c90c96) (w 0x198432781610c1e 0xf64464864b11f2 0x20ac31e865d1116 0x2292445c7710926)) (q (w 0x152c1ae865909fe 0x222c32883df089e 0x1024415848f0c9e 0x197c3b886570652) (w 0x159c2c644098e1e 0x22963ca86609117 0x2326327865b09f6 0x232247cc14110e9)))))))) (q (q (q (q (q (q (q (w 0x1fd432348c98e36 0x163427f86590a9a 0x193c33085630a66 0x125409b88748feb) (w 0x3dc46487f50772 0x10e432884530be6 0x102420f842907e6 0x1dc432b83290e1e)) (q (w 0x102631e865d0cbe 0x2dc0c881950451 0x2dc4188402816f 0x28432c87f3099a) (w 0x1e1442a854b0a9e 0xe4c32b816d02ce 0xeec415865b089e 0x124c229878f091e))) (q (q (w 0x206c0698628816f 0x100e32b878510aa 0x100c2f9828b105d 0x1e3c1c980b70c96) (w 0x4dc22784530096 0x1e1205bc48f0926 0x21aa05bc0b707be 0x2dc21483f311ea)) (q (w 0x1dc432b83290812 0x79c11440b78cbe 0x247432d44038626 0x1c3e2a188c08813) (w 0x30409947f3816e 0x20be2b186609037 0x196432784ff1149 0xda448d48318a7e)))) (q (q (q (w 0x21ae07b830490ab 0x20ac43ac7011149 0x19743f9853f1062 0x2dc21b87710c7a) (w 0x1e123b8c6570652 0x1dc605b87710a82 0x22123c2c137114d 0x20c616f87f3852a)) (q (w 0xbfc3ce878d0c8e 0x229e32b8902914b 0x147a0dbc1b70395 0xd2428c41cb8936) (w 0x4400048c9869a 0x16fc1c7838b0076 0x101c2058097046a 0x15540db85588023))) (q (q (w 0x195401dc31b0b8a 0x14cc22e85050c9a 0x1ec44728484812f 0x19743d880970746) (w 0x19642a286610cbe 0x116c3304097916e 0xea04bc409012e 0x13c431d41b78a66)) (q (w 0x13fc2a58658846b 0x2a04bc0970637 0x25c2c645bf85ca 0xc6e18d858c812f) (w 0xe840db83db080d 0x11fc27f83850746 0x197c32686550cc2 0x25c48e86510b1a))))) (q (q (q (q (w 0x13fc2a28658812f 0xc6c2c680970cba 0x25c18d87b0812f 0x6de0868414812f) (w 0x19721d0c10d106d 0x151404bc097105e 0x10561d2848487b7 0x191a2e2c1090589)) (q (w 0xf6c32c854911ee 0xf6e04b86510f62 0x91231dc1091169 0xb241638655849a) (w 0xf6c2a38096906f 0xf6e1ab8518812f 0xfb245ac105058d 0x20fc47ac4550152))) (q (q (w 0x23de191846306ca 0x107c21f87f50be5 0xc7c32b85a3091e 0x197c1c184090feb) (w 0x2de04b8653016e 0x116423287df0c1d 0x25c329865f0a66 0x25c32988f7016e)) (q (w 0x125205bc6610cba 0x2dc32447df8b46 0x22e62a288b8816f 0x23dc3b840b7816e) (w 0x1fd2481c0970ca6 0x25c329865f0706 0x134442d47f58cba 0x8dc2a84909878a)))) (q (q (q (w 0x88422582c5114e 0x13b432584e30436 0x1dd42b782cb0f2e 0x11642328909100e) (w 0x14cc04b86530fea 0x1984481865f0cba 0xcb444e40b7816e 0x2de45c80b68feb)) (q (w 0x192a3fac7f50cb1 0x1e5c0a748819102 0x15143fa414f8c1e 0x22023cbc5490c8e) (w 0x1754307864b02a2 0x1fd40a788e08feb 0x74c27b414f8c96 0x53e3c2814e8feb))) (q (q (w 0x138a05bc0b70811 0x3d2204c4eb0fea 0x26618980f30132 0x1e1616e81d3058d) (w 0xf1c2ea8063071d 0x25c3298497073e 0x10fc3cb85f28feb 0x196419687f5083e)) (q (w 0x18f42c086510a8a 0x198405b85630cba 0x197a05bc0970ca6 0x2dc04b8653029e) (w 0x30403188da829f 0x5b40b785f30baa 0x194405b8137029e 0x25e04b86530706)))))) (q (q (q (q (q (w 0x2de3ef84290925 0x19742b1831b012d 0xd7422a414f8cc2 0x25c2a3814e8637) (w 0x22dc29f8658812f 0x119c194414f812e 0xdfc48c479788d2 0x120a3fac4e309d6)) (q (w 0x13c4271489d874a 0x13d402481dc916f 0xca227ac4e309d6 0x1bf221dc4430876) (w 0x1462221c3fb06f2 0x6ec45346fd89e2 0x238647a844e9173 0x91247ac10308a5))) (q (q (w 0x240e16182c7014e 0x53e32e882f029d 0x120a484c2590a71 0x3ca489c64b02b6) (w 0x78411349158066 0xc7c1918770922f 0x1bf62d186fc9233 0x22e248dc3790651)) (q (w 0x53a45cc51909e6 0x238204bc0970a7a 0x53e42a87f50646 0x248638d83f311c1) (w 0x24961ca834b11ad 0xca4494c3f30e35 0xda449283510886 0x20342c68701046a)))) (q (q (q (w 0x19842b1853f0a82 0x197404b864f0cae 0x24b602f81309257 0x772497c35f11c1) (w 0x1bc314493183ca 0xfdc38d493380e6 0xc8c49743f787fe 0xeac0a98482926b)) (q (w 0x53e1b4814e82a7 0x3c249bc22500f5 0x24e61a18027003a 0x24da496c0f71259) (w 0x13ac1cc88cf008a 0x24ee0de8036926f 0xb8445c85390ac1 0x2ac162885508de))) (q (q (w 0x23840ee810b08ae 0xc7c1a680450c52 0xe541cc88cf063a 0x13ac27181e511ae) (w 0x15040a748b986d2 0x195c40680970c9e 0x24fe3cb8454927b 0xfdc2b0890f1225)) (q (w 0xed428885d50652 0xe7c1bd893d077a 0x138c27581e51172 0x14fc04b864f06d2) (w 0x24ac32b880d0a82 0x1141cc437b8ca6 0x14461b684eb07ef 0xe5245cc3fb1251))))) (q (q (q (q (w 0xd8445b490f8662 0x115405488c6916f 0x2b2463c3690e36 0x14cc3ba40b18162) (w 0x244e1b484e28eeb 0x197c299856f09da 0x128404b864f0cc2 0x20bc32e837b0cae)) (q (w 0x141c2b749298cba 0x1984283c53308fe 0x197432f865b0b1a 0x194c1bd89290f62) (w 0x15bc47284808adf 0x194c1bd89290f62 0x21121bdc65d105e 0xfac499456f86ea))) (q (q (w 0xeac22b83990baa 0x192423f863b073e 0x193c1b488990aca 0xe6231dc65b012e) (w 0x24cc314882f86da 0x24cc1db839b0666 0xe641d8860c9253 0xec61b489331252)) (q (w 0x24a61f5810b08ad 0xe52384c3610e11 0xebc3fc492b86c2 0x211e1da88468ff3) (w 0xb2246ec31d11b9 0x14f447342418482 0x2394329837b0a8e 0x14f43d886610c76)))) (q (q (q (w 0x194c1bd85450a8e 0x11642e388c686f7 0x25c327865306f6 0x201c27a88548c77) (w 0xda422a81090a96 0x117c307845909eb 0x193c329837b0cc2 0xcf41ce48e5812e)) (q (w 0x1ed4314893311cf 0x238440380a9020e 0x1c6c1b4814f08aa 0x193c4728933918e) (w 0x117c3078459012e 0x2396330865306f6 0x138c27584f303b9 0x18ec3d8853f100e))) (q (q (w 0xca4084810707be 0xda41d783b508aa 0x116432b88c70e36 0x194c1bd845f0c1e) (w 0x155249ec0970c9e 0x24f447245558a66 0x24f62a388e58cc2 0x193a47ac3eb11e9)) (q (w 0x18324a0c0971246 0x1c0446383af076a 0x25040848649117a 0x24f431d87b10a7e) (w 0x198422f860f11ca 0x116432980970c9e 0x6e40d7460d86f6 0x18ee24e85d4835f))))))) (q (q (q (q (q (q (w 0x231a27ac4f51265 0x25c327837b08b2 0x19241de84f48c93 0x25c32781490baa) (w 0x117c307860d08b2 0x13d6329837b0cc2 0x23d40a483b10ba9 0x198422f860f09ea)) (q (w 0x183422c80970c9e 0x12521bdc65306f6 0x1c4432f43b188ca 0x21fc32844f58be6) (w 0xe6c19584f5085e 0x193c1bd89190836 0x194227ac657012e 0x197431e842d1036))) (q (q (w 0x194406089048c1b 0x247c32f4649885e 0x4dc247841f0c92 0x5842f981670c96) (w 0x195c48c841b092a 0x17cc27a805f0c1a 0x4dc0b381610c96 0x246420d848f092a)) (q (w 0x195c04b864f06f6 0x13d61bd84650cc2 0x4dc207892d08a1 0xd7c24a83950732) (w 0x246420d884f08c6 0x195c04b864f06f6 0x19261a588488c1b 0x23dc1bd47118ee2)))) (q (q (q (w 0x246420d87110a36 0x195c04b864f06f6 0x118c497460d8c1a 0x21fe19888488e23) (w 0x123c231877110ea 0x195c48c841b0c1a 0x21d61bd80970c9e 0x201c1b489371101)) (q (w 0x2322440c51b0a7e 0x106c1b4839510b2 0x14cc2b186571232 0x1dc443a88810cbe) (w 0x123c09b845908c6 0x246420d860d092e 0x195c04b864f06f6 0x201a27ac66109ea))) (q (q (w 0x4dc40d460d8662 0x246420d86488ee3 0x18f432b80970c9e 0x21d61bd84f50cba) (w 0xcbc02f88c50ca1 0x15241ca83990c8e 0x21d424b813706d2 0x25c32789190836)) (q (w 0x13d432e863d0cae 0x118c470409786f6 0x14621bdc851085e 0x198227ac32906fe) (w 0x18f447b48758b26 0x194c21e8851085e 0x25c33086570b26 0x22061d688508c7b))))) (q (q (q (q (w 0x18f4451c8a30cbd 0x1dc4328463d812e 0x17cc2c7865f0a82 0x1754327806302da) (w 0x19842ca864b02de 0x125c04b88750ca6 0x18f404b88750ca6 0x194406088da8ee3)) (q (w 0x5b42f980630a82 0x11842ea8493026e 0x196c32585a30796 0x164c2c885950ca6) (w 0x18f404b86570cc2 0x25c45187710c9e 0xda440389368c7b 0x196c325853d0a7e))) (q (q (w 0x1dc633085910b2a 0xee432d85910cc1 0x228c43a86530ee2 0x1e3204bc0970c7a) (w 0x22cc307463d85be 0x1c3e38780968ee3 0x21d62c4857f0a19 0x1dc409b81630c75)) (q (w 0x18ee09b80970afe 0x17523b8c49b0969 0xa340ab88a70432 0xbfc45286470be6) (w 0x49a0abc1bb012e 0x15fc3ba48a381d2 0x5144868646914b 0x18f430748c785fe)))) (q (q (q (w 0xeac241463d88be 0x87c09f88db8baa 0xb6c16f88a70c1e 0x18f40f3857f0f1a) (w 0x18f632d80970626 0x4dc04b857f0901 0x239633086530c7a 0x109c2f9816911b5)) (q (w 0x25c2bf870f0cbe 0x18f432d88e5026e 0x18ea387c6610ca6 0x191c2a1865f084e) (w 0x183c0af85f305fe 0x25c31e870f08be 0x18ee32986610cb6 0x25c2bf88c70901))) (q (q (w 0x117c0ab860e8c7b 0x23020abc65b0c7a 0x197c21385f3052a 0x18ec04b815711b2) (w 0x11520abc6610ca6 0x754163463b915a 0x1c3e0e181fa8c7b 0x19e23f1c45f0fc5)) (q (w 0x75c16448c78516 0x236e24f84ea91b3 0x2472c5650cc5 0xca247ac0fd01fe) (w 0x1c2a482c46d08d6 0x934164470b86c2 0x1d9a48fc2c7121b 0x24b6338800d0016)))))) (q (q (q (q (q (w 0x175c0ad85870b8d 0x19b410a8665042e 0xe6c45586688b8f 0x175c332815b0b8e) (w 0x19b42c38217042a 0x216629988588b8f 0x19c442886790a32 0x19dc18e85810af6)) (q (w 0x19ec27f86730a8a 0xd5c1a884fb0cea 0x11fc1d385d6925f 0x161c2bd841f042e) (w 0x24bc33685030c8e 0xb1a497c4fb0cea 0x56445549338212 0x85410b86650bae))) (q (q (w 0x10ec21e85f50cda 0x161c2bd841f0ce2 0x191c27d8675063a 0x116c01d49378a06) (w 0x13ec27f857b08ba 0x10fc48385f48077 0x854332803b0cda 0x15ec20f866f0cce)) (q (w 0x24bc2818647068a 0x19ec49b86790a66 0x151433b84fb0cea 0x6ba01dc4ff0ce6) (w 0x19a20d7c0210406 0xd4401d82039092 0x1c496403b8696 0x15ec20f8554868b)))) (q (q (q (w 0x24b627f86688aab 0x5c2265c4cb0aa9 0x171c08188fb110e 0x13240d781ad0ece) (w 0x113c229836f09b6 0x13c419483fb07e6 0x132c28c8215042e 0x13fc28186730c8e)) (q (w 0x19ec33b857b083e 0x14fc33c86710076 0x212433484ff0ce6 0x19cc27f82028997) (w 0x19a2101c4cb0a8a 0xca2265c4fb1256 0x19a426585559172 0xec101867509f6))) (q (q (w 0x104447042038ce2 0x13fc3398545089e 0xdcc33884430646 0x85c33a44cb8406) (w 0xf3c281864709f6 0x80c01d84cb0706 0x175c07b88f88b8f 0xf2c229866b0bea)) (q (w 0x16242e3884f110e 0x13ec33a82030886 0xec265832907e6 0x75c16344cb8ce2) (w 0x1e427e86468b8f 0x2a41d787670cea 0x115438f83290086 0xec45c83690e36))))) (q (q (q (q (w 0x19a433882030886 0x6cc10242038996 0x203442644cb9122 0x19d445b83af09e2) (w 0x1c7e338867309f2 0xebc27884bd0a31 0x1304271492b916e 0xce424f8934925f)) (q (w 0x15140a7449f86fe 0xce41b0892f093e 0x80c01d871f1256 0x1c7e0148204893f) (w 0xec338849f0aa9 0x127e1fd883c8077 0x155622a80a9089d 0x20f621b86fd10a1))) (q (q (w 0x19a427f853f0ce5 0xe9c390492b8076 0x85410b86650bae 0x19d42c3857b083e) (w 0x19a4281864709f6 0x51c32047218076 0x85433185d70cca 0x146433d81d70796)) (q (w 0x15ec26084bf09ca 0x140c32387210cda 0x13fc33984fb0cea 0x80e101803b0cd2) (w 0x14cc10a89070cc9 0x19ec2a285f50cee 0x19b410184f1110e 0x191c49586790e42)))) (q (q (q (w 0x13ec28186730cea 0x15ec01d866909fe 0xb0a01dc41f0ce2 0x19c41a242038476) (w 0x12fe1dd8494868b 0xb94390c29b0625 0x24ae4718886920f 0xd12497c2e50625)) (q (w 0x6ca49ac2e705ca 0x167423f44c7898e 0x1bc3b3447f8b06 0x29c161493780e6) (w 0x7b402e493d858e 0x175a4a0c11f0242 0xd124a1c6750752 0xca24a2c29b0542))) (q (q (w 0xed41ca49478662 0x94612882449293 0x79c4a5c24d05d9 0x253e0518180929b) (w 0x115c22a83f51235 0x20da4a8c3491237 0x105c22b495383aa 0x5fc0be820492ab)) (q (w 0xb360a882cc92af 0x24c6275893109c5 0x3b24acc7690615 0x25441cc495b869e) (w 0xda42754951873a 0xf5e1bc83d692bb 0x13da4afc1a3096d 0xfd422a496183de))))))))) (q (q (q (q (q (q (q (q (w 0xfb2478c8f107da 0x68c369496387ea 0xcce199882292cb 0x125c411c46b0835) (w 0x30c3f349678926 0x220644084948fcf 0x91a4b4c6390926 0x134c28c496b849a)) (q (w 0x13941bb84ea92db 0x25c62c888bc92df 0x25ce03580610bb9 0x4ca4bac3a90a1d) (w 0x2594336497780d6 0x10562ce841492cb 0x25e634b81490bb5 0x25ee34080fb0c2d))) (q (q (w 0x25f634580fb0c41 0x1bca4bfc4f309c9 0x164428449818b3e 0x13944b082c68a13) (w 0x1ac349496192de 0x198c2a1868e9307 0x17a4109869e930b 0x2c00385ac930f)) (q (w 0x81c00349898dc2 0x81c31f498b841a 0x1c317498d841a 0xd124c7c6870016) (w 0xbec331499185fe 0x344c7499385fe 0xa541038990931f 0x23024cac2a10536)))) (q (q (q (w 0xa544ca88c18602 0x1c9617a8724932b 0xb22133c2670585 0x3431849978216) (w 0x7340ea80071333 0xa64133899b8d32 0xbec33e879d051e 0x26764ca82f50e4a)) (q (w 0x1a64003800b1331 0x26640f3899c9333 0x1c94147829905ea 0x117c4524995932a) (w 0x26762108694914b 0x120a4cfc0ab08ad 0xbe433e49a1874e 0x16140e584e485f3))) (q (q (w 0x1a6c19686948397 0x269626687709347 0x3b24d3c2530585 0x73c10249a98062) (w 0x7340f382c6839f 0x269e12589a69357 0xbe2399c7330d39 0x15fc45542f98e56)) (q (w 0x194c2ea864f0b16 0x193e22f87748bab 0x11b424a837d024d 0x266417988a68e57) (w 0x26b612282c49157 0xb1a413c8270d75 0xbf432849af808a 0xb6c18949b18cd6))))) (q (q (q (q (w 0x26d60eb89a69367 0xb02316c62d0625 0x83400682db0472 0x1d9a4dbc201040e) (w 0x75c27549b985fe 0x26f61be84949377 0x18b24dfc2ff0ce9 0x1c9446081f1055e)) (q (w 0x26d4460462d85fe 0x116420f8492936b 0x18b64da862c9383 0x18b4103820d1321) (w 0x12d2316c7251182 0xf1c19444b5899a 0x41c22a43c18782 0x143a4e1c36f136b))) (q (q (w 0xc741ea49c589fa 0xd407643d387a6 0x271e2d1848e87ab 0x23024e4c5a11201) (w 0xca24e5c237042a 0x42422943c98792 0x273e22c8572939b 0xe624e8c4fd0b19)) (q (w 0x1d41cc49d386d2 0x166437c49d58776 0x1a5a3bfc77f0db6 0x27223a9c86d0ea6) (w 0x1ec4329415982b2 0x1a3c21285f68ca7 0x17d42a785fc8f63 0x108421285fe90db)))) (q (q (q (w 0x182421186d89393 0x109c2fe49c99392 0xcb425b44278d82 0x275e2768570896f) (w 0x109e4e484270d99 0x150c2a7899d0d41 0x27261aa8036933b 0x276618e88870e9d)) (q (w 0x276e1dc83cb12e5 0x2352466c1391199 0xcb43a249dd854a 0x19ac178869493bf) (w 0x278e0eb888893c3 0x279610c821f0689 0x106a4f3c4650e7d 0x125a4f4c4950852))) (q (q (w 0x3ec15b49eb909e 0x2cc07a49ed85aa 0x27c6035866893df 0xa7e21d829f13dd) (w 0x20324f9c42d093d 0x12a4407480d8952 0x128625484a0901f 0x264a484c3ff1211)) (q (w 0xa544a249f58c5a 0x1ca63948978928b 0x131a483c15f120d 0x165432044c78052) (w 0x18fe006863e92f3 0x55a3bac58f0ee9 0x11e446241578c72 0x22762ce889c918b)))))) (q (q (q (q (q (w 0x1eda4bac4fb12e9 0xbc448047b78b1e 0x5560aa87e29203 0x163214fc199053d) (w 0x167448e47e38b1e 0x22c623d88b0923b 0x15ca488c4791221 0x164c3fb49f78b2a)) (q (w 0x27ee17981fa93f3 0x206a177c2ef1179 0x1664242481b88f2 0x566178815893fb) (w 0xdea096c4770259 0xbcc185437b886e 0x141e2c3850693ff 0x2272500c2ff1189))) (q (q (w 0x11cc20a489d88e6 0x254e0048952882b 0x24723f1c5630fc5 0x13ec458447388e6) (w 0x19062d086409163 0x27fa177c59505dd 0x15ec283491d8b3e 0x1b6c09f86268a0f)) (q (w 0x263e343898e93ff 0x280e0018005021d 0x27da502c36913a9 0xda44a849f785b2) (w 0x84c10a8942940f 0x1afc1d385ec9287 0x17441d386169413 0x283616a87749417)))) (q (q (q (w 0x283e149828d114d 0x284635f832d0dd9 0x284e0c8854d0361 0x7c139854912d5) (w 0x15fc3fb496b800a 0x133425b4a158b0a 0x1bb426686f8896f 0xb5429989f8942f)) (q (w 0x138c02681dc93f3 0x283c1894a1989ca 0x286e22c8774941f 0x2876272896f09ed) (w 0x2c50fc00d12ad 0x2886103820d1316 0x262c005800d0b4d 0xa34511c20d040e))) (q (q (w 0x1702512c6dd0d36 0x1b8c003800b001a 0x81c1468297144f 0xc3f442978376) (w 0x1b2c29986ce8fd3 0x28ae28a84e29453 0x229a516c0a111b1 0x2841624a2f8602)) (q (w 0x8542a188c09463 0x18a618086289467 0x1405081b104e5 0xc0432985d48363) (w 0x9cc01080291016 0x89451988f301a2 0x18a42a78313026e 0x644146854d0362))))) (q (q (q (q (w 0x272c16d82c50092 0x854460878d0f5a 0x18a618089188bab 0x2e2329c57f0a6e) (w 0x5cc329825b0c52 0xc4c519857f0212 0xb140d88549044a 0x1e344e5854d05b6)) (q (w 0x8544608191051a 0x88451740b98baa 0x2e605c82150436 0x13920d8c4cd12e9) (w 0x14cc37245d583d6 0x2622314c6e30dc2 0x342e087550a66 0x18a631480070016))) (q (q (w 0x1c005800d0305 0x8dc31f46538952 0x25d608485c68f1b 0x72e17f81cb0ced) (w 0x19dc4e5c5330cf1 0x8ec40681cb05fe 0xbfc4a186688397 0xb124a1c7251182)) (q (w 0x239a4cfc10b133e 0x6b440348e780f2 0x263403c823b040a 0x264c161893d1372) (w 0x26e625488c10e4a 0x264c392830f0c59 0x8b40e5898c945f 0x12a451782c3127a)))) (q (q (q (w 0x230427681d709ca 0x21d20e5c7251326 0x1c9405c89bf1286 0x13141cb41cb8396) (w 0x12bc40382050f66 0x26e411d836d00ee 0x28744c882c3058e 0x18b4103820d061e)) (q (w 0x264c39280b91182 0xb7c49941cb8396 0x264c0eb81ca898b 0x42422a41cb9182) (w 0x162c2bf815290eb 0x230608682c882a7 0xb243c682e3058d 0x250e03882049267))) (q (q (w 0x120211fc23f0585 0x75c1614991884e 0x26e60d482049327 0x265a4dfc0a10591) (w 0x175450e4997847a 0x1ede21287b68bab 0x42517c42511d5 0xda446b4011865a)) (q (w 0x124c0de80989467 0x158c28f4a3582da 0x269c0dd8652946f 0xbec31685f69473) (w 0x28f643f83289477 0x212251fc4790bf9 0xca451f8a41865e 0x18e4300846108c6))))))) (q (q (q (q (q (q (w 0x290e31c86010eb2 0x17ea4fbc53313ed 0x290e5218a4588f6 0x1804005800d0be1) (w 0x5fa2f8c601000e 0x18ca523c00d000e 0x1ad4006800b000e 0x1adc0d186689493)) (q (w 0x293617d82b89497 0x1ea23c5c78b012d 0x1c744704a4f80c2 0x1ef62b387bc94a3) (w 0x294e06580bf0bf9 0x1d5a52ac5990b19 0x295e005800d000e 0x49c090803f00b9))) (q (q (w 0x1ff617d87fc807f 0x29662fb80c10d05 0x294c2fa80c10cd5 0x5040a285e094b7) (w 0x297e005800e94bb 0x169a52bc6d114ad 0x1b74005800d000e 0x2626006898894c3)) (q (w 0x298e03081a30f51 0xe42532c4db0a31 0xbec4b84a6788f6 0xcb4035839092e3) (w 0x32c13143918a02 0x29ae17d82b694d3 0x1f9a536c32d14cd 0x50c1834a6f8346)))) (q (q (q (w 0xf40bb4a7184fe 0x5de17d82b5056e 0x29ce06780d302fd 0x29d6281806b0f51) (w 0x1b4c53bc5010b19 0x1b6c3ca86d694f3 0x29f6030871494f7 0x186453fc46d110d)) (q (w 0x180a540c4310d8a 0x13fc1c74a838286 0x25e434a4a85865a 0xd2c24b813702ce) (w 0xc442b04a878eba 0x165429886cd0d2a 0xb542ba85770b1e 0x13b42b28a870c32))) (q (q (w 0x125c4e384591192 0x1d74194834d0696 0x16321a6c6c50b46 0x116c2de45318f46) (w 0x8e4162445b88ba 0x5dc0c281a488bb 0x207411987fd002a 0xa0c13d85a882ef)) (q (w 0x9ee080874a830b 0x1f0a141c1091245 0x1b3c2b286cb1452 0x16f603a89d28aef) (w 0x25c23aec1db0eed 0xdc427747778c72 0x13be1b4855486e3 0xab23e1c369119d))))) (q (q (q (q (w 0x147a156c1bb134e 0xda446948c99452 0x2a1e27c89709247 0x21f2544c7e50d95) (w 0xb3c17d86cd0ed2 0x17f2545c6950296 0x1fac24b4a7194e2 0x29c417d86c5110e)) (q (w 0x19ac17d83b911ba 0xbec29887690d2a 0x1a5416785950aca 0x1fba298ca870d92) (w 0xda44ea85df028e 0x2a2c36085310ec6 0x146c3e485450d2a 0xbec544853d0ed2))) (q (q (w 0x1a5416785650cd6 0x82c31b45318386 0xbec2c647eb8422 0x1a0a538c5650fdf) (w 0xc7c1a645318a62 0x13a246bc3b911ae 0x13a2543c4f106c2 0x8c2544c4f106ca)) (q (w 0x2a2e34a853d0ed2 0x1e8e403895d0f45 0x540bd88f50b85 0x1c6440e82b70aee) (w 0x159417d86350d4e 0x1da43658233059e 0x23d633586950d9a 0x16942d885b302ed)))) (q (q (q (w 0xadc00a80c5007a 0xbec12f881d056a 0x159431a86a70466 0xda43b14015859e) (w 0x5de1dd8496807b 0x19ac36580150d29 0x12c429f88f4802b 0xf42c642b58f46)) (q (w 0x159417d880709d6 0x1da400a45b38b2a 0xad42d984b10a7e 0x5634a81f11516) (w 0xf0215ac92b02ed 0x16ce24b849308d6 0x18643d1c8e3110e 0x14c400a48f58bbe))) (q (q (w 0x23d436040158d06 0x4dc0a58147027a 0x14c60a185fd0d8a 0x1f2427c82150d91) (w 0x115a47ac0150a36 0xb9c31b492b8206 0x2a3615086369517 0x186423281670e7d)) (q (w 0x1cfe36280f701f6 0x146c538858f0fb5 0x2a4634188f5151f 0x24bc4308255007d) (w 0x11940b3890705ca 0x2a4e1d688dc925f 0x2a560b688871051 0xbde102819d05ed)))))) (q (q (q (q (q (w 0x70c17b805f0255 0x159433582fb0572 0x2a4c54a85fd14b6 0x18e43b185450e7e) (w 0x1a0c00a86c51522 0xbde54786828257 0x834103892f0555 0x12fc4b48313152a)) (q (w 0x151423281671526 0x186417b86390ec6 0x23d409582cb05aa 0x4ae00a86830d8a) (w 0x28da155c56514d5 0x1ac40a7849b0f9e 0x85436484f909f6 0x1cfc15b42f78d96))) (q (q (w 0x19ac11982f6856f 0x18da17bc6cb0d06 0x23d6483820d040e 0x1b02388c3230e21) (w 0x159417d863910f6 0x8cc2b282fb056e 0x1a0c365866b05ee 0xc4c14e892e856f)) (q (w 0x1b2431b877702ce 0x8541068213040e 0xadc16a86190596 0x2a2a15bc68305ee) (w 0x59c18942f785ca 0x5409582b68eef 0xade2a286c68257 0x4ec2fe89070c31)))) (q (q (q (w 0x81c2ef86370282 0x293243dc20d0426 0x21ec00a492f8386 0x14f43b440158256) (w 0x21ee1d688868257 0x27b62b282fb13d9 0x124a535c1e90239 0x146c3e44a8b910e)) (q (w 0x3ac00d87d0951f 0x2a46129825701de 0x1fba54bc41b091d 0x543674a998ace) (w 0x2a6e1e08498802b 0x10de3ef84370925 0xf023dec2fb0f79 0x2a7624984950872))) (q (q (w 0xf5e37f83d70731 0x233246ac29b11a9 0x1f5254fc0fb05f6 0x14043ea4aa189f2) (w 0x1b1a551c5530ca2 0x14c44bc4aa58a7e 0x2a9e34a86cf0d06 0x1f22554c4610b45)) (q (w 0x159433582fb0fca 0x194428086cf0d06 0xda446d47e5802a 0x2aac3fe86ca9557) (w 0x19ac3f281c303e6 0x1ac428086c70d06 0x7ce00a86510a06 0xade3288501056d))))) (q (q (q (q (w 0x170c0bd8aab0aed 0x1f940e181c5030a 0x19ac31a86c303e6 0x1ac428086c70d06) (w 0x1b3400a86510a06 0x98411987c8830b 0x57c2fe8a5b050a 0x7ce36685010cd6)) (q (w 0x15da130c015056d 0x1b0c2d485c302f6 0xb4416985010c6a 0x67c12f417b8d9e) (w 0x984365823302f6 0x1944335868305f6 0x5ee0c286cd002a 0xb2c0bd82750625))) (q (q (w 0x61416a861903e6 0x543288aa70d9e 0x5ee00a8aa30d06 0x1b3c36085931179) (w 0x5ec34182fb0c72 0x299444984c882f7 0xd3411284d10662 0x1254540846d088a)) (q (w 0x18640b388fb092e 0xee428086c70d9e 0x13f436485030d62 0x3ec3de41858ca2) (w 0x1b2c367818505aa 0x140436385451546 0x29320c2c6510cd6 0x2a9c0bd873f0aca)))) (q (q (q (w 0x29c20f9c6cf0d06 0x1b342c78015030a 0x5ec55386830d9e 0x124c45c841a84bf) (w 0x97c3b18465092a 0x7cc16a861902ce 0x2a9c36786830d8a 0x163c53841f382f6)) (q (w 0x235c25a86c884bf 0x1b1c549849b0346 0x1d8c01e88db09d6 0x1b340f981c304be) (w 0x61436786510cd6 0x1a0c00a8aa702f6 0x7fc0d18aa483e7 0x238c42842618cd6))) (q (q (w 0x18435885df02ee 0x18640b3826100d6 0xbec36282b905aa 0x2142130c73f0aca) (w 0x5dc1cc849506ea 0x25a215bc16f0776 0x8ba15cc16708ca 0x7140e481a1033e)) (q (w 0x18d436186a703fa 0xaaa0cfc66b05f6 0x296a0cfc19f0e7e 0x67c165813513ba) (w 0x7cc130873f05f6 0x1b3c553817b030a 0x67e00a86510d06 0x18435882b70bbd)))))))) (q (q (q (q (q (q (q (w 0x686362805f00d6 0xf446d88150d8d 0x9840e181a1033e 0x194433582fb03e6) (w 0x2a9c0bd81850d9e 0xaea0cfc683002a 0x1b3c2b282fb0e7e 0x716365866b0466)) (q (w 0x28da0e4c25f0d9d 0x72401e84eb0936 0x1b2c11986cf1452 0x7ce53886ce8393) (w 0x124c24b84010b45 0x4dc22082a501de 0x4d409880bd14b6 0x1644364873f0d8a))) (q (q (w 0x68436782fb03e6 0x19ac0e181c90d9a 0x6863288185038a 0x1cfc30c82d50f79) (w 0x1b340d087630572 0x1b2c0e281c30392 0x1b140bd8185033e 0x1b3c00a866b0d06)) (q (w 0xa741894015954e 0x616428874e82f7 0x21420cfc851092d 0x68624a849708da) (w 0x19e03480670b49 0x12fa034c3cb0929 0x1244a841c582de 0x13a20e4c4eb0ff6)))) (q (q (q (w 0xf220f5c1e103d6 0x87431b41f38786 0x13344e241fd8446 0x97e17d8716845f) (w 0x9863ba89c111d5 0x1b1a155c4651185 0x214424942b78a9a 0xb460b58a9c8573)) (q (w 0x1a52169c04703d5 0xd54076434d8a62 0x64454882728787 0x14cc31343c9849a) (w 0xa0418344b58c46 0x1af41d38778897f 0x22d2298c4810842 0xc1433b457783aa))) (q (q (w 0x1cfe08489328b87 0xb1416481e305d9 0x1f9621088b28ef3 0x1ff618a83170819) (w 0x19ea449c0771121 0x252c16448b5860a 0x250a45ec1d7058e 0x1ac50048c383ae)) (q (w 0x236e030813291af 0x28024a1c0790409 0x10842f5494b80be 0x1cb2298c5310902) (w 0x1cb24b4c6251416 0x25a422f86f91412 0xbfc33d45318a62 0x140435b41cb8396))))) (q (q (q (q (w 0x1bc24b4c5030e5b 0x120c24083ab0842 0x54e22f81529383 0x1cb24e2c5910da9) (w 0x17d244bc58d112e 0x17e2463c7f1118e 0x25fa3f8c7f11066 0x3044bb483383a6)) (q (w 0x28260058a4692ff 0x2052505c3050cc9 0x88c31f48158a02 0x1b844c44a37843a) (w 0x260c50086649313 0x23be22c88ee9307 0x291e28184fd0d71 0x1b2a526c3050ce9))) (q (q (w 0x280401d4a658ac6 0x2a764b98a009523 0xc124afc32d12bd 0xbd41854aa381f6) (w 0x21f22d0c14b0b42 0x7441634aa58ada 0x9ee082827a9557 0x2ab6086810b0c65)) (q (w 0x297e003800d14bd 0x2abe2f685630bd1 0x2ac637985650d15 0x47a559c059023d) (w 0x29d255ac467016a 0xa6448a4a758346 0x245602880948533 0x2ade1fd840101d9)))) (q (q (q (w 0x18da55cc23b0589 0xa0435e4abb85c2 0xa045134abd8cd2 0x342dc4abf868a) (w 0xc22560c00b000e 0x342db4ac385e6 0x47a562c00b000e 0x16320f6c2e903da)) (q (w 0x4fc30a4ac785f2 0x2b2e2b3867c9593 0x2822566c5650cf9 0x4fc3094acf83c2) (w 0x108419685d295a3 0xcb4210874495a7 0x4fc0a485d095ab 0x2b6607d881895af))) (q (q (w 0x2b6e2ce85930de5 0x223256ec06b0d01 0xd744584adf827e 0x263c2b286449163) (w 0x159c2b286f695c3 0x1a442b1868c95c7 0x291c2c64ae395c6 0x2b9e09d861a95cb)) (q (w 0x2ba60a581450bf1 0x2bae0a2813f0bdd 0x5ce189822502e5 0x206a562c6df1589) (w 0x178c52f4aed80d6 0x2bc64b9813295df 0x189246dc0c111b5 0x8945624af388be)))))) (q (q (q (q (q (w 0x2bcc37c4af58432 0x5240a285ce95e7 0x2be63f1898895ef 0x2bc24bfc30112fd) (w 0x2b92578c301044a 0x1a040608af10aca 0x206a4bfc97f0602 0xda44984ae580c2)) (q (w 0x7c4407851115e3 0x2bf6180858c95f7 0x25fe4bf839f15f5 0x121257dc54d0e01) (w 0x1afa4bfc14512fe 0x2bfe060814512ee 0x115446780430ea9 0xe7c1b489d30aaa))) (q (q (w 0x2bfc4568145090a 0x108c180897f028a 0x25fe3fd87e8890b 0x1632580c3691262) (w 0x3040a289770e5a 0x158c57686ba8e5b 0x51457f854d0e5a 0xb6c2e281728e5b)) (q (w 0x13cc3c68a09051a 0xda427184eb095a 0x1cb406f847d101e 0x37e1808549090a) (w 0x37c0b9c80f029d 0x152420283010e5a 0x1014110817281bf 0x37c18085490e5a)))) (q (q (q (w 0xb9c1888a6a81bf 0x191457c8a2682e7 0x16fe17385be890b 0x17a21ffc3ff0a71) (w 0x23aa29cc6bb074e 0x171636486c71452 0x1cb637987e30ddd 0x1b1c535c56314ed)) (q (w 0x153c2a687dd0d9e 0x37e06f830104ba 0x2be62a785430d99 0x48257fc1db09d5) (w 0xb9c5624b0382c6 0x241c52f4b05920e 0x297e0a48ad70bc6 0x29da583cae30b19))) (q (q (w 0x17dc30586030aca 0x2862584c0df0602 0x884322862913ae 0x241c44282cb05ce) (w 0x1baa4ebcae303e2 0x1bb4374861f13f2 0x2b8c57e85010d12 0x203c571889913ae)) (q (w 0xc040f88b090a92 0x180a44cc5430a9a 0x1594180854d14ee 0x37c14a860b0bee) (w 0x5a418948999132 0x27e610f8ac093af 0x7c450cc70115f9 0x15243ca86069613))))) (q (q (q (q (w 0x182c2a686030a02 0x1baa06fc0df0602 0x150c37c86f514d6 0x29ae2a683010a92) (w 0x2c2e1d08963036d 0x2c364c487950c89 0x1912587c17f09d5 0x2c4e4c48b118ac6)) (q (w 0x70c0fd8061155d 0xc042c68b130f5a 0x89444c821b0a92 0x187c3f286c6962b) (w 0x29ac58a85010dda 0x226406f82951176 0x2b023f2c54f0a9a 0x1f9450c4ac18c3a))) (q (q (w 0x175250cc1f10a9a 0xb6c4eb4b1583a6 0x286458a8b130452 0xa5444c81f10fca) (w 0x15342a4880701be 0x11543f684568fcb 0x275e2a985308fdb 0x1f7450cc5630d9d)) (q (w 0x8843f249d793ae 0xd943fa88e0962f 0x53c4eb4b198646 0x87c58b87010b1a) (w 0x1524403854f0fca 0xc040f8825d1176 0x37c14a8a6b1132 0x22ec56b47e58a9a)))) (q (q (q (w 0x226406f87e5052a 0xb6c16e89f893af 0x20c44fcc61d0626 0x1f9409b89d7027e) (w 0x37e44c80df052a 0x263a3f2c8bb13f1 0x108c36448318fde 0x87c57a48998c0a)) (q (w 0xaee17d82ba93af 0x2a124fcc6dd1445 0x11d456f4a2388ee 0x1bf619286fc88eb) (w 0x28c2010c02112d5 0xbfc466496b8146 0xe4623b8390919b 0x142a518c2a11469))) (q (q (w 0x24585450b8b2e 0xad60ae82b4946b 0xdc21e4c2530791 0x5743d14371894e) (w 0x1e8e17e8814894f 0x29f240ac1470e81 0x13fc4af4a6b828e 0x1f960b487e492bf)) (q (w 0x7ea53ec5990ab1 0xbc43d24a858a06 0x25de23d897685e3 0x9924e0c4711381) (w 0x11c42984adf85fa 0x14c62b188d088e3 0x2762008c4770021 0xbfc53444778642))))))) (q (q (q (q (q (q (w 0x207617d881c91a3 0x2b8a285c4f90a15 0x160428349d9946a 0xbc62cd82f08a0f) (w 0x2c6251ac30112ed 0x11c4784a69846a 0xb0c256863e95eb 0x28223d6c7ad09ca)) (q (w 0x158c4e841e583ca 0x158c2a68a7893a3 0xc0406f86db0dae 0x182c4b9881a94f3) (w 0x1b2c4e886c89617 0x236c3664b178d9e 0x236e18085eb0c12 0x2c242b1814f1615))) (q (q (w 0x2b943034b098602 0xc045848b0b8bd2 0x236c2a6880f0b8a 0x182c4e886048b8b) (w 0x2c5c18084250c0e 0x171618088db0b8a 0x15342f28ae50c05 0x182a4e8c3010a02)) (q (w 0x2bf42b185ed15ca 0xc04585830113a2 0x163428082b693a3 0x274436786cb0ac6) (w 0x5bc0b682b78602 0x23fa4e8c13714f2 0x15244e848ff8212 0x1a24196868093a3)))) (q (q (q (w 0x29ee06f8a7a94f3 0x1112584c0651445 0xf44222c49711f6 0x1ec43414b0b90c2) (w 0x289c3dd8636962f 0x20c23ddc5f10c52 0x86c3dd483195c6 0x8841898275051a)) (q (w 0x93450982728f77 0x18240a088da9427 0x5042e848db8bd6 0x29ee1808a7a9633) (w 0x1f8c58dc1390c4d 0x219408485c5111e 0xc4c149822903c2 0x236c18089d103e2))) (q (q (w 0x219609c86208527 0x171444787951635 0xa4e180829305be 0xc4c14682190909) (w 0xb6c5864795843e 0x87c3ca82dd11b7 0xb7416d8a26963b 0x274458e8292963f)) (q (w 0x5042e242938602 0x26222e2c6070bd2 0x1e5458ec2dd05b6 0x274414985c5043e) (w 0x294424a42938602 0x10fc21c85c5893e 0xb7458681931462 0xa4c14a831305b6))))) (q (q (q (q (w 0x2bec18089d114f6 0x4e4446429383e2 0x294644384968f2b 0x2bec1498ae315f9) (w 0xa34242429383e2 0x4e411282b6890b 0xb7c16d8ac10be2 0x88410d84850626)) (q (w 0x12164e883010526 0x29ee44781391631 0x121458342b7856e 0xc0446d44858602) (w 0x124c21c87de91b7 0x79c46d8b0695f7 0x88424282950626 0x121618089d10526))) (q (q (w 0x1eee14989d10f75 0x140446dc54d0da5 0xd2c003878695fb 0x1d241dc84450642) (w 0x89410d82e51492 0x1eec57e8225056e 0x274411080df03e2 0xade24285030526)) (q (w 0xee446e86dd110d 0xb6c524854d0e92 0xa5418981e70442 0xee44e784948f0f) (w 0x66447b83288f77 0x34401b80f50872 0xbac12b84770792 0x37c0f388db0f0e)))) (q (q (q (w 0x88428185010626 0xadc14a822513a2 0x29223c3c293090a 0x241c32286290f76) (w 0x79c46d87870596 0x140415b82950626 0x88424285810a06 0x150c4e880df0526)) (q (w 0xade1d48a228527 0x2872242c7fd0d4d 0x1524149478783de 0x17cc51786588527) (w 0x194429988f30a9a 0x196c04b81570cbe 0xa4c10687730cba 0x8f40c047bb8322))) (q (q (w 0x1eb60eb87ac8ffb 0x1a2c2ec849d0d09 0x108434248db85f6 0xbec46d88f38d06) (w 0x1b9c27f86b891b7 0x53c2c686fb8df6 0x201c09b88db139f 0x97c37548db95c6)) (q (w 0x2b8c46d868f0de2 0x201c10382130f5a 0x2b8c40389ce91b7 0x55c3dd88da93a3) (w 0x28ba46dc54d0526 0x19642f98afd8a66 0x196c32f86610ca2 0x14cc30546598cba)))))) (q (q (q (q (q (w 0x1a243d889268cb7 0x1a0c348868d0d16 0x2c54114465f85f6 0x8a410387ac8453) (w 0x1a2c57e86888453 0x17dc34186910d1a 0x53c35b46618d1e 0x1c5c3d585e51032)) (q (w 0x23e23d8cae3100e 0x1b242f3860512fa 0x1ec633082fb0f62 0x1eec09b88070452) (w 0x236c0b7816d02ce 0x54c30942298a9a 0x1a4434586850bb2 0x28542c6415385f6))) (q (q (w 0x295c56086290c8a 0xb2c16f82db05ba 0x1a14452861291b7 0x162446d86910d1a) (w 0x229616582fb0b0a 0x236e16e81d71439 0x2b8c40388a5139d 0x198417d89d0914b)) (q (w 0x1a3a330c8a502be 0x1bac27c8ae30fde 0x201c46d86610de2 0x1eec14981570a9a) (w 0x236c45346618452 0x201c3d882db05ba 0xb6c16e88a68f63 0x15343d848a58f16)))) (q (q (q (w 0x19840b3816d02de 0x4dc14987bb0452 0x1b4c27f86b28453 0x1eee27f86be8cc3) (w 0x14cc453c5550b59 0x15d62ba857108b2 0x182c35f80631035 0x25a47cc6cf0bda)) (q (w 0xa4c11480b9042a 0x83440387ac8173 0x55c40388db040e 0x2b12114c2930a9a) (w 0xa34512883109f2 0x1eb6103820d0606 0x201c5718153139d 0xa3418941538426))) (q (q (w 0x2b5c57385e09063 0x54e2a68152939f 0x289c31488eb13f1 0x1eb418982e5158a) (w 0x81c1068153084e 0x108447549d18a9a 0x295c513862913f2 0x1fcc47a8907160a)) (q (w 0x834103854d13a2 0xa4c0ab822902a6 0xa4c32c41538172 0x18dc212873482af) (w 0x28943b985f1158a 0xc4c13a828d052e 0x236c103820d0606 0x2e4149880702ae))))) (q (q (q (q (w 0x10fc2e241578a9a 0x195c48c88a51462 0xa5418981530526 0x201c46d42298172) (w 0xa5418982290a9a 0x187a0abc0b902ae 0x219438b82298272 0x84c57187b1111e)) (q (w 0x1eb4189865f041a 0x55c149878b0a9a 0x5343d8428d8172 0xa3431286090bd6) (w 0x1eb41898213041a 0xa4c0ab878b0a9a 0x18a4517428d8172 0x27e42f88ac5144e))) (q (q (w 0xc4c14682e505ee 0x1534103820d0f5a 0x2e414981570f16 0x1a34493868a851b) (w 0x1dc3f442978d22 0x16dc2c686fb0b8b 0x2b8c14b82fb0e2e 0x125c4e480f4852f)) (q (w 0x163447486fa8cb3 0x10fc14b868905f6 0x34432c841f0872 0x66412b83c9019a) (w 0x84c1068ae305d6 0xa5e14a8313040e 0x27e431482611311 0xa5c1728b050ee6)))) (q (q (q (w 0x1534103820d02a6 0xb2c14981570f16 0x2e414682950626 0x1bac12f898482a7) (w 0x9742a681530de2 0x283a0a9c15715c6 0x86c1108215114a 0x2e614980b902a6)) (q (w 0x54e36d84210d9d 0x181205cc5490171 0x158c379415790ca 0x1bd42b186f884bf) (w 0xa3609c861a84c3 0xe62149c2e50eed 0x2e214ac4e90402 0xf9c22740b98a9e))) (q (q (w 0x181c09c8622852f 0xf2605e8a3485d7 0x2b02314c7bb0dd9 0x29ec10c85f10272) (w 0x1a2c27c86888be3 0x1b5427c86d28cb3 0x289c2108a568cbf 0x159c34447358c6e)) (q (w 0x3dc02f8a068ee7 0x1eb622c871a8eef 0x1b523d8c5670d15 0x1eee37886c90842) (w 0x1bd4447c5670d1d 0x236e479868e914b 0x2822474c3d91221 0x13e437541cd839a)))))))))) (q (q (q (q (w 0x5fc50e48f38de2 0x24461d28a2291eb 0x247248cc9d90b19 0x249c34f49858516) (w 0x272634d869d0d46 0x25824e8c0b905ea 0x7bc49e4a0f83ae 0x8f408588d883df)) (q (w 0x13a43938398942b 0x28960ec836d00ee 0x28be2db84f90b4d 0x2e44e882f51339) (w 0x169c4938754933b 0x209416249278b5a 0x2464493823d0216 0x2e44e4854f0e02))) (q (q (w 0x2e44e4814b133a 0x1cb64ce87010e5a 0x24660ea880912c1 0x42c50749c9900e) (w 0x1cb440389c9124e 0x28740f785b69393 0x7be48c81d709ca 0x1cb6403872d1392)) (q (w 0x153c3ee856302a5 0x1c042c6891984ba 0x1cb4210899d08fa 0x13e42a786c69393) (w 0x11f421089190b1a 0x267439689c903de 0x2b1a0f7c549100e 0x7bc57180b90e02)))) (q (w 0xbec17a867c8e5b 0x141c22c84ee9233 0x289437686e9124e 0x2b8c2c686fb09f2) (w 0x2e40f7872d1232 0x124f 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,18943730260033700543557558457627852834),(10,117660227911766),(16,6973707030560253272199),(29,119309226336310),(30,14362959967),(31,544755279439118145865691332752),(41,58337054090517623562469515),(51,14942159963120948363279),(52,1085491220019675281),(75,95663820357678),(76,66801121396443998319747208),(88,64383048328715367900954771),(91,8892357587952868188320),(92,1116998822741934174),(111,7121267441558950232111),(149,8966081495708430155833),(150,3210089270789955305489),(167,1090003066387349711),(169,1008923972597653593),(170,4612122919274195460125),(171,1080949682677350433),(172,53330676473881),(185,7121276473501243621524),(187,1013428677307007121),(188,11289920815357093109778),(189,1121502422705283232),(190,91819019944070),(191,94018043199622),(192,98416089710726),(193,124804368777350),(194,75264524628598617919791264),(195,14905419600110310195234),(196,92918531571846),(197,95117554827398),(198,99515601338502),(199,1116998273120780461),(205,136355885326525),(207,9187505493131415617696),(208,9187505493131415257245),(210,10847144907794660253702),(215,12215181455),(216,4722911480553876873233),(217,1035927981128999046),(219,14094393483),(226,1013430876330533009),(228,1026944973747601547),(229,1491007),(230,8412557569709665771688),(231,96218878623886),(238,837765199746654346),(242,1067478468093370536),(245,1654957),(246,4462605538907061055616509398958228),(247,41210936217146210566373560281142665310),(249,1085492868750647441),(252,4058747601066272350250),(254,1085485170021245014),(257,1094478076094881962),(276,1035913683047555097),(279,4722911480553876881455),(280,68723839295544),(282,16175087821),(287,1094478076094898346),(288,1094477525197996179),(289,1089973376620331187),(290,1089971177462849682),(291,1089973376486105234),(292,1089973376620322962),(296,1103514961828012178),(303,131949650665584),(304,136355683197048),(307,846779546699489450),(317,7896048723000072126550),(321,120960172122269),(326,1008892084880678937),(329,1013416031379955869),(330,1062963875161915567),(331,133605428486346),(332,65288746528717261354746001),(335,75263159357832243644145800),(341,123709018054801),(342,9150449854505146466456),(346,8412728721337704718481),(347,4169428079254035374094),(348,9187505493132220924064),(349,549471593488007194),(358,576496490390986769),(360,1026944424863801489),(361,11611005067),(373,1089956881932107809),(375,563010432869605435),(376,66524816007200),(379,7896075762190894997590),(380,105565599940671),(386,47832447057946),(397,14765211723),(409,1085481323139809415),(418,819754099772031030),(422,117660629778465),(440,37480722217142522764345388),(445,9187568545176607203530),(456,463918595677175855),(464,14765482123),(472,123709018079389),(480,1026944424327389329),(481,65289705903524282327285908),(484,83018429882400),(489,1080987069898670224),(490,65289410570967669760229521),(491,72543814313632103021019278),(493,1085497267132694729),(494,9187491964736656015496),(507,936862535503929483),(511,134706416558260),(513,72542670448848202592682128),(516,1080988169074720955),(521,12885680192),(522,508960090113040416),(525,1026944424327389391),(531,1117015867252736089),(539,9187564041576979857568),(541,1121521666105114777),(545,125359158403281),(546,74961702814824861019668632),(557,123315045737123898500644930),(558,846779546430816403),(568,614080524921291509471438888992),(569,549501283456376894),(570,53330273607702),(571,1085491218744606873),(575,4538408002222931247184),(578,117654052954134),(590,4169401061505165950993),(591,1026944424931434696),(592,1859799),(593,508960089509019662),(594,8855450584058294812829),(595,1026944420635943057),(599,15838961803),(601,1022377595532795974),(602,1089956879851757596),(603,36574175502955780592230438),(607,38690090632502035968614432),(610,106115422830749),(611,109413622153383),(613,8486322025257252274310),(615,66524144877593),(618,1117024664621465768),(619,1080992019110232232),(620,1117020816129196200),(624,1022428728394137754),(631,14765645971),(634,72846340947973834312122568),(635,131957301805228),(643,309521584070648515997811310680),(644,4612194985665668907088),(645,66528037666919),(648,124258774278283),(656,4612235524110098776114),(657,4501523521823851372599),(664,4612203994514325225534),(667,136355885498580),(668,8929151952371149709393),(669,74960522106096258303393944),(682,14765605011),(683,4722911482203211227161),(695,1026942225639629000),(698,40213244260945597373417346769148018748),(699,846779546028187787),(720,6510092344),(721,1085492869623087313),(722,14942159955973048975366),(723,1035908187906162790),(724,15089887040847405711394),(725,1049409090042626104),(726,1089951383434608754),(727,120956615057555),(729,8412728726285708402833),(731,1080944184179867760),(732,702641815480746012),(733,102816082608270),(734,114363102257297),(735,8412584596254762442891),(736,1116972981198831736),(737,8929043849485605928986),(738,1035945575932354699),(739,103366643802266),(740,8855139778499468304443),(741,127007955288150),(742,436892598725197841),(745,48384350666807),(746,16107978922),(760,7121253952754260574241),(774,1089995918286594247),(788,126457662636143),(790,102816552321087),(791,837749804301860922),(792,864771402066083904),(793,927821796849270862),(795,963869287847886934),(796,1835103),(797,61056436064227560790884384),(798,846779546028163211),(799,1026919683100868776),(800,563003284097818656),(802,98967590600828),(804,119310971953353),(807,38690238458685344318980125),(809,124806650757288),(810,1089975025887764626),(812,1080990366889271354),(813,684613671666475032),(815,1080990369439408224),(816,1035951073422860384),(893,131956832059503),(894,1085495068646342861),(895,113813011112078),(896,131956831797359),(897,495430047025676305),(898,9150621011629736509529),(899,783720353071489158),(900,113813211979918),(901,113813212225681),(902,1026940026482163865),(903,770176013581017102),(904,1089994819244777677),(905,576514084523606048),(906,423374101248393230),(907,4722915984153504366654),(908,544971292731129894),(909,14765670607),(910,1026940026280878283),(911,896312544523829383),(912,869298094323531929),(913,1026937277300465809),(914,12886392895),(915,16108069073),(916,123158188392481),(917,8301958174457740894356),(918,337600322000791262070071445269344051535966),(919,1094477525801844870),(920,1013423728900579470),(921,594269252019235509207277502520),(922,74961665921321318558793817),(923,3468267139273010126862),(924,38690238206454625577926688),(925,111610899841052),(926,1085497268139466959),(927,8412557571358597644445),(928,70373106745376),(929,851266649557827642),(930,436897548205604886),(931,1013424278857842841),(932,1085491219751624864),(933,963850593868234838),(934,576496490458341408),(935,1085491219751575712),(936,86322065752122),(937,15033958529),(938,80273610948732),(939,1008886590141939808),(940,1026944424931369167),(941,1040449725382910154),(942,12617998475),(943,8301989711202151415872),(944,14362312799),(945,14362984543),(946,123709555318944),(947,819735405792378934),(948,9150548936445525671993),(949,9150593984536427307062),(950,9150593972441799458873),(951,7896075762185391259694),(952,1022377595532795942),(953,1035930177131929702),(954,563016481593065532),(955,125358217322511),(956,7084391996402779259034),(957,136352327803005),(958,136348099911726),(959,16644833409),(960,131951596937240),(961,121508719665298),(962,106115422855322),(963,1080994217864962218),(964,15369683039),(965,102266259095598),(966,8412557571359201657000),(967,113261375381550),(968,1040432130981970062),(969,85766269542459),(970,423370802512207894),(971,125359158263965),(972,927847083804196911),(973,927847088032440384),(974,12886327359),(975,136353267253343),(976,136353804124255),(977,56628540203022),(978,4722911454162846146592),(979,7563885732483294199948),(980,60476293955598),(981,1035930179346415643),(982,14094557277),(983,47832514355250),(984,1080966173405634672),(985,131957301846188),(986,1080987070167130256),(987,4612231017210057261081),(988,4611978786491785805853),(989,9150666047630171045977),(990,517946946456313882),(991,972895731307823254),(992,68916704763853643288092822),(993,13960339591),(994,968387732895285383),(995,125358755668122),(996,7651246166),(997,102816753819802),(998,6309281903255692296206),(999,117655596744790),(1000,977373487780929670),(1001,136354944974934),(1002,8053899350),(1003,16710942806),(1004,16711041110),(1005,8053997654),(1006,7651115062),(1007,8892357587952868163744),(1008,8486466158039661658246),(1009,4612231017211601076286),(1010,7121285486747543805980),(1011,4464503913093844484121),(1012,1035945575932084363),(1013,1085485170021490774),(1014,1008918480274292890),(1015,576527829895462971),(1016,1116998270905163831),(1017,869298094457725081),(1018,131956563747018),(1019,38690238463189493702164509),(1020,1085492868750647503),(1021,15167774859),(1022,842273747645841542),(1023,33249260347934903093248014),(1024,8154037410059590205548),(1025,1067423488015188048),(1026,316950433490470860304020889629),(1027,16242229475),(1028,15167873163),(1029,13893157006),(1030,2040035),(1031,1859767),(1032,118211057508499),(1033,3800457151388492054542),(1034,70373106745361),(1035,30790016974873),(1036,355818457570426897),(1037,391847254589382670),(1038,517946396499173398),(1039,120960373448851),(1040,133605428469962),(1041,8412728729037776216221),(1042,851250702679785504),(1043,1089984367642452046),(1044,1026944424595808416),(1045,1085491220020134095),(1046,14094557338),(1047,114363101986955),(1048,869298094457921696),(1049,132506319282349),(1050,8412728726839155613899),(1051,8929066404872709161106),(1052,96218408665227),(1053,133605092835482),(1054,9187564043776204480729),(1055,15101214925),(1056,7084252354570109820987),(1057,4722911482203815600184),(1058,1026942225639637192),(1059,1085485721589465289),(1060,13960339654),(1061,1080969475833266320),(1062,74962293209726508034818248),(1063,1026944424662982860),(1064,1121521666642092236),(1065,4612235524110098907218),(1066,131956563632332),(1067,14094540954),(1068,71633577741666679998275676),(1069,596757224307513005136652697692),(1070,124258841370826),(1071,125359426871496),(1072,9150598488137598763160),(1073,1094477526070542490),(1074,1080949679992348697),(1075,106115221528736),(1076,123709823721632),(1077,85217990074400),(1078,83568655515672),(1079,436883250863095830),(1080,4538335941879778246681),(1081,819750799357165583),(1082,120959836577949),(1083,133056142303399),(1084,1013430876196315281),(1085,8412728726838752960665),(1086,4464404833902378024992),(1087,127007553347785),(1088,75264044999739154682732704),(1089,423370802713542678),(1090,869298094524833945),(1091,1026944424662892697),(1092,134702725243050),(1093,4722884457306241089595),(1094,423370802713567254),(1095,1116994970424639603),(1096,96218677321870),(1097,932341341543014539),(1098,114363102093451),(1099,69520835262927374702329903),(1100,8855401009271242760281),(1101,15167996043),(1102,508960090381475872),(1103,3468343704314966097937),(1104,3468343705964233539601),(1105,544759208448090440205664985228),(1106,1117025760978100344),(1107,8929215034653381017714),(1108,1094477526070411403),(1109,7084360467906450227263),(1110,8154037394664548139040),(1111,126455515504774),(1112,111608014168081),(1113,38690238350587407785787421),(1114,819723307741085722),(1115,132506319446221),(1116,14564368591),(1117,869297544769020057),(1118,7084391993653597536410),(1119,55616491349509745386070151),(1120,102816283967627),(1121,842269348726972551),(1122,391847256132943886),(1123,1116992773347090489),(1124,599227661047023988480561299506),(1125,4464391319254533873686),(1126,423368603488960537),(1127,114363102478471),(1128,47832514355238),(1129,1085491219147604103),(1130,1013416031648391321),(1131,391856601981902880),(1132,102816284008602),(1133,9150593984536695742522),(1134,1035945575999725773),(1135,130307229155533),(1136,1089992070465749194),(1137,123708816728209),(1138,837769594638655542),(1139,1040445326933483655),(1140,116006597615641),(1141,544999334170386520),(1142,4722929468561355440157),(1143,8154438232074015719456),(1144,73147908202978552159813771),(1145,1117024664419237999),(1146,8855455063464169521286),(1147,133056008208589),(1148,64685132092567345701568544),(1149,123709354016928),(1150,123709354033359),(1151,106115422896285),(1152,576496490122575897),(1153,8929070911221921120426),(1154,1026944424931295389),(1155,106115020071065),(1156,134706416558269),(1157,355818457369100305),(1158,851283146058317978),(1159,1040445877025063113),(1160,4169428084752130891790),(1161,15839543503),(1162,62870046285209169762017416),(1163,864786797443743888),(1164,12886425663),(1165,1026935627563204762),(1166,508942495779250208),(1167,102816485294234),(1168,8929215042904819097802),(1169,132506252337287),(1170,8486479672687237652682),(1171,2765621837830482018865935800057861698482847832),(1172,133604220297363),(1173,115462278193299),(1174,927841586246377526),(1175,770182610516664346),(1176,1017924578943811722),(1177,68915671624569631903293594),(1178,7121294492848293650486),(1179,7637771781922016583734),(1180,569517707961641409315949715604),(1181,109960827576454),(1182,103366643761299),(1183,1026931779137937562),(1184,544755278406032920444406988938),(1185,932341341542989959),(1186,869296444452053046),(1187,8523422699330979070151),(1188,1085481323207401670),(1189,78620920307744),(1190,105565801308316),(1191,98416425255046),(1192,1026934528051200142),(1193,8929066404873044705419),(1194,968384983914987671),(1195,788210208669253766),(1196,5030567478077582940749641472786464),(1197,65289410746611903719719060),(1198,15168299178),(1199,3837386685927263756335),(1200,1080988167933608090),(1201,1089992620221554834),(1202,8486511180284925698087),(1203,8412728726288862544029),(1204,126457662529583),(1205,103366643605651),(1206,1121528814205796553),(1207,15168282794),(1208,563012083211026491),(1209,113259361722383),(1210,103366643802269),(1211,355818458577109014),(1212,68723839295520),(1213,927843788289327131),(1214,1080966175620202523),(1215,1035952173472145547),(1216,131950053392449),(1217,62266764079580672197779488),(1218,4464621008332886638617),(1219,1089967324742025232),(1220,1089970077414260850),(1221,1026926829993582727),(1222,8412584591307698462866),(1223,837768498281513018),(1224,5030592243526353851597226603413536),(1225,103366643826863),(1226,12416393279),(1227,102816619511955),(1228,864790096045736000),(1229,58035339234529919429312576),(1231,111063292403859),(1232,38689205319407381053177873),(1233,8486466149785069477952),(1234,8375366807148838051878),(1235,102816753819818),(1236,65289410570967669760229511),(1237,102816082665626),(1238,73146948904729977818398866),(1239,846779544618786955),(1240,963870387493060671),(1241,869297544769216672),(1242,120959836332171),(1243,68915893003515662766858383),(1244,824254950485901447),(1245,124258371461295),(1246,1013430876196044941),(1247,842270998262898835),(1248,614090799757528876717321748497),(1249,14765236363),(1250,1080987064529297504),(1251,8892357587952868196564),(1253,9150404784419448447030),(1254,120960373448861),(1255,123155772473377),(1257,13960339598),(1258,1013423729169260689),(1259,106114952863856),(1260,133055269396603),(1261,1085491219280551951),(1262,1121520015226929305),(1263,3800466176732373311510),(1264,963875885588070463),(1265,134702725243055),(1266,869294795721416758),(1267,1026944420837302426),(1268,68917073743778261719703712),(1269,8412728725739174199456),(1270,68723436568605),(1271,65288783476248604570755208),(1272,927841582420713487),(1273,1026944424931434711),(1274,12215124031),(1275,37783433413509929845137437),(1276,1035934029248323686),(1277,495431696293117966),(1278,4464548966684519170080),(1279,123155772309537),(1280,47832447057934),(1281,102265051635847),(1282,123708951093393),(1283,125358218363022),(1284,1026919682631098536),(1285,7084369427269700288538),(1286,4612231017210392829981),(1288,1035941172315086919),(1289,57128534202868602909147270),(1290,102816619552915),(1291,1117019159747502185),(1292,117655999504470),(1293,995364245246730300),(1294,131956563345578),(1295,564555066033151200969620537478),(1296,1026926829993582734),(1297,463918595744325646),(1298,131955288301707),(1299,1116991675178483832),(1300,1089988765688963158),(1301,132506319462602),(1302,842270998598443155),(1303,8855473063568490938479),(1304,1013428676367556761),(1305,1035945575999725768),(1306,43433863675926),(1307,1085492866602918033),(1308,1022419932166848682),(1309,819743103312715800),(1310,8523422699331046203596),(1311,117657945497624),(1312,118211460325577),(1313,121506236194840),(1314,113259898986520),(1315,131955220668463),(1316,927840490828922958),(1317,8486430115490425069607),(1318,8855256872091256094746),(1319,60476293955601),(1320,8412728721890614706329),(1321,117657945169943),(1322,4501550550019692281918),(1323,1008905284121591904),(1324,963872585039691799),(1325,117659959230487),(1326,123154966257689),(1327,58337017233056073467568161),(1328,1035926881885814886),(1329,495452587550957585),(1330,1089988765957447766),(1331,495439394686681102),(1332,133056075317453),(1333,423374102255026193),(1334,4058747614811778531342),(1335,36573806464468972835561497),(1336,576529479162904635),(1337,968367938397724810),(1338,56630150881327),(1339,4722915978655341985839),(1340,8486430117690052501562),(1341,85772108693537),(1342,544999333096521784),(1343,8412728729038312677529),(1344,8302030247994227081244),(1345,1035911484024561697),(1346,355818458577190926),(1347,132505044361386),(1348,16174915754),(1349,8412728728487684472985),(1350,64684652625860011387723862),(1351,16308289622),(1352,8006706644150860906510),(1353,1035951623716331725),(1354,8412728721340859162777),(1355,8412728728488490205391),(1356,576523981604765755),(1357,68917073743777711762178193),(1358,7600707124547123798048),(1359,423370804257071129),(1360,65978281877590),(1361,391845606865502237),(1362,309522188754829154913249329184),(1363,117660630597718),(1364,1085492869623161041),(1365,846779545893945483),(1366,927844337978490958),(1367,133050571644944),(1368,131953878589552),(1369,66498483964537087903039633),(1370,7859033637662647066764),(1371,8154420235271450837128),(1372,1094478076094881946),(1373,64684505060910222651138134),(1374,9150512902143969075257),(1375,74960116241692341310070841),(1376,810742502202245148),(1377,576496490458243104),(1378,1080962878159519856),(1380,864776896872185889),(1381,864793391291850816),(1382,864793391426134080),(1383,125356406562984),(1384,837755299107913761),(1385,4464575989931483717687),(1386,4464575989931483717654),(1387,85771571437601),(1388,2914864819260746866705),(1389,16107184225),(1390,927843781712404495),(1391,247725470450499606),(1392,837768498281513083),(1393,16241868923),(1394,3210012717843029893137),(1396,105563317608481),(1397,85772108308513),(1398,3210089287284039090201),(1399,810742502202146832),(1400,1017927327722881162),(1401,1116978477548707933),(1402,73147908135406415270502539),(1403,83572548182049),(1404,12281905238),(1405,8892357587952867737753),(1407,124258371461259),(1408,8486520205083816706222),(1409,66498041368780108440174737),(1411,8929061871582240817214),(1412,3800421136337515962385),(1413,5030631860934444735308793803636880),(1415,1017924576259162246),(1416,810742502201974899),(1417,1089970077414260859),(1419,9150548933144977547322),(1421,85770228736025),(1422,8929093430319905046642),(1423,9150454359204419666040)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573549,get4 s2573549 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573549 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26761b487f50aa9 0x163437d8a250b6e 0x24645718807124e 0x1cb605c81ef0e5a) (w 0x249e210854f154d 0x7be0f780b90e5a 0x7ba396c107127d 0xdbc47841ef8a92)) (q (w 0x22a44e8c0091393 0xb1411e817e941f 0x42c2db4ac7858e 0x20be037882e95cf) (w 0x3aa445c88b0d3d 0x1a7a57ec0af02ba 0x2c1633e85670a92 0x472586c1d91135))) (q (q (w 0x8f41644b1582ba 0x5fc1644b1983ae 0x159c3404b218302 0x2b260a58ac89647) (w 0x1a6a592c14b0d25 0x1f440754b278296 0x52c31847d181de 0x2cae08381031653)) (q (w 0x1c6a596c0350129 0xbd42c64b2f915a 0x1bac27c80b90d42 0x1be2598c1ef0de2) (w 0x283c599c68f0aca 0x2cd61b487e0941f 0x283c2c28825158d 0x7bc05c86a11662)))) (q (q (q (w 0xda444e86bc966f 0xfac229845708b2 0x283c2e08b37114a 0x153c59881ef0de2) (w 0x42c08685c0941f 0x2292507ca0f03de 0x7bc5988a0f0a92 0x2e40f786a10296)) (q (w 0x229619686ba83df 0x284a1fbc04d07ed 0x6041644a0f8f96 0x1ba2509cb1903ae) (w 0x145427348a5914a 0x7641b680770732 0x139e53b86ec83b3 0x136026800911e1))) (q (q (w 0x284a31ec63d158d 0x29da4e4cb191392 0x153c4e4864b0f3a 0xb1a325c0b90d36) (w 0x169a026cac7009a 0x22bc1394b1994ee 0x9d422c8453014a 0x8f4299887d0ae6)) (q (w 0x2cc453b86e89663 0x274427380971632 0x1e7404b804d0596 0x153c32580b91392) (w 0x284c0eb889a89cf 0x140c58086b68c97 0x1e2c403858d0a02 0xdbc58c489b85f2))))) (q (q (q (q (w 0x22b4229845507d2 0x139c17c878b1136 0x2e427389270172 0x1154276880085f3) (w 0x1a4c1b4878b89c6 0xbec34d858d09fe 0x1a7c35185330cfa 0x13fc3404801900e)) (q (w 0xda44bc889b8d12 0x1e2e299858d0f16 0x76427184ed0ae9 0x163427f86bb06d2) (w 0x1e2c34686e9059e 0x76640082f5100e 0x25442bac20109d5 0x163427f86bf06d2))) (q (q (w 0xbd40ec86ed0dca 0x139c17c8801100e 0x3c20ecc0b903de 0x1a4a17cc34b069e) (w 0x15240ec44e79346 0x22bc0dd827283b3 0xb2450781e31626 0x2b1c590823d014a)) (q (w 0x1e2e57184530742 0x2b4507811b05d9 0x200611e82c903c6 0x2c8440080cd1321) (w 0x2b8c0db8ac70a9e 0x11f40ec878b08b2 0x158c45240cd8172 0x101c19589491422)))) (q (q (q (w 0x229653286ce9003 0x153c45284211001 0x138c23784ad127e 0x3341ec844707ea) (w 0x76411a847d0f16 0x2b8c325880703de 0xe52066c80703b2 0x159453c41d98ff2)) (q (w 0x152406643f59422 0x1a8c22f8614819b 0x18c416c864e88df 0x42c2dc85ad0eaa) (w 0x33405c88090212 0xda4587464b900e 0x169c3f784ff0c66 0x193e57188070c5e))) (q (q (w 0x1a8c30a846f1009 0x1e2e571867d0d3e 0x15ca3fbc2d90fed 0x13fc3c986170f5a) (w 0x15ce3fb861f0c26 0x2b8c2b988b30969 0x13fc59786be896b 0x2c1c3c584b50dda)) (q (w 0x246432780a90206 0x192c49388071012 0x1f82054c0cd0172 0x1afa066c04b0086) (w 0x2b7403584b58aca 0x2a62a480a88ae7 0x1d0a325c3bd105d 0x1344e682cb1436)))))) (q (q (q (q (q (w 0x1a7c2a782af07da 0x2ca40a58051156a 0x4dc574847d0e52 0x222c33e404d9592) (w 0x1e7404b8b270a02 0x2e4054804d0c9f 0x2662026c0a90296 0x874170814b0446)) (q (w 0x2423e8729158e 0x2a4026864f1592 0x2a40a580b903de 0x2e45648b2b0a92) (w 0x52c34c404d8152 0x11f410b8728843b 0x7bc054804d0172 0x2a61de89d2809b))) (q (q (w 0x2122327c3e30835 0x9ca3a1c3691236 0xcf4403478b84a6 0xda440589310f5b) (w 0x234c0a747f78006 0x18e4407854906d2 0x11ec35a48018ec6 0x222e23d86b6900b)) (q (w 0x1ae2456c1430bf5 0x6ec0e648af88f6 0x106c46741cd840a 0x153c40049198c72) (w 0x249e23d86329003 0x1d2a4c8c47b0d7d 0x11e436349c988f2 0x286e23c86c893a3)))) (q (q (q (w 0x1524532c807029d 0x4344784a778ec6 0x11841f648f18012 0x29e631c845708aa) (w 0x29da55ac0430fd1 0x11ec35d4a778a9e 0xc8c1bb88e095bb 0x22542a48a7886ef)) (q (w 0xee440089c906d6 0x249253cca770c72 0x18e41dc8749007a 0x2cd4043807a9603) (w 0x2c0453c80091002 0x15d459a4a7794ee 0x200453b880f007a 0xda449248018a9e))) (q (q (w 0x12ac256851894ef 0x153c400876294f3 0xdac44a84549003 0x20062a688009603) (w 0x113a583c47b0d01 0x11e43414b1386de 0x200423d86688d07 0x29140b6841288f7)) (q (w 0x11ec31c82850502 0x213c208883e948b 0x249c050841c8823 0x104a1a0c7630682) (w 0xabc50181670e72 0x4dc31c858b0afa 0x1e3c4ed88128b17 0x145427281c303ae))))) (q (q (q (q (w 0xf141a0858b160e 0x2914247888b08f6 0x18e458984530926 0x162e42188ae8683) (w 0x2914445857d0682 0xd0629986390926 0xd041ef85a30b15 0x20143b1857d0a66)) (q (w 0x124c522848f1116 0x1e7c20889910c72 0x2b7425085410a96 0xd0631c8763100a) (w 0xd04424840f0e35 0x19aa207c639091e 0x1f2239cc80108f2 0xf4490478f88f2))) (q (q (w 0x18e4247840f0682 0xf7c254841a881f 0xeb41dc871b10aa 0x204e31c8341081e) (w 0x23c223cc4791451 0x14743c7484386d6 0xd0438d83d90b06 0x53c40384b10936)) (q (w 0x103c1dc87a108f2 0x11e640983410c72 0x11e40a7853f100d 0x18e420788130772) (w 0x13c442743418682 0x10b441a875b109a 0x5b451f440f9056 0x18e414282810826)))) (q (q (q (w 0x233c4e444798e72 0x1e3e3b18b010aaa 0x1e3a409c5470681 0x1e2401e871b0c9e) (w 0xd0431c88130ec6 0xd062a0879e807b 0x118c4278497148a 0x193e4028639007a)) (q (w 0x11642c1857d10b5 0x14cc2be85ab007a 0x152c445858b1322 0x264456e857d0a66) (w 0xca21a0c3410c9e 0x11842318a791482 0x21541a08639007a 0x18e423183410942))) (q (q (w 0x13342594341807a 0xd062a383408967 0x107453985571485 0x1fd4272844706de) (w 0x14cc266850909da 0x15042a5879f1116 0xca445783490942 0x2b7423d89910b46)) (q (w 0x118c2c3857d100a 0xd04243839f08c2 0x215223dc03d0c72 0x118c23d83b90942) (w 0x151c1a0803d0c72 0x1d6423c84968683 0xd043b1803d0f12 0x296c13144798c72))))))) (q (q (q (q (q (q (w 0x200443f855088f7 0x1e2419487630eb2 0x18e401e846108c6 0x80403d44878682) (w 0x144427580870a13 0x1d641b489d31232 0x2144414880d08c2 0x1d8c01e8463090e)) (q (w 0x121e31c83410f12 0xa1423c88871485 0x1e2401e863908c6 0x13aa23cc3410e72) (w 0x104a284c5110a12 0x24a410a86830462 0x115c44a89c900f6 0x1d8404385090a52))) (q (q (w 0x24644e987a108f2 0xda4492882908c2 0xf43ac84870a8a 0x18e41a087890ec6) (w 0x286c25988548827 0x2744424832b0826 0x118c2c387a10a8a 0x1d8c01e87890eb2)) (q (w 0x14f424386390682 0x10942fd403d890e 0x60c0c588f48683 0x104e463830a8317) (w 0x132a23cc4310925 0x1b7c194448783aa 0xefc42f8a8a8967 0x95405d43bf878a)))) (q (q (q (w 0x16322abc0ed01e6 0x1fc4332457d807a 0x165c2c786f28b07 0x163c2c886f08b0f) (w 0x51c09e85d08b17 0x16ae40c85ec8b1b 0x17fa31cc0630bd9 0x295a327caf714ba)) (q (w 0x2c94359468394be 0x19ec17886f88e73 0x4e42fc476192f2 0x50c2f747638c2a) (w 0x1e3e01e89708f13 0x23ba240c03d0901 0x52c44e479f807a 0x200601e89a08f43))) (q (q (w 0x1a6a3f7c03d0fdd 0x2132402c69309fe 0x205a1bfc37906fe 0xf1c24b4813845a) (w 0x16442ca869c90b7 0x161e2c386f890ff 0x86410f89070c89 0x1e22445c5ed0c16)) (q (w 0x8343294789827a 0x125a457c907040e 0x1772477c3c702d6 0x186a478c693028e) (w 0x23d65648697027a 0x3b2097c03d025d 0x220a48cc0af019e 0x5bc42d4883807a))))) (q (q (q (q (w 0x248605f812e90b7 0x1a72492c2130c9d 0x166c35145c98b92 0x1d8a3bdc77b0df2) (w 0x4f435147638f12 0x162c2c347898c4e 0x185c09c85fa8b0f 0x248609c89208b17)) (q (w 0x60a098c03d0261 0x120a493c1050202 0x3dc0984483807a 0x21fc4c086a292e3) (w 0x225e01e889690ff 0x1b6a4c0c1471031 0x23324c8cadb138a 0x1ac09848cd807a))) (q (q (w 0x228601e88a09343 0x295239bc03d0e6d 0x52c36c49c5807a 0x27460a5866c9393) (w 0x4ca413c8270d79 0xf42034133807a 0x4d601e8134880f 0x1032205c03d0815)) (q (w 0xf41c6440d807a 0xe3e01e838e871b 0x1c521c5c03d0715 0xf424e4715807a) (w 0x1f8e01e87e2893b 0x2a62446c03d1119 0xf404b4a1b807a 0xbbe01e82ee812f)))) (q (q (q (w 0x27f20aac03d02a9 0xf454f49fd807a 0x14c601e8530947f 0x29aa520c03d14e1) (w 0xf444f4a43807a 0x37e01e80de913f 0x1e5238bc03d0e2d 0xf44594795807a)) (q (w 0x121601e84849167 0x13205cc03d0171 0xf40f7404d807a 0xf601e863a83df) (w 0x9b40c0801f0409 0x7c4dc463b847a 0x29162c986f69373 0x8542f48a630cb9))) (q (q (w 0x1bdc2ca869f044a 0x1ba42a186770af6 0x6ec4c44a558a7e 0x298e07d813094bb) (w 0x29ae36785950d29 0x29c633d85950cc9 0x29ce37685950d35 0x1a6254cc215012d)) (q (w 0x101a54fc6e50b2a 0x30c205440787b2 0x2b6e0d18ade9593 0x2b762bf8aed0d7d) (w 0x2b7e35f85950d25 0x103252ac53d14a9 0x2f40994aed865a 0x2c062ca85ec95ef)))))) (q (q (q (q (q (w 0x2c1e011801706b5 0x18da589c57f0265 0xe7c5308a491446 0x20ac247853512e6) (w 0x14d610d8221138e 0x14224e3c9731625 0x271c1b489d311a6 0x20342b085350916)) (q (w 0x25c0b781370a7e 0xc4c52d857f042a 0x122e2a189dd0a82 0x134c28b885f091d) (w 0xd741c6448b8916 0x234e1ec8aec8a6b 0x15824e3c30f0915 0x10dc24b89090a2e))) (q (q (w 0x295428d848b138e 0x10f442f84368917 0x14641bb8850938f 0x15744e3848d0912) (w 0x150452a851b0916 0x217a188c31106ef 0x157c18884370e9e 0x2c2435a431186ee)) (q (w 0xe7c1dc85e3012e 0x29e43628225042a 0x150429f83110dba 0xcb420543118afe) (w 0x122e41e856086ef 0x177a246c0610265 0x1644322455d80c2 0xa8c14e855f958a)))) (q (q (q (w 0xa8e0eb85d4853b 0x188a41ec80d0622 0x14408f49c7894e 0x2c4e035871495db) (w 0x18c58cc1410265 0x2c9642f84929643 0x4ca595c4650925 0x17c38a4b2f80be)) (q (w 0x2cd623286229663 0x1aea59bc9790ded 0x78452e4b399032 0xc00480da83c3) (w 0x2cee1cb86ba94bb 0x15f259ec1f30129 0x2d459e4b3f89fa 0x140c2be4b3d81c2))) (q (q (w 0x26225a1c6bb1683 0xb9c1728b45843e 0x2d2610c8b44968f 0xa6c4c44b4b8166) (w 0x86410f80f5169b 0x2d2c04a81270886 0xff429b4b4f8dc2 0x3d4084824904b6)) (q (w 0x87c4c4829b053e 0x45402c8057168e 0xa845a641158c46 0x2d1c08a8b4e87fb) (w 0x16b400f80d10032 0x181c34f80a1020e 0x92208ac6230bd2 0x14dc12d80a30fca))))) (q (q (q (q (w 0x27bc06f8b0307f6 0x167405982e5053e 0x22c32e86ef1312 0xff41098225043e) (w 0x28e311805700b2 0x28c5a58b470239 0x181c2f481150c46 0x4dc0a28149027e)) (q (w 0x2d12051c14b0d3e 0x241c4c440df8166 0x37c1fe80eb0066 0x4fc2f486230432) (w 0x52c34f81370292 0x51430340a38146 0x165c2be40a38146 0x124c42d890481bf))) (q (q (w 0x23e0478126822b 0x4d2124cb3f0cb9 0x37c377425b81ee 0x273457140df8dea) (w 0x165c05c89f501be 0x1aec27d86f50dde 0xf041dd844307e6 0x238c09b811510a2)) (q (w 0x1bbc37080a30dae 0x1b5c09b82250762 0xbec12440df8146 0x37c0a085e8822b) (w 0x164437b40df8c0e 0x37e06f82ea8493 0x1b84175c85f0929 0x28c36b813708ee)))) (q (q (q (w 0x4dc37083bf01be 0xefe06f80a30dae 0x14de35d84fb0af9 0x1f9621888f7110d) (w 0xeb624a83ad1685 0x165c45d811b15c6 0x4ec37a83010c46 0x1104443865d01d6)) (q (w 0x28c410681bd0bd2 0x1bbc06f86e1043e 0x28c36b8313077e 0x261c08a49f5826e) (w 0x1bdc571813b0b22 0x2c74172868d0c46 0xc4c0f389f51312 0xefc3778303026e))) (q (q (w 0x17a409d8622822b 0x4dc18682190e56 0x1b5c370888707fa 0x45406f80e90146) (w 0x17a409d8b3493eb 0xff44fa84930432 0x28c36b8137022a 0x96c08e411581be)) (q (w 0x17a409d80610c46 0x81c10c81e90cba 0xff44ca80bd061a 0x37c09b811501c6) (w 0x13f4571857c822b 0x87c32e8b1d0602 0x4ec2f489870492 0xefc37783030c46)))))))) (q (q (q (q (q (q (q (w 0x7a609b81150626 0x221c32e846d0759 0xbec518820d0b22 0x1a3457189890dee) (w 0x79c0f488bb120e 0x4dc37081150626 0x1bbc06f80a30dae 0x1e3c37b40df877e)) (q (w 0x54459a41158d1a 0x37c34f80a30dae 0x1bc48a41518bd2 0x1a7c09e89c683d3) (w 0x1b5c370815101be 0x1b8416841518146 0x28e0a880a30dae 0x1a7c05181470bd1))) (q (q (w 0x50c30340a381be 0x28e06f869f0146 0x299a06fc89f0d75 0x1c3c274415180d6) (w 0x1434276830106ba 0x1262124c4fb071a 0xb64561425b910e 0xeb62a180b8861b)) (q (w 0x1c0a1dfc3510c91 0x1c52324c30109fa 0xe7c1c547038182 0x1c3e15b869c8717) (w 0x1cca48ac1a90b75 0xaa399c2750afe 0xe4205832b04d6 0x4b431886930666)))) (q (q (q (w 0x5043e580f70216 0x8140ea82170bb6 0x64414886a10e66 0x19f43ce869b0e4a) (w 0x26542fc80c105f6 0xbec33e8699039a 0xa440e6412d8f3a 0x1a6409684250d42)) (q (w 0x1c943ce82fb0cfa 0x602096c9950bf2 0x26fa0e6c94300ee 0x15344d1426b847a) (w 0xcce0a085f88523 0x18c411e826b04e5 0x1e740d389431126 0x1cce17d867d0e4a))) (q (q (w 0xa442ed83a9071d 0x17c107869d0d26 0x75c2dd82110e66 0x69c17d867d0b12) (w 0x1c942a787250f3a 0x1e3416982048523 0x19f2169c1d504da 0x19f21d4c2fb1182)) (q (w 0x18f2399c2fb021a 0xc3998933129a 0x1c943ce81d50752 0xbec33e82910d32) (w 0x82c38785da8753 0x266c102805f00e2 0x8f43c681810d2a 0x1a64139854f046e))))) (q (q (q (q (w 0xbec33e83a90522 0x1c943ce854d0d36 0x6a450a86308523 0xbec33e83a90522) (w 0x16ea148c7250f3a 0x18c40d4870f803e 0x19f43ce8725142a 0xea4148873385f6)) (q (w 0x230602686a08523 0x75403b82710409 0x1e7417d867d0e66 0x9c614886930e4a) (w 0x8f40c0826f1285 0x5f6085817c8303 0x60413982c90352 0x9c41d482910d26))) (q (q (w 0x1c9417d867d0f3a 0x1e7417d867d03ae 0x1a54100812c8303 0x1e740c082690a9e) (w 0x150c15687250a9a 0x19f40c089950e4a 0x13cc4b0412d85f6 0x15fc47c418189ca)) (q (w 0x9be28d837a84d3 0x2954138c51b11ed 0x2a7c3bd8851085e 0x122a148c75310fe) (w 0xab60c881bb07fe 0x13ac0438201122d 0xab41bdc36913a6 0x2a7c415853f100e)))) (q (q (q (w 0xee43bd8a550a36 0x1d4c43f82910e92 0xea4269885e8753 0x1dec43f8a9f1056) (w 0x1a421d4c2910ea6 0x29ca1ffc67d0b2a 0xea456f853f11a6 0x1dec2a18a710196)) (q (w 0x3dc15d459594d6 0x13ac0e1859508ae 0x8cc29f88070af2 0x146c2a18a7107fe) (w 0xffe3bd887f14aa 0x6cc00d84c706b5 0x15fc53a80968b2b 0x1c963bd853f14e6))) (q (q (w 0x8142dd84df07fd 0xab453885950e4a 0x217c269896d0a86 0x123c29f83a915be) (w 0x1d4c52a851b153e 0xab63bd887f0522 0x134c583808700f9 0x201c156885f0ff6)) (q (w 0x2a7c24b848f0a7e 0x1dec43f8a550a36 0x21e1d482910ea6 0xe3a148cb010bb5) (w 0xe7c1d48adf0af6 0x14fc3bd42ad810e 0x18c156832d14e6 0xa441d48adf14d6)))))) (q (q (q (q (q (w 0x1d4c43f80870796 0x2c0038a1e810f 0x1dec2a080868523 0xab64d38902810f) (w 0x160a1c7c2330f5d 0x18c1c643a9918e 0xffe11982ba871b 0x134e57481430d2d)) (q (w 0x15f22c1c0610261 0xbd40964595810e 0xe7c043848285eb 0x1cce0a189008e4b) (w 0x1a4a3a9c0230b75 0x164435f477b957a 0x21fe09e86168f3b 0x1172095c5490255))) (q (q (w 0xd3213dc74b04f6 0xeb400a445d844a 0x117436486cf0b22 0x186408487ca88bb) (w 0xc4c14d85fd0272 0x117609b845d05b6 0x86422e821f0c6d 0x231e2368ab288bb)) (q (w 0xb1a1a6c45d0699 0x524360445d85be 0x22ea469c34d0bbe 0x2e400a82df1146) (w 0x1f7c1be86c90b2e 0x221c54086cd092a 0x4dc36284410872 0x1a54595811111a6)))) (q (q (q (w 0xd342ef8137028e 0x2d04358411191a6 0x44409d861886fb 0x17f2088c34d0bbe) (w 0xd342ef81110282 0x11dc4828afa8223 0x1b242c883ac869b 0x1fcc17b82210d9e)) (q (w 0xbde0848aa7002a 0x1b222efc2a11175 0xb8c55d41fd83fa 0x228e36284a68fe7) (w 0x3b2469c1090029 0x54316811115ee 0x6ec07948f980be 0x23e405780dd1203))) (q (q (w 0x240247cc15d0066 0xcc0ae88f9003e 0x240621d895891f3 0x1c4c48bc3a503f9) (w 0x64445186c10222 0x107c00a85df010e 0x253603986b11267 0x11640c480af023d)) (q (w 0x24cc358848103d2 0x107c4a680850112 0x1b040ae811111f2 0x177c04380331146) (w 0x240247cc8d3002a 0x1c4c1cf809500b2 0x57431681110d8a 0x21c01988a30d82))))) (q (q (q (q (w 0x23e400a85df0d2a 0x1da429e89ac9203 0x444561891d0596 0x24ce34a8087002a) (w 0x194448080f5015e 0x6440ae820f0376 0x234c00a85df0066 0x3d20fec19103fa)) (q (w 0x107c019815d0376 0x24cc328490183fa 0x1b140f986c9041e 0x234c00a85df0322) (w 0x177e48080af016a 0x624194802706b5 0x6fc028805901e6 0x2bc2ef80950376))) (q (q (w 0x7f420f8901016a 0xcc0ae86c511f2 0x7f63cf89ee8313 0x1c8c364889d0d61) (w 0x25447cc1f30bbf 0x13c1ba8329006a 0x2bc22c874b03a2 0x15c08e8123016a)) (q (w 0x1fcc36081110d8a 0x228c17b80150312 0x14413d404f82ba 0xbdc31b80b3023a) (w 0x540c487f302ba 0x1f2c31b404f809e 0x57417b811d00ae 0x7f400a81890fe6)))) (q (q (q (w 0x18dc14f86cd0b32 0x48408e838100ae 0x6243f986c10222 0x57445182f7002a) (w 0x177a0e8c04f005a 0x48c04a8b3d08b2 0x2d4059863700ae 0x1b0408886c503a2)) (q (w 0xbdc00a81890fe6 0x13c016815d1146 0x25422c88f883a3 0x2cc31b80570246) (w 0x57408886c5016a 0x1b342cc879e83fb 0x47407683810876 0xb40e881fd0242))) (q (q (w 0x1b0408886c5009e 0xbdc00a81890fe6 0x2bda027c15d1146 0x540ae862d0222) (w 0x12020e8c04f00be 0x3ac14d841f010e 0x15c041863701da 0x444090811d08b2)) (q (w 0x1fcc45186c102ba 0x74402780150312 0x1ac448b848283a3 0x120a0fec11100e6) (w 0x26bc3a5427b8222 0x116410c808703fa 0x2cc31b80570246 0x13c46981d1015e))))))) (q (q (q (q (q (q (w 0x228c36081890fe6 0x2ea027c01502ba 0x44441240bb8802 0x7461d584828313) (w 0x7f616d82dd0c6d 0xc4a16ec11112b1 0x247217bc21f03fa 0x44448e43758ed2)) (q (w 0x61c16b8ac28703 0x4ba0c3c59d00ce 0x9dc0c380f9018a 0x13c30c838104fa) (w 0x1b0c34a87330bfa 0x26c408886a70c6a 0x19442ae859d0cd6 0x31607c88cc809f))) (q (q (w 0x15f207cc17904c9 0x3e428d8179914a 0x9e406280670b6a 0x13f415786a70c6a) (w 0x17f40b186190346 0x296c13182f702d2 0x157402782f702d2 0x68c4d880150b3a)) (q (w 0xbda027c6510cd6 0x19e328855d02de 0x5ac24b844106e9 0x1ccc35885fd0776) (w 0x21c34a855d00d6 0x5402786c100ce 0x13e328866b0222 0x13c32887a30cd5)))) (q (q (q (w 0x19e2b1857c809f 0x1b2c27e89b10a61 0x194402786c70a8a 0x13f43d4404f8d9e) (w 0xe6c1af8946818b 0x91207cc7230732 0x5642fe41638156 0x61e21f88ee82b3)) (q (w 0x1e8a13bc29b1519 0x194410c82798aba 0x1b1c2a2817884fb 0x26c4335827d05af) (w 0x1b3c2c8865109fa 0xb5a13bc04f04ee 0x13f44d8866b0346 0x11ec36785910ca2))) (q (q (w 0x9d44d8866b04ee 0x247434a4277809e 0x1944027827504ee 0x444185404f8222) (w 0x21c365812b04ef 0x1392095c69513c2 0x2a842be427d901a 0x146c4f08087114a)) (q (w 0x4ac34a866b0502 0xb5e0d689428257 0x278434a812b04ed 0x13e44d2412b810e) (w 0x15143638a1d0fb6 0x81c0eb85050a36 0x9de00a812b009e 0x147a17bc20d03f9))))) (q (q (q (q (w 0x8b4258849b0f9e 0x75c2828a1d0586 0x229450e8807040e 0xbdc0eb86cb040e) (w 0x54282804f04ee 0xbfc098412b8256 0x17c3b785c701ee 0xabc33581110b76)) (q (w 0x67400a804f03e2 0x20342ea412b8256 0x13c00a81d70a0a 0x21c4f0869512b2) (w 0x1f52027c1110256 0x256434a412b8962 0x154c088821513c2 0x9de02786c90b1e))) (q (q (w 0x4aa157c1610699 0x1542095c6cf04ee 0x56213bc12b0aa6 0x122c2b086c10876) (w 0x13944d388890a26 0x75c3f586c512de 0x19ac34a86cd0d92 0x85413b804f002a)) (q (w 0x201a0acc04f0d92 0x1462095c1590256 0x201c02786c90976 0x8b446486cc82b3) (w 0x1b2c26e82c30a7e 0x5445288070936 0x109c1428a7c84ef 0x117c30c89070bfa)))) (q (q (q (w 0xdf217bc5530d82 0xbdc241434d8772 0x28a42c7834d0d82 0xe7c45286cf0222) (w 0x19ac13b81590b96 0x1b2409586511362 0x18da0acc807009e 0x56448181d30442)) (q (w 0x56600a804f0d92 0x540ac822103f9 0x21f20acc04f0d92 0x26c416e42778502) (w 0x1a5404382dd8256 0x566403853f02b2 0x4ac32889b106f9 0x117c43a861885ef))) (q (q (w 0x1e5c141434d88b2 0x1b041cf827a8507 0x13c36482f70772 0xd7e1b482f684f7) (w 0xd7c13d834d0d9d 0x5417b83b90d82 0x9ee452804f0d92 0x140c0bcc9b102f1)) (q (w 0xbde09586510d62 0x6be26481af0735 0x24f426f85090731 0x6be0d7833d0e96) (w 0x6ba0bcc12b02f1 0x89411081fd0a22 0x13c364851902b2 0xb7434a41af802a)))))) (q (q (q (q (q (w 0x140436381af0a7e 0x9ec095865102f2 0x144c489412b85ee 0x1b240ac82f70256) (w 0xc44360412b809e 0x21c2c785930d9a 0x1b2409586cf02b3 0x14042be412b809e)) (q (w 0x1fac11d899282f3 0x7e628081f8835f 0x278436781590311 0x13c36482150d2a) (w 0x4ac02786c9035e 0x7e43e44189802a 0x18dc11d82c30386 0x19ac110821b03fa))) (q (q (w 0x13c364812b0a36 0x62432889b1002a 0xb0c0e181f8835f 0x9ee547812a83fb) (w 0x564088882503f9 0x13c34a86c90d9e 0x9ec0d789b1002a 0x5660c486510cd6)) (q (w 0x56411d8a3704f1 0x19ac0c4865104f6 0x13c364812b0d8a 0x2b643084015802a) (w 0x4dc0b781670bae 0xbec3168662809f 0xc4c0dd8ace8257 0x6262c988b282b3)))) (q (q (q (w 0x15f20d7c0271015 0x1dd433c41fd89fe 0xe6c1a5856e84f3 0x304590427b8732) (w 0x4342db42dd8afe 0x6a431e893d05ef 0xd340ea8ae6869b 0x236415f8a1c869b)) (q (w 0x69c36f878d101e 0x6a431e41a783ce 0x69c1a6435f834e 0x2bd20d3c1a906be) (w 0x15242a782050086 0xd360ea8009034e 0x94c0dd81e71589 0x150c05c82f486bf))) (q (q (w 0x99c13943758afe 0x1ae437d8a6c84cf 0x13ac02f807906ba 0x201c37385bb03ae) (w 0xe060a3830886fb 0x15342a7837d0d91 0x8f42db81a70a92 0xd7c133434d869a)) (q (w 0x75c0d3834d04e6 0x26e402185b6834f 0xbda133c1a7040a 0x9ac16482670352) (w 0x205434e4267834e 0x1b44c685e7010e 0x8dc13682050c76 0x9ac36f82cb04ce))))) (q (q (q (q (w 0x10c31d4267834e 0xb0c163826d040a 0x69e0eb81a704ce 0x99e34782810cf9) (w 0x5dc1688187093d 0x1a8409e862484db 0x19dc0518a0085ef 0xb140cd8452869b)) (q (w 0x66e29e85270a4a 0x2b221afc5910e2d 0x1843d1437d884a 0x5e60bc86e88737) (w 0x1b2a212c4210901 0xa7c4c4447b8a96 0x127e065847a853f 0x1bd225dc0cb0819))) (q (q (w 0x16442c786ef14aa 0x142640184e289bb 0x1b2a0e4c3690391 0x19da288c3e91402) (w 0xc4078451f919a 0xf560ae83d48a4b 0xf32293c16511f5 0xda437f43cd894a)) (q (w 0x15e40358248894b 0x15760dc85ba8493 0x5622dac49f0dd1 0x205a2e5c3130496) (w 0xd6442245df84fe 0x4722fec0eb01de 0x24c047462d8202 0x24e2cf8814811f)))) (q (q (q (w 0x18fa31ac3010265 0x8dc31dc2110416 0x1946380857c8c7b 0x19ae36981450c05) (w 0x134e57484d30bfd 0x1ac630585630c0d 0x241447181650571 0x15f4179812c8573)) (q (w 0x226436a42f3810e 0xd9e1b384e88d83 0x23d4394810515d9 0x87436846c3826e) (w 0x1b160eb84e4843b 0x1bb2363c1690c05 0x4d237fc6890aca 0x1e44066476985fe))) (q (q (w 0xeb40e540cd8092 0x15f43b7c57f05ea 0x31606286d48f23 0x17442f78ae50c31) (w 0xeb42a185868ba3 0x1e763ce86b88bdf 0x289c3cfc58f0c89 0x174653185d08f53)) (q (w 0x1f3e3bf83b913a5 0x296226ec4dd0ded 0x5b40b381330ba2 0x17c04b813702de) (w 0x29dc3a445d18efe 0x1dfc1dc87cf0ba2 0x153c2a1854d075a 0xeb22e8c5ef0ede))))))))) (q (q (q (q (q (q (q (q (w 0x1f3e2a183ad8efe 0x17ac3048ae50d99 0x2e42c786bc8fd7 0x8542e886bf0a86) (w 0x274c4b945d18bde 0x70c0fd805f13b6 0x2c7a3f9c0970586 0x29e23cfc2db0f3e)) (q (w 0x1e3452488038772 0xc3c11087f3046e 0x5bc2a180b90af6 0x1dbc2e8821b0f9e) (w 0x1f3e2f782150bde 0x86c3d4879f1061 0x174405c87cf0442 0x1c4a2e8c5430bde))) (q (q (w 0x160c2f445ef8842 0x1f3e1cf8a228f3f 0x20da3f9c10d0b59 0x42c3f947cd8f9a) (w 0x101e19684068fe7 0x12fa3a0c5790e81 0x107225fc5850af2 0x12b40f2480d888e)) (q (w 0x205e2108a7c83cb 0x163430a813b0bb5 0x1bf619186fc9063 0x21a188c311010d) (w 0xbf40fc429d853a 0x7462ce81d083f3 0x5422cec165118d 0xbec53141518a06)))) (q (q (q (w 0x1362cc804c908b 0xc322ccc5f10ec5 0x5ac136459f8b3e 0x17c653c884c84db) (w 0x103a0fdc30103f5 0x14043ff440f8772 0x213617f812e8fff 0x12321bfc31d06fd)) (q (w 0x21c46043018602 0x20f641e8086891b 0x1d02066c0430199 0x165c1174741828e) (w 0x226617f8976845f 0x421e6c31f0799 0x166c2be401189fe 0xc0c04383088b37))) (q (q (w 0xa7614e85869147 0x1482026c5530099 0x165c38b45218ac6 0x1ffe17e87fe914b) (w 0x3321bfc32506fd 0xc8c1e640cd8006 0x6060eb81808647 0xf36150829b000d)) (q (w 0x1afa459c06b012d 0x66c29748c191ae 0x14be18286788337 0x231e33a84150cd9) (w 0x562464c06103f5 0x124a469c90702be 0x163c13448ef82ce 0x9a609b816d02de))))) (q (q (q (q (w 0x8942f6814d15b9 0x25c13484770c16 0x189c367885f042a 0x17441c1858f0dca) (w 0x161c2a784650afe 0x1faa47cc3ad0172 0x1df411285eb029a 0x153c2bf84770c12)) (q (w 0x217c23286250df2 0x2e42c388f90dc6 0xb742f5414d875a 0x5340b6816f0c12) (w 0x2e42e888f915f2 0xb7457c414d875a 0x5b4304816f0bd6 0x1df61d680b90ba2))) (q (q (w 0x2dc36682dd0ba1 0x182424a83cb0bd6 0x1df43ef84930872 0x1b8c0a680b90b0e) (w 0x153c134477d875a 0x17441c1849304d3 0x10e416e860a8fd7 0x1b9405b87df0d9e)) (q (w 0xb741e585ec85bb 0x163c3f58269092a 0x17441c185870efa 0x2e60a683ad0172) (w 0x5362f6858f0bd5 0x188205cc5430171 0xada134c6270b22 0x1594342406580ca)))) (q (q (q (w 0x1d4430942dd8db6 0xeb622c845f08aa 0xa36575828d0bfd 0x4820e0c1c10551) (w 0xa2c34741ed83da 0x3dc4d045d18bee 0x1df644e86928dcb 0x1f7e002800900f9)) (q (w 0x1a823f5c0bf1469 0x99c331489d9392 0x23e60678afc84cf 0x1ae2480c70d1231) (w 0x33c056491380d6 0x184c16c8690815b 0x13fc37547938f26 0x73410249178d7a))) (q (q (w 0x11544b18456839b 0x247648389ce9233 0x1d6441049338c9e 0x208642483690836) (w 0x79627181e509d5 0x123a396c36b0e59 0x16524a3c5f1085a 0x13e434d4595825a)) (q (w 0x13e4376494d8d3a 0xe4c51549598de6 0x198c2b386768727 0x2396472867a92c3) (w 0xfee1fd844309e9 0x13d655380b90029 0x258e30585650bed 0x25b634e83a50d25)))))) (q (q (q (q (q (w 0x17b225ac4b50d01 0x189a4bbc5d90aca 0x2b8a4c9c6130aca 0xe8c22d49958a7a) (w 0x279a1d1c4810e26 0x61c42f445b8212 0xae24d0c2d11337 0x15ba0d0c1a1078e)) (q (w 0x27540bb82d1030e 0xbae0c382ea8573 0xc8a316c0af0c59 0x213c1dd83c10796) (w 0x13aa191c8e313d6 0x13e436e48e38386 0x268e09d8ac08dbb 0x135a4d2c4cd12bd))) (q (q (w 0x3b21a9c3530a2e 0x17e226bc0f304aa 0x15f228bc0870616 0x51c2eb49ad932a) (w 0x4f431049af8cca 0x26e606586349363 0x18424dfc31104d1 0x148629082330a9a)) (q (w 0x1a4a37ec6fd109d 0xd1c28748ad915a 0x14a44958182868f 0x13ac28a8807119e) (w 0x17161b485c509d2 0x22e645c83bf0651 0x25a495c4a109d5 0x4b4280880500f2)))) (q (q (q (w 0x152433249c78d36 0x17c4eaca011393 0x155a4edc5470d2a 0x119442f8763087e) (w 0x10fe09b869908c2 0x20fa248c7cf0921 0x3042fc8887080e 0x10fc248841f0816)) (q (w 0x1a64410869309ce 0x4dc2a2869b0d2a 0x102c06589c8880f 0x14f435045578842) (w 0x139c34b86950aae 0x151c203872900e6 0x7c00b80230a8a 0x8e4ed805f000a))) (q (q (w 0x101e02181030c61 0x2b342abc72f11b1 0x8c1c1859500fe 0x1a8c4168693100a) (w 0x101c22b804700ff 0x22a44d647cf8046 0x139c25d8665091a 0x8c0968087100a)) (q (w 0x12ee34b84b1080a 0x12ec037872913a9 0xfac31889c308ca 0x17c20387cf07b2) (w 0x19f2203c4b10046 0xd442f44bb908a 0x20c447a843f0f9f 0x2f406085f9108a))))) (q (q (q (q (w 0x1a6409680fb026a 0x266c3b1412d8c2a 0x1994500883111ea 0x1154096867d10c6) (w 0x17c0048045008e 0x1fa022c4070d32 0x8c022863107d6 0x1f3c07640458962)) (q (w 0x1d8c41f88870922 0x1f425d813711ea 0x185434c805f0d26 0x221c4ad885e80ff) (w 0x23d43b18821107e 0x211438d8699026e 0x26c050867d00fe 0x10c31883eb0216))) (q (q (w 0x17c2038615008a 0x151434d40238046 0x11943b140238046 0x8c2a38694808b) (w 0x68c28084b88047 0x26e16d8ab880ff 0x179a096c2db0405 0xcca101c69d028e)) (q (w 0xcce34c85db055e 0x51c2e785e3055d 0x202a199c3330286 0x101e05c863100e6) (w 0xcf453280730151 0x101e05c8631080e 0x101a21fc7970e35 0x10fc50144078a92)))) (q (q (q (w 0x10fe18f8a0707c6 0x27f2248c3bb0a4d 0x203c1c944b98842 0x202c19e857d129a) (w 0x1e4043876f13a6 0x2e458280b90c62 0xe4c4078af08727 0x12ee03c89148727)) (q (w 0x3dc08488310b05 0x25c1b485491232 0x176c318876f0976 0xe4e05c84070726) (w 0x101e3b782f3012d 0x13ac0e188c9155d 0x1dbc2038097100e 0x160c2f2440786d2))) (q (q (w 0x1dbc04b84070a02 0x2464084858d01ee 0x2e425d854d06d2 0x53a203c5490726) (w 0x15344e98807077a 0x3b225dc0730a92 0x12ec203452787e6 0x1d22203c0050006)) (q (w 0xd5e26a84d906ae 0x17b225dc1430c11 0x152412344d580c2 0x13661fc8526848f) (w 0x101a123c24704e5 0x152457145278a9e 0x153c42145278a4e 0x13ac13581828b1b))))))) (q (q (q (q (q (q (w 0x115c052817e84d7 0x149c2c6826b057e 0x9aa15fc54906d2 0x25ac1b4852702fe) (w 0x9ae15f875d057e 0xafe27589970305 0x13436d85630dad 0xbb4130854d08ca)) (q (w 0x11545638a0f0a86 0xafc0eb81d30172 0x149c1b4826b0b1a 0x42c0bf426b8a92) (w 0xda42c682bf04d6 0x152457185270a92 0xafe0c1895c84d7 0xdb61b683f709d1))) (q (q (w 0xfde05280a11059 0x121e0018077090d 0x149e34c813d0c39 0x23d22c6c13d0b71) (w 0x149c418876304da 0x291c17946958172 0x16362c686308ebb 0x212a3e7c1871649)) (q (w 0x152c30f48218322 0xb5c2dc484389f2 0x187a2dcc3a103ae 0x16e430984f90a42) (w 0x187c38d83d90aaa 0x13e430786170e76 0x116429884fd09f6 0x210c2be45218c4a)))) (q (q (q (w 0x18942cb84210c32 0x15f22dcc61b0ac6 0x186c29085b90a0e 0x141e31285630b2e) (w 0xf6447e841b1479 0x1c440a7849b0a3a 0x14cc2b1861d0a36 0x187c28284fb0c2e)) (q (w 0x1e1c272449b89f2 0x14c4421849a8a3b 0x124a24dc6250a0e 0x299a283c49510f6) (w 0x70c15d45218656 0x7ac14a81dc8577 0xebc543836109e2 0x8540d8868a83bb))) (q (q (w 0x17fc3f386d88363 0x59419145318cda 0x17a440086d68647 0x1fac303822502da) (w 0x28c05c86770af2 0x20022dcc5851532 0x27aa2bcc5e90af2 0x48a307c0b71552)) (q (w 0x188c02e82df0212 0x15e422c845f0742 0x183c36b82250146 0xe8657186f70dc2) (w 0x1ac416282851025 0x188c0af82df0212 0x2e433b85b908be 0x2b8c37b84050fb6))))) (q (q (q (q (w 0x1fcc28a88ce88bf 0x1aec1b487c709c6 0x1b84571845f0af3 0x15e222fc6d70942) (w 0x1b8457188330742 0x19721d0c4a1046a 0x128405189bb0602 0x15e41b480de8af3)) (q (w 0x17a4051858515c6 0x5b430380bf02de 0xe8422f80b90cee 0xe8626e857c81bf) (w 0x181a22fc4db0991 0x1da431180bf1176 0x81402f876f1216 0x19dc16b81ad0d76))) (q (q (w 0x242c59d44c98172 0x20e43b787b310ee 0x188c021804b095e 0x3dc26489270306) (w 0x2c7449e82c7130e 0xc0c103820d1472 0x12be151880703ae 0xbd405c82ff0ced)) (q (w 0x1324522857c8993 0x15e6264857c89b7 0x132409987a30b69 0x16e605f83008b6b) (w 0x18405c85b50ced 0x186626481328b6b 0x16d230dc0ab1059 0xd6449d45b58146)))) (q (q (q (w 0x17a2388c0eb01de 0x8e45a4865d0b6a 0x1ac50386ba8b6b 0x18d6370863500be) (w 0x197405f8313026e 0x91412586550cee 0x62239dc0b90b6a 0x28c30c47878842)) (q (w 0x15f428087c88c33 0x19dc26486190196 0x17a40308a450172 0x1b2c06586348c33) (w 0x70c32486ef01be 0x5a42f48619106e 0xc4c05180b90cee 0x1cec30388d50dae))) (q (q (w 0x91412586550cba 0x1ba206fc0b90b6a 0x2e428f46198a7e 0x181c0b4879e8a3f) (w 0x197426483130a3e 0x16d4122824b0caa 0x42431180f70172 0x2c7206fc0a301be)) (q (w 0x8641fe8313043e 0x4ec2c143fd82d2 0x147c1fe85e88a3f 0x240a28fc65d0992) (w 0x188c16f890711a6 0x147e05c86e10a3e 0xb0616f88d30581 0x19dc1a687ff0f91)))))) (q (q (q (q (q (w 0x70c2f480610172 0x3dc32e83fd0592 0x1cda1fec0df0a3e 0x181c05c86770992) (w 0x124c43c88508a3f 0x147e1fe851e8b6b 0x147a0bdc17b02b1 0x1eb442a451f8146)) (q (w 0x281c3f987091016 0x1ac2f486bb0dc2 0x197428f805f00c2 0xb141108b1c8a3f) (w 0x2482162c51f01be 0x23fc31182c501ee 0x37c05c86770992 0x28c206fc3fd0c0e))) (q (q (w 0x217c57d42c58882 0x140c1d043fd88ee 0x132432e80df15c6 0x118c0c2885e8743) (w 0x7245784185886e 0x4bc3bb8132886f 0x202c044884888ef 0x1b8421b88070982)) (q (w 0x2261d086bb01be 0x5e632e84c902f1 0x132403088c50f91 0x28c05c86770cba) (w 0x5e425880890bd2 0x22626e80df15c6 0x11641b487c3114d 0x5e6043857881bf)))) (q (q (q (w 0x5e21d0c5010c31 0x211c42f451f8112 0x117c0ec461986d2 0x1bd20ecc31f0662) (w 0x9fc14586770a86 0x117e264830a863f 0x22434f80a3010e 0x22434f8607063e)) (q (w 0x246c07b8582863f 0x188c47686f68c6b 0x21c26486e1055e 0x28c18f80890d3e) (w 0x167e2cf86228e77 0x1cec37780a308ca 0x1bdc32e80890d3e 0x124c0b0859e8eef))) (q (q (w 0x1f9405186f70eee 0x1cec37786e1063e 0x167e32e80890d3e 0x167c36b83a50491) (w 0x6bc26c42498cba 0x1b5a26cc02d00e6 0x2242cf80a30e4a 0x1444416472588b2)) (q (w 0x11d239dc7f30b5a 0x1a3421b8807093e 0x19dc2cf86d70dc2 0x11d612486bb04d6) (w 0xfe449c82750b41 0x1fcc38d833d0676 0x281c45c83290e4a 0x1294384880b0732))))) (q (q (q (q (w 0xc7c2cf86d70dc2 0x1aec1b480890d3e 0x1cea2d0c4750492 0x168402f807300de) (w 0x1aec135867708ea 0x1022124c0a30492 0xc741db88490c1a 0x2b8c37083690506)) (q (w 0x116418d84a28507 0xa0c35d806b0f42 0x9243118ae30212 0x1a7c282859f0dae) (w 0x3d2124c65d0112 0x9242be42838232 0x21c32e84c909fa 0x1e5c08f42498112))) (q (q (w 0x2bc07683d50106 0x37c212408382ba 0x1b5c04480a3010e 0xef42a586cb0b3e) (w 0xe8432e40df8c96 0xc6c06f86f48637 0x140428186e90d76 0xc6e12486ef0cba)) (q (w 0x37e12480df0ddd 0x1fcc45c80830fd9 0x37c4038931116e 0xda43e185ad07ee) (w 0x167c370864b13a6 0x20e12486ef063e 0x19dc1f489b90d95 0x14085804d08ae)))) (q (q (q (w 0x167c05186d70cba 0x3cc26b81e081bf 0x1fb448c815d0e1a 0xc7c016859f0dc2) (w 0x13ac06f85ad12e2 0x1ac05184c915fe 0x8d432e80830d76 0x2b8c12486ef100e)) (q (w 0x1b2a06fc31b0a3e 0x299c195832d0f82 0x1ac18f86e1089a 0x201c11a86e90cba) (w 0xd7412486ef0636 0x153c0d187cc83c3 0x101432e84c90fba 0x10721d0c3e90dd2))) (q (q (w 0x1b2c38683a10a42 0x37c1ae81e10722 0x1ac18f86e115c6 0x1ba432e80830d76) (w 0xc6c28f8807046a 0x28c1e482490dde 0x37e32e80830d76 0x20c35d8a350cb9)) (q (w 0x32c3e440838146 0x20c0f0c54d0cee 0x1b2a041c0df0962 0x1b5c04383df0bde) (w 0xe7c2cf80890146 0x1bbc04186e103e6 0x14d422b40df8492 0x1aec03580df12e2)))))))) (q (q (q (q (q (q (q (w 0x1324041839f077a 0x92437780a30cba 0x13244b840838636 0xc3431140df8146) (w 0x1a7c05180870cba 0xa7a186c6f70112 0x5743cb8223006a 0x14fc4038833061a)) (q (w 0x1ac06f845310ae 0x147c4ca865d0dc2 0x20c37a831f0636 0x20b206fc2490dde) (w 0x1aec1de87c30fe6 0x265412486ef01be 0xc6c28f80830dea 0x17c28885ac81bf))) (q (q (w 0xef432589d30f86 0x1bd42a186770146 0x37c12486ef0106 0x150c1a687da81bf) (w 0x1aec03580830dea 0x2b0a041c65d01be 0x18d206fc4830ada 0x140c35d8369076a)) (q (w 0x1b8437b80df0afa 0x1b5c043865d0992 0x167c044869f0146 0x9261cf80830bd2) (w 0x74422c854b11c1 0x13f41b48509100e 0x92437783d30f6a 0x28c36b8087073e)))) (q (q (q (w 0x20c2f480890b3e 0x77c32442498cba 0xd1c1f8856b06e2 0xeac24e81d10a1a) (w 0x15f406f86f683a3 0x167c36b80a30992 0x197404480870d3e 0x76449f87ec81bf)) (q (w 0x225440384bd10ee 0x1ec54484eb09d2 0xda43e188490e0e 0x1bbc06f853913a6) (w 0x1b84355857d03a2 0x1b5c043865d0992 0x17a42cf80890146 0x2462044c2490106))) (q (q (w 0x1d6c03d8009112a 0x1aec4e983690f86 0x22428085030dd2 0x20e041865d0492) (w 0x1a7a044c4c90611 0x2e406fc55d1662 0x1b8446c883705a6 0x20c0ea8009017a)) (q (w 0x756184869e83a3 0x28b20ecc0250e1d 0x20c0ec85ad129e 0x201a0e8c1d103bf) (w 0x10c40485bb0986 0x28c04181df03a2 0x1a7a08ac11503a3 0x13742bc41df92f2))))) (q (q (q (q (w 0x75214fcae30493 0x13e437782d3842a 0xb5404184c90dd2 0x13743118579026e) (w 0xb54044430d8dee 0x19dc24f888c85ab 0xc3416a869f0172 0x2b8c26e86f7026e)) (q (w 0x22216ac68d0c46 0x4dc34f80870596 0xc360b685068113 0x125a16ac16705a9) (w 0x127c097427b84f6 0xb4a18dc6770992 0x5e2169c0830992 0x13242e641798172))) (q (q (w 0x8241078988863f 0x28c22f43478106 0x1321b8c281069b 0x20b20d5c1a90356) (w 0x261a1c8c26b02c6 0x20c26480810612 0xc261658a450146 0x79c0c882db0455)) (q (w 0x262410681d48457 0x20c26485050456 0x79c1658a450146 0xb4c37741d58612) (w 0xb2c52280a303aa 0x17a42038b3883ab 0x28c26483471206 0x7542e387f301ee)))) (q (q (q (w 0x170a184c08303ae 0x28c2028309046e 0x171c0eb82c301ee 0xc7a184c08303aa) (w 0x20c0ea85c701ee 0x1bd421a80f0863f 0x6c39987190c0e 0x17a44c388c3033a)) (q (w 0xe720e8c1d10106 0xcee1b4833b00f2 0x269c12781d10ced 0xc7c2f48347046e) (w 0xc24365833b0d76 0x171c16187f3045a 0x291404181d703aa 0xc6a0e8c4db15c6))) (q (q (w 0x188a0eac0a30a9a 0x25e416c868d12ea 0x28c16982cb0dee 0x20c10a869f148a) (w 0x13e40ea86e8846f 0x7560e882370dde 0x1ba20f5c36903d5 0x7860e884f903c2)) (q (w 0x211c4a483310b89 0xda4503893f0402 0x291437082cd0c46 0x85434f81d501ee) (w 0x78437782170bd2 0x24342e342378106 0x8dc166c68d03ae 0x78437782111312)))))) (q (q (q (q (q (w 0x7ac0ea80f70106 0x262410680de83c3 0x75c2e382c9049a 0x75407b80a30106) (w 0x252206fc1e103d6 0x13dc40381e18662 0x80423484e909d6 0xda45038455127e)) (q (w 0x37c34680fb0c46 0x3dc04186e103d6 0x28c59b40df83aa 0x13ec37782150d3e) (w 0x37c35d808303a2 0x8441058989059a 0x37c35d84fb0dde 0x74404181d501ee))) (q (q (w 0x6b60d688c281bf 0x101406f88f70dad 0xb540ef41d188f6 0x1b8445c853683ab) (w 0x1e3a0efc5970992 0x77c41486bb09f6 0x37c36b86e105aa 0x14fc37a81d10d1a)) (q (w 0x74657186f70dde 0x1a7c2a683710ced 0x14fc37a859703a2 0x21a458541d18dde) (w 0x7ae1b886f483bf 0x12bc34f84dd0a7e 0x153433b81d10106 0x21c3d2869e83a3)))) (q (q (q (w 0x20c05184c9042a 0x14fc2a686f50cee 0x5b452841d183a2 0x4544068550846f) (w 0x74440385530fea 0xf14377834906a2 0x1f6208ac0df0dae 0x1bbc0e886e9056e)) (q (w 0x21a403181150dea 0x17a41d986bb078a 0x45606f86d7078e 0x1bdc15181d50d19) (w 0x37c36b80a30106 0x4540eac1d1100e 0x97406f86d7078a 0xb3622588bc822b))) (q (q (w 0x45c16ac1130b8d 0x10f42a842cd859a 0xb34247842d0613 0xa7c4dd8833042a) (w 0x201c06f86d703aa 0x454041825d03a2 0x1d3c4f5830883ab 0x74406f86d70dc2)) (q (w 0x75408a831d04ba 0xb361518ae2853f 0xb340cf88a50de9 0x4540ea829f0dde) (w 0x20c26486e1063a 0x201c37480df0dae 0xb34041411583a2 0x17a20eac1d1100e))))) (q (q (q (q (w 0xe7c1e5835d071a 0x103c247844f0d76 0xca42a8842907be 0x92442f81d5046a) (w 0x37c36b86e10aa6 0x45412e81d1100e 0x123c196838a83ab 0x25741ae88510d76)) (q (w 0x75c4dd87db12de 0x1ba4370899510be 0x45404181d1100e 0x37c36b81d50dea) (w 0x85404141158492 0x1ba408a84f90dde 0x28c16941d583a2 0x13e4377857b0493))) (q (q (w 0xb3c0e886e9022a 0x1a340ea869f0dee 0x269c24581ea853f 0x144c108898913c6) (w 0xa7c0eb86c51066 0x15ec40380830dc2 0x1ba408a84f90dde 0x1a7c06f86d703a2)) (q (w 0x1c5c377411583aa 0x22428a849483ab 0x1e3416188d90896 0x75c15184f30422) (w 0x1b8457186c51376 0x201c06f86d70106 0x45433b80b903a2 0x1ba426481d48113)))) (q (q (q (w 0x19dc05c808703a2 0x5e20f5c089022a 0x45433b81798112 0x13fc46e86ba853f) (w 0x5e4166c1d10dd2 0x19dc3708851085e 0x5e606f86d7022a 0x221c303828b0699)) (q (w 0x13fc35d840f059a 0x7ac0bc86f50afa 0x37c36b84c90dc2 0x1a7c04381d10dd2) (w 0x22408a86770172 0x1b2c02f870282f3 0x221c427827b0c0e 0x1b8427f837f0d76))) (q (q (w 0x1a7c0e886e90146 0x122408a86770172 0x15f40bc80df0dae 0x19dc05c80870992) (w 0x15f2051c089022a 0x28c0cf842f059a 0x2e404384c90dc2 0x122404481150cee)) (q (w 0x75406f86d702f2 0x21c0e886e90992 0x22408a86770172 0xee40fe86ba8147) (w 0x1b5c26480a303d6 0x21c0e886e901be 0x22408a86770172 0x188c16a868c8147))))))) (q (q (q (w 0x20c16582d9059e 0x45433b80b90d3e 0x1aec3a4882b0dee 0x744374829f09fe) (w 0x20e06f86d70146 0x19dc05c80870491 0x1ba40ea8083022a 0x19dc05c808703a2)) (q (w 0x20e04484c9022a 0x1824041865b11d5 0x10bc301841f0a8e 0xdfc27889468113) (w 0x10bc04486050b46 0x152c2148601109e 0x151c358857c8113 0xbfc304860b0b1e))) (q (q (w 0x1b12051c54f0bea 0x128422c808310b2 0x25c2fd882b0a8e 0x28c2c0850109fe) (w 0x2242a785f505fe 0x182c304858f0c06 0x180430c882a8147 0x7f42fd40df8112)) (w 0x180c304858f01be 0x17dc4b1860b05f6 0x28e2a585410146 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,2312449737063961360003637638086690),(10,14362787926),(16,6973707030560253272199),(17,133603548848192),(29,119309226336310),(30,7453178230496528367648),(31,544755279439118145865691332752),(34,1013431425079377953),(38,1035928528602734689),(39,557131355064557495367439441974),(41,58337054090517623562469515),(50,4169428079254035619857),(51,576529479498580030),(52,1085491220019675281),(63,463924642386993199),(65,1982578),(67,1572993),(68,1013429227599626264),(71,8117508748118953459857),(73,62126769537041),(75,11677450286),(76,66801121396443998319747208),(77,1094480824873951386),(81,1085491219684065304),(84,132505043869838),(86,64987511238522682488291475),(88,64383048328715367900954771),(91,8892357587952868188320),(92,1581239),(93,995394484165582994),(98,8855446014476828327950),(102,7896138809287613046923),(124,8523422699330978586766),(136,14362001441),(149,100066296062006),(150,1094480824873951402),(151,34087008157718),(152,34087008157710),(153,34087008124942),(154,34086605471758),(166,136349106577424),(167,1090003066387349711),(168,43435675926575),(169,1008923972597653593),(170,563003285641371677),(171,1080949682677350433),(172,8412584595705812050080),(177,1089987120515678387),(185,7121276473501243621524),(187,1013428677307007121),(189,9187505475537887125664),(190,842264949942206598),(191,94018043199622),(192,1017916331868397722),(193,124804368777350),(194,1121528813669064864),(195,123708548259985),(196,563003285641101341),(197,131951194357894),(198,99515601338502),(199,1116998273120780461),(205,8966135548799899549850),(207,9187505493131415617696),(208,9187505493128194007185),(210,10847144907794660253702),(211,1080966727188471920),(213,824254950284402785),(214,1040434330005020807),(215,113809588076679),(216,3914965620094614072899163073757201),(217,1035927981128999046),(219,14094393483),(224,9150634504838647824564),(226,1013430876330533009),(228,125359493865611),(229,1491007),(230,7637758287067730985106),(231,96218878623886),(236,102816082485383),(238,1085481323408605322),(239,5030631860934666132269773872103568),(240,1085494517682487497),(242,124258371403944),(244,62871780292669494613074056),(246,544751652587908354480348020884),(247,74962256289190918019350625),(249,1085492868750647441),(252,56628540203050),(253,60476293988366),(254,576527829425578046),(257,1080969473349779489),(270,125909115338785),(276,1035913683047555097),(277,1080967826968584336),(279,544997684231667759),(280,68723839295544),(282,16175087821),(283,8412728721890614976665),(287,1094478076094898346),(288,1094477525197996179),(289,1089973376620331187),(290,1089971177462849682),(291,56221839838157080735432850),(296,1103514961828012178),(301,68917073743773313178796185),(303,131949650665584),(304,136355683197048),(307,9150449853955188408377),(308,131951865372700),(309,13893034107),(310,1026944423991386257),(311,9187505493132019581043),(312,123709421101171),(315,4464404833902378016800),(316,74960115993963020622987318),(318,16712040618),(321,547234786147519752868272906376),(326,123155772538913),(328,8412526041763293757582),(329,1013416031379955869),(330,1062963875161915567),(331,133605428486346),(332,65288746528717261354746001),(334,131953811882113),(337,131956563468463),(341,123709018054801),(342,8929070911222122463402),(343,1085492869622636697),(346,8412728721337704718481),(347,4169428079254035374094),(348,68917073685208373128274065),(349,770182610449481754),(351,932338591153078406),(352,68915893003517312235683993),(354,1121520015226773657),(360,1026944424863801489),(363,1040445325121503367),(366,123157785567328),(373,8412728721887661858961),(375,68726859243579),(376,66524816007200),(377,105561304449071),(378,1572927),(379,1116998271174115361),(380,7416487435122425118868),(384,25840670916625),(386,47832447057946),(390,8412728728487886069913),(392,136905372737665),(401,1026944424528289937),(409,8892344059007815778337),(413,118211392954503),(416,7600743172038122463310),(418,819754099772031030),(425,128108541386920),(427,74961998034796980729086112),(431,563017031214751806),(435,129756130787467),(438,129756332417163),(442,1499199),(443,463919145969901590),(445,8338865183851550146721),(446,544983388365709337),(448,576496490592567313),(455,517961789863297079),(456,8929156475766348923003),(457,7896138809285666750528),(461,56628540203025),(465,8275540068722560238990303989088288),(468,1116998272919207993),(470,61057616682885269330567226),(472,123709018079389),(479,14564319433),(480,1026944424327389329),(481,65289705903524282327285908),(486,8412584594056007590023),(489,1080987069898670224),(490,65289410557456870878118033),(491,72543814313632103021019278),(493,1085497267132694729),(494,9187491964736656015496),(506,8486430117692468551751),(507,13892771987),(509,8892375604000712237256),(510,1085492869622661273),(511,4501523500381562552346),(513,72542670448848202592682128),(515,963884132261617799),(517,48384350666774),(518,47834259308566),(520,125359426838743),(521,74960116115567355575648288),(522,508960090113040416),(525,1026944424327389391),(530,4722911471757045719072),(531,1117015867252736089),(539,1026944973747470510),(541,1121521666105114777),(543,73450656216266866485739655),(545,125359158403281),(546,74961702814824861019668632),(557,1026944422649266333),(558,869297543829495962),(567,864776896872423488),(568,614080524921291509471438888992),(569,549501283456376894),(571,1026934518654959638),(572,1013430876867133593),(575,4538408002222931247184),(576,576514084792107040),(577,576514084792041504),(578,14361845782),(579,8486434621845811880075),(582,74961887183172657987985472),(584,1013427028039540881),(589,74959156763271189135605788),(592,1859799),(594,13893181582),(595,1026944420635943057),(601,1080980472493310064),(602,113262180917326),(603,36574175502955780592230438),(604,544988887064903712),(605,1116976278525190177),(607,4538444013425616412704),(610,106115422830749),(611,109413622153383),(613,8486322025257252274310),(615,66524144877593),(617,123158188458017),(618,79173159084047),(619,7969808679346279465096),(620,64383085352811203048644743),(624,1022428728394137754),(627,8486466157489234174016),(631,14765645971),(634,14362820694),(635,131957301805228),(643,8412728728487885799577),(645,66528037666919),(651,7084234305536446955544),(654,131956563484842),(657,4501523521823851372599),(658,65289410679054060817121415),(659,125906967560225),(663,9150404781668655431706),(664,614085966046746478339783376934),(669,74960522106096258303393944),(682,14765605011),(683,8965959889170763694214),(686,102816082632846),(687,1080962878159519873),(695,1026942225639629000),(697,927843786074480655),(698,124258371362959),(699,846779546028187787),(702,70376932360254),(705,279249017567920145),(707,16644964481),(709,927827295346475041),(710,7084252366119948566561),(714,105561304449088),(716,810740302373650465),(717,549505682375188542),(718,8301958157414907936913),(722,14942159955973048975366),(723,1035908187906162790),(724,15089887040847405711394),(725,5313220783017015115802),(727,120956615057555),(729,8412728726285708402833),(730,75264044999739153071734929),(731,1080944184179867760),(732,247723820176318481),(733,102816082608270),(734,114363102257297),(735,8412584596254762442891),(736,1116972981198831736),(739,103366643802266),(740,8855301932278463569979),(741,8412584595705744941216),(744,9150422813657874776121),(745,48384350666807),(746,16107978922),(751,35737819299865),(760,9150670557827942711496),(766,564567458592767445992035500180),(775,8892357587952532553888),(781,113811467223187),(788,126457662636143),(790,56826413324833400894414988),(791,837749804301860922),(792,864771402066083904),(793,927821796849270862),(795,963869287847886934),(796,79173159346191),(797,1085492866602918063),(798,8892357567059663937711),(799,1026919683100868776),(800,563003284097818656),(802,98967590600828),(807,123155504037921),(808,8855473078960982540350),(809,124806650757288),(810,1089975025887764626),(812,1080990366889271354),(815,1080990369439408224),(816,1035951073422860384),(821,1035951069798907937),(833,554655474912249347053079101473),(842,113811735674913),(856,133051108515864),(864,8855446079355061403737),(865,67707963330605608711839777),(866,129757540212911),(867,8486371557154893905944),(878,126459206049903),(882,698101377112858656),(893,131956832059503),(894,8892375604000980672727),(895,126456320450662),(896,131956831797359),(898,9150621011629736509529),(900,113813211979918),(901,113813212225681),(902,1026940026482163865),(904,55616491349509745386061958),(905,576514084523606048),(906,35736275566606),(907,576527830096863294),(909,14765670607),(910,1026940026280878283),(911,896312544523829383),(912,869298094323531929),(913,1026937277300465809),(915,16108069073),(916,123158188392481),(917,8301958174457740894356),(918,1026934527917006987),(919,1094477525801844870),(920,1013423728900579470),(922,74961665921321318558793817),(923,279253415614423054),(924,1008919579114192929),(926,1085497268139466959),(927,8412557571358597644445),(928,67624327675921),(929,1026934527917342874),(930,436897548205604886),(931,1013424278857842841),(932,1085491219751624864),(933,963850593868234838),(934,576496490458341408),(936,86322065752122),(937,896319141929336967),(938,80273610948732),(939,1008886590141939808),(940,1026944424931369167),(941,1040449725382910154),(942,1080977173152481327),(943,8301989711202151415872),(944,1116992767508570144),(945,105563586494497),(946,123709555318944),(947,819735405792378934),(948,30238314774542),(949,9150593984536427307062),(950,9150593972441799458873),(951,63),(952,1022377595532795942),(953,1035930177131929702),(954,563016481593065532),(956,7084391996402779259034),(957,9150512907648506642489),(958,62266763768837797346541600),(959,16644833409),(960,131951596937240),(961,121508719665298),(962,106115422855322),(963,4612231007314452414493),(964,105563586265121),(965,6973693518111768363158),(966,8412557571359201657000),(967,68727060938811),(968,8590934126),(969,102265050898493),(970,32437539381270),(971,125359158263965),(972,927847083804196911),(973,927847088032440384),(974,131955220815950),(979,7563885732483294199948),(980,1116991675178483841),(981,1035930179346415643),(983,47832514355250),(984,1080966173405634672),(987,4612231017210057261081),(988,4611978786491785805853),(989,9150666047630171045977),(990,517946946456313882),(991,972895731307823254),(993,13960339591),(994,968387732895285383),(995,125358755668122),(997,102816753819802),(999,8412728726285708370065),(1000,455612715245090992391564951686),(1001,136354944974934),(1002,8053899350),(1003,16710942806),(1007,113259563843727),(1008,8486466158039661658246),(1009,563016481593212990),(1011,4464503913093844484121),(1012,1035945575932084363),(1013,355814610286411801),(1015,70376932360251),(1016,1116998270905163831),(1018,131956563747018),(1019,8929156479064548163719),(1020,1085492868750647503),(1021,15167774859),(1022,842273747645841542),(1025,132506520920271),(1026,1035941176878686272),(1027,16242229475),(1029,13893157006),(1031,1859767),(1032,118211057508499),(1034,70373106745361),(1035,544999333096513592),(1036,355818457570426897),(1037,391847254589382670),(1038,517946396499173398),(1039,120960373448851),(1040,131954281717904),(1041,8412728729037776216221),(1042,851250702679785504),(1043,1117025762320228430),(1044,1026944424595808416),(1045,1085491220020134095),(1046,14094557338),(1047,114363102011531),(1048,105563586428961),(1049,132506319282349),(1050,8412728726839155613899),(1051,8929066404872709161106),(1053,133605092835482),(1054,1121520014824169601),(1055,15101214925),(1056,7084252354570109820987),(1059,1085485721589465289),(1060,13960339654),(1062,30238717460502),(1063,1026944424662982860),(1064,1121521666642092236),(1065,4612235524110098907218),(1066,131956563632332),(1067,14094540954),(1069,1013428676904624273),(1070,124258841370826),(1071,125359426871496),(1072,9150598488137598763160),(1073,1094477526070542490),(1074,1080949679992348697),(1075,106115221528736),(1076,123709823721632),(1077,85217990074400),(1078,83568655515672),(1079,436883250863095830),(1080,4538335941879778246681),(1081,819750799357165583),(1082,120959836577949),(1084,1013430876196315281),(1086,4464404833902378024992),(1087,927827290380312609),(1088,75264044999739154682732704),(1089,32437740716054),(1090,869298094524833945),(1091,1026944424662892697),(1092,134702725243050),(1093,869281048066981904),(1094,32437740740630),(1095,1116994970424639603),(1096,96218677321870),(1097,932341341543014539),(1099,8486430085806564032559),(1100,355814610286411798),(1101,1035941176476033082),(1102,1117015865776078881),(1103,355818457570394129),(1104,355820106837835793),(1105,35738289143840),(1106,549505682576826430),(1109,7084360467906450227263),(1110,927847086555775009),(1111,1022423230030520473),(1112,111608014168081),(1113,95662813724687),(1114,819723307741085722),(1116,125358889885900),(1117,869297544769020057),(1118,7084391993653597536410),(1119,55616491349509745386070151),(1120,7600617052554576388128),(1121,842269348726972551),(1122,391847256132943886),(1123,72543814137926288356589600),(1125,4464391319254533873686),(1126,30238516133913),(1128,47832514355238),(1129,8412584595705207955609),(1130,1013416031648391321),(1131,391856601981902880),(1132,102816284008602),(1133,9150593984536695742522),(1135,130307229155533),(1136,1089992070465749194),(1137,15168258091),(1138,102266796204086),(1139,1040445326933483655),(1140,116006597615641),(1143,1013430876934512797),(1144,927847086018904097),(1145,1117024664419237999),(1146,123158188490785),(1147,133056008208589),(1148,64986551913254707258335368),(1149,123709354016928),(1150,123709354033359),(1151,106115422896285),(1152,564565645203929936007949082760),(1153,8929070911221921120426),(1154,1026944424931295389),(1155,106115020071065),(1156,134706416558269),(1159,1040445877025063113),(1160,4169428084752130891790),(1161,1080977167783157775),(1162,842273747377438855),(1163,1117019165250486383),(1164,1089988771125084306),(1165,1026935627563204762),(1166,8265010639266032779297),(1167,102816485294234),(1169,132506252337287),(1170,1008912431148367905),(1172,133604220297363),(1173,14430060714),(1174,927841586246377526),(1175,770182610516664346),(1177,1008912431550955553),(1178,7121294492848293650486),(1179,7637771781922016583734),(1182,103366643761299),(1183,1026931779137937562),(1184,544755278406032920444406988938),(1185,932341341542989959),(1186,869296444452053046),(1189,78620920307744),(1190,1080990367291924544),(1191,98416425255046),(1192,1026934528051200142),(1193,8929066404873044705419),(1194,968384983914987671),(1195,788210208669253766),(1196,131956831387759),(1198,15168299178),(1199,3837386685927263756335),(1200,1089973376619864118),(1201,102264782938136),(1202,8486511180284925698087),(1203,8412728726288862544029),(1204,126457662529583),(1206,8855365002463449587776),(1209,113259361722383),(1211,102264246067216),(1212,68723839295520),(1213,927843788289327131),(1214,1080966175620202523),(1215,1035952173472145547),(1216,355820108851134481),(1217,62266764079580672197779488),(1218,4464621008332886638617),(1221,1026926829993582727),(1222,8412584591307698462866),(1223,837768498281513018),(1224,16107962497),(1225,102265051373596),(1226,16711630971),(1228,864790096045736000),(1230,131956563632275),(1231,111063292403859),(1232,125359426314385),(1233,6641602578040792293393),(1234,36574175471421786570547247),(1235,102816753819818),(1236,65289410570967669760229511),(1237,102816082665626),(1239,864791193677381665),(1240,1080949679992610849),(1241,869297544769216672),(1242,120959836332171),(1243,68915893003515662766858383),(1245,124258371461295),(1246,1013430876196044941),(1247,1121520012743417884),(1248,614090799757528876717321748497),(1249,14765236363),(1250,549505682375450686),(1251,8486367043658990870592),(1253,9150404784419448447030),(1254,120960373448861),(1255,123155772473377),(1256,1008906376451637281),(1257,13960339598),(1259,106114952863856),(1260,133055269396603),(1262,1121520015226929305),(1263,3800466176732373311510),(1266,869294795721416758),(1267,1026944420837302426),(1268,68917073743778261719703712),(1269,8412728725739174199456),(1270,68723436568605),(1272,927841582420713487),(1273,1026944424931434711),(1275,37783433413509929845137437),(1276,1035934029248323686),(1277,495431696293117966),(1278,544988887132012576),(1279,123155772309537),(1280,47832447057934),(1282,123708951093393),(1283,125358218363022),(1284,1026919682631098536),(1285,7084369427269700288538),(1286,4612231017210392829981),(1287,467997858884264306003884032134),(1288,1035941172315086919),(1289,6899906538516784431238),(1291,1117019159747502185),(1292,117655999504470),(1293,70376462598203),(1294,131956563345578),(1296,1026926829993582734),(1297,463918595744325646),(1298,131955288301707),(1299,1116991675178483832),(1301,132506319462602),(1303,8855473063568490938479),(1304,1013428676367556761),(1305,1035945575999725768),(1306,43433863675926),(1307,1085492866602918033),(1308,1022419932166848682),(1309,819743103312715800),(1311,32439284244505),(1312,70377133686843),(1313,35737282199569),(1315,131955220668463),(1316,927840490828922958),(1317,8486430115490425069607),(1318,8855256872091256094746),(1319,60476293955601),(1321,117657945169943),(1323,1008905284121591904),(1325,117659959230487),(1326,117657945956491),(1327,58337017233056073467568161),(1328,1035926881885814886),(1332,133056075317453),(1335,36573806464468972835561497),(1338,56630150881327),(1340,16175112400),(1341,85772108693537),(1342,544999333096521784),(1343,8412728729038312677529),(1345,1035911484024561697),(1346,355818458577190926),(1348,16174915754),(1349,8412728728487684472985),(1352,8006706644150860906510),(1353,1035951623716331725),(1354,8412728721340859162777),(1355,8412728728488490205391),(1356,132504103665710),(1357,68917073743777711762178193),(1358,7600707124547123798048),(1361,391845606865502237),(1362,309522188754829154913249329184),(1364,1085492869623161041),(1365,846779545893945483),(1366,927844337978490958),(1368,131953878589552),(1370,1035945575932190859),(1371,8154420235271450837128),(1375,74960116241692341310070841),(1376,810742502202245148),(1378,1080962878159519856),(1381,864793391291850816),(1384,837755299107913761),(1385,4464575989931483717687),(1386,4464575989931483717654),(1387,85771571437601),(1389,463901001544753174),(1392,837768498281513083),(1393,16241868923),(1399,810742502202146832),(1400,1017927327722881162),(1401,1116978477548707933),(1412,3800421136337515962385),(1414,15168037003),(1415,1017924576259162246),(1416,810742502201974899),(1417,355820107844550678),(1418,56825306493165181198278796),(1419,9150548933144977547322),(1420,279236922268852238),(1421,85770228736025),(1425,927843786075037774),(1426,1026944424595751072),(1427,1035933474257379361),(1428,7084207325725359611937),(1429,123709554950301),(1430,62871558931738411075223692),(1431,78619242397718),(1433,136351925100664),(1439,576527830096527407),(1440,576527827814826031)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573549 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37e17f83750be9 0xbc208ac83b0105 0x180419185cf028e 0x21b42a086090bf2) (w 0x1d8c28b4179880a 0x21b43f880df02f2 0x17ca06fc541080a 0x128430182a30736)) (q (w 0x37c05c85f50a96 0x216c59241798146 0x37c044860102de 0x2240bc85ce8113) (w 0x151c50d80828113 0x17dc2a5860309f2 0x28c30285970112 0x20a051c5410c12))) (q (q (w 0x151404140df8a8e 0x74618182f282f3 0x17fa0eac53d0105 0x1ac432841eb8296) (w 0x28ec2a3854b124a 0x17fc3058593026e 0x8940f585f90172 0x7ae32781eb0bf2)) (q (w 0x19a2124c7bd0105 0x14c2031c5d700c6 0x30c33a427b92ca 0x184062429f8c0a) (w 0x1ea2062c9650bc2 0x1e72166c1990326 0xd4c24b42d39102 0x21c18989090ac2)))) (q (q (q (w 0x17b42c885e685ab 0x19ec2c886748613 0x22218dc0870172 0x1bb2044ca5b017e) (w 0x182218ec6d30b26 0x178218fc60b0b1e 0x19ea1a3c5ed0b26 0x21c05c866d0b26)) (q (w 0x19ec2c78678869b 0xdc62c8860a86a3 0x1b9a1bac0bf0145 0xd421bfc6ed0b22) (w 0xe621a8c0870172 0x30c1b8438b8772 0xc6c04380b9053e 0xdc603083088187))) (q (q (w 0x157a1c6c1410b71 0xe660cc8193032e 0x1a421cdc53f05a9 0xdda1d0c68b0b22) (w 0xb4e24982d3083e 0xe7c20d8b090f39 0x10f442d819f0612 0xb4c42f846308c2)) (q (w 0xdfc2a080150186 0x21c05c853f0732 0x296c18040c38622 0x4dc05c80a30b9e) (w 0xb4e061808702de 0xb4c2bf83710e6d 0x30c0b781370622 0x30e188831b010e))))) (q (q (q (q (w 0x21c112838d0299 0x30c18f83510b0e 0x5362a282488187 0x161c043816d07f9) (w 0x65c16642498186 0x1e0c07742498492 0xd5401b80050032 0x124c24b80990122)) (q (w 0x11040b689dd1462 0x21c0618249054a 0x89452783468033 0x14fc18e81a30af6) (w 0x264400c8087069a 0x6600c877f0032 0x21a01bc37514a5 0x25c2c38091842a))) (q (q (w 0x124a061c57f0032 0x3be061853d0736 0x15fc00c8091012d 0x92651f83a08123) (w 0x2642166c53f0185 0x81c2af829d0526 0x25c043820d0122 0x30a149c57f0032)) (q (w 0x20f412442d38a7a 0x264406184410f02 0x25c14982690636 0x926048857f0032) (w 0xe8406587950f01 0x964444801513ba 0x30c05c85610a82 0x157c14e831b1322)))) (q (q (q (w 0x25c043820d040e 0xa4c134857f0032 0x9a212cc2490122 0xdc3c082930f2a) (w 0x9a6048831b1322 0x9a4149c83d0741 0x21c4c880c313ba 0x2442bf8019012e)) (q (w 0xc3c16a849884d3 0x92412c835304d2 0x81c14e82cd05a6 0x25c0488991041a) (w 0x30c043857f0032 0x92618780868123 0xa74124820d01dd 0x15fc00c809703c6))) (q (q (w 0x3be4c88091010e 0x26fc3c087950525 0xe640bd803702ce 0x264407789dd0122) (w 0x15fc00c80970186 0x21c10a831b010e 0x2462bf8019012e 0xe6442882d311ed)) (q (w 0x30c0488991085e 0x15fc00c8097042a 0x21e2be8019810e 0x182436c82b90bd5) (w 0x4dc09c813f0276 0x1c52048c6250dc6 0x24429740c38196 0x152c08280cd0d9a)))))) (q (q (q (q (q (w 0x33607b82d70b82 0x2ad42e084070a5d 0x3be06680f7080a 0x121c2a488071375) (w 0x3bc366404b8096 0x33402585c10676 0x3363b78b2e8097 0x42c4db86a1028e)) (q (w 0x224c03c85c10dc6 0x3be44880750bd6 0x13e416483910af9 0x9040c8876f0dd6) (w 0x170408582110de2 0x64448889300f2 0x19e406587d282f7 0x3be077817b0a9a))) (q (q (w 0x247c0bdc1e7144d 0x78e077810b127a 0x5ee48f817b058d 0x244025424981de) (w 0x3bc0f38a2705c2 0x78c025425983c6 0x1a8410985ea84d3 0x3ac30484bb0282)) (q (w 0x15dc2e080250036 0x93c13481370122 0x7340778a270496 0x78c12482590586) (w 0x17ac0a3804a804b 0x9410382090d42 0x1bc2012c1e30492 0x18ec2f586a10126)))) (q (q (q (w 0x904102806d131a 0x247c16382cb0592 0x6e40d9404b8dc6 0x12e00188630096) (w 0xb1c33c82ff1049 0x289a036c01910c6 0x51c17185eb041e 0x247c350806d05ee)) (q (w 0x247c371898b058e 0x12e164804b0e5e 0x245403883810bd5 0x195405c86a105ea) (w 0x64002804b0596 0x245c2be406d858e 0x12c1308019004a 0x170411e867905fe))) (q (q (w 0x12c4038b0d00da 0x75c0bd404b8592 0x15744d58a2680db 0x1952048c1d7123e) (w 0xb1c16487df0a9a 0x12c10785450122 0x12e0eb802500da 0x64036c2610af9)) (q (w 0x19e417f806c8123 0x4c2036c0190a8a 0x854049c6a1028e 0x1b427d86f101df) (w 0x1af42a6867905fe 0x1b62f581d7004a 0x1b8c31d823b0121 0x5ee40382a28123))))) (q (q (q (q (w 0x8ec4c689810d41 0x19e417f809102f6 0x29c35e80f70dc6 0x9448b85eb0096) (w 0x22c44dd409183ae 0x8fc31e88070de2 0x1c42f5806d0122 0x17c15e80a70b82)) (q (w 0x12c02180f70dc6 0x1b60eb80250d7a 0x1f4115898b0125 0x3dc01286e300be) (w 0x1b4161804b0086 0x1702012c5eb03ae 0x10c01280710216 0x1b610b80258096))) (q (q (w 0x9403680ef0bd5 0x1dbc02580f700be 0x12e0b3845a804b 0x1a4c293826d1061) (w 0x1b647a876309f6 0x1d8c293813707f9 0x1b42be409191ea 0x159417a80910d3a)) (q (w 0x1a4a036c0190d46 0x1f3c47a409190fe 0x4dc29388310ec6 0x4dc1e082ea8127) (w 0x24c21c88310a4e 0x29e3b188f50127 0x2d02077c8d9012d 0x51c34d417b8032)))) (q (q (q (w 0x1b433e41b98bca 0x51c0a185ce80db 0x78e2a68804839b 0x108c09983890e89) (w 0x1fba060c5890182 0x1ac524422b8032 0x90600c8a1a847f 0x1e42033c01900cd)) (q (w 0x6444b42498032 0x9861f3808284b3 0x20a134c5490105 0x1cbc041423b8476) (w 0xa7629680828527 0x20a15cc5290105 0x6418542bd8a56 0x91628d8244859b))) (q (q (w 0x1202169c0190e25 0x642ac42d58032 0xc0600c855a85ef 0xfb2184c3e30105) (w 0xfac041430b8a36 0xc4600c8570861f 0x154218dc0190905 0x146c121431d8a36)) (q (w 0xc1e00c83068487 0x1d3218fc0190a1d 0x146c40343478032 0xd4628d88e0869b) (w 0x53a1a9c9290105 0x146c4a9414f8a36 0xdd600c8a4086e3 0x20521bfc0191381))))))) (q (q (q (q (q (q (w 0x6423843818032 0xe3628d89028713 0x27621c8c51b15c5 0x146c53443998a36) (w 0x7be00c81ee8737 0x1fda01ec0190079 0x6420943a18a36 0xa5e14b80828757)) (q (w 0x20a1dac51b104d 0x146c15643c990c6 0x94628d8250855b 0x10920fec01903f9) (w 0x146c41b43e38032 0xfae28d86b087cf 0x24620cdc19b0105 0x146c4b043ed8a36))) (q (q (w 0xe8e00c83a287e3 0x20a0d8c0190361 0x4b4041409b8136 0x8e0118082825b) (w 0x2cfa204c0190e2d 0x64328440f8032 0x104e2ab80828033 0x20a0b1c51b02c5)) (q (w 0x17243454083887e 0x109652380868847 0xd8425986dd0651 0x21a0f2c6fb03ca) (w 0x5b401b44298df6 0x4ac01d80868873 0x11062768310887f 0x117e22783f306a1)))) (q (q (q (w 0x72c033c0670cf5 0x158c33d41cb8076 0x11fc06f876a88e3 0x116423e839f0cea) (w 0xe7c22c831a88eb 0x199411285d688f7 0x11ec23a814b0292 0x75223ac67b0ac6)) (q (w 0x11d623a867b0ac6 0x11ee33887590cda 0x5e400a82b70ce5 0x175c2b180df08ff) (w 0x2aa41e386750cf6 0x27c423a866d10be 0xf1e338847b0cd2 0x19ca23ac2191289))) (q (q (w 0x4fc336447b82f2 0x19b416885d68903 0x4e409f813b0bea 0x1842168c6110ce2) (w 0x110c3e744818902 0x4ec2eb81370ce2 0xb4417581390bea 0x17d409d85d70ce2)) (q (w 0x4dc24086110272 0x221c141849885a3 0x199448389e48507 0x1992175c2d113a2) (w 0x2cc4f2848193a2 0x16414182ea8907 0xb4409b8671012a 0xbae17289e48507))))) (q (q (q (q (w 0x3d4221808f0902 0x120c16881370ce2 0xb443388283094e 0xa0e2ce8886811f) (w 0x21416882eb1629 0x28414189d10cca 0x3d416886710ece 0x23c09b80eb003e)) (q (w 0x3740e58114810b 0x21400480470086 0x4dc07a80eb003e 0x129c4e84085811e) (w 0x19c44f2808f8cca 0x21416880b305a2 0xa0e14d89e4810b 0xbae0dd82530689))) (q (q (w 0x11b41a2c18f024e 0xb4409b86710342 0x199404280e913a2 0x120e472808681d3) (w 0x3a4244c88713a1 0x1222074c6650ce2 0x19c433280e900b2 0x3a6042828305a2)) (q (w 0x122605a81191535 0x19c402b8945011d 0xd12047c08505a2 0x4dc33881a108d6) (w 0x23c18189d105a2 0xbaa1a2c08501c6 0x2840d08b15031e 0x4dc338876713a2)))) (q (q (q (w 0xa0c33280e305a2 0x9e2050c085011e 0x68408a82cb08b2 0x274406e8b15023e) (w 0x28400480470086 0x19ec09b8671003e 0xa0c33280e305a2 0x2742023c085011e)) (q (w 0xd1402380950782 0x4dc33882830cca 0xaa2023c08f010a 0xc0c4e881a10376) (w 0x11c26b80850ce2 0x11e16880e9026e 0x11c33284750109 0x21649a8480808f))) (q (q (w 0x23e33884a705a1 0x241402c808d04b5 0x214168408d806a 0x21604780470066) (w 0xd4338879705a1 0x2cc4f240a1808e 0x22c09340e985a2 0x274433280e90142)) (q (w 0x4dc023808f010a 0x288c23d404785a2 0x10c4334839f002a 0x124c18684950396) (w 0x8340a488730cda 0x4dc3388313126a 0x21602385d705a2 0x16c0a48a8b0cd9)))))) (q (q (q (q (q (w 0x2144a282e7024e 0x175c16881370ce2 0x21602389af008e 0x19940ad84650cd9) (w 0x21402385d705a2 0x19cc3f181788117 0x19e41038647045e 0xd5407a83dd128a)) (q (w 0x19d41e983d109f6 0x22c33d81370256 0x19c4221839f008e 0x23e334808506f2) (w 0xd5407a821b1289 0x4dc04782af079e 0x110c045804705a2 0x23e04283790ce2))) (q (q (w 0x175c050c1490cd9 0xb44338808f1046 0x8da047c085008e 0x22c04780a108da) (w 0x175c1688671010a 0x4dc5954085808e 0x175c16881490cda 0x10c423f408b808e)) (q (w 0x19d4031808b0396 0x175c0a4866d055e 0x19a433882d1008e 0x23e09b84948117) (w 0x21405a86710836 0x2412074c08b05a2 0x19c420d80e90e8e 0xb4404280b5026e)))) (q (q (q (w 0x11c2eb80a10116 0x221c24480ec808f 0x50c332408580b2 0x10fa045c0470bea) (w 0x12c47240a1826e 0xb44338808b0142 0x22e09b82d11656 0x17d404581450cd9)) (q (w 0x5942d94047808e 0xfcc22189cc8117 0x286338808b0782 0x19d401d878f0cf5) (w 0x22c1e580a10cc6 0x22e0b283b10ce2 0x17d433c88e90e35 0x2a5a050c465002a))) (q (q (w 0x273443a83df106a 0x1dbc2cd40e988ca 0x56c1f880de82b7 0x23ba0adc6790cca) (w 0x56c0c7c16713d2 0x284338846501d2 0x11b41d989ea8143 0x3a60b3818f120a)) (q (w 0x19920adc54b14b5 0x1dbc02388ef0756 0x28605084650076 0x4ae095816705e9) (w 0x19d427c806780ce 0x7f4334418f8ce6 0x198a12dc82b045f 0x140432385c712f2))))) (q (q (q (q (w 0x96c0898117010e 0x11c0b386650cf6 0x11c433981cb0256 0x1d241174113831e) (w 0x19cc0c784710226 0x152c089c1cb0256 0x8be52d889e831f 0x11c33882af031e)) (q (w 0x19d404585d70256 0x19e033866909f6 0x259c0b0815b08ed 0x72c09580470ce2) (w 0x754033c0670226 0x141c53f89668227 0x19c40508161031f 0x18a089c1130143))) (q (q (w 0x22c2eb41cb8116 0x98422980f71032 0x11940958047002a 0x13ec241425b80ce) (w 0x44c0e542798cea 0x296c15782788397 0x96c20281cb0266 0x19a409580470ce2)) (q (w 0x19c422d41138226 0x11c11741138226 0x4ac050866901be 0x58404585d700ce) (w 0x19e03381d50226 0x205a045c36510e9 0x44e347868504ce 0x52095c0f70f79)))) (q (q (q (w 0x24cc39441cb9402 0xa6c150800c845f 0x4fc30e425b8bfa 0xa8400542798da2) (w 0x52400742838536 0x95400542d18eae 0x8aa175c3130376 0x109404b422b89fa)) (q (w 0xde62b3840e868b 0x120a1d5c88d0c21 0x5e433984ff05f6 0x93412143b18cc6) (w 0x11c46386688767 0xbc07543cf8ed6 0x1e4c42086a2805f 0x79439e86b487bb))) (q (q (w 0xc9c19084a909fe 0x65c53084ad0956 0xf7e04381990326 0x14fc1ef43f19622) (w 0x64c0cc81d51622 0xbfc33843df832e 0xf7e2a183df07e7 0x2a12212cb11010d)) (q (w 0x65c0c98199047e 0x8fe35a80970386 0x85435a8503012d 0x215435a443f9006) (w 0x141419284a909f6 0x64c0cc842488db 0x11de2368475832e 0x215404b895f0d69)))))))) (q (q (q (q (q (q (q (w 0x13340438ae10d8a 0x5e406f8a61002a 0xc94254825d08ee 0x64c1ef86e3095a) (w 0x11b42828199032e 0x19c42128268864b 0x65c0c9846d064a 0x15341f843258332)) (q (w 0x65c0c9819904d2 0x1394362823e87e3 0x64c25684a915c2 0x1b7c4018199032e) (w 0x8c4343423f864a 0x26641138abf0d8a 0x12a41f88087087e 0x65c0c9864507be))) (q (q (w 0x12ac28c83cb0332 0x8fc19286df095a 0x2e436288aa844f 0x89c17d83f30d0e) (w 0x65c0c984a90332 0x140454c4227895a 0xc9c19084a903ca 0x6640c9819714c2)) (q (w 0x1b1432086868463 0x12b42548501012e 0x298432282270da2 0x8fe0cc8193032e) (w 0x14fc0ea8b11010e 0xc960cc8193032e 0xc9434c823108e9 0x28ca192c1d50a7e)))) (q (q (q (w 0x1ad4190847501be 0xe7c53c86df074a 0x5e21d2c2270da2 0x64c1d283df884a) (w 0x18da1d2c199032e 0x2c444e243f18972 0x89c36883250dc6 0xfce0cc8193032e)) (q (w 0xe941f980df07e1 0x65c0c982270da2 0xe9619286e30332 0x5e42a5814f0d69) (w 0x12a436f81e509f6 0x6640c983270642 0x66439a89fc83cb 0x14641cf8193032e))) (q (q (w 0x1b8c25684ab03ca 0x2662190c2270da2 0x64c0cc8231047e 0xc82118c3a5032e) (w 0xc941d282310a96 0x8940a485e28463 0x87411fc2270da2 0x796118822703ca)) (q (w 0x6640cb819307bd 0x8fc118432183ca 0x6645708086847f 0xc960f281970326) (w 0xc9445d82750601 0xb7c57088a48603 0x8c409b83010a76 0x133405c82270e6a))))) (q (q (q (q (w 0xc84530823f0dbe 0x1b8c0cc8193032e 0x874118822704f2 0x109210ec231044e) (w 0x66410e80df03ca 0x75210ec193032e 0x64c0cc821d084a 0x195a0c9c1e5032e)) (q (w 0x2e433882fd0d8a 0xbec34384ad0952 0x64e0c982f50326 0x7e20cbc4651399) (w 0x8dc53d41998386 0x1d5a0f2c1931062 0x1ca4037821d9652 0x8c62808248844f))) (q (q (w 0xe5a11fc26b0491 0x202a13cc06f0e46 0x106405280db003e 0x169c135823081b7) (w 0x1dbc597895685eb 0xbec17a809685f7 0x2f43b780db01a2 0xaaa06dc54d014a)) (q (w 0x134c3b181cd0776 0x1d5c15a800e85eb 0x51c17a80d10b1a 0x2941c980db0296) (w 0x36e0c984190172 0x246a0c7c193031d 0x89c3948397076e 0xdac34a8107031e)))) (q (q (q (w 0x64c09b80030172 0x89e0c98278831f 0x29740c78b2f1015 0x2f43b7841901b6) (w 0x3344a840db814a 0x63e0c9844906d6 0xd241a781e90e51 0x4dc34a872d08ca)) (q (w 0x63e0c980b9031e 0x3dc08380a7025d 0x2e43b7818f08aa 0x63e06d80bd06d6) (w 0x7a61dd816b0931 0x1d2a13cc14b0d39 0x63c19583d9081a 0x29406d8417004e))) (q (q (w 0x54c37c40bd817a 0xf743c9867c81b7 0x37400f81ae82a7 0x234205ec0bd014a) (w 0x5142fb418f8346 0x2f620c80bc835f 0xd8c0208b2d0651 0x2212037c06f044e)) (q (w 0x1ba113c11d01c6 0x89a037c1930e46 0x41c22b422782be 0x1e9a05ec0bd06d6) (w 0x64c386805502be 0x36406e80e5020e 0x16fa02ac0b90006 0x6f4072c8850326)))))) (q (q (q (q (q (w 0x2e400180d901ce 0x3d4029828281cf 0xc06c815f01ce 0x14e0c980550172) (w 0x89a073c15f10cd 0x46422a40418082 0xf4c4aa835a8233 0x46409184650f2e)) (q (w 0x6fc10f80e10082 0x64c0af80b30016 0x15405e80dd01ce 0xc06c805301c6) (w 0x46c4e140418172 0x106083804100a6 0xa0a029c1930645 0x10411080e50436))) (q (q (w 0x64c05c800301b2 0x1561c880868083 0x1c7205ec1930651 0x64c38640d98326) (w 0x3860c9882881bb 0x106a071c1930f8d 0x64c42740e58326 0x46e0c988868233)) (q (w 0x2a006c1930019 0x64c003400b8326 0x2de0c980b6800f 0x1e5a091c1930885) (w 0x64c21d41bd8326 0x89e0c9826e837f 0x18fa137c19312a1 0x64c4c542b58326)))) (q (q (q (w 0xbee0c983c085eb 0x1fe217ec1930eb1 0x64c2b743018326 0xc8e0c98a208643) (w 0x2a52192c1930f19 0x64c25343278326 0xd260c98a088653 0x10421b1c193127d)) (q (w 0x64c3a143978326 0xf060c98a36874b 0x24121e9c19310bd 0x64c0f943dd8326) (w 0xa460c9829083e7 0xaba1efc1930e7d 0x64c13642af8326 0xfc60c989e684db))) (q (q (w 0x17f20acc19302b1 0x64c39143f38326 0x105e0c98aa88823 0x18f20e4c1930391) (w 0x64c46944198326 0xf360c983cc8837 0xfea212c19308b5 0x64c37e43fb8326)) (q (w 0x6860c981a08877 0x3e221fc1930c75 0x64c50340f98326 0xb060c982c08887) (w 0xff2186c1930619 0x64c21b43fd8326 0x11260c985ca886f 0x612041c1930105))))) (q (q (q (q (w 0x64c45c41858326 0x11b60c9860e88b7 0x268223ac1930b69 0x64c0cf44778326) (w 0x12e0c9804a833f 0x23211bc193046d 0x64c042408d8326 0x3a60c980e8810b)) (q (w 0x96a23dc1931201 0x64c141425b8326 0xbae0c982ea8507 0x12120c9c19313e5) (w 0x214a23fc6a70196 0x120635783170632 0x120e0de81030241 0x148a242c54b08fd))) (q (q (w 0xc5e18b83190ace 0xc5c23fc0df08fd 0xda40fe86a4862f 0x19fc4dd86af0ac6) (w 0x11fc1a686a9062e 0x1fc3264317890a 0x1aa418c8315062e 0x199a03fc2ff090a)) (q (w 0x20aa17fc07f04d2 0x1204356431587a6 0x150c333431785fe 0x1aba03fc31700fe) (w 0x1fe17f807f0ac6 0x6a4586817d1425 0x223c25b84f482fb 0x5f44ca8b230a9e)))) (q (q (q (w 0x12c41a68581033a 0x150c285802482fb 0xd3436284ed0b76 0x960be83910962) (w 0xb0a0bec1a70d15 0x940be419d8f16 0x963b9826b0ace 0x1f0a0bec4650931)) (q (w 0x9ae42a836910ba 0x84420e84c70ea5 0x27fa17fc9bb089a 0x1a8a18bc13708da) (w 0xf0411085ed0e82 0x152c1a688330c8a 0x158c1c882c9123e 0xc64250851c8633))) (q (q (w 0x1b9435f43198596 0x85c2d543c186d2 0x147418b83c1012e 0xc6407b81090942) (w 0x1afc1b283910b0a 0x25a18cc56306d2 0xf0406e80d305fe 0x13dc46683170c16)) (q (w 0x12841c684e5032a 0xd942a7867b0b0a 0x42431380f70632 0xdbc1c8810b0eaa) (w 0xe4418c82c70ac6 0x152c37641959256 0x153c33d82ff8346 0x158c2c281d7012e))))))) (q (q (q (q (q (q (w 0x1afa18bc391032a 0x7fc02f87c500d6 0x25c0e18581062e 0x20440bf858503ae) (w 0x6541c881db0ac6 0x16042c281fe862f 0x70c2a7867b05fe 0x6540eb809700d6)) (q (w 0xda435f85850722 0x1a8a0cac563062e 0x12e0a18b1b0096 0x43e22a8555021d) (w 0x17c31989571165 0x16ec2ae81b283ff 0x26ac48f82908367 0x45217fc1d70aba))) (q (q (w 0xf84058431786d2 0x17e40a085da8163 0x174c00a41cd839a 0x46218cc32b0672) (w 0x44376432b90f2 0x107c0bc839f07de 0x124c24a86bf017a 0x71443c839110d2)) (q (w 0x1b6c2f6804b08ca 0x4dc32181450282 0x1fc0a186a30d9e 0x14c2f640119636) (w 0x2c6c0a281410db6 0x7c400c40118022 0x7160a186048097 0x7f219cc7b70d1d)))) (q (q (q (w 0x3dc17f41fd8ede 0xf06500830500be 0x1b5420286c10079 0xfbe208882e87c3) (w 0x74e17181d30719 0x220a098c76f0261 0x10163458865017e 0x532226c3050d91)) (q (w 0x42c211868b01ee 0x153433a414d8206 0x1ec4043414d829a 0x267437d44238ede) (w 0x42c134834d0846 0xaee15d84ea88ff 0x1ec407b86fb06d2 0x19d4085868b0466))) (q (q (w 0x1ec4043834d08fe 0x1132240c76f0216 0x11fc33a80f701be 0x11dc2f3444d8902) (w 0x55c09f813b0daa 0x40c22681578c42 0x152c52686c8889b 0x113407b814d0172)) (q (w 0x1b520a6c10302ae 0x11360ab814508ca 0x21c41681790df5 0x1dbc187814d132a) (w 0x120648389d688ff 0x113622c844d07c5 0x12042f3814906fd 0x114c22c844d0c0a))))) (q (q (q (q (w 0x1b24378830f029a 0x22321bfc0df0daa 0xdfc226c62102ae 0x37c36480cb0d16) (w 0x18840ab8aa286ff 0x1bca240c68b08ca 0x1a740a58277059e 0x114c24086d506fe)) (q (w 0x1b24345830f029a 0x11fc3b786f101be 0x66a1bfc2690cea 0xdfc002829309c2) (w 0x240a6830f08ae 0x181406082488337 0x30636a814b0d92 0xbba149c76f0851))) (q (q (w 0x1a2c379854d0df6 0x1bca177c0b90d3a 0xdfe345862113da 0x57c34e80cb1141) (w 0x179c3e8813706fe 0xdfe33a86b9000a 0x4dc0ae888d0c41 0xd4241844c82bb)) (q (w 0x253c04e815d01d6 0xdfc06580050012 0x244a7809d045a 0xecc33a868b000a) (w 0x66c121824b0322 0x1bc20aec6c905de 0x92437d853f1196 0xa7c3b786050f62)))) (q (q (q (w 0x1b240cd822d0cea 0x153437d415d82ba 0x1ec4121c087045b 0x5763b7815d0336) (w 0x1bea125c75d012d 0x574043829f8a96 0x20b43b7819b0f62 0x186a0aec0ab029a)) (q (w 0x97c12442ef829a 0xa7e14f837f8336 0x75c1a243b385de 0x55c46243458ede) (w 0x8343b780971226 0x1e14562834508ba 0x53411e86750472 0x27dc29f86f0868b))) (q (q (w 0x1a7437984590c42 0xfcc0604429869a 0x65c0e981171472 0x215c2e382a30852) (w 0x2740cd824b0d3a 0x1ae411e8239103e 0xbbc1d986c9068a 0x244a780ab02ba)) (q (w 0x2763b7814d000a 0xd1404e81d70495 0xecc364815d05de 0x2760cd825f0ede) (w 0x3ba060c25f0335 0x1a72077c76f0a06 0x45e0ab814b11fe 0xbe407883550729)))))) (q (q (q (q (q (w 0x1ebc1f08a9104ea 0x1b5403a85e70292 0x111c0de846504de 0xc3436a415d84ba) (w 0x1b2450082030292 0x18120e9c5e707d2 0x179c0e9876f1632 0x74e1f486c90196)) (q (w 0x280211ec0750885 0x27c0e9815d02ae 0x8f405283e90d92 0x17c22140a5829a) (w 0x2960a680a502bb 0x110a0e9c14d02b9 0xd344ce424b829a 0x922137c19b0a9a))) (q (q (w 0x1a2c3d88233014a 0x29613786750336 0x280410188ff02ad 0x1d41378675014a) (w 0x1b2405581d30496 0x1ec22140a587d2 0x2940a68009000a 0x92e4a5844283a7)) (q (w 0x2e447f867502ae 0x203c3fa426f8d92 0x7a2177c36909de 0x1b54232859d0236) (w 0x92c08b8157038a 0x27c0a6826f0d3a 0x19d41f486c90156 0x4c2055c1d305de)))) (q (q (q (w 0xcc41b1815712fa 0x2bc4424805f069a 0x74c20883690886 0x241f280a50156) (w 0x1012052c19b029a 0x29441640ab92fa 0x3bc04340a5829a 0x1dbc0a680a50d72)) (q (w 0x108a043c09d0182 0x2940cd854d0df6 0x234042409d810e 0x2144de8940810b) (w 0x2bc0b08465023e 0x113423285af0012 0x216043868b029a 0xfc40b385df0d39))) (q (q (w 0x181405586750466 0x27433a80cb010a 0x66c043868b029a 0x14fc37d40858d92) (w 0xb4a046c7bb014a 0x32c0a58133070e 0xe14205409d8ede 0x30606582d30157)) (q (w 0x3040a482130bcd 0x1ae4046809d0d3a 0x25c04286d50d92 0x1dbc052837f148e) (w 0x2141218674810b 0x66c04387b1014a 0x216052829f0ede 0x9da043c76f14dd))))) (q (q (q (q (w 0x1dbc00c408d8ede 0x2763b7812e8033 0xb3208bc76f03ed 0x1dbc451411f8ede) (w 0x4ce3b78132825f 0x98a09ac76f0269 0x1dbc183414d8ede 0x66e3b7826482c3)) (q (w 0x1ee20e9c76f10f9 0x1dbc3f141e98ede 0x90e3b7886e83ef 0x1692131c76f08e5) (w 0x1fc000426580fe 0x25e3b780968003 0x1f9a137c76f1035 0x1dbc45242778ede))) (q (q (w 0xb363b78582853f 0xd7a027c76f009d 0x1fc1d142d38ede 0xbbe3b7840880ff) (w 0x126a17cc76f081d 0x1dbc55243078ede 0x5ee3b7817a868b 0x96213dc76f04f5)) (q (w 0x1dbc02a42598ede 0xd7e3b7837880ab 0x12a0ffc76f03fd 0x3dc04e404b8ede) (w 0x1de03b85b686f3 0x13a020c0090081 0x13ec124404f8172 0x1ca4199883086ff)))) (q (q (q (w 0xe1652d809c8667 0xe1e4bb814905b9 0xc3417e8463046d 0xe8e1a68436861b) (w 0x119417e846303c9 0xece15c81c883cb 0x4542a5834d0391 0xecc22b43e186d6)) (q (w 0xdac1f0800907da 0xf8603081348767 0x1241b5892b0fd1 0x722024c3b30086) (w 0x10c024839d0982 0x2c3a021c36b0766 0x10c0c1804309de 0x265412440498aaa))) (q (q (w 0xdae20a86be8393 0x189c351846511dd 0x23ba1d9c13b028e 0x51c31386a308d6) (w 0x46c23b85ed0276 0x46c1d985ec87cb 0x61e1f280bd030e 0xf2c35f837f0de5)) (q (w 0xaaa1d9c8fb0922 0x17b400883b305f6 0x61c30581411636 0xdb40ee4187826e) (w 0x4c20eec3af09e2 0x18e4511436d81ee 0x20636783a70102 0x922121c0f70485))))))))) (q (q (q (q (q (q (q (q (w 0x1e437d8025804a 0x25ea1d3c2690a9a 0x4c41d9c7ab09fe 0xba4129802087cb) (w 0x114c18583f9024a 0xf94232813101ee 0x82c02e82490666 0xe9c001834d0736)) (q (w 0x9a4002854d0a9e 0x2e402f807100f2 0x1a010c2690722 0x82c1088419033a) (w 0xd34151405d8352 0x75c134805d0a9a 0xa4200fc01f0042 0x9a2010c2470376))) (q (q (w 0x2814116854d004a 0x16ec0e780211042 0x6a400f80b9000a 0xd641a5802a804b) (w 0x18a202ec497088a 0x226a092c89b12f2 0xf6c2f8419d868e 0x8b6247845f09be)) (q (w 0x54c124819d1009 0xac01c82af1062 0x2e411683c5067e 0x153410b8191040a) (w 0xe44491854f0a86 0x16ec00281cf0042 0x9413481a9003e 0x9cc12785248057)))) (q (q (q (w 0xe60d4828f0236 0x64612481251009 0xf4c01c805d026e 0x9c41c8802b082e) (w 0x15342a1854f1246 0x2e4010802504d2 0x7c2dd81cf000a 0x174419c40218352)) (q (w 0x13d42fb86910a86 0x182c14586f8804b 0x9408f854312f2 0x16ec01080d701a2) (w 0x78a012c1a9003e 0x924012802b8726 0x35c00280030172 0x7c2dd83910042))) (q (q (w 0x2e401540258352 0x712001c0050006 0x2e4456800309f6 0x73410b87310492) (w 0x9c05c8391004a 0x16ec01080d701a2 0xe13481a9003e 0x50c36a83290c09)) (q (w 0x1a744d882030296 0x1af414285fa803f 0x961b480488043 0x88452f402b8f86) (w 0xe623e864f0436 0x2bba02ec1490bcd 0x3464838207041a 0x35e14d82a115dd))))) (q (q (q (q (w 0x11f4327814901a1 0xe402e84fd012e 0xb9c1728aee80bb 0x17602e8ad6833b) (w 0x9e20e2c47d0e52 0x140c27d8097042e 0x78e0a5867c839f 0x3d2123c14b0d45)) (q (w 0x7f207ac2a7037e 0x158c124424f8ac6 0xa162b1817a84a7 0xa3e349877b023d) (w 0x74a148c233099d 0x5641c641d3859e 0x34c01684d682b3 0xba63ba889c854f))) (q (q (w 0x20b2185c1a30299 0x7aa19cc3e90206 0x17fa0f5c47d028a 0x7dc34840a38146) (w 0xd1e5238248867f 0xc84110875b06ad 0x2dc216842f07f6 0x672190c3b90e92)) (q (w 0x119401f419d841a 0x83457782550e56 0x81c0a0819d0626 0x29ec0f580a3026e) (w 0x47201fc9250426 0x28e172805105d6 0x1b5427e81950491 0x25c112805301be)))) (q (q (q (w 0xa320cec03f03d6 0x216a0f5c19d07a6 0xcac2494255885a 0xa3412a813703d6) (w 0x119453d419d833a 0xa5a0f5c19d0c9e 0x4641b98347032a 0x7ac2498495016e)) (q (w 0x67453d864f01d2 0xfe09b803f012e 0x188205bc4311655 0x562074c627060e) (w 0x1dd42ec82cb11aa 0x4ec2f585ed141a 0x3a408cc0b9026e 0x10c424984590a82))) (q (q (w 0x56609b803f016e 0x124c0ac8417092d 0x37c01f8431026e 0x152c0bb829282b3) (w 0x37c0ca84970796 0x4dc01f81590862 0x5de06988be82b3 0x5dc0c681050145)) (q (w 0x23fa051c29b0166 0x87c09b80a3056a 0xb02051c03f0432 0x28c080800d0472) (w 0x28e10c821f007e 0x2cc47c80350905 0x144083811c833b 0x2cc0bb819d031a)))))) (q (q (q (q (q (w 0xd7c06f41778536 0x5dc0cec9d7131e 0x87c09b803f0146 0x28e10980970432) (w 0x28c16f82e50339 0x87c1098219012e 0x2b0409f8a568147 0x28c10f81778432)) (q (w 0x4fc310419d82b2 0x25c11282f90daa 0x7ae05181590426 0x7ac4c9813f05b9) (w 0xa6c4d981590146 0x28e01f8137033a 0x67601f8159123a 0x34c1e6802f000d))) (q (q (w 0x33c02082d0805f 0x56405189cf007e 0xb9c15086828083 0x40c16841eb939e) (w 0x1c4212ac9cf020e 0xb9c017804103d6 0x28c4e7803f026e 0x2f2150c19d02b2)) (q (w 0x3b4018801d0f7e 0x34c017805b01ba 0xa84090812704aa 0x28c4e7803f026e) (w 0x26a200ec19d02b2 0xa0a017c43301a6 0x10741f482d102e6 0x9541f980ed069e)))) (q (q (q (w 0x11a4219802f0082 0x273c01f8137037a 0x7600e81590146 0x88410d803914ad) (w 0x1c00582d0805f 0xe602e82488063 0x564051819d005d 0x16e07380308083)) (q (w 0xe601c82f90da9 0x74057819d00b5 0x564051803f139e 0x22ec1c38038803b) (w 0x25c0ac80a3139e 0x10401f801d041a 0x128420d85d4803b 0x273c020819d03d6))) (q (q (w 0xfc00e81590146 0xe61c88178803b 0x3cc1ad85410381 0x10cc2a78337054e) (w 0x1ca406981bd005a 0x7409b84d311ea 0xfc0c98496807f 0x106047803f826e)) (q (w 0x15400e808b11e9 0x1cc04b87390a06 0x37402c809500e2 0x23d401f80df026e) (w 0x1042698729005a 0x153c154403f803a 0xa9c07985410376 0x34c016803f00b7))))) (q (q (q (q (w 0x4dc02084d30e52 0x2c9c369403f803a 0x1c60f186848083 0x1d8c047c0530399) (w 0x10c41ee8492812b 0x4dc0e687291062 0x28e01f8355003a 0xb426980530ec5)) (q (w 0x252051c01d0146 0x4dc05b8095803a 0x2dc05d8492816f 0x34c21884d701da) (w 0x28c0028137012a 0x4dc069805a812b 0x25439484d30146 0x48c227405b803a))) (q (q (w 0x134c02d842b01b2 0x28e00e803f012a 0x227414f839104c1 0x10ac0f9801f086a) (w 0x25439484d300b6 0x92205bc01d007e 0x2dc02080398072 0x7cc00f84fb0146)) (q (w 0x16c21584110e72 0x7401f872909a6 0x48c47a8875012a 0x134c02d842b01b2) (w 0x7e00e803f012a 0xfe1f4810308a1 0x7c01f89b50439 0xd6a01fc01d11ea)))) (q (q (q (w 0x1b54268833503e6 0x1c412084fb0cc2 0x1ce439484d3006a 0x85c04b405b803a) (w 0x16c0e78240812b 0x7439c872900e2 0x6f423480dd08ce 0xfc021811509a6)) (q (w 0x23d400f821d020e 0x3741ea405b803a 0x16c06780af037a 0x23d4269803f08d2) (w 0x1b6a01fc01d0e52 0xd423d405b848e 0x7b201ac469037a 0x2b401a8121049a))) (q (q (w 0xdbc10e80af07d2 0x23d4269801f026e 0x87201ac01d0e52 0xfc01a81070206) (w 0xd600f801d11ea 0xd4232813708f1 0xfe01a801d011e 0x74047c0930ec5)) (q (w 0x25a01ac035007e 0x13ec02a403f8462 0x28e17786d48127 0x2b639c81fd0081) (w 0x2ce05982e10239 0x18b410e81051555 0x7c09b805705c6 0x1ca447a84d3006a))))))) (q (q (q (q (q (q (w 0xb1c01a4057803a 0x1ce407781f6816f 0x22742a7824507de 0x2406f842b086a) (w 0x16c39484d3020a 0x2ee00e88f5006a 0x34e299844106cd 0x37c06985411139)) (q (w 0x35414c40d3803a 0x654069805a81ab 0xba2069c01d01be 0x4dc36180f508b2) (w 0x36639484d30066 0x922037c32f00dd 0x2f4037873901de 0x91406980d9016a))) (q (q (w 0x16c0ca80bb01aa 0x37c39480b70596 0x414059800b0012 0xd400e84d311ea) (w 0xd40ed8057026e 0xcc0dd88f88013 0x87408080b3001a 0xd400f81370012)) (q (w 0x7439488f509a6 0x8e4058400980ae 0xf5401980bd001a 0x11ec08080cf015e) (w 0x14402c821d01ba 0x23d439480570012 0x7c00e813709a6 0x29c0298009806a)))) (q (q (q (w 0x1094418401f803a 0x4dc01a8009003e 0x5fc15f4009803a 0x4e009819a803b) (w 0x25a00fc20b012d 0xf0404b4033840e 0x25a028ca35006b 0xd1416a405385fe)) (q (w 0x1660c4861080af 0x25a037c211012d 0x9942d840af9376 0x2ac25c40b1834a) (w 0x2ce49686728157 0xc205ac6590491 0x13e43394031801a 0x28c36940b78cea))) (q (q (w 0x245c04680b28147 0x33e12480bb900a 0x34e06583b10cd1 0x24206ac37d0bed) (w 0x2464568739055e 0x236a06cc05f0269 0x1db41c740dd8a96 0x9b430240e7808e)) (q (w 0xdfc34940ed8406 0x1de03c807681df 0x47a079c37d0bf1 0x15343b0854d04ce) (w 0x4064bc86f881eb 0xf2082c9790cf5 0x23433d410790d6 0xf6121803c822b))))) (q (q (q (q (w 0x152c27a8421020d 0x1a5c350854d0cca 0x2ac124410781ea 0x152c27a84210196) (w 0x1a84565854d0cca 0x5e407a86930d2e 0x2ac1b481068157 0x41e0a9812e8157)) (q (w 0xe3a08ec1530119 0x78418a411f8752 0xf4c17e890e8243 0x49e44686148247) (w 0x49a08fc11f0cc9 0x1a72093c67d055e 0x32c08f812706fe 0x1534332854b09ea))) (q (q (w 0x1a4c33e80ab1596 0xdd4351411f81ea 0x47e08f8178824f 0x13f40accacb0491) (w 0x39434e80970612 0x18c4015892311ce 0x10c0918555089e 0x2ac07a811f06d2)) (q (w 0x4442a680e68157 0x2ac0a5800900e2 0x7840de802a80e3 0xe52073c369077a) (w 0xd4207ac331076e 0x6f438d804909b2 0x5e208fc36901ea 0x1a4199407180e2)))) (q (q (q (w 0x24c1014069826e 0x24c302417391e2 0x50c0b98329115a 0x2ac047846500d2) (w 0x8ac04b409380e2 0x239c07685d902e7 0xda401580490776 0x50c0a383910126)) (q (w 0x1c4047846500d2 0x1e6a038c1790156 0x98c13c8241042e 0xe4434986970e52) (w 0x47c05580710cfa 0x1c40368009026e 0x5e4055872909a6 0x3b6077869c8127))) (q (q (w 0x24c036846500d2 0x3be05580710722 0xda402488e702e5 0x1a7433e839101de) (w 0x24c036846500d2 0x1b60bc80710156 0x1c60e9838f0cf5 0x3e2049c0df09e9)) (q (w 0x3dc221407580ea 0x20604085ec8157 0x3be036812500a9 0x1f0a07cc1010d1d) (w 0x18ba080c04d0a2a 0x47e02183390676 0x184a089c11309e9 0xcec08f83ad13ee)))))) (q (q (q (q (q (w 0xda427181010226 0x1a242998501012e 0xe44036834d0d22 0x44e077805501f2) (w 0xce441681530255 0x13d419d817f07d2 0x1c6021828100e2 0x19ec4e582cf0621)) (q (w 0x13ac276810100e2 0x44c21b836909c6 0xe44036834d01f2 0x25e436d407181de) (w 0x28ba038c0710d0a 0x1bec4ce826b0086 0x1b41a6824901df 0x180a038c0710722))) (q (q (w 0x257207cc61f055e 0xd342a78465045a 0xdc40e41138772 0x47c089867a823f) (w 0x182c14582af0d22 0x46c0784113855e 0x18a4089810681e3 0x1c437c806d0492)) (q (w 0x41c4ac8248820f 0x94c083c39100da 0x9623280248227 0xee41b4857513a5) (w 0x140404b806d069a 0x1c403686891136 0x47e08389790226 0x158c37582d30de1)))) (q (q (q (w 0x4ae2b180b4824b 0xc512899d145d 0x4941a68281016e 0x44c0e987010df6) (w 0x41c08f81250256 0x564038c06d00e2 0x44e50084f4820f 0xd8c24688470cca)) (q (w 0xda430a805f138e 0x19f407b80fb0886 0x1b40838805129a 0xffc332411f80e2) (w 0x13ac27181c30202 0x19f41a6811f06d2 0x20144a686a11596 0x4060368071020e))) (q (q (w 0x3ec49180250c29 0x54c497411f8cfa 0x248c1b4802509d6 0x20140808697023e) (w 0x19f45658107129a 0x1c6036834d00e2 0x9a2080c0f90da5 0x32c049410780e2)) (q (w 0x1be425f88e48127 0x92434882b1020e 0x49618284f4823f 0xe7c015412b81be) (w 0x5661f184b908b2 0x47c083812b0cf5 0x1c406f411f80e2 0x29f42b4808c82e7))))) (q (q (q (q (w 0x1a3c34288db0492 0xda41fa840c811b 0x1194229845507b2 0x234124811d0196) (w 0x47c07b817309ea 0x99c331806d0d1e 0x5cc092408d820e 0xdd40838663011a)) (q (w 0x1e4317408d823e 0x10c4168443061e 0x140404b889b01ee 0x9a4331812b0d12) (w 0x41e046807100da 0x9413481530229 0x13d40ac86db1246 0x18a427c86f301be))) (q (q (w 0x1c403686f90dda 0x13fc30b408d811a 0x2344bc8106822b 0x1a8a083c595011b) (w 0x23433e81070aca 0x20c06f87e0820f 0x282a08ec02306d2 0xa5c27784f50726)) (q (w 0x474180841107ae 0xda422189d301ee 0x41a08fc0230086 0x1c408f8107900a) (w 0x19f208fc06d011a 0x4743af4125824e 0x41c011838313a6 0x234038806d023e)))) (q (q (q (w 0x24427f80f880e3 0x2360a1813d0df6 0x2340dc826d1505 0x41e136833281f3) (w 0x1c4124814b05b9 0x25dc1948962823b 0x50c124811d014e 0x25a08ec071028e)) (q (w 0x198428083bd0b7a 0x47e02087290cbe 0x13e43808a050405 0x119404680f900d2) (w 0x52c08e811f014e 0x494034c07100da 0x3e604a8332811b 0x1a6c046894d0a02))) (q (q (w 0x1a6036807100d2 0x1c60da81750161 0x236249885b07a5 0x232058c16707e1) (w 0x3442e7408d82de 0x3f4038819a81a3 0x382038c233103a 0x56427a40fd82da)) (q (w 0x47e05c8679023b 0x90c22141138226 0x47c065811300be 0x56c1d5411389ea) (w 0xec33680fd0142 0x21ac221403b8172 0xec050ca0100be 0xee27a80390226)))))))) (q (q (q (q (q (q (q (w 0x48c22d88ef021d 0xda40ac868504e2 0x1a3c0bc84f50086 0x66a01dc54b0076) (w 0x32c1198a0103ea 0x3f605c85030cd2 0x11f405c8215079d 0x1c607f80708227)) (q (w 0x12c45008013060a 0xec07e80cb0466 0x3f404b81130072 0x3f627a803b0072) (w 0x1a0433188db0181 0xe405c847d01fa 0xff2060c4f50076 0x85404b40fd82da))) (q (q (w 0x13ec281867501ff 0x17ea089c0b90cd2 0x1af435980fd0522 0x1b5208fc503148e) (w 0x1c2091c6b309f6 0xc1406582330026 0x1af2009c11f1402 0x4c08940718682)) (q (w 0x3fc345401389ea 0x4c34084fb0a06 0xec01c84b10182 0x4e29f81790a96) (w 0x202c1d280730ea1 0x5242ec831901ea 0x11c06e868515a2 0x116c070403986d2)))) (q (q (q (w 0xee004813704e2 0xe8201cc2410071 0x1b542db805d00e6 0xec01c84fd014a) (w 0x25c00980b90086 0x8bc01840398a7e 0x2961068213040e 0xf0a060c009029d)) (q (w 0x20b4424864f013e 0x40c19883bf01ea 0xfdc1b48137037a 0x1d4200825a813f) (w 0xa344e7870b0412 0x1240c183f7013e 0x10c09b836911ce 0xec01c80130182))) (q (q (w 0x84c01840398026 0xc61038907041a 0x15203ac13b01d1 0x1a3a04fc039148e) (w 0x172060c241067e 0x30409180dd8426 0x27c04b80390026 0x10f41e940c18a7e)) (q (w 0xf42046c08d08ea 0x29ea081c49510d2 0x116423280e90232 0x4dc13882130206) (w 0x30404f80970012 0xe629f80390026 0xd8c2f080f707c1 0x78411289cf038a))))) (q (q (q (q (w 0x2408880cb06d2 0x90404b80b9008e 0x17204fc0390026 0x27c359805d844a) (w 0xe412080970a06 0x27e00980a50026 0x15428180e70d01 0x52401885d9012e)) (q (w 0x27c3428ad1035e 0xbda02ac0390026 0x1af41da802100e2 0x3fa010c18501fa) (w 0xec01040718a06 0x11c0048111026e 0x4c12080710172 0xaaa010c0550072))) (q (q (w 0x4e42ec86130796 0x1c607e85f70282 0x4c010803900aa 0x1c7c265401382f2) (w 0x241c4fc4021873a 0xce412584f48073 0x10c22180790b4e 0x19cc3d582490df6)) (q (w 0x15607b80130172 0x1bec04280770885 0x3dc02a824909f2 0x8cc15d40558026) (w 0x47203bc369069a 0x1dc0ea88f301be 0x2e400980b70df6 0x4c12480550cbe)))) (q (q (q (w 0x2ccc0ac836a80ab 0x1bcc27a899501b6 0x1542b2856701be 0x66a02ac05505ba) (w 0x15400c40779496 0x15cc099409f8026 0x1ac03b40a5862e 0x56459940779402)) (q (w 0x265405284f500ee 0x159c04982b301ee 0x1dc56d86d280ef 0x1de2b382b30126) (w 0x27404f85670125 0x15404b80b900ee 0x28d203bc09f0026 0x13d40ac866901a6))) (q (q (w 0x1dc336867901be 0x25c04f8567132a 0x92202ac0b900aa 0x4c00c805501ba) (w 0x19aa00cc0130146 0xe600987ab0072 0x12d203bc0d1139d 0x4a400481111222)) (q (w 0xe403b8ab1047a 0x5140a480f70032 0x2b6c37f403980aa 0x32c0098039012e) (w 0x2e402380090222 0xb7400c82b300aa 0x84c03b40398032 0x1de16e8149028a)))))) (q (q (q (q (q (w 0x27e02a83870031 0xd0a051c0130dfd 0x129440580bd0106 0x17c2b987090107) (w 0x32c009809f026a 0x2e402380090222 0x159c03b80970072 0x85400cc0550032)) (q (w 0x25c21b89688073 0x4c01c834d0492 0x92418b896880ab 0x25a203bc0f70026) (w 0x1dc27a82490496 0x154009809701ee 0x154049809d0072 0x1de118867280ab))) (q (q (w 0x4c01c8055012e 0x17412440558172 0xfa02ac01900aa 0x154369803f842a) (w 0x34a02ac0190026 0x2e4065867902b2 0x17606f84f5132a 0x24e06f80d309e9)) (q (w 0x37c27a80cb11c9 0x2b6c472409f8172 0x25c00980b90dfe 0x27e2b382b3013e) (w 0x4d202ec56700b9 0x17404e40a58ae6 0x17602a8039013e 0x28a04fc2dd00a9)))) (q (q (q (w 0x32c02a82b315b6 0x17402380090222 0xe404b80b9013e 0x44406580a48147) (w 0x27c02e80470012 0x15401c80970172 0x36404140398146 0x28c01c81dd0ace)) (q (w 0x2408880470196 0x6402a809f00ba 0x2d200cc0130172 0x1a2201cc0190026) (w 0xe401fc013007e 0xe4406f40398032 0x2e433180cb09ea 0xc5a02ac0390032))) (q (q (w 0xe440ac84f506f2 0x2654347868500aa 0xe202ec0190072 0x236c4ef409f8722) (w 0x15404f80df09ea 0x1a24342805d0d02 0x6401c89950026 0x1763b8843680ab)) (q (w 0x1a145688031035d 0x68c02e40318032 0x13342c08031012e 0x1a3c00986890d16) (w 0x15405c8663132a 0x1a02018c0390032 0x4c344803115aa 0x44406589950d1e))))) (q (q (q (q (w 0x15405c86630012 0xc601c80190d0a 0x1540a482250bb1 0x6601880190d0a) (w 0x10e427a843101c1 0xc600c80cb006e 0xc9c02f826f0bed 0x37c27a8a930106)) (q (w 0x4c32c82490722 0x6c42ec40398032 0x4c344801908ee 0x13d406a868e80ab) (w 0x37c27a832d00aa 0x2e433180130d12 0x25a02ac9950d1e 0x1a041c8805514ea))) (q (q (w 0x198c32c82490072 0xe600980b90d12 0xda427188df10a9 0x89c1cb831c80bb) (w 0x6405c836900ba 0x33202ec013069a 0x2a4c193808314b6 0x17406f80130172)) (q (w 0xbf411b405d8032 0x37c0878a9314b6 0x4c05c803100ce 0xa4a018c0190086) (w 0xc202ec01300ba 0xc605c809306d2 0x17401c856701bd 0x6443580b08107)))) (q (q (q (w 0x24c07d89928127 0x20c27a8093813a 0x17401c85670062 0x20c03383aa8107) (w 0x159c01880190172 0x1ea01cc05d0072 0xf4c22d885b042a 0x248c4e9802b08c6)) (q (w 0xe202ec3b90086 0x13c334403f807e 0x2e452d803708da 0x2c41d9403781fa) (w 0x13e00c801301ee 0xfc01b82491106 0x174009834d046a 0x27201bc0190072))) (q (q (w 0xdc0188249009e 0xde01c801900ba 0x17400c403f8722 0x2c5c1bb404f8072) (w 0x265400986890d02 0x239427a809309ea 0x2e401880fd01be 0xfc01b80390032)) (q (w 0x2a4c22d4031809e 0x64009803781c2 0xe60188009026e 0x83414d89a301ad) (w 0x11941aa8a7b0132 0x125c249876507a2 0xe4149403f826e 0x3dc058404f8026))))))) (q (q (q (w 0x8944b98a7b0ed2 0x13c07e8215012e 0x2408880cb0032 0xe405c8031008e) (w 0x8341a48a1c8073 0x1a02027c8af120e 0x61a02ac03900aa 0x11dc43080550aca)) (q (w 0x2401b8391132a 0x4c00c8031026e 0x13c0ef40558072 0x1c9c271404f88ca) (w 0x20fc1b284950572 0x13c53d811b08c6 0x81c1c88055007e 0x2401b8039132a))) (q (w 0x4c00c8031026e 0x2c407b80a4807f 0x2e402381110196 0x4dc00480370072) (w 0x13e00980190062 0x13c4c9813912c5 0x2ac0390062 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1841990940500246534),(1,123707340480647),(3,98967590600839),(4,1761313),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,68177975582745),(9,15503728826),(10,14362787926),(12,15033966778),(14,113809252499590),(15,16174653486),(16,69520872489714885332385934),(17,105562713768000),(18,123708950945926),(21,14765654223),(23,8892339555959487725601),(24,12953534496),(25,12953428014),(26,842220962765455392),(27,1035951623716331680),(28,12953534586),(29,123708950601761),(30,909780456948629526),(31,131954348867759),(32,1035951072483262497),(33,1695883),(34,1013431425079377953),(35,12214255649),(36,120960172245126),(37,131956831371311),(38,1035928528602734689),(39,106115355615279),(40,6899474140169354084374),(41,102814673125422),(42,106115355574319),(43,309522188754847181956343857184),(44,55011880739619910470516768),(45,123158188228641),(46,132506252337345),(49,927841588460568591),(50,4169428079254035619857),(51,123707273224246),(52,16644571322),(54,136354945564858),(55,16174620718),(56,8892344059559517044769),(58,9150666010240131276817),(59,1035927978041065519),(63,123315045737123898165157920),(64,7895855050070663372879),(66,16107331696),(67,4464575984431777832985),(68,8301877106365375635479),(69,120960037904541),(70,1121520015226699921),(71,123707944304673),(72,1085480772779491361),(74,16174424110),(75,1425454),(77,869297544567668850),(78,2147696662),(80,113805292396576),(83,12886179873),(84,132505043869838),(85,13892698139),(86,8486511193485508296737),(87,124258371461166),(89,1035941176207597622),(92,1581239),(93,614087780321099807087309324320),(97,391848905400385550),(98,72544035688058038629695535),(103,614087780321099807088047521824),(111,1761394),(113,14430101658),(114,123709286916303),(116,1117024659453141020),(118,1080977173152481344),(119,131956832223343),(120,68009604453651418717520008),(121,58034047696683996455370807),(122,1040445326933696657),(124,132504036425761),(126,132506252222617),(127,16174817326),(128,8892366527523834789912),(130,819690870269198368),(131,8892344067256501870625),(136,14362001441),(138,927827292595216412),(139,25841342136334),(141,123709622419609),(144,8892371098751481798858),(150,869297544567799922),(151,4362567712),(152,2147696654),(153,2147663886),(154,1745010702),(166,30790016876566),(167,1080988169745850483),(168,43435675926575),(170,563003285641371677),(171,131951865233441),(172,932311649829445664),(174,13892796431),(176,35738154893344),(177,950359589014364275),(187,67706967152371988044062753),(188,1892466),(189,8187928623),(190,1013428677374115997),(192,1017916331868397722),(193,124804368777350),(194,136905372737696),(195,123708749348897),(197,131951194357894),(198,99515601338502),(199,463918594133516335),(200,8486430120995231580192),(202,14429413491),(203,123709152518301),(204,94015156838447),(207,1121520016233693344),(208,1121520013012082833),(211,1080966727188471920),(213,824254950284402785),(214,1040434330005020807),(217,8486344547104015368326),(219,14094393483),(220,1035933477075992609),(223,136903761952921),(228,16711630958),(229,963870379506663438),(230,105563317993505),(232,67077591801903),(234,2039922),(236,102816082485383),(242,1013431426085945377),(244,562985691307573277),(247,9150666050926625734753),(252,56628540203050),(253,60476293988366),(255,927821796849270799),(276,1035913683047555097),(279,123157450194977),(280,8188125231),(285,102816485367922),(287,13893034094),(292,999534),(293,932329791099953184),(295,68727195099215),(296,1103481976277581939),(297,8389550190),(300,126457662619695),(303,131949650665584),(308,1499250),(309,131956563632263),(311,47830903496718),(312,123709421101171),(315,544983387358937113),(317,614087780985137541250898649135),(318,16712040618),(322,68727194902575),(327,9150512907648506642464),(330,1062963875161915567),(334,124808731189362),(337,131956563468463),(342,6936818046562150465651),(343,132506251927705),(346,98968060395688),(347,4169428079254035374094),(348,15235440754),(350,15235178610),(354,1121520015226773657),(358,25840670949393),(363,1040445325121503367),(376,66524816007200),(377,105561304449071),(378,106114953109639),(379,66528238829624),(380,8188207151),(381,123709286916241),(384,132505379938511),(386,47832447057946),(388,14295916658),(389,463901551636111382),(390,123708951240857),(397,53332488618016),(398,1117019165787865203),(399,62129789796432),(400,8892344071655555342496),(401,106114953109646),(402,842273747646120104),(409,132504037228577),(419,131955220758575),(422,15436898419),(425,111063224967282),(433,111064097464474),(438,10402136078),(440,6899902034917157068915),(444,10402136086),(445,8338865183851550146721),(448,4362567697),(450,963870386016223258),(452,74961001577306090384318496),(453,1085491219147604110),(460,117657073311859),(465,1035941726232363123),(468,1116998272919207993),(483,8154402232965555208239),(484,842273747041992818),(495,842273747042107549),(499,6899902032168378056819),(501,83571139043352),(507,13892771987),(510,132506251952281),(513,72542670448848202592682128),(515,963884132261617799),(517,48384350666774),(520,116562259992721),(521,6899870498173819601010),(524,1085470326815875247),(530,123707608793245),(531,1117015867252736089),(541,1085495068646383831),(543,132503232209071),(545,13892796558),(548,869298094189404320),(557,14564319436),(567,864776896872423488),(568,100063813460022),(571,15100747921),(579,8486434621845811880075),(610,106115422830749),(617,123158188458017),(618,79173159084047),(627,8486466157489234174016),(709,927827295346475041),(710,7084252366119948566561),(716,810740302373650465),(723,1035908187906162790),(724,15089887040847405711394),(733,102816082608270),(739,103366643802266),(788,126457662636143),(802,98967590600828),(809,124806650757288),(816,1035951073422860384),(866,129757540212911),(867,8486371557154893905944),(893,131956832059503),(896,131956831797359),(898,9150621011629736509529),(906,35736275566606),(909,14765670607),(912,869298094323531929),(916,123158188392481),(924,1008919579114192929),(938,80273610948732),(945,105563586494497),(947,819735405792378934),(948,30238314774542),(949,9150593984536427307062),(950,9150593972441799458873),(956,7084391996402779259034),(957,9150512907648506642489),(958,62266763768837797346541600),(962,106115422855322),(963,4612231007314452414493),(964,105563586265121),(972,927847083804196911),(981,1035930179346415643),(993,13960339591),(997,102816753819802),(1002,8053899350),(1003,16710942806),(1013,355814610286411801),(1018,131956563747018),(1021,15167774859),(1022,842273747645841542),(1026,1035941176878686272),(1029,13893157006),(1040,131954281717904),(1046,14094557338),(1049,132506319282349),(1062,30238717460502),(1077,85217990074400),(1080,4538335941879778246681),(1082,120959836577949),(1092,134702725243050),(1093,869281048066981904),(1100,355814610286411798),(1114,819723307741085722),(1118,7084391993653597536410),(1120,7600617052554576388128),(1121,842269348726972551),(1128,47832514355238),(1131,391856601981902880),(1132,102816284008602),(1137,15168258091),(1144,927847086018904097),(1146,123158188490785),(1150,123709354033359),(1151,106115422896285),(1167,102816485294234),(1179,7637771781922016583734),(1185,932341341542989959),(1198,15168299178),(1199,3837386685927263756335),(1201,102264782938136),(1202,8486511180284925698087),(1204,126457662529583),(1206,8855365002463449587776),(1209,113259361722383),(1215,1035952173472145547),(1217,62266764079580672197779488),(1218,4464621008332886638617),(1226,16711630971),(1231,111063292403859),(1234,36574175471421786570547247),(1235,102816753819818),(1255,123155772473377),(1257,13960339598),(1272,927841582420713487),(1277,495431696293117966),(1279,123155772309537),(1280,47832447057934),(1287,467997858884264306003884032134),(1288,1035941172315086919),(1291,1117019159747502185),(1292,117655999504470),(1297,463918595744325646),(1301,132506319462602),(1306,43433863675926),(1308,1022419932166848682),(1313,35737282199569),(1315,131955220668463),(1317,8486430115490425069607),(1325,117659959230487),(1328,1035926881885814886),(1338,56630150881327),(1341,85772108693537),(1342,544999333096521784),(1345,1035911484024561697),(1348,16174915754),(1358,7600707124547123798048),(1366,927844337978490958),(1371,8154420235271450837128),(1385,4464575989931483717687),(1389,463901001544753174),(1401,1116978477548707933),(1414,15168037003),(1417,355820107844550678),(1427,1035933474257379361)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573549 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1a2434080650bb1 0xacc56d87aa8107 0x26609d861e8127 0x55c04180930269) (w 0x15423b8973009e 0x6401b803f012e 0x4440658013026e 0x2e401880470012)) (q (w 0x444b140138072 0x6407e80710aca 0x4e00980390062 0xc0200cc1150c3d) (w 0xae015871b0612 0x25a018c213012d 0x6a404b403783ae 0xfe03c80968073))) (q (q (w 0x25a027c1f100f5 0x7c43804055840a 0x1e6106809680e3 0x25a03dc201012d) (w 0x7c42014083841e 0x27e1b880968127 0x25a051c2f5012d 0xc8c04b40a58b76)) (q (w 0x2d64a180968163 0x25a05bc8c3012d 0x7c450740bd852a 0x33658680968183) (w 0x25a068c5c7012d 0x60404b40d391b2 0x35e0d3809681ab 0x25a06cc6c5012d)))) (q (q (q (w 0x106404b40db85ae 0x38621f809681bb 0x25a073c413012d 0xa8c04b40fb890e) (w 0x43e45e80968207 0x25a089c1d9012d 0x6ac04b4115835a 0x4760d980968233)) (q (w 0xe8a001c003012d 0x8404b411f83e2 0x25e10480968043 0xbca088c0090221) (w 0x139c079412380e2 0x496009806881e7 0x1fd402441278392 0x49a024c36904d6))) (q (q (w 0x682077c34d01de 0xde4125412982ca 0x3bc0ea412b802a 0xd8405e40ef824a) (w 0x49205ec4f1075e 0x28400a41358a82 0x4d609a825d0283 0x47c0a9c0950e51)) (q (w 0x75409a801301de 0x1bc1bd4135824a 0xd341dc80bd033e 0x3bc09a81250026) (w 0x75408f812503aa 0x4c0c840bd824a 0x47e05e8125132a 0x4944ca8013015a))))) (q (q (q (q (w 0x4dc0c240ad817a 0x49407780ad023e 0x1b6009806d015b 0x9c41b4845b0241) (w 0x14fc03640bd8a96 0x6842f6406d815a 0x2b609b8789028e 0x198a08fc30908a5)) (q (w 0x1b40098665020a 0x492077c0ef0a9a 0x1b407780470a86 0xda451589d281df) (w 0x2572077c0ef069a 0x7541a680ef00f6 0x1a429f801300d2 0x14fc03b40138026))) (q (q (w 0x49403689950026 0x2ca009c1250a86 0x49c2a1801300da 0x4e092853f024a) (w 0x40a034c0810dd9 0x194a036c013069a 0xdc019812d00f2 0x1df203dc0130206)) (q (w 0xa447a846f1016 0x14c02a811d0212 0x1ec34e86970046 0xa6009803700da) (w 0x46405a896d063d 0x1a5c34d84cd03de 0xa405c80d70d42 0x60a014c013006e)))) (q (q (q (w 0x841a980af007e 0x4c01b80fb06d2 0x42447a812e8043 0xaf416182c90596) (w 0xc0c01b806d0206 0x82014c0130052 0xda4057834d04d2 0x1b40ea40218026)) (q (w 0xa601086fb0052 0x4a01fc4c50025 0xb6c00940558476 0xde01b80128103) (w 0x4a059c10d0025 0x42400940b58216 0x3be16f801281af 0x4a07dc2c30025))) (q (q (w 0x222400941058592 0x42e1a980128213 0x4a086c7850025 0x294009409f813e) (w 0x4663e58012814b 0x4a08ec9a70025 0x6dc0094121864a 0x49e4cf8012824b)) (q (w 0x4a09aca390025 0x2dc0094147955a 0x3060608012816f 0x4a0adc7790025) (w 0xf24009416590ea 0x5b6156801282cf 0x4a068c0d10025 0x35400940d381a6)))))) (q (q (q (q (q (w 0x5be1ef801281ab 0x4a06cc0d90025 0xf9c00940dd81ba 0x2be057801282e7) (w 0x4a0bac8330025 0x26c009417f884a 0x4b609680128137 0x4a073c0e70025)) (q (w 0x23fc00941038206 0x43e08780128303 0x4a0c2c4070025 0x22400941138226) (w 0x45608a80128113 0x4a0c4c91f0025 0x22c0094191832e 0x64e3fe80128117))) (q (q (w 0x4a029c0530025 0x1440094035806a 0x19ec3c386108027 0x65406740518cf2) (w 0x3ec16580ff063a 0x62407040cf8042 0x6416c80ba832f 0x6541248629100a)) (q (w 0x65c06b80ff063a 0x8401b8029019e 0xe2401a866c8177 0x35c04a80df002a) (w 0x1540704035820a 0xa401080bb006a 0x3fc0a94035806e 0xd601a80bb8052)))) (q (q (q (w 0x33e01b819701a5 0x296c205812f09cd 0x4742b0841f037e 0x5416582ed0212) (w 0x1a435f4105806e 0x55400c40698db6 0x158c1248661100a 0x9442b0841f00d2)) (q (w 0x254082816d01f6 0x33c06b80b501fe 0x2a2413e80bb0a26 0x150400f80370042) (w 0x6601a802903aa 0x9ca01ac0dd01a5 0x4740c681130072 0x7c09080fb05da))) (q (q (w 0x5bc01a80b3016a 0xa405c803700de 0x47407540198032 0x1a6a014c0370226) (w 0x1a84332869315a6 0x34041807c806b 0x5cc0c4805301aa 0x841a6809f006e)) (q (w 0x1401b81728073 0x118408f40398072 0x49415c80cc80d3 0x40c14e81908177) (w 0x28c0f380e1021e 0x3440c480bb01ce 0x28e00c803701a6 0x10ec24740398072))))) (q (q (q (q (w 0x40c2898515063a 0x6427580d90896 0x33601c8037069a 0x6c1c2816b0051) (w 0xbb44108257016e 0x20c15a402983ce 0xc140314097812e 0x15404b80638262)) (q (w 0x5401b802901f6 0x2d40c5807b01be 0x3dc00c80d70166 0xa601080cd0072) (w 0x123c24a811b02e1 0x13ac06c844b0a2a 0x25407f8a8901ae 0x6c0524055806e))) (q (q (w 0x3c41c24017802e 0x3ec0898257002e 0x4d415e81830ca6 0x2d4544806f00aa) (w 0xdc01c80f70166 0x6401480df003e 0x1c03e4017819a 0x1e4019812d0162)) (q (w 0x2ec06b80a70062 0x24010831d0146 0x296a00bc037002e 0x33c036401b81be) (w 0x7c02a806c803f 0x5c0ea834d0032 0x1d8c09481cc802f 0xa607986a0803f)))) (q (q (q (w 0x59c0c9834d0ff5 0x64001805301a6 0x4c2018c037002e 0x2d405981ff0b1a) (w 0x6400180b901ae 0xc407b8021002e 0x2d405985a68007 0x6240b1882c802f)) (q (w 0x3440f3800c8033 0x20c01b81730312 0x5cc002801900fa 0xdc0698053013e) (w 0x2ba002c00302f2 0xda405a80b30306 0xdc002800301b6 0x8605a818a8033))) (q (q (w 0x52018c0050166 0x45401cc54b00c6 0x1407b80030062 0x20432940318032) (w 0x25401c40538066 0xc018800501ee 0x14c18940318032 0x1e40198103026a)) (q (w 0x158c0764033826e 0x35c0748789027a 0xc401b80050066 0x3fc07c40058032) (w 0xc0bc8031000a 0xc29f80030a9a 0x161a680488007 0x5200cc04b0005))))))) (q (q (q (q (q (q (w 0x257c35f40319306 0x97c33d86ed142e 0x1240ca8a190ac6 0x150400a4033869a) (w 0x29d435f40378196 0x158c024867b0dda 0xe6001834d0096 0x14e35180ad00b5)) (q (w 0xc12480e312d1 0x88c2f64055863a 0x8c400140638c8a 0x18411185e480db) (w 0x1bc01b813280df 0x5d4001806d14c2 0x1dc1a6803900aa 0x50c08040378006))) (q (q (w 0x15634d8b27027a 0x5d40368a610442 0xde01b8039069a 0x2864500806100c5) (w 0x2862037c19500c7 0xa03cc1951402 0xd340ba856300de 0x1bc238803680df)) (q (w 0x1912037c039006e 0xfaa03dc5630442 0x4402d8789055e 0x1bc03d807d8ac6) (w 0xd3401c803702ea 0xe6071831c806f 0xe42a98a010fa9 0x96411885e500c2)))) (q (q (q (w 0x6600c8003044a 0xe6001815d022d 0xe40fa80c30fad 0x92434d800312d2) (w 0x70c0c440398032 0x1baa01cc0370072 0x6434d803905e2 0xc03b80030462)) (q (w 0x1ac22186be8033 0x158c001807900be 0x642b1867b0032 0x20408c83128033) (w 0xc11880548073 0xdc00c81370072 0x4dc01b803900fa 0x14c019406f8032))) (q (q (w 0xdc01c82490ac6 0x1bc0388019026e 0x1b1c2f240198006 0xc04e82cd017e) (w 0xa6c3828a7c8067 0xc8418986d304ea 0x1f542a085330066 0x5ec35b886b002a)) (q (w 0x6407b80030dda 0x1dc00182310102 0x135409940338006 0x286433d80cb044a) (w 0xc0198563032a 0x5d41108a608067 0xc118834d0066 0x654031867a806f))))) (q (q (q (q (w 0x5d401980370ac6 0x12c019c34d0006 0x230433d40378006 0x158c0ca8a19029e) (w 0xcc1a68003006e 0x18405485e48067 0x5ec35b836d00be 0xc11880190006)) (q (w 0xce01980030246 0x158c0ca88b51431 0xce00c80f70066 0x19b401bc1590cf1) (w 0x12e2a581ca8073 0x14fc01940538066 0x1c651a800280c7 0x1ac35f8563068d))) (q (q (w 0xa3a03bc0530006 0x1ac0318077044a 0x18e001805312e6 0x202c05a833d0ea9) (w 0xe6403c805f0886 0x18c1248563032a 0xcf40c140778066 0x10c02480851016)) (q (w 0x17c001807709fa 0x12e01980630096 0xcf41de80b5001d 0x10c40589d30886) (w 0xc029805f00c2 0x3e02580630066 0xc33482850cf5 0xbe433a404b801e)))) (q (q (q (w 0x3c33d85630006 0x5429f803680a7 0x14c05e866d0a96 0x3e019800f0096) (w 0x3a019c56305f1 0x153c00740378a9a 0x14e2a1800e8097 0x5441ae88e303f5)) (q (w 0x1b3c196800300d6 0x25a41a686ed0a9e 0xdc00786bf0006 0xc01b896904a6) (w 0x10c010844280bf 0x3c11f805e8043 0x49c060815a80c3 0xda400b83f7004a))) (q (q (w 0x169c36980b90006 0x1bac4bf804d0326 0x14040298037069a 0x12c0c2800300c2) (w 0x3a2007c05f001e 0x4fc0a486a31116 0x14fc00786db028a 0x1d42f640178ac6)) (q (w 0x44305847702fe 0x3c09b8563002e 0x11dc2f640118a7e 0x4412440178c16) (w 0x61a008c003148e 0x158c02d802584e2 0xc1a3800f0012 0x273a008c0110606)))))) (q (q (q (q (q (w 0xa94049403782ee 0x13603e82488097 0x14e00780030f32 0x112202fc225139d) (w 0xfe0c0803f01de 0x17c1fe822514f5 0x3c09b8053007e 0x894117802e80a7)) (q (w 0x14e0298010805f 0xc0c04885030099 0xc008800f00a6 0x13612989fe8023) (w 0x23453d82c50095 0x5a025c1370006 0x3a409c813b04a6 0x25a406b804d0096))) (q (q (w 0x3c00880190006 0x3c06b80a6802f 0x1da2025c0110032 0x35c1fe858b00d6) (w 0x44402380cb026e 0x5c01780f70006 0x3c00880190096 0x242b18024802f)) (q (w 0x93c02d40198492 0x6405c80410e72 0x444b48017001e 0x3d41b140118006) (w 0x1ca4008836901ae 0x1400bc00f11ea 0x3c04780058022 0x14007813702fe)))) (q (q (q (w 0x55c01989fe800b 0x4dc01f800f0006 0x4401d8005001e 0x35c0374005801e) (w 0x14007801711ea 0x5c02a8501047e 0x3c00280110006 0x41c0228494802f)) (q (w 0x4dc19983bd002e 0x5e0088005001e 0xee411281e50929 0x440028017005e) (w 0x754002c00f026e 0x460028268801f 0x5e200bc00501bd 0x1fac3494019800a))) (q (q (w 0x19a2012c5f90cca 0x92017c5fb04fe 0x15b4438403389a6 0x17ec35f81d102c2) (w 0xc4b48b130d66 0xec038802e8077 0xcc00b801514b6 0xce00c800309a6)) (q (w 0x1842012c0250005 0x22433d806703d2 0xee001806b0e2a 0x19a452580890299) (w 0xcc01280030076 0x6c038403b8032 0x9401d802f000a 0xa41858a828037))))) (q (q (q (q (w 0x73452d81a10752 0x2408880a7008e 0x64019801b026e 0xa004c0110006) (w 0x21c350401b84b2 0x962fc86650d36 0x2fc42680230155 0x2413485f90cca)) (q (w 0x9a40954029800a 0x19d2017c0050012 0x261449b866d0716 0x17d433c85d702b2) (w 0x541b4810b005e 0x1400482691486 0x3c00b8a5b0006 0x26014800504d2))) (q (q (w 0x44400180190049 0x134c00f800504d2 0x63c54140258012 0x11c08880030032) (w 0x24269801f0752 0x26012800504d2 0x17d200fc8d70bf5 0x1af2012c9f104de)) (q (w 0xc0098a4b04ee 0x5c52d800f002a 0x7c00c80090172 0x2e400b80150006) (w 0x5c00a80250012 0x4e00480b90006 0xc13d83690079 0x296c00a80190026)))) (q (q (q (w 0x3c21380090172 0x3943e1401f802e 0x42c15c818311fa 0x10c02e83690092) (w 0x4c00f8025800a 0x87c2cc40138012 0x4c09b803f14f6 0x8a4301401f8012)) (q (w 0x140cc812c8053 0x2405c8013008e 0xfc014801f0006 0x140bc8013026e) (w 0x11a404540098012 0x7e00b81408027 0x1c2014ca350d25 0x2842017c0150196))) (q (q (w 0x108417b840b0ad2 0xbc3bd86bd02c2 0x32c00d80030052 0x640078017002a) (w 0x6c44c86b28037 0x5c00a80030196 0x16a40e389fa8037 0xa24143807f0002)) (q (w 0x32433d824900ae 0x19a44f88a35018e 0x199433686790ed6 0x5400d862b0cde) (w 0x640018969002e 0xe400f8001801e 0x3c0008017002a 0x1b4a000c00504d2)))))))) (q (q (q (q (q (w 0xadc334401b80da 0x7e33985d70cea 0xa600180170061 0x394017c30911f9) (w 0x14011802913a6 0x11dc54e40298002 0x175a018c0030012 0x184416c84770702)) (q (w 0x24018867b00ce 0x3943e1801c8063 0xda4021810b005e 0xa400b80150062) (w 0x141348001000a 0x8c06b84428003 0xd4088401d800a 0x64007801d0002))) (q (q (w 0x7600080a70d2e 0x2594007876d11a1 0xc00e814b0032 0x760008111008e) (w 0x23c40358a230371 0x5f41cf82fb02f2 0x594034811b06d2 0xc23280d70026)) (q (w 0x4400e8111026e 0x1400080a70012 0x4603286168003 0x14059809b0015) (w 0x87c003400b8002 0x2c0c540078002 0x26c003821f001a 0x2e0008005021a)))) (q (q (q (w 0x1ada006c2190001 0x7ec03589f103f2 0x14003812d0386 0x405c800312d2) (w 0x1d9c46b8146800f 0x54001800d000e 0x2cc05a80010172 0x89400c80170016)) (q (w 0x20439040078002 0x40b4821f006e 0x1c00580d70012 0xfa003c001044a) (w 0x4004800b82be 0xc0038a9c801b 0x405c8017002a 0x4c028866c8027))) (q (q (w 0x2e40078017002a 0x344e78001001a 0x2adc38d4007800e 0x10444058309004e) (w 0x60c3e1802d00e6 0x1402483690216 0x10c004800102d2 0x13c0104013800e)) (q (w 0x1c02180130006 0x3c0ac8af2803b 0x540018019018a 0x405c8007002e) (w 0x1f0c1cf831b0026 0xc00c80c5003a 0x4c00080b9000e 0x2e00480010016))))) (q (q (q (q (w 0x273c09b803f0001 0x2005c0130016 0x14015400f844a 0x1d9c1e387c28027) (w 0xda405080130216 0x1406f80150006 0x273c00380430172 0x4005800d001e)) (q (w 0x19ec3b580588027 0x406f80b903aa 0x37c0a04017800a 0x5c05c8005000e) (w 0x3c4e78001001a 0x4c00d800b001a 0x72a003c00502f2 0x37c01289730172))) (q (q (w 0x1c0048477000a 0x7a005c0030002 0x11dc06f801501fa 0x2e40048005000e) (w 0x944b9800b0002 0x1c23b80030032 0x1792005c0010012 0x26942ee400f8132)) (q (w 0x37c00a81d50bd6 0x24002800708ee 0x4e00180010172 0xc009813b0021) (w 0x11c00280df002a 0x3c07e81570172 0x2423b800b0032 0xe0008007001a)))) (q (w 0x4004830d000d 0x6 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h15 h79 h88 h95 h97 h109 h111 h117 h123 h125 h126 h128 h136
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2573549 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u88 Z1158 88),(R u98 Z2161 98),Z3933⟩,⟨Z353,Z1401,(R Z2458 u176 176),Z4053⟩,⟨Z650,(R u63 (R u15 Z1573 15) 63),(R u63 Z2824 63),Z650⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1949 98),(R u63 Z3238 63),(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u65 Z126 65),(R u88 Z1226 88),Z2229,Z3957⟩,⟨(R u65 Z443 65),Z1437,(R Z2538 u97 97),Z4077⟩,⟨Z720,(R u98 Z1737 98),(R (R Z2935 u59 59) u185 185),Z720⟩,⟨Z934,Z2013,(R u63 Z3274 63),Z934⟩⟩,⟨⟨(R u65 Z227 65),Z1280,Z2268,Z4014⟩,⟨(R u15 Z519 15),(R Z1494 u95 95),(R u123 Z2634 123),Z4115⟩,⟨(R u15 Z782 15),(R Z1795 u97 97),(R u127 (R u123 Z3050 123) 127),(R u15 Z782 15)⟩,⟨(R u82 Z1011 82),Z2052,Z3756,(R u82 Z1011 82)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z1364 u59 59) u155 155),(R u109 Z2356 109),(R Z4033 u126 126)⟩,⟨Z593,Z1532,(R u117 Z2745 117),Z4148⟩,⟨Z816,(R u117 Z1881 117),(R Z3123 u128 128),Z816⟩,⟨(R u88 (R u82 Z1103 82) 88),Z2094,Z3909,(R u88 (R u82 Z1103 82) 88)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u88 Z1211 88),(R (R Z2193 u59 59) u171 171),Z3938⟩,⟨(R u88 Z389 88),Z1412,Z2474,Z4059⟩,⟨(R u109 Z654 109),(R (R Z1630 u24 24) u160 160),(R Z2880 u184 184),(R u109 Z654 109)⟩,⟨(R u82 Z901 82),Z1977,(R u63 Z3245 63),(R u82 Z901 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u88 Z1231 88),Z2250,Z3982⟩,⟨(R u65 Z450 65),Z1442,(R u98 (R u82 Z2577 82) 98),Z4091⟩,⟨(R u15 Z726 15),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u123 Z2952 123),(R u15 Z726 15)⟩,⟨Z960,Z2021,Z3328,Z960⟩⟩,⟨⟨(R u65 Z237 65),Z1287,(R u109 Z2309 109),Z4018⟩,⟨(R u15 Z530 15),(R (R Z1499 u95 95) u125 125),(R Z2643 u119 119),Z4120⟩,⟨(R u15 Z786 15),(R u98 Z1826 98),(R u127 (R u123 Z3057 123) 127),(R u15 Z786 15)⟩,⟨Z1037,Z2056,Z3854,Z1037⟩⟩,⟨⟨(R u15 Z317 15),(R u123 Z1376 123),(R u109 Z2364 109),Z4038⟩,⟨Z607,(R Z1548 u126 126),(R (R (R u117 Z2750 117) u119 119) u125 125),Z4155⟩,⟨Z820,(R u117 (R u109 Z1892 109) 117),Z3184,Z820⟩,⟨(R u88 (R u82 Z1114 82) 88),(R u109 Z2103 109),Z3915,(R u88 (R u82 Z1114 82) 88)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u88 Z1215 88),(R u123 Z2199 123),Z3944⟩,⟨(R u88 Z398 88),Z1424,(R Z2483 u111 111),(R Z4064 u126 126)⟩,⟨Z671,(R u88 Z1649 88),Z2897,Z671⟩,⟨(R u82 Z907 82),(R Z1984 u167 167),(R u63 Z3266 63),(R u82 Z907 82)⟩⟩,⟨⟨Z176,Z1247,Z2256,Z3988⟩,⟨Z489,Z1457,Z2594,Z4103⟩,⟨(R (R u15 Z748 15) u143 143),Z1778,Z2965,(R (R u15 Z748 15) u143 143)⟩,⟨Z966,Z2041,Z3505,Z966⟩⟩,⟨⟨Z275,(R u82 Z1323 82),(R (R u109 Z2324 109) u111 111),Z4023⟩,⟨Z546,Z1507,Z2679,Z4134⟩,⟨Z791,(R u98 Z1836 98),(R u123 Z3068 123),Z791⟩,⟨Z1057,Z2060,Z3896,Z1057⟩⟩,⟨⟨Z332,(R u123 Z1387 123),(R u63 Z2388 63),Z4043⟩,⟨Z615,(R u63 Z1560 63),(R u117 Z2782 117),Z4163⟩,⟨(R Z824 u79 79),(R u34 Z1922 34),(R Z3199 u190 190),(R Z824 u79 79)⟩,⟨Z1129,(R u34 Z2128 34),Z3921,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u88 Z1222 88),(R u123 Z2212 123),Z3950⟩,⟨(R u65 Z434 65),Z1428,(R Z2487 u128 128),Z4072⟩,⟨Z715,(R u34 (R u1 Z1669 1) 34),(R (R Z2906 u119 119) u128 128),Z715⟩,⟨(R u82 Z914 82),(R (R Z2008 u111 111) u119 119),(R u63 Z3270 63),(R u82 Z914 82)⟩⟩,⟨⟨(R Z193 u66 66),Z1267,Z2262,Z4000⟩,⟨(R Z507 u66 66),(R Z1471 u157 157),(R (R Z2620 u59 59) u179 179),Z4110⟩,⟨(R u15 Z778 15),Z1789,(R Z3016 u126 126),(R u15 Z778 15)⟩,⟨(R u88 (R u82 Z997 82) 88),Z2045,Z3633,(R u88 (R u82 Z997 82) 88)⟩⟩,⟨⟨Z288,(R u82 Z1332 82),Z2329,Z4028⟩,⟨(R Z559 u79 79),Z1516,Z2697,Z4139⟩,⟨Z796,(R u98 Z1840 98),(R (R Z3094 u59 59) u188 188),Z796⟩,⟨(R u117 Z1065 117),Z2064,Z3902,(R u117 Z1065 117)⟩⟩,⟨⟨Z345,Z1397,(R u63 (R u15 Z2401 15) 63),Z4048⟩,⟨(R u15 Z619 15),(R u63 Z1568 63),(R u63 Z2811 63),(R Z4167 u126 126)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1942 98),(R u63 Z3232 63),(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1151 u24 24) u151 151),(R u98 Z2152 98),Z3925,(R (R Z1151 u24 24) u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u88 Z1161 88),Z2166,Z3934⟩,⟨Z380,Z1403,(R Z2459 u176 176),Z4054⟩,⟨(R u109 Z651 109),Z1606,(R u63 Z2826 63),(R u109 Z651 109)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1958,(R u63 Z3239 63),(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z127 65),(R u88 Z1227 88),Z2230,Z3958⟩,⟨(R u65 Z446 65),Z1438,(R u34 (R u18 Z2551 18) 34),(R Z4078 u126 126)⟩,⟨Z721,(R u98 Z1739 98),(R (R Z2938 u59 59) u185 185),Z721⟩,⟨Z935,Z2016,Z3317,Z935⟩⟩,⟨⟨(R u65 Z231 65),Z1283,Z2269,(R Z4015 u126 126)⟩,⟨Z522,(R (R Z1495 u95 95) u125 125),(R u123 Z2635 123),Z4116⟩,⟨(R u15 Z783 15),(R Z1796 u97 97),(R u127 (R u123 Z3051 123) 127),(R u15 Z783 15)⟩,⟨Z1023,Z2053,Z3774,Z1023⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z1366 u59 59) u155 155),(R u109 Z2357 109),Z4034⟩,⟨Z594,Z1534,(R (R (R u117 Z2747 117) u119 119) u125 125),Z4150⟩,⟨Z817,Z1882,(R u63 Z3125 63),Z817⟩,⟨(R u82 Z1107 82),(R u109 Z2096 109),Z3911,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u88 Z1212 88),(R (R Z2195 u59 59) u171 171),(R Z3939 u126 126)⟩,⟨(R u88 Z391 88),Z1413,Z2476,Z4061⟩,⟨(R u109 Z663 109),(R (R Z1631 u24 24) u160 160),(R (R Z2881 u24 24) u184 184),(R u109 Z663 109)⟩,⟨(R u82 Z902 82),(R Z1979 u167 167),(R u63 Z3246 63),(R u82 Z902 82)⟩⟩,⟨⟨Z139,(R u88 Z1234 88),Z2253,Z3983⟩,⟨(R u65 Z452 65),Z1444,(R u98 (R u82 Z2583 82) 98),Z4097⟩,⟨(R (R u15 Z745 15) u143 143),Z1746,(R u123 Z2953 123),(R (R u15 Z745 15) u143 143)⟩,⟨Z961,Z2031,Z3488,Z961⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1316 82),(R u109 Z2311 109),Z4019⟩,⟨(R u15 Z531 15),Z1500,Z2647,Z4121⟩,⟨(R u15 Z787 15),(R u98 Z1827 98),(R u127 (R u123 Z3061 123) 127),(R u15 Z787 15)⟩,⟨(R Z1046 u53 53),Z2057,Z3866,(R Z1046 u53 53)⟩⟩,⟨⟨(R u15 Z320 15),(R u123 Z1377 123),Z2368,Z4039⟩,⟨Z612,(R Z1551 u126 126),(R (R (R u117 Z2752 117) u119 119) u125 125),Z4156⟩,⟨Z821,(R u109 Z1893 109),Z3185,Z821⟩,⟨(R u88 (R u82 Z1115 82) 88),(R u109 Z2109 109),Z3916,(R u88 (R u82 Z1115 82) 88)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u88 Z1216 88),(R u123 Z2204 123),Z3945⟩,⟨(R u88 Z399 88),Z1425,(R (R Z2484 u111 111) u128 128),Z4067⟩,⟨Z701,(R (R Z1655 u95 95) u128 128),(R u88 Z2898 88),Z701⟩,⟨(R u82 Z909 82),Z1985,(R u63 Z3267 63),(R u82 Z909 82)⟩⟩,⟨⟨Z184,Z1248,Z2258,Z3994⟩,⟨Z497,Z1466,(R (R Z2615 u59 59) u179 179),Z4105⟩,⟨(R (R u15 Z749 15) u143 143),Z1779,Z2966,(R (R u15 Z749 15) u143 143)⟩,⟨Z967,Z2042,Z3524,Z967⟩⟩,⟨⟨Z281,(R u82 Z1325 82),(R (R (R u109 Z2325 109) u111 111) u125 125),Z4025⟩,⟨Z547,Z1509,Z2690,Z4135⟩,⟨Z792,(R u98 Z1837 98),Z3071,Z792⟩,⟨(R u117 Z1058 117),Z2061,Z3899,(R u117 Z1058 117)⟩⟩,⟨⟨Z333,(R Z1388 u95 95),(R u63 Z2390 63),Z4044⟩,⟨Z616,(R u63 Z1562 63),(R u117 Z2783 117),(R Z4164 u126 126)⟩,⟨(R Z825 u79 79),(R u98 Z1932 98),(R Z3200 u190 190),(R Z825 u79 79)⟩,⟨Z1142,(R u98 Z2145 98),Z3922,Z1142⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u88 Z1223 88),(R u123 Z2216 123),Z3952⟩,⟨(R u65 Z437 65),Z1432,Z2488,Z4073⟩,⟨Z716,(R u34 (R Z1729 u2 2) 34),Z2912,Z716⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2009 u111 111) u119 119),(R u63 Z3271 63),(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1268,Z2265,Z4006⟩,⟨(R Z510 u66 66),(R Z1473 u157 157),(R u123 Z2622 123),Z4111⟩,⟨(R u15 Z779 15),Z1790,(R Z3017 u126 126),(R u15 Z779 15)⟩,⟨(R u88 (R u82 Z1007 82) 88),Z2046,Z3635,(R u88 (R u82 Z1007 82) 88)⟩⟩,⟨⟨Z293,Z1337,Z2341,Z4030⟩,⟨(R Z560 u79 79),Z1527,(R u117 Z2732 117),(R Z4140 u126 126)⟩,⟨Z797,Z1850,(R (R Z3096 u59 59) u188 188),Z797⟩,⟨(R u117 Z1069 117),Z2067,Z3903,(R u117 Z1069 117)⟩⟩,⟨⟨(R Z347 u79 79),Z1398,(R u63 (R u15 Z2402 15) 63),(R Z4049 u126 126)⟩,⟨(R u15 Z621 15),(R u63 (R u15 Z1569 15) 63),(R u63 Z2814 63),(R u15 Z621 15)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1943 98),(R u63 Z3234 63),(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1153 u24 24) u151 151),(R u98 Z2154 98),Z3928,(R (R Z1153 u24 24) u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1181 u95 95) u119 119),Z2170,Z3936⟩,⟨(R u88 Z382 88),Z1404,(R Z2460 u176 176),Z4056⟩,⟨Z652,(R (R Z1628 u24 24) u160 160),Z2859,Z652⟩,⟨(R u18 Z890 18),Z1964,(R u63 Z3240 63),(R u18 Z890 18)⟩⟩,⟨⟨(R u65 Z128 65),(R u88 Z1228 88),Z2233,Z3959⟩,⟨(R u65 Z447 65),Z1439,(R u34 (R u18 Z2557 18) 34),Z4079⟩,⟨Z722,(R u98 Z1740 98),(R u123 Z2941 123),Z722⟩,⟨Z940,Z2019,Z3325,Z940⟩⟩,⟨⟨(R u65 Z232 65),Z1285,Z2273,(R Z4016 u126 126)⟩,⟨(R u15 Z524 15),(R (R Z1496 u95 95) u125 125),Z2636,Z4117⟩,⟨(R u15 Z784 15),Z1799,(R u127 (R u123 Z3055 123) 127),(R u15 Z784 15)⟩,⟨Z1025,Z2054,Z3794,Z1025⟩⟩,⟨⟨Z310,(R (R Z1367 u59 59) u155 155),(R u109 Z2359 109),Z4035⟩,⟨Z595,Z1538,(R (R (R u117 Z2748 117) u119 119) u125 125),(R Z4152 u126 126)⟩,⟨Z818,(R u117 (R u109 Z1886 109) 117),(R u63 Z3128 63),Z818⟩,⟨(R u82 Z1109 82),(R u109 Z2097 109),Z3912,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u88 Z1213 88),(R (R Z2196 u59 59) u171 171),Z3942⟩,⟨Z392,Z1421,Z2479,Z4062⟩,⟨(R u109 Z664 109),(R u88 Z1643 88),(R (R Z2883 u24 24) u184 184),(R u109 Z664 109)⟩,⟨(R u82 Z903 82),(R Z1982 u167 167),(R (R u63 (R Z3247 u59 59) 63) u191 191),(R u82 Z903 82)⟩⟩,⟨⟨Z172,Z1235,Z2254,Z3984⟩,⟨Z455,Z1446,(R u98 (R u82 Z2586 82) 98),Z4099⟩,⟨(R (R u15 Z746 15) u143 143),Z1763,Z2958,(R (R u15 Z746 15) u143 143)⟩,⟨Z962,Z2039,Z3495,Z962⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1319 82),(R u109 Z2320 109),Z4020⟩,⟨Z541,Z1503,Z2652,Z4122⟩,⟨Z788,(R u98 Z1828 98),(R u127 (R u123 Z3062 123) 127),Z788⟩,⟨Z1051,Z2058,Z3868,Z1051⟩⟩,⟨⟨Z329,Z1381,Z2370,Z4041⟩,⟨Z613,(R Z1552 u126 126),Z2753,(R Z4157 u126 126)⟩,⟨Z822,(R u117 Z1894 117),Z3187,Z822⟩,⟨(R u82 Z1119 82),(R Z2114 u97 97),(R Z3917 u126 126),(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u88 Z1217 88),(R u123 Z2210 123),Z3946⟩,⟨Z401,Z1426,(R (R Z2485 u111 111) u128 128),Z4068⟩,⟨Z702,(R u34 (R u1 Z1663 1) 34),(R u88 Z2901 88),Z702⟩,⟨(R u82 Z910 82),(R (R Z2005 u111 111) u119 119),(R u63 Z3268 63),(R u82 Z910 82)⟩⟩,⟨⟨Z185,Z1260,Z2259,Z3995⟩,⟨Z498,(R Z1469 u157 157),(R (R Z2616 u59 59) u179 179),Z4107⟩,⟨(R (R u15 Z750 15) u143 143),Z1780,Z3007,(R (R u15 Z750 15) u143 143)⟩,⟨(R u18 Z972 18),Z2043,Z3560,(R u18 Z972 18)⟩⟩,⟨⟨Z282,(R u82 Z1328 82),(R (R (R u109 Z2326 109) u111 111) u125 125),Z4026⟩,⟨Z548,Z1510,Z2695,Z4137⟩,⟨Z793,(R u98 Z1838 98),(R (R Z3092 u59 59) u188 188),Z793⟩,⟨Z1063,Z2062,Z3900,Z1063⟩⟩,⟨⟨Z336,Z1394,(R u63 (R u15 Z2392 15) 63),Z4046⟩,⟨Z617,(R u63 (R u15 Z1563 15) 63),(R u117 Z2789 117),Z4165⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1936 98),(R Z3201 u190 190),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1148,(R u98 Z2148 98),Z3923,Z1148⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u88 Z1224 88),(R Z2218 u111 111),Z3954⟩,⟨(R u65 Z440 65),Z1433,(R Z2511 u53 53),Z4075⟩,⟨Z718,(R u98 Z1735 98),(R (R Z2933 u59 59) u185 185),Z718⟩,⟨Z917,(R (R Z2010 u111 111) u119 119),(R u63 Z3272 63),Z917⟩⟩,⟨⟨(R u1 Z211 1),Z1273,Z2266,Z4010⟩,⟨Z512,Z1479,Z2623,Z4112⟩,⟨(R u15 Z780 15),Z1791,(R u127 (R u123 Z3045 123) 127),(R u15 Z780 15)⟩,⟨(R u88 (R u82 Z1008 82) 88),Z2047,Z3641,(R u88 (R u82 Z1008 82) 88)⟩⟩,⟨⟨(R Z296 u66 66),Z1341,Z2343,Z4031⟩,⟨(R Z564 u79 79),Z1528,(R u117 Z2733 117),Z4142⟩,⟨Z814,Z1852,(R u123 Z3105 123),Z814⟩,⟨Z1070,(R Z2089 u45 45),Z3906,Z1070⟩⟩,⟨⟨(R Z348 u79 79),Z1399,Z2435,Z4050⟩,⟨(R u15 Z630 15),(R u63 Z1571 63),(R u63 Z2815 63),(R u15 Z630 15)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1944 98),(R u63 Z3235 63),(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1154 u24 24) u151 151),(R u98 Z2157 98),Z3929,(R (R Z1154 u24 24) u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u88 Z1210 88),(R (R Z2191 u59 59) u171 171),Z3937⟩,⟨(R u88 Z387 88),Z1407,Z2472,Z4058⟩,⟨(R u109 Z653 109),(R Z1629 u160 160),Z2862,(R u109 Z653 109)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1968,(R u63 Z3244 63),(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u65 Z129 65),(R u88 Z1229 88),Z2242,(R Z3960 u126 126)⟩,⟨(R u65 Z449 65),Z1440,(R u34 (R u18 Z2560 18) 34),Z4081⟩,⟨Z723,(R u98 Z1742 98),(R u123 Z2942 123),Z723⟩,⟨Z948,Z2020,Z3327,Z948⟩⟩,⟨⟨(R u65 Z233 65),Z1286,(R u109 Z2307 109),Z4017⟩,⟨(R u15 Z525 15),(R (R Z1497 u95 95) u125 125),(R u123 Z2640 123),Z4118⟩,⟨(R u15 Z785 15),(R u34 Z1813 34),(R u127 (R u123 Z3056 123) 127),(R u15 Z785 15)⟩,⟨Z1026,Z2055,Z3813,Z1026⟩⟩,⟨⟨(R u15 Z314 15),(R u123 Z1371 123),(R u109 Z2362 109),Z4036⟩,⟨Z599,Z1540,(R (R u117 Z2749 117) u119 119),Z4154⟩,⟨Z819,(R u117 Z1888 117),(R u63 Z3137 63),Z819⟩,⟨(R u88 (R u82 Z1113 82) 88),(R u109 Z2102 109),Z3914,(R u88 (R u82 Z1113 82) 88)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u88 Z1214 88),Z2198,Z3943⟩,⟨(R u88 Z395 88),Z1423,(R (R Z2482 u111 111) u128 128),Z4063⟩,⟨(R Z665 u79 79),(R u88 Z1646 88),(R (R Z2884 u24 24) u184 184),(R Z665 u79 79)⟩,⟨(R u82 Z906 82),(R Z1983 u167 167),(R u63 Z3265 63),(R u82 Z906 82)⟩⟩,⟨⟨Z175,Z1236,Z2255,Z3986⟩,⟨Z486,Z1447,(R u98 (R u82 Z2587 82) 98),(R Z4101 u126 126)⟩,⟨(R (R u15 Z747 15) u143 143),Z1777,(R Z2963 u125 125),(R (R u15 Z747 15) u143 143)⟩,⟨Z964,Z2040,Z3496,Z964⟩⟩,⟨⟨Z244,(R u82 Z1322 82),(R (R (R u109 Z2323 109) u111 111) u125 125),Z4022⟩,⟨Z542,Z1504,Z2670,(R Z4123 u126 126)⟩,⟨Z789,(R u98 Z1829 98),(R u127 (R u123 Z3063 123) 127),Z789⟩,⟨(R u117 Z1053 117),Z2059,Z3895,(R u117 Z1053 117)⟩⟩,⟨⟨Z330,(R u123 Z1382 123),(R Z2381 u126 126),Z4042⟩,⟨Z614,(R u63 Z1557 63),(R Z2778 u53 53),Z4162⟩,⟨Z823,(R u117 (R u109 Z1898 109) 117),(R Z3198 u190 190),Z823⟩,⟨(R u82 Z1120 82),Z2117,Z3918,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u88 Z1218 88),Z2211,Z3949⟩,⟨(R u1 Z421 1),Z1427,(R (R Z2486 u111 111) u128 128),Z4070⟩,⟨Z713,(R u34 (R u1 Z1668 1) 34),(R u88 Z2904 88),Z713⟩,⟨(R u82 Z912 82),(R Z2006 u111 111),(R u63 Z3269 63),(R u82 Z912 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1262,Z2261,Z3996⟩,⟨(R Z506 u66 66),(R Z1470 u157 157),(R (R Z2619 u59 59) u179 179),Z4108⟩,⟨Z777,Z1781,(R Z3012 u126 126),Z777⟩,⟨(R u18 Z985 18),Z2044,Z3613,(R u18 Z985 18)⟩⟩,⟨⟨Z287,(R u82 Z1331 82),(R (R (R u109 Z2328 109) u111 111) u125 125),Z4027⟩,⟨Z558,Z1514,Z2696,Z4138⟩,⟨Z795,(R u98 Z1839 98),(R (R Z3093 u59 59) u188 188),Z795⟩,⟨(R u117 Z1064 117),Z2063,Z3901,(R u117 Z1064 117)⟩⟩,⟨⟨Z342,Z1395,(R u63 Z2399 63),Z4047⟩,⟨Z618,(R u63 Z1566 63),(R Z2805 u126 126),(R Z4166 u126 126)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1937 98),(R Z3202 u190 190),(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1150 u24 24) u151 151),(R u98 Z2151 98),Z3924,(R (R Z1150 u24 24) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u88 Z1225 88),Z2223,Z3955⟩,⟨(R u65 Z441 65),Z1436,(R u117 Z2525 117),Z4076⟩,⟨Z719,(R u98 Z1736 98),(R (R Z2934 u59 59) u185 185),Z719⟩,⟨Z922,Z2011,(R u63 Z3273 63),Z922⟩⟩,⟨⟨(R u65 Z225 65),Z1274,Z2267,Z4012⟩,⟨(R u15 Z518 15),Z1481,(R u123 Z2628 123),(R Z4113 u126 126)⟩,⟨(R u15 Z781 15),(R Z1793 u97 97),(R u127 (R u123 Z3049 123) 127),(R u15 Z781 15)⟩,⟨(R u88 (R u82 Z1009 82) 88),Z2051,Z3706,(R u88 (R u82 Z1009 82) 88)⟩⟩,⟨⟨Z300,(R (R Z1363 u59 59) u155 155),Z2345,Z4032⟩,⟨Z565,Z1529,(R u117 Z2736 117),Z4146⟩,⟨Z815,(R u109 Z1880 109),(R u123 Z3107 123),Z815⟩,⟨(R u18 Z1083 18),(R u109 Z2091 109),Z3907,(R u18 Z1083 18)⟩⟩,⟨⟨(R Z352 u79 79),Z1400,(R Z2456 u176 176),Z4051⟩,⟨(R u15 Z632 15),(R u63 (R u15 Z1572 15) 63),(R u63 Z2823 63),(R u15 Z632 15)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1948 98),(R u63 Z3236 63),(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1155 u151 151),(R u98 Z2160 98),Z3931,(R Z1155 u151 151)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
