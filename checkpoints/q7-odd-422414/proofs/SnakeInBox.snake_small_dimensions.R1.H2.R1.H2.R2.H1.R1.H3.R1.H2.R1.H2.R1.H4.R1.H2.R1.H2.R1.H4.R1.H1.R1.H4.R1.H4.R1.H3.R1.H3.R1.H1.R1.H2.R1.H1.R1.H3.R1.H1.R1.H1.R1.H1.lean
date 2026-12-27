import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2573951 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 132504104607919) (lf 53332287348761) (lf 3260741)) (node (lf 2951695242168969052168) (lf 103916399648939) (lf 1859683) (lf 14362001443)) (node (lf 10537361547) (lf 127008023044231) (lf 16175194287) (lf 16643981379)) (node (lf 7046766631) (lf 132505178595533) (lf 4722911483302723125304) (lf 7046766631))) (node (node (lf 13355901063) (lf 63225610002451) (lf 123709622493337) (lf 9664118800)) (node (lf 10403111059) (lf 68723839311901) (lf 131407143526599) (lf 117659421818926)) (node (lf 846763051944411276) (lf 8560262142083443769480) (lf 1990771) (lf 136353804124246)) (node (lf 58827831894059) (lf 8855378520966094717072) (lf 8255332459) (lf 58827831894059))) (node (node (lf 13624254603) (lf 31339772796967) (lf 120960373571738) (lf 102264782405656)) (node (lf 47832447000599) (lf 1581121) (lf 136904835915977) (lf 15435874358)) (node (lf 53328528777233) (lf 14832771277) (lf 1108019114164240562) (lf 136354877866086)) (node (lf 12684992653) (lf 14564368595) (lf 1007727) (lf 12684992653))) (node (node (lf 9731956875) (lf 136902151184565) (lf 123709890863261) (lf 113260167282716)) (node (lf 119309428007049) (lf 11953940565911115726914) (lf 68726792478765) (lf 136351925076026)) (node (lf 1417379) (lf 131405532717255) (lf 7986896951) (lf 1417379)) (node (lf 1071953480082866318) (lf 135804250415315) (lf 8658034801) (lf 1071953480082866318)))) (node (node (node (lf 1204363) (lf 132503030833297) (lf 53332287234073) (lf 3162451)) (node (lf 114908697059465) (lf 846779546229620890) (lf 16242204834) (lf 1335402)) (node (lf 12550627467) (lf 1646665) (lf 1080995317645164718) (lf 126457662455886)) (node (lf 11342766217) (lf 114912858284177) (lf 136905641238745) (lf 11342766217))) (node (node (lf 40133852274697) (lf 837768498751226002) (lf 136904298930329) (lf 117657408552976)) (node (lf 14161240211) (lf 103916399665309) (lf 9076870068535266394278) (lf 11677810734)) (node (lf 990895282651824268) (lf 12175328511995280900106) (lf 4501537042520552914994) (lf 131956428636256)) (node (lf 102816082649227) (lf 12470386349580669698066) (lf 70926889492541) (lf 102816082649227))) (node (node (lf 11476885643) (lf 4353710855362368127014) (lf 1810525) (lf 123155503644696)) (node (lf 14429659287) (lf 4722659250934043246624) (lf 1117024664621465768) (lf 16643981366)) (node (lf 53330676293657) (lf 14832738445) (lf 136905641320661) (lf 16643981418)) (node (lf 61026049810471) (lf 14832836821) (lf 974943) (lf 61026049810471))) (node (node (lf 13892722831) (lf 136902151184537) (lf 6376054863) (lf 10469851164)) (node (lf 972878684850667656) (lf 14228750536) (lf 7584211051) (lf 123158187999296)) (node (lf 1482925) (lf 936862535504150670) (lf 16712130803) (lf 1482925)) (node (lf 35737416622097) (lf 135804116164807) (lf 8657969217) (lf 35737416622097)))) (node (node (node (lf 9597689991) (lf 132504104607889) (lf 119311441764505) (lf 3342691)) (node (lf 936845489248256140) (lf 102816283967642) (lf 56631493189671) (lf 16643981347)) (node (lf 12550627467) (lf 15638012103) (lf 132507191877809) (lf 136353267253326)) (node (lf 15637815465) (lf 132506252353741) (lf 1121531563521933496) (lf 15637815465))) (node (node (lf 110512261177481) (lf 12416622771) (lf 9150593986187843240088) (lf 131951059927056)) (node (lf 46731190542357) (lf 851282596235411612) (lf 9076870067985174806694) (lf 11677958190)) (node (lf 1261718) (lf 113263389532298) (lf 134706483716275) (lf 868453)) (node (lf 1417261) (lf 16309199059) (lf 4722929499901061201980) (lf 1417261))) (node (node (lf 24740957921293) (lf 1515577) (lf 68725987057693) (lf 133051108442136)) (node (lf 963853893275631750) (lf 12953551032) (lf 58830516477995) (lf 113262180548666)) (node (lf 417827) (lf 4058707078566841499662) (lf 136355885252788) (lf 16107143280)) (node (lf 4058562945234340462606) (lf 14832803989) (lf 778303) (lf 4058562945234340462606))) (node (node (lf 113811198697611) (lf 1116998273120764056) (lf 4722803383716721328160) (lf 10469998620)) (node (lf 32437539397643) (lf 118211393167559) (lf 7449960551) (lf 133053792796736)) (node (lf 30239724199943) (lf 1712209) (lf 16577880279) (lf 30239724199943)) (node (lf 62126769446929) (lf 972895731106496662) (lf 3293443) (lf 62126769446929)))) (node (node (node (lf 10134610055) (lf 32439284441139) (lf 136903762043081) (lf 83572547584016)) (node (lf 5570453523) (lf 68723839311931) (lf 4353927053985891008550) (lf 102266258800686)) (node (lf 121506572230805) (lf 14027399305) (lf 1085498367919587504) (lf 126458199326806)) (node (lf 1400875) (lf 123709085524113) (lf 1121530463204868280) (lf 1400875))) (node (node (lf 5033287691) (lf 12416622741) (lf 14832787611) (lf 85772107743256)) (node (lf 117108525703317) (lf 4362592303) (lf 108807751488355205353373736) (lf 13825065014)) (node (lf 18143888220177) (lf 7315628109) (lf 1108019665061036242) (lf 1015909)) (node (lf 15906218155) (lf 133605092909203) (lf 1056879) (lf 15906218155))) (node (node (lf 918828892453707914) (lf 66524816023607) (lf 15101304989) (lf 95667980976156)) (node (lf 101715094462613) (lf 581699) (lf 4501501008774590709802) (lf 126456320278586)) (node (lf 1466531) (lf 131405666967755) (lf 8121147479) (lf 1466531)) (node (lf 131403519221903) (lf 4353854988144777773078) (lf 8658067577) (lf 131403519221903))) (node (node (lf 13892968591) (lf 4501284810151336230954) (lf 15101296856) (lf 12482723875)) (node (lf 1286299) (lf 118210990497927) (lf 7449927727) (lf 15435874371)) (node (lf 127005338427527) (lf 62127843434513) (lf 66528306077785) (lf 127005338427527)) (node (lf 106114751783081) (lf 1777753) (lf 3309861) (lf 106114751783081))))) (node (node (node (node (lf 1138823) (lf 132503030849681) (lf 66526426882073) (lf 3293509)) (node (lf 97316511015053) (lf 103916399648923) (lf 63229100089443) (lf 14362632278)) (node (lf 12550643867) (lf 963883583378350214) (lf 16040911055) (lf 1015875)) (node (lf 7046897705) (lf 114912858316945) (lf 136905775456473) (lf 7046897705))) (node (node (lf 13356032135) (lf 102816485367955) (lf 136903762026649) (lf 102264245534736)) (node (lf 12013723795) (lf 106115557187765) (lf 131407143297191) (lf 123156980039726)) (node (lf 990878240020267148) (lf 1663051) (lf 64329148555347) (lf 14362312790)) (node (lf 58827026554891) (lf 1728595) (lf 8255332411) (lf 58827026554891))) (node (node (lf 10403045515) (lf 65424767508519) (lf 14765670554) (lf 105563317338136)) (node (lf 10268893331) (lf 4722659250934311747632) (lf 136904835915945) (lf 868406)) (node (lf 53330676293661) (lf 15906513101) (lf 2007157) (lf 15436054630)) (node (lf 15906349229) (lf 14832804051) (lf 1007711) (lf 15906349229))) (node (node (lf 9731956871) (lf 136901614280857) (lf 1008927826794610844) (lf 117658213859356)) (node (lf 828746454143238280) (lf 1679561) (lf 132507057627309) (lf 12483264570)) (node (lf 1482915) (lf 113813078204559) (lf 7986798679) (lf 1482915)) (node (lf 1071953480082833550) (lf 119311441748119) (lf 8658034785) (lf 1071953480082833550)))) (node (node (node (lf 1335435) (lf 106114751733905) (lf 66526963769369) (lf 3277139)) (node (lf 792713258540826760) (lf 103366643826858) (lf 827491) (lf 16107462768)) (node (lf 1269899) (lf 7047094345) (lf 1974385) (lf 13825294414)) (node (lf 15637749927) (lf 132506252353743) (lf 136905641107641) (lf 15637749927))) (node (node (lf 84122371432583) (lf 1089973376486105250) (lf 136903761928345) (lf 123154966773776)) (node (lf 14161436819) (lf 103916399599773) (lf 8781695141208057757862) (lf 131953073193006)) (node (lf 10403111055) (lf 13893214411) (lf 4501537041969656250418) (lf 133055940280416)) (node (lf 837765199746654370) (lf 14430150867) (lf 68727329366109) (lf 837765199746654370))) (node (node (lf 13624369291) (lf 4353710855362368126998) (lf 68725987057749) (lf 126454038577176)) (node (lf 118207768879239) (lf 106115557171377) (lf 1080992019110232232) (lf 1015862)) (node (lf 53330676293649) (lf 1695823) (lf 136905641320629) (lf 1015914)) (node (lf 4058562945784431853606) (lf 16443449557) (lf 974911) (lf 4058562945784431853606))) (node (node (lf 113811198713999) (lf 136901614182553) (lf 1843297) (lf 131951865233436)) (node (lf 972878684850651272) (lf 1630279) (lf 7584211047) (lf 126456722931776)) (node (lf 98967590600866) (lf 1071971074416656526) (lf 16712130791) (lf 98967590600866)) (node (lf 62126769446959) (lf 118211661586583) (lf 8657838145) (lf 62126769446959)))) (node (node (node (lf 10134560903) (lf 7084346957107568115856) (lf 123709622509769) (lf 3309929)) (node (lf 936845489248256136) (lf 1548349) (lf 4353927054535982596166) (lf 16644333688)) (node (lf 3394471143134332141588) (lf 13490512009) (lf 132507057856689) (lf 13825441870)) (node (lf 12416524425) (lf 123709085556881) (lf 1121531563521802424) (lf 12416524425))) (node (node (lf 110512261243017) (lf 12685058227) (lf 9150562459341049888920) (lf 133050571571216)) (node (lf 86321931657363) (lf 864795044384964764) (lf 1908841) (lf 12482723894)) (node (lf 1261710) (lf 1679437) (lf 134706483585203) (lf 16107044965)) (node (lf 11879686315) (lf 14295916691) (lf 4722929499900524331068) (lf 11879686315))) (node (node (lf 86321394720907) (lf 35737953558581) (lf 68725718491165) (lf 136349643374616)) (node (lf 1253401) (lf 12953551024) (lf 4501501009324950700106) (lf 117660227125306)) (node (lf 811043) (lf 4058707078566841466894) (lf 2023543) (lf 136355683172466)) (node (lf 97318524510375) (lf 1761367) (lf 4722915986902753198142) (lf 97318524510375))) (node (node (lf 11745222791) (lf 1116994424494424216) (lf 4722803383716452892704) (lf 11678277678)) (node (lf 10537361555) (lf 127007486189767) (lf 7449960527) (lf 136352327729216)) (node (lf 56628540203047) (lf 53331750412361) (lf 16577781975) (lf 56628540203047)) (node (lf 106114751783085) (lf 1108004270019068054) (lf 3326211) (lf 106114751783085)))) (node (node (node (lf 11208351879) (lf 63225610018867) (lf 119311441666201) (lf 85771570872336)) (node (lf 10134659219) (lf 68723570860085) (lf 128108608643271) (lf 105564793733166)) (node (lf 103914386186381) (lf 15638143177) (lf 1085498367919390896) (lf 14362165334)) (node (lf 32438747504683) (lf 132505178546321) (lf 8389615731) (lf 32438747504683))) (node (node (lf 5033385995) (lf 16443187381) (lf 14832722075) (lf 10939990040)) (node (lf 954862087250813074) (lf 4228341815) (lf 136905372803303) (lf 14362001462)) (node (lf 35736342732825) (lf 14027432139) (lf 1108019665061036210) (lf 15435907174)) (node (lf 12685025453) (lf 16309182611) (lf 1056863) (lf 12685025453))) (node (node (lf 1171471) (lf 66524279136281) (lf 14832803997) (lf 10469425180)) (node (lf 119307280507029) (lf 614467) (lf 1941613) (lf 12483117114)) (node (lf 1859747) (lf 114912858300559) (lf 8121147447) (lf 1859747)) (node (lf 96218744414351) (lf 4353854988144777674774) (lf 8658067569) (lf 96218744414351))) (node (node (lf 7600842263877932630150) (lf 4501284810151336230938) (lf 15101296848) (lf 12483584058)) (node (lf 102814874558611) (lf 127008023109831) (lf 7449731119) (lf 868419)) (node (lf 783718705347707014) (lf 53331750395921) (lf 4722911483303528562776) (lf 783718705347707014)) (node (lf 97318524493969) (lf 53332287348821) (lf 3326245) (lf 97318524493969))))) (node (node (node (node (lf 1204359) (lf 106114751766673) (lf 53332287332377) (lf 3342661)) (node (lf 114908697059469) (lf 103916399583387) (lf 106994141352965631956762658) (lf 15033720928)) (node (lf 12550627475) (lf 1035941177416278150) (lf 16040911023) (lf 117661569302606)) (node (lf 11879653543) (lf 123709085573321) (lf 136905775456441) (lf 11879653543))) (node (node (lf 13745036271623) (lf 133603213615283) (lf 136904298930377) (lf 105562780467216)) (node (lf 14161207443) (lf 106115557187757) (lf 135805189808295) (lf 11677769774)) (node (lf 990895282651873428) (lf 58829174317131) (lf 4501537042520553046098) (lf 126458870415456)) (node (lf 102816082665643) (lf 63227757764691) (lf 8255266875) (lf 102816082665643))) (node (node (lf 11476787339) (lf 30239992635415) (lf 14765605018) (lf 113259898847256)) (node (lf 118207768879251) (lf 4722659250934311747616) (lf 136905372803273) (lf 16107044918)) (node (lf 35736342700049) (lf 14027432077) (lf 68727597867123) (lf 16107044970)) (node (lf 15906218125) (lf 16443416787) (lf 1007679) (lf 15906218125))) (node (node (lf 96216999387271) (lf 106115288604825) (lf 6510338135) (lf 123155772080156)) (node (lf 972861642219094152) (lf 1745097) (lf 15906472108) (lf 113262583201856)) (node (lf 1417385) (lf 131405532717199) (lf 7986798647) (lf 1417385)) (node (lf 1071952929991475342) (lf 135804250415303) (lf 8658034753) (lf 1071952929991475342)))) (node (node (node (lf 1335443) (lf 132504104607913) (lf 123709622509781) (lf 3318163)) (node (lf 936828446616682632) (lf 103366643826842) (lf 860261) (lf 16241279011)) (node (lf 1532059) (lf 14027399367) (lf 132507192074449) (lf 131955220676686)) (node (lf 12416589993) (lf 123709085573265) (lf 136904835801273) (lf 12416589993))) (node (node (lf 92919001325703) (lf 1089970077883973778) (lf 9150593986187843240136) (lf 126453501706256)) (node (lf 15944596496403) (lf 106115557138589) (lf 9076843046387410583718) (lf 133052584837166)) (node (lf 10335993998) (lf 13758980235) (lf 135806129692883) (lf 136354475212896)) (node (lf 783720904639398026) (lf 133605092925651) (lf 4722929499901061333084) (lf 783720904639398026))) (node (node (lf 13624500363) (lf 4353710855362368028694) (lf 68725987057741) (lf 10201415704)) (node (lf 14429642899) (lf 106115490054320) (lf 1117020816129196200) (lf 105565599039546)) (node (lf 319523) (lf 44535523139655) (lf 136355885498548) (lf 133057014022256)) (node (lf 4058562945784431853582) (lf 14564368533) (lf 909407) (lf 4058562945784431853582))) (node (node (lf 11745222795) (lf 864792845361676440) (lf 4722803383716721393744) (lf 133051376877596)) (node (lf 1269787) (lf 47834058006599) (lf 7584211023) (lf 12885770304)) (node (lf 1368103) (lf 1071971074416623758) (lf 16712130775) (lf 1368103)) (node (lf 62125695688721) (lf 135804116164759) (lf 3162371) (lf 62125695688721)))) (node (node (node (lf 11208302727) (lf 8855234388183685070992) (lf 136904298930391) (lf 3285391)) (node (lf 936845489248239752) (lf 35738222026805) (lf 4353927054535982596134) (lf 1335420)) (node (lf 3394471143134332141580) (lf 14564335817) (lf 132506789224625) (lf 123159664394326)) (node (lf 15637881001) (lf 132505178579089) (lf 9187586568371679461560) (lf 15637881001))) (node (node (lf 900812294115631238) (lf 16443154611) (lf 9150593986187843141784) (lf 136349106503696)) (node (lf 99516339626131) (lf 4362592315) (lf 66528037642343) (lf 12885426230)) (node (lf 1228942) (lf 6241755211) (lf 135805995212979) (lf 16241279077)) (node (lf 12684992683) (lf 16309215443) (lf 1056891) (lf 12684992683))) (node (node (lf 95118293082253) (lf 35737953558569) (lf 15101305045) (lf 10201563160)) (node (lf 3246879176145877778452) (lf 12953518256) (lf 4501501009324950700074) (lf 123157785346106)) (node (lf 1368227) (lf 4058707078016750108686) (lf 8121147507) (lf 16241361010)) (node (lf 97318524510351) (lf 52232641470487) (lf 2023663) (lf 97318524510351))) (node (node (lf 13892706439) (lf 1116998273120665752) (lf 123709890961617) (lf 442403)) (node (lf 10537361547) (lf 113812943986823) (lf 7449960495) (lf 12885917760)) (node (lf 96218610196615) (lf 62128917192783) (lf 1117028513516142806) (lf 96218610196615)) (node (lf 97318524526737) (lf 1108004270018969750) (lf 3350935) (lf 97318524526737)))) (node (node (node (lf 13355835527) (lf 32439284424723) (lf 136903762043033) (lf 10939924496)) (node (lf 10403094675) (lf 68723570860077) (lf 135805324288199) (lf 11677491246)) (node (lf 121508719730837) (lf 14564270217) (lf 1085498367650955440) (lf 131955757547606)) (node (lf 58827026571307) (lf 132506252353681) (lf 8389615723) (lf 58827026571307))) (node (node (lf 9597722763) (lf 12685058197) (lf 14161633435) (lf 95667712540696)) (node (lf 954862087519248530) (lf 4228341807) (lf 132506789404873) (lf 15033172022)) (node (lf 53328528777241) (lf 14832738507) (lf 1108019665060905138) (lf 131956831289446)) (node (lf 11879686285) (lf 1089988771796639890) (lf 1056831) (lf 11879686285))) (node (node (lf 43431850270727) (lf 66524816023577) (lf 14832738461) (lf 102265050841116)) (node (lf 119307280507017) (lf 680003) (lf 68727060930667) (lf 131953878499386)) (node (lf 10773348927599370633250) (lf 114912858267791) (lf 7986896999) (lf 10773348927599370633250)) (node (lf 792729753094504590) (lf 4353854987594686316566) (lf 8658067553) (lf 792729753094504590))) (node (node (lf 1187857) (lf 4501284810151336165402) (lf 15101264080) (lf 12886237248)) (node (lf 10537361555) (lf 118211393151111) (lf 16175194343) (lf 16107044931)) (node (lf 1035920284480454790) (lf 62128917192721) (lf 4722911483303528562744) (lf 1035920284480454790)) (node (lf 132503030849705) (lf 53332287348809) (lf 3350935) (lf 132503030849705))))) (node (node (node (node (lf 1335431) (lf 132504104607917) (lf 66526963769417) (lf 3162443)) (node (lf 97316511015049) (lf 102816351084699) (lf 15436898466) (lf 15436374118)) (node (lf 1269907) (lf 1035945575462789254) (lf 16040714415) (lf 123159127523406)) (node (lf 12416524455) (lf 132505178595529) (lf 136905775325369) (lf 12416524455))) (node (node (lf 22541666230281) (lf 133603213598867) (lf 123709622395033) (lf 113259361976336)) (node (lf 12013756563) (lf 106115557187741) (lf 9076870068535266394310) (lf 126455514972206)) (node (lf 990895282651873420) (lf 58829174300683) (lf 4501537042520553046066) (lf 15033253984)) (node (lf 96218878664843) (lf 63227757748243) (lf 70926889492573) (lf 96218878664843))) (node (node (lf 13624270987) (lf 65424633258023) (lf 14094516378) (lf 117657945423896)) (node (lf 10268893319) (lf 4722659250934311682080) (lf 136905372803241) (lf 16241279030)) (node (lf 53328528744465) (lf 15906611405) (lf 68727597867093) (lf 16241279082)) (node (lf 1433647) (lf 14295916693) (lf 974959) (lf 1433647))) (node (node (lf 11745239183) (lf 136902151184553) (lf 6510338127) (lf 126454307012636)) (node (lf 972878684850667668) (lf 1745101) (lf 1957999) (lf 117660629778496)) (node (lf 1482921) (lf 1071971074416656582) (lf 7986667575) (lf 1482921)) (node (lf 1450033) (lf 119311441649815) (lf 8657969249) (lf 1450033)))) (node (node (node (lf 89070240874630) (lf 132503030800529) (lf 136903762043093) (lf 3162467)) (node (lf 7674638247921714299016) (lf 103366643761306) (lf 1892455) (lf 16241680498)) (node (lf 12550627475) (lf 14564270279) (lf 132507192074417) (lf 133054732320846)) (node (lf 11879653513) (lf 132505178595473) (lf 1121531563521933528) (lf 11879653513))) (node (node (lf 92919001391241) (lf 1482805) (lf 8265118743802991411352) (lf 9664544784)) (node (lf 29139004497941) (lf 106115557073053) (lf 9076870068535266164902) (lf 136351119769646)) (node (lf 10335993998) (lf 13893197963) (lf 135806129692851) (lf 15033401440)) (node (lf 837764100167843978) (lf 118211795902611) (lf 4722929499901061333052) (lf 837764100167843978))) (node (node (lf 15944059559947) (lf 4353710854812276670486) (lf 53332555702301) (lf 131951596797976)) (node (lf 14429642887) (lf 106115490054320) (lf 1117024664621220008) (lf 12482797626)) (node (lf 352291) (lf 4058707078566841499718) (lf 134706416484532) (lf 136355548954736)) (node (lf 4058562945784431820814) (lf 16443482325) (lf 909375) (lf 4058562945784431820814))) (node (node (lf 13892706443) (lf 1116998273120764072) (lf 4722803383716721393696) (lf 136349911810076)) (node (lf 32437539397651) (lf 56630687948871) (lf 7584210991) (lf 131954281152576)) (node (lf 30239724216359) (lf 1071970524325265550) (lf 16577880295) (lf 30239724216359)) (node (lf 35737416605713) (lf 1108004270019068102) (lf 3187075) (lf 35737416605713)))) (node (node (node (lf 13355786375) (lf 1466419) (lf 123709622509721) (lf 3187075)) (node (lf 1204243) (lf 35738222026781) (lf 4353927054535982366758) (lf 11677384750)) (node (lf 86322065875085) (lf 15638077641) (lf 1085498367919587536) (lf 14362124374)) (node (lf 15637749897) (lf 132506252353737) (lf 1121531562716496056) (lf 15637749897))) (node (node (lf 900812294652502150) (lf 12685090997) (lf 14832787659) (lf 9664692240)) (node (lf 99516339658901) (lf 4362592311) (lf 108807456308923179341512744) (lf 548918)) (node (lf 10335993998) (lf 6241787981) (lf 133605898215603) (lf 16643981413)) (node (lf 11611234445) (lf 14430134419) (lf 1056887) (lf 11611234445))) (node (node (lf 918828891648401546) (lf 35737953558553) (lf 15101305037) (lf 10940022812)) (node (lf 3246879176145877778440) (lf 106115490054320) (lf 4501501009324950503466) (lf 12483076154)) (node (lf 1400995) (lf 114912858300615) (lf 8121147495) (lf 16644014200)) (node (lf 97318524477583) (lf 52232641372183) (lf 2015470) (lf 97318524477583))) (node (node (lf 113811198697607) (lf 1531963) (lf 123709823844560) (lf 1335350)) (node (lf 12550643867) (lf 127008023060679) (lf 7449927759) (lf 14362001475)) (node (lf 127005338443943) (lf 53331750412305) (lf 2039929) (lf 127005338443943)) (node (lf 132503030849709) (lf 1108003719927611542) (lf 3178789) (lf 132503030849709)))) (node (node (node (lf 11208417415) (lf 63225878470707) (lf 136904298930389) (lf 95667175669776)) (node (lf 12013707411) (lf 68723570860061) (lf 135805324288167) (lf 113261375242286)) (node (lf 121508719730829) (lf 15638012041) (lf 1085497268139327664) (lf 133055269191766)) (node (lf 32438747488267) (lf 8265082710607389065360) (lf 8389615675) (lf 32438747488267))) (node (node (lf 10403029131) (lf 16443220149) (lf 14765670602) (lf 10200989720)) (node (lf 1237015) (lf 4228309039) (lf 132506789404841) (lf 827446)) (node (lf 35736342732817) (lf 15906480331) (lf 1099011914909499570) (lf 133056342933606)) (node (lf 15906250925) (lf 6241853525) (lf 1007735) (lf 15906250925))) (node (node (lf 43433863553039) (lf 106115288703129) (lf 123709890928797) (lf 105563585773596)) (node (lf 101715094446217) (lf 811075) (lf 68726792478797) (lf 133053390143546)) (node (lf 1384611) (lf 131405666967695) (lf 7986896983) (lf 1384611)) (node (lf 1071953480082866342) (lf 119311441748167) (lf 8658067521) (lf 1071953480082866342))) (node (node (lf 2951695242168969052172) (lf 4501284809600976371738) (lf 123709823844560) (lf 13825761358)) (node (lf 102814874558603) (lf 127007486173319) (lf 16175194319) (lf 16241279043)) (node (lf 1035923583015338118) (lf 123709085573325) (lf 4722911483303528431672) (lf 1035923583015338118)) (node (lf 106114751783057) (lf 66526963769431) (lf 3178821) (lf 106114751783057))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a8a3acc3b507dd 0x1a6a3adc62b03da 0x18923aec1ed03e2 0x1d763ae861f03d6) (w 0xdd42768467069d 0x13ac27687088ebf 0x1d8e18a82e88ec3 0x1d9639e84ef0d4d)) (q (w 0x1d9427584f90d55 0x1d9e0f482c88ecb 0xb223b4c1730931 0x106c174476b83e2) (w 0x12d42ab857a8edb 0xae415b86968edf 0x1dce27585d28ee3 0x1dd615b82590491))) (q (q (w 0xdb23bbc18b099d 0x11c00747798032 0xcec3b1477b8032 0xba23bfc36d0efb) (w 0x72a3c0c3830712 0xdc4239478382e6 0x1e1e0f582c88f0b 0x1e2609a80a10265)) (q (w 0x11ca3c5c0c70269 0x1aca3c6c37d028e 0x1cf23c7c2b5056e 0x1a823c8c4e909e2) (w 0x1b223c9c6af0ab2 0x1aea3cac5590ace 0x1e563ca87210ab6 0x1b023bfc77f06dd)))) (q (q (q (w 0x1d023cbc5570ab6 0x1e5e3cb86c90aca 0x11ca3ccc1a10399 0x89c007479b87fe) (w 0xa64161479d82b2 0x1e8611d85508f3f 0x1e8e15e81eb0395 0x1e96186831507e9)) (q (w 0x155c27884b5092d 0x1ea625a85808f4f 0x8a23d5c5570bb2 0xa6416247ad8462) (w 0x1ec61e0877c8f5f 0x1114221847908f6 0x1bd415386e28f67 0x1ede12f816a8f6b))) (q (q (w 0x11f23dcc42708f9 0x15cc2eb47bb8716 0x1efe06481348f7b 0x1aea3e0c0c90261) (w 0x3aa3e1c1310192 0x1e409947c584ca 0x1f26341800e8f8f 0x1f2e20b80c901c9)) (q (w 0xba40b584270f89 0x1a5c03c86b88f8b 0x1f3e036800e8f9b 0x1f123e8c6970cee) (w 0xad416347c58d06 0x1f561cb847c8fa7 0x1f5e07e8101001d 0x1f5a3ecc5df0e5d))))) (q (q (q (q (w 0x1a5400747d78cf6 0x1f7633e800e8fb7 0x3a3efc685001d 0x6ec15847e18cf6) (w 0xba23f1c2d105aa 0xbec1b347e5870a 0x1fa622b87e48fcf 0x1b923dbc2650f6d)) (q (w 0x10443b647eb865e 0xed42b883ee8edb 0x1f7c03787068fdb 0x1c14037800e8fdf) (w 0x1fc63f784650d06 0x1fce23384690e29 0x30c06487f18fe2 0x1a8a3fac1330262))) (q (q (w 0x9323fbc70700f2 0x119437347f984a2 0x1e435047fb8dd2 0x1ff63fb84650e0a) (w 0x1ffe37285070d35 0x1b94400c37f05d1 0x2016085800e9007 0x11a43418807820e)) (q (w 0x202e2bf872c9013 0x203637385670d69 0xb4a407c677001d 0x964390481183e6) (w 0x1b2a409c6e70d76 0xffc36448158ace 0x1cb240bc6bd0d76 0x206635e86e904b2)))) (q (q (q (w 0xba240dc079026d 0x1bc099481d88aa 0x5aa410c109103f 0x1a54358882383e6) (w 0x19dc15287b6904b 0x1e40f048278d66 0xafc0f986989053 0x20ae33d86b30f6e)) (q (w 0x1ac2416c59b0b61 0x5aa412c82503f2 0x17fc170482f8d06 0x20ce34a816a9063) (w 0x20d620b84290f29 0x17d60ae85f50bf5 0x4ca2fdc0a50885 0x42434d883780da))) (q (q (w 0x1b3435a87dd057e 0x20ee06181309073 0x1b3441c883d820a 0x20fe088828e9073) (w 0xa2a411c1f91045 0x43409b48418366 0x1b5423286d29087 0x211e03787dc908b)) (q (w 0x1a7a424c6e5076e 0x4da425c06f00da 0x211c372484d80da 0x213e15f869a908f) (w 0x214637286b500f2 0x214415c82b70f99 0x1ad42ad86f290a3 0x215628385d690a7)))))) (q (q (q (q (q (w 0x175a42bc201059d 0x3343e7485989ce 0x19123e7c1310266 0x4c242dc63d00f2) (w 0x1194238485d820e 0x177c2ec86f290bf 0x218e178836c90c3 0x2196389838b0ea1)) (q (w 0x219e38e84bb0e31 0x21a62ee85d90e59 0x21ae0bb84bf095d 0xb4a436c33d08f5) (w 0x47405e486f840e 0x47604d823d07a2 0x19c2438c32f087d 0x1b7a439c299052e))) (q (q (w 0x1ac243ac66d052e 0x1d2a43bc6590542 0x1b9243cc6690542 0x21f634d887b89f6) (w 0x211a43fc673001d 0x2f2440c809020e 0x46604e83d10232 0x782441c67f001d)) (q (w 0xc5c26648858352 0x1d12443c51b0a32 0x1472444c4f109d6 0x1aaa445c3150636) (w 0x1aa2446c74509ea 0x223644684ef09d2 0x223e35083ff0d5d 0x224635184f50e4d)))) (q (q (q (w 0x224e1c384bd0641 0x1cac44ac5450afd 0x1eac392856f112f 0x9323d5c5bb0aa6) (w 0x30c40248998182 0x226e09a8133018e 0x1a1439684030c92 0x11a4232870700f2)) (q (w 0x227e17f836c913b 0x1cb444e82510f55 0x7dc0d747ab88ca 0x34400f81e303ca) (w 0x226c050810b021a 0x22762ea81350266 0x1ca2450c2a10589 0xf4c03c87ab113a))) (q (q (w 0x1cbc34284690e0e 0x68413e47ab88ca 0x1994451c29f113b 0x3b408680f90daa) (w 0x9c2452c5d10b86 0x9ca138c27502ce 0x4ca13ac16502d2 0x1a8c393872f114a)) (q (w 0x202a3d5c4650f56 0x15bc243853f0a86 0x225c34285bb0aa6 0x29405186490806) (w 0x9442dd85530186 0x1d9a405c4650e5a 0x4c244bc5d10b76 0x1d43f881071016))))) (q (q (q (q (w 0x1194383872f0f56 0x8b23d5c3d308d2 0x202e145828f014e 0xa7c453c21f04f5) (w 0x170c2a985269153 0x151439387250906 0xa32455c72d0e5e 0x137426a48ad821a)) (q (w 0x6b41008729115f 0xa3414581990092 0x1a142e685c30596 0x146439448b18e4e) (w 0x22ce2ea84db09ba 0x8dc13981950b5e 0x9d445882d30526 0x1c9424185c30b76))) (q (q (w 0x1cb439785450e4e 0x22ac10f86d5042e 0x1af42b8872b0ae6 0xb4a458c7ab0e2a) (w 0x22c43db82a51082 0x22ac10b821f0daa 0x1cac35e85730d0a 0x21063d587150ae2)) (q (w 0x22c62e685c3115d 0xb0c15080f70cc9 0x79c14685d10b76 0x22d43cf86d4916b) (w 0x6341378231046e 0x9442e885bb03ce 0x65444348b58dd2 0x135439484db1166)))) (q (q (q (w 0x17342e185d51162 0x59408182b29163 0xa2c148823704de 0x22dc0cc88b0916f) (w 0x22ac10b821f0daa 0x1cac2418841116a 0x15cc2b886bd0e4a 0x1eac38a872f0e4e)) (q (w 0x14641a184e49083 0x22d60ca88b18a3a 0x133428e48b98baa 0x139417183431177) (w 0x175445c88bd910e 0x4343e048b98ae6 0x9ba460c271117f 0xcc2461c16502d2))) (q (q (w 0x110c22388c5867a 0x4da464c079118f 0x6bc02480450192 0x55c13888c31182) (w 0x232e02281329183 0x4cc03c88c30359 0x6ba466c1571196 0x2334024810d1186)) (q (w 0x1eac0ab88c10e0a 0xb12460c84108ce 0x211433188730286 0x16ec3fd810d01f2) (w 0x21043d582510ba2 0x84e0c68212919b 0x1c340b981a10f45 0x1c2434f86d10e16))))))) (q (q (q (q (q (q (w 0x233e2e686e50d72 0x233646687bf04e1 0x23460af816304dd 0x22dc08282310459) (w 0x3a45bc8d10ae2 0x234646888d380ea 0x18c10988b9119d 0x119c468888300e6)) (q (w 0x15cc46680431082 0x41c46188c1116e 0x1c1408388d28427 0x233402182130d06) (w 0x84e42084670f56 0x1ff4314814b0ecd 0x9442e885bb0ff6 0x1a442084670f56))) (q (q (w 0x4c245bc2130266 0x22dc46888b9819a 0x22de109813300de 0x119c38287c104e1) (w 0x23060a5889684e3 0x1eac10988b704e1 0x1db41f842139082 0x314223832b06c6)) (q (w 0xe8c29240c5876e 0x22de205857e84e3 0x149a461c4dd0b59 0x149a466c5c3043e) (w 0x233433d48cf842e 0x151424187f5021a 0x1a1c344868f04e6 0x3c0af81630cee)))) (q (q (q (w 0x15cc03a806f0aa6 0xf241f848d18ae2 0x110c195836308c6 0x33408383b7088e) (w 0x3cc09848d591a2 0x234646880cd11aa 0x9cc0c981950641 0xba42188121046e)) (q (w 0xd8c1ad845b00ae 0x9d422384430656 0x1bc09880a50136 0xac2190c10700d2) (w 0x79c0e64431846e 0x21140d0843105a6 0x28c13a81ad0522 0x1e402d85d10b9a))) (q (q (w 0x119c3fe871b0d06 0x41c3fa83211082 0x1eac03780750f92 0x1f2408381310426) (w 0x1bc03a87ab11a2 0x110c02288c48427 0x1b440868291088e 0x149410b821f0746)) (q (w 0x151424185530a4e 0x15c435c87090e1e 0x84c382870b0ae6 0x210423387ab0b86) (w 0x33c066800e8427 0x111c09b832f0643 0x16ec2a9857e918b 0x14641c084e491a3))))) (q (q (q (q (w 0x1cfa46ac5d50a3a 0x1c7a46bc5730ae2 0x236646b87190ade 0x9f23d4c5bb0f51) (w 0x228c35048db853e 0x79438d8663108a 0x3c0d780cf003e 0x43408580f904ea)) (q (w 0x4d409980a101da 0x84c2e885c30baa 0x58c13948a38f56 0x33c40248dd82be) (w 0x201609a81330142 0x237e11882370519 0x1a0a451c8dd1145 0x228c44d81350192))) (q (q (w 0x4ca109c2130f56 0x1a5440248a3821a 0x2386066885c91bb 0x237403780750fb6) (w 0x1eac10987130e46 0x3a109c84108ce 0x2376037807511c2 0x231609b83ed1189)) (q (w 0x1c4439088dd1009 0x210423382130d26 0x22a433142138f56 0x3b408680f9108a) (w 0x1aec09985d10b86 0x15b42b4871f0e46 0x78c35147ab8426 0x21062ea816d02e6)))) (q (q (q (w 0x22a62e88553049a 0x238e0b9821f049d 0x7cc40586a30daa 0x30445482cb0366) (w 0x1c94395864902d6 0x1eac23286850d7a 0x154c134826104ce 0x15a42b582510ba2)) (q (w 0x228c36a47ab8426 0x17442dd879f11cb 0x119412881e711cf 0x22a41eb849891d3) (w 0x1cac24188e91082 0x1cbc39386bd0e4a 0x9442e6855308ca 0x1eac3fd85690ad6))) (q (q (w 0x191a1ebc2130ada 0x22a634181491136 0x237c14680a30459 0xa4c14c86d3021a) (w 0x4d445482c50d06 0x1fec1eb87150e46 0x9442e885bb0f56 0xf5e109856d0ad2)) (q (w 0x68410b82910da5 0x154c0e882490332 0x7423d5c5d10b9a 0x1734152880b0332) (w 0x6840e8480b8ba2 0x5ac405884511d3 0x23043fd826104ce 0x1aec0b980690c52)))))) (q (q (q (q (q (w 0x1c54341871b0e0a 0x9442e885cd0e32 0x1ff402d85690ad6 0x23a2405c56d0fe6) (w 0x922460c5d10b9a 0x6d40d648eb8ba2 0x23be146829111db 0x230436a88eb042e)) (q (w 0x1bc03a87df020e 0x1af4392870702e6 0x202c23286850e4e 0xf5c02d87fd038e) (w 0x84c2b5856d0fe6 0x23ba109c55304a2 0x1c1c1ebc10d00de 0x23b2405c68508d2))) (q (q (w 0x4341468291008a 0x185c2f648eb8d0a 0x57400085f711db 0x6760ce81a311e3) (w 0x1b520d1c4b30af9 0x71c02d88c111d6 0x15b43fd48f3842e 0x43414848f58de6)) (q (w 0x23e60cc821711ef 0x1b4433d88dd1089 0x74447c88fb88ce 0x16c2e885cd1182) (w 0xf5c36d48f391e6 0x1d1c233821f0e16 0x71c47987270d12 0x41c3d548f3842e)))) (q (q (q (w 0x1c140378075001e 0x16c232871b0d06 0x1b523d5c5710fe6 0x1eac39388eb11d2) (w 0x17442e6821711e6 0x154c12481c700b6 0xedc46347ab8ba2 0x1b403987df020e)) (q (w 0x1fdc351834b0fe6 0x41c1db88c88fef 0x212c34f80731106 0x31445b863c91d7) (w 0x1abc0078545020e 0x1d435686730d62 0x15b42b888eb00f2 0x1fdc23387fd1096))) (q (q (w 0x16ec2a987ab018b 0x16ec2a980c48ce7 0x1eae2e18526818b 0x31633981730189) (w 0x170c29483d50495 0x202c36a46738ba2 0x19cc405c217043e 0x1cb4383854500f2)) (q (w 0x15ac39587f30e2a 0x1cbc392856f0ae6 0xf5a475c0c50aa6 0x1a0c38286d300f2) (w 0x23721ebc46508ce 0x23ce2b987090d0e 0x20ec32348f988ce 0x1f2408388d10816))))) (q (q (q (q (w 0x119c382806f00ea 0x1c642b5872108ca 0x314475846511f2 0x15142b5872091a3) (w 0x23e646c87230e32 0x15cc3a085450e85 0x236446888f90ada 0x31606288eb08ca)) (q (w 0x234633b88dd0d71 0x119435d8467018a 0x31606286bd018a 0x192246cc5210ae9) (w 0x1af4475c7f504b6 0x1bc03a87df020e 0x1c5247cc7f30e0e 0x1fcc3fe81c71016))) (q (q (w 0x202e2b4872b0d7a 0x15a439584830a4e 0x170c2a988f90e5a 0xf5429548f98e4e) (w 0x1af40b9824f0b86 0x120c2a2872d1016 0x1c5439385d10aa6 0x1cb21eac7f30ffa)) (q (w 0x15a4405c6bd11d6 0x1cac1ea88f891d7 0x1bc3ef810711d6 0xf563f9870700ea) (w 0xf54392856b1015 0x1bc03a87df020e 0x73a1eac7f30e0e 0x1fdc0b982d503ce)))) (q (q (q (w 0x1af402d85d10b9a 0x15b440c85730e4a 0x314109872f07aa 0x43446688fa87ab) (w 0xf3405e47f78aa6 0x1fde3fb83d49017 0x18ea475c31d0069 0x23e644188dd0fea)) (q (w 0x23e403787f50c89 0x6409848f99172 0x119c3fb88f911f7 0x120c062825b07aa) (w 0x14842bb848f0aea 0x1a5446e87228fef 0x41c3e446958e26 0x191c03a806f0fea))) (q (q (w 0x1fdc47987f58e0a 0x119423380c504b6 0x15cc39047f787aa 0x15b438c48f38e82) (w 0xf5a479c8f30ad6 0x170c2a988cd119e 0x11943fb88f30906 0x1a4c46e48f987aa)) (q (w 0x23e42b688fd8e22 0x1fde3fb83d508ce 0x1bb247cc1e9039d 0x1c2a47fc74904b2) (w 0x2406344871b11ba 0x23f434ac5450d29 0x235234ac6950e42 0x8cc152816b098e)))))))) (q (q (q (q (q (q (q (w 0xb3c38e83d70da6 0x7440f381ed0342 0x84c2e885cd039e 0x18a43fe868300b6) (w 0x15b4233870500d2 0x23d21ebc3d508ca 0x5cc31483d711f2 0x23cc38287fd00d2)) (q (w 0x1fdc34a85770ada 0x240402d85d10b9a 0xf5e1ea846708ca 0x1a562b4856d0e3d) (w 0x1a543a985710e41 0x1a3c46e870e8fef 0x1fdc12d87f50ae2 0x119423380c507ae))) (q (q (w 0x15c436340c587aa 0x234435d43d78d76 0xf542338465018a 0x17bc2f68000818b) (w 0x17b6186830687ab 0x17be001800901a1 0x22da3fac0f90265 0x31409947fd84b6)) (q (w 0x17442e1889c916f 0x235626e85b291a3 0x170c2dd82010e3a 0xb3c0da81ae91bb) (w 0x234435088dd03c2 0x1a0c228871b0baa 0xa7c086810b01da 0x21143fa86630e46)))) (q (q (q (w 0x84c38a88b7021a 0x17bc09b48b7818a 0x16ca47ac04911bb 0xa8c0b5818b1166) (w 0xb3c0da88f5035e 0x16ec2ea81e303c2 0x22ce39386850b86 0x22cc10088d50e51)) (q (w 0x22ce39385c30b76 0xdb247ac29305a1 0x17ec09b48f98042 0x42c46e45fb820e) (w 0x7940dd81ae91bb 0x175400f82d105aa 0x1f7c099810d026a 0x237445984490bf6))) (q (q (w 0x23d423286851136 0x22dc232872f0426 0x96c33948b3818a 0x1cac396821f0a8a) (w 0x14a247ec56f0ad6 0x154c47e49018a8a 0x84c16a48fd88ca 0x23f43c187248427)) (q (w 0x1af445186d50342 0x17442e6821303ce 0x1a8c32487270e5e 0x1a14062889b1166) (w 0x1f7a109c8b708ca 0x96c126489b820e 0x154c12b824c9167 0x43409b80bf0ba2))))) (q (q (q (q (w 0xdbc2f6836a916f 0x31c3ef832f0bdb 0x22dc32488fd8186 0x1c1c2ea810d026e) (w 0x175447e48b78fe6 0x240e0cc827c91fb 0x3b445286a303c2 0x170c2ea88fd026e)) (q (w 0xa643f987070ba2 0x123c42088b70daa 0x226245bc7fb0d7a 0x210445b864904ae) (w 0x1c543fd85d10aa6 0x6cc0d748418d7a 0x22de00f81349133 0x241608581070fbe))) (q (q (w 0x24140f288a50d45 0x1a142ea810b1132 0x1a1609982770e4e 0x23f4324825711cd) (w 0x1a1436a810d026e 0x314247884103ce 0x1c9c39782130ff6 0x1a1635e87f30e0e)) (q (w 0x1514339821f11c9 0x15ac395872d1032 0x1af434287250ade 0x1cbc10980c50aa6) (w 0x204c16246858e2a 0x16ec13d821f0d2a 0xa6435d85d10b86 0x79444c81e28d2b)))) (q (q (q (w 0x43434a88449083 0x1194454872301da 0x31434282130ff6 0x1a161e184628427) (w 0x1a562e885bb0f5d 0x9323d7c2170495 0x84c09948a582da 0x55c0f24213818a)) (q (w 0x2102454c5d502aa 0x194a420c8a90baa 0x1362473c25704b2 0x151446648fd8906) (w 0x1a1c347867b0906 0x3c34986890cee 0x56414889058fb6 0x33c066800b02ae))) (q (q (w 0x3142a98137118a 0x84c2b885730ada 0x241e0038804918b 0x42c0868107120a) (w 0x15b40628553118a 0x231610985710ae6 0x241639584670e1d 0x242635e84670d71)) (q (w 0x242e39684670e21 0x243638984670e5d 0x1912487c10d0885 0x16ec2a984670ffa) (w 0x13422349118a8a 0x33c06683ed0fbe 0x1b540868291026e 0x24444558217043e)))))) (q (q (q (q (q (w 0x2424485890d0f7e 0x15b406288c5120a 0x31610985710ae6 0x16ec14682930b61) (w 0x110c22488cf0b86 0x932109c5c30aa6 0x96c2bf48ab82e6 0x233e1c382e8918b)) (q (w 0x17442e1821f04fd 0x24360b981d09217 0x24463fd82570c8d 0x4d2489c0a50261) (w 0xa4436a491580ea 0x16ca48bc217043e 0xc5c1cf491989b6 0x19ca1cfc5190a36))) (q (q (w 0x244c22346738a8a 0x1c1c23287049227 0x24760b981ce9237 0x79248fc2590591) (w 0xb12490c16d0332 0x248e2e885bb052e 0x1662492c21f0491 0x15b435d4927863e)) (q (w 0x14aa495c6c91253 0x124465492d843e 0x24c60f681cc925f 0xbe4499c807088d) (w 0x1fcc48d42f987d2 0x43c1db844687d3 0x17442e6890c8fe7 0x244e08389129237)))) (q (q (q (w 0x230249ac21f0495 0x43c221493782e6 0x24ee0d0890a9273 0x24f60da81bb03c1) (w 0x5f449fc18503c1 0x61400f817c9283 0x250e2ea81e103ca 0x1754420804903c9)) (q (w 0x1f7c2338882928b 0x252621d8132928f 0x24c24a5c5c30a49 0x4c24a6c5d10b9a) (w 0xa4c163494f8146 0x254e086813092a3 0x19dc484806f11a5 0x1c9423387088cef))) (q (q (w 0x18224aac93711a7 0x185c30346098c2e 0x255e060824a8c0f 0x11f43f4c4550fd1) (w 0xe2c23b495988f2 0x1d403c887e92b7 0x1a7c039888292bb 0x4c4021810712ba)) (q (w 0x1d43c5495f826a 0x258e259858092c3 0x23be148815711dd 0x1daa4b2c31d0129) (w 0x1bba3b5c5d10b76 0x259e0f684b30a3a 0x18c24b4c0790d35 0x7ac4b5c6ab03d2))))) (q (q (q (q (w 0x1d744b5496d838e 0x1ea62e487a892d7 0x1f724b7c29f11a9 0x10fc22280a90216) (w 0x25ce281817e92e3 0xe141b4836700f2 0x25c422a845705d2 0x11a437287fb0cfa)) (q (w 0x6840e549758dce 0x4343ae86cd12ef 0x1ffc1c681370dde 0xdbc1b484ff0a0e) (w 0x17344ba8075003e 0x1b943fd816d0ba2 0x25d637686e708d2 0x136c26e85170ddd))) (q (q (w 0x25ee2a8853a92f3 0xba4187838508f9 0x201c222845508ae 0x11a437287fb0046) (w 0x25d633e89750dce 0x25da4bec75d039d 0x173434d89778eba 0x96c379497f8ba2)) (q (w 0x25ce28389729303 0x19f445b88070265 0x14744be86ee9307 0x5fc0bd849f030a) (w 0x5b433e85d10b9a 0x1a403a807900b6 0x260c1b2835b12d2 0x25d437384690dca)))) (q (q (q (w 0x1b944c183650bae 0x25d64ba86e708d2 0x25f603a801f026d 0x4c24c1c40d05d1) (w 0xed42234985900e 0x4dc4248446930f 0xbec1b74849900e 0x140c3f349898a06)) (q (w 0x1b941c288028fcf 0x262e22b82e89007 0x10fa4c6c29f0cbd 0x12d42be498f88aa) (w 0xfda4c9c25b1323 0xba24cac01f0046 0x141c1b549978792 0x8c1b4499980f2))) (q (q (w 0x6c402499b8036 0x25d433e8933100b 0x267617883669267 0x211e3728075108d) (w 0x267e49983ab12e9 0x1bca4d0c8070f9d 0x2fc2ca86431166 0xfd42a780bd0f96)) (q (w 0x59c0c3818b0312 0x5fc0bd857305ee 0x116417484131342 0x17442e4897108ae) (w 0x267c35a816d0cfa 0x25d449983b5076e 0x6264ba867d100a 0x1bbc376838312ed))))))) (q (q (q (q (q (q (w 0x13fc28387ff05d2 0x8c4cd836f0f4a 0x5b42e885cd003e 0x211c1d586e5018a) (w 0x6243748467076e 0x25f23e5c9751266 0x1b943e586cd021a 0x1f2e0c486e908ce)) (q (w 0x25cc1b783eb026d 0xedc42387cb100e 0x62437484670dca 0x6264ba867d1266) (w 0x4da3e5c90b0de1 0x24ce19087ff820e 0x19f40f0804d001e 0x5f40c2818912ea))) (q (q (w 0x25d433e82fb02fe 0x201c09b49738046 0x5fa4bbc67d0046 0x163c37949419282) (w 0x110a4bec5430a8a 0x250417b82e908aa 0xfac190804d065a 0x119c374880712ee)) (q (w 0x25d433e89730dca 0x1bca4b9c0230312 0x1bb437785970f4e 0xc3c1888501030e) (w 0x1bac182817f02fa 0x25cc2ea84a306c2 0xbac0c4816d0cfa 0xb8c19843618046)))) (q (q (q (w 0x8c0238363060a 0x1df443682e88947 0x15cc17b83f3081a 0x1ba419083b70946) (w 0x11c372800f08ce 0x19f4011836106c6 0xfda1b0c18912ea 0xd844ba83b7019a)) (q (w 0x19f40c48047001e 0x1f3a251c9750ae6 0x3c251817f020e 0x6244ba867d008e) (w 0x5fc499897482ff 0x2502251c67d001e 0x1eca3d3c5d50ae6 0x1ba420983ef086e))) (q (q (w 0x1e9c025836108ce 0x5fc0c484a3009a 0x6243f5867d12ea 0x119c3f547cf8946) (w 0xeac20683ee8fd7 0x19f43d3832d05d2 0x1340bf836112ea 0x128c3f586e90f9e)) (q (w 0x19f44ba88050312 0x146c0c884cc82ff 0x170c46d41898a2e 0xd642eb43618ba2) (w 0x103420982e88947 0x1f3e12d86b48f4f 0x22ca3f5c2fd07ed 0xba2402c5d10b92))))) (q (q (q (q (w 0xc3c174486d884a 0x24ce2a2852491b7 0x4c24a0c7a707e1 0x4d41ad847b0876) (w 0xfdc1db884692e7 0x25cc06287fb12eb 0x25ce09a834b06c6 0x17242dd89630959)) (q (w 0x151437a496382fe 0x258c37584831296 0x1bcc37684890f9e 0x105c20a86f10c86) (w 0xfd41d183b507f2 0x1ba433e85c907ee 0x1b9423486e708ce 0xcf422147cf92e6))) (q (q (w 0xedc1f987a71297 0x1f3c00e8807001e 0x1ba409a80470cfa 0x1b9423486e708ce) (w 0x744c247cf92e6 0x25024b1c1350cfa 0x11ea4bbc33d086e 0x26164bb89410676)) (q (w 0x25dc4c283e108f1 0x1ba437387cf12c6 0x25cc372846708d2 0x258e3d384788f9f) (w 0x1d740e681a10dd9 0x43403986cd0d36 0x17442e6844512e2 0xe4c377805b0f9e)))) (q (q (q (w 0x258c09a847b0722 0x200c1d9884692c7 0x25ce372836706de 0x11a4372891512e1) (w 0x258e3e789630dce 0x119c1db88470269 0x3143fd86e907ee 0xf0c4a0497792c6)) (q (w 0xba24c2c3411006 0x3141fb87a50786 0x26164bb8341130a 0xda41b385d512e9) (w 0x25d63e786e5130a 0x14944c2c4830dd9 0x1bc437986eb0a8a 0xe8c1da856d0ae6))) (q (q (w 0x115c3d3894107ea 0x25d423386e90dea 0x25d64bb85c90b86 0x1bbc3ae891d0d69) (w 0x1a428184ff0dd6 0xd9c4cc805b12d2 0x1b9422a880306d2 0x25d437387fb08d2)) (q (w 0x1f3c2e885cd12ee 0x165c11d854e92d3 0x11400749758b1e 0xa34147801d0156) (w 0x1b340868447026e 0x25de33e8293053e 0x4dc3738469108d 0x266e21c83b50776)))))) (q (q (q (q (q (w 0x1b9c17a84690dc9 0x19f422383f3100e 0xbd64b4830f0f9e 0x266c378897d0b61) (w 0xc3c188897705ea 0x115422b865f05d2 0x16ec22486f508b2 0xbd64b487cf0b86)) (q (w 0x11ea1b0c1a106c1 0x11544c542f585ea 0x125c0f3896692ef 0x17442e685c9039e) (w 0x1b9c17c8976892f 0x25a43e7867d08d2 0x1ad40b9849685f3 0x175417582fb0dd6))) (q (q (w 0xa7c14686cc892f 0x220409849678526 0x1a434d8625092e 0xdac00e805b1332) (w 0xbd42ea82f90dca 0x25c217cc9690f9e 0x11a4372836b003a 0xbe423b83e50dce)) (q (w 0x25a43e782f50baa 0xbe61b0869a85eb 0x20721f2c05f0399 0xbd418689630682) (w 0xbf442442f592d2 0x119c37287cf0cfa 0xbd43fd89690dd2 0x125e085881e85eb)))) (q (q (q (w 0x119c372867d0642 0x12523e7c2f50dd2 0x85c148449582e6 0x172446687ab0d9a) (w 0x12b448e86ea8f57 0x1bbc3ae87ab0902 0x11f418b839712fa 0x1bc40bf85d10b9a)) (q (w 0x18403680450d36 0x87c294448180b6 0x92a294c5c90b86 0x1204099484984a2) (w 0xba437a83eb076a 0x1f3c22b87a708aa 0x19f4190810b0d6a 0x26143d5448185ea))) (q (q (w 0x1bc44be8447009a 0x9b23d5c10b0dea 0xa3c2cb82b302ca 0x14e411a82290aa2) (w 0x261c02684870a82 0xc4417b86eb0f56 0x1ad4085848107de 0x1e9c19080cd0192)) (q (w 0x116422a845705d2 0x12063e782f50cfa 0x10fc221804b0641 0x120417a867d076a) (w 0x220633e83208f57 0x1204221496385ea 0xbe617c86ec92d3 0x258c4b4804b087d))))) (q (q (q (q (w 0x25f429249638902 0x120c37a85c90b86 0xc5c25686ed0dd6 0xba4244847702fe) (w 0x19f40858445065a 0x1eac37884810f9e 0xbd41f183eb0746 0x19f419089630756)) (q (w 0x5cc402432185ea 0x164c0ca84ca8903 0x6442cb47ab8b1e 0x84c46686cc8f9f) (w 0x172437a843b0a8a 0x1bcc35a82f507da 0x15cc37584830ada 0x111c19085710de2))) (q (q (w 0x1bb406788070886 0xbd419083ed0cfa 0x1bac2b787ca8427 0x25fc34d81730342) (w 0x1ad4376817f128a 0x1b3417a812b01da 0xe2c377838d021a 0x1fec37384690dca)) (q (w 0x1b941b685d70426 0x201c010812b08d2 0xbd433e82130dce 0x5fc1ac847a82ff) (w 0x11a437287fb0876 0x4ca0bfc2130dce 0x5fc23486e506ca 0x16ca190c2130dce)))) (q (q (q (w 0x25e43bd80a312ce 0x11f4187831b06da 0xbd433e85c30b76 0x200c37a84490dda) (w 0x1b94195845505d2 0x1fec22c865f08d2 0x1b9c0bf84430642 0x5fc09943218426)) (q (w 0x11a419080a5108e 0x5fe17a82130dce 0x141c36682f90cbd 0x25cc076810d01f2) (w 0x25c421f84450042 0x11a40bf86f50dca 0xbd410987fb0dce 0xda4187847c85f3))) (q (q (w 0xba417a80a5108e 0xbe422a880308ae 0x1b9c23486e50ff6 0xda2190c17f0426) (w 0x1dee403812b0042 0x200c3bd8321088d 0xbd433e82f908aa 0x1b9c23486e50ff6)) (q (w 0xda20bfc17f0426 0x10fc09584570fca 0xe144004213888e 0xba4187821285eb) (w 0xbd423d847d08ae 0xbe60f687988427 0xd9a109c98f0425 0xb4c187821509fe))))))))) (q (q (q (q (q (q (q (q (w 0xbd415882e908fa 0x58c21f845508ae 0x434403815f02c2 0x17343cc432181f2) (w 0x1a4190467d8ba2 0x4d4098807500f2 0x1a41b442138426 0x1e41b74321871a)) (q (w 0x18ec007477b8a0e 0xb5411b82d28c77 0x59c0b482150f97 0x447685fe8ff7) (w 0xa401285ff85c2 0x35406b80b1015a 0x24ec36840298272 0x1ae4385869f0e1e))) (q (q (w 0x8a411982d08163 0x141424340d58f5a 0x86410e88f081af 0x12d625a84949003) (w 0x14ea401c23f0aa1 0x17543fd823301ae 0x17342e484b4900b 0xfcc1e18478896b)) (q (w 0x57e0af800e91db 0x1ec15881d905a5 0xbd41f18393026a 0x58c23d84790f4e) (w 0x3e4403843902c2 0x201e1d5810b021a 0x151414885290cf5 0x55c0ac868f0d26)))) (q (q (q (w 0x14a6007880f0fb6 0xb4c168818d04e5 0x9d40dd82d48cf7 0xba24b1c67b0562) (w 0x25a63fd8967872e 0x25a4116829112c5 0x2c0368061008a 0x25d2294c1330a52)) (q (w 0xc5c17449718baa 0x116422b852912e2 0x3241f1847d08f2 0xeac1db88070262) (w 0x4ca294c3a3076a 0xc34174480780c2 0x11542ea847d07de 0x14a422b87a708ae))) (q (q (w 0xcec18a898292e3 0x25c421f847b08f2 0x1fec4b145298a52 0x11ec3d3839112c7) (w 0x4c408680f90872 0xfdc1fa8417082a 0x4d40398063003a 0x14a62ea8529019e)) (q (w 0x25c623e834108f1 0x25ce17182e70866 0xcc24bcc0a10269 0x111c221833d06ca) (w 0x41c0988133014a 0x11a43e4497d8012 0x109c068497f9106 0x1b4433e870a9307))))) (q (q (q (q (w 0x263e152828e930b 0x34407587b7130a 0xe5c05e870d03da 0x260c23e89690632) (w 0x184022884b0c4e 0x11a4441867f00da 0x4c400c82e300b6 0x25f417287b308b2)) (q (w 0x19f438d47b78a52 0x1c740f6898f0da6 0xc641cb80bd0f8a 0x25f4213847d12d2) (w 0x1ecc22c82e505c6 0x19f629486290d42 0x1f1616a81bb05a1 0x184022867d01a1))) (q (q (w 0x643db87c900da 0x14a402d897d0262 0x1c6c17c871c8cfb 0xbe62e885cd09fa) (w 0x7b40e781730d75 0x1c6a3dbc5d10b9a 0x17442e1884b913a 0x260e2a185b092d3)) (q (w 0x1a823dbc7b70e39 0x1b4c039829f12d2 0x14a43e486630e46 0x43408580ed12fa) (w 0x1ae24b4c67d01f2 0x1c2a4c2c70902e6 0x17340f681cd0342 0x434368805b0ba2)))) (q (q (q (w 0x18c31380730d3e 0x11a4085897d1106 0x1a7c44e870a9333 0x1c4c3688073053e) (w 0x25a423488830cc2 0x3b44be85d10b86 0x19f407c810d0216 0x11ec18a84788cfb)) (q (w 0x11a44cc870c913b 0xbe43db871892d3 0x1ede36986a10c52 0xba419883c1087d) (w 0x1eda4cdc3911333 0x25f43e4807300c6 0x42c4cd810d00b6 0x19f423d84790f66))) (q (q (w 0x42c4cd89690a52 0x19f423d84790f66 0x25ea33ec67d12ee 0xba40ac815b084a) (w 0xf041de8457001e 0x1fec109847b08fa 0xd941af806f00ea 0x19f428384ff00d2)) (q (w 0xd7e4be85290baa 0x19f621d84390425 0xd6410983c105e9 0x4cc33e847b08f2) (w 0x11a438d421386be 0x11a4313467d8e16 0x234438547b78c52 0x1b443308713053e)))))) (q (q (q (q (q (w 0x1aec48e871891a3 0x11a402f86d305f2 0x17442e681ed11a2 0x1a8217cc7b701da) (w 0x1c32468c69f08d2 0xbe44b4c71d08d2 0x162c41182d485f3 0x3544b9853b0a96)) (q (w 0x19fc411c0c701ae 0x208a4cfc5d51106 0x267c23488090d06 0x43408581350baa) (w 0x25f41de835f0266 0x11e418a83c105d2 0x208e294821308f6 0x10fc41182f911a1))) (q (q (w 0x3e408683930676 0x11ec23c83151336 0xd7c099810b0426 0x238c35d42f98a52) (w 0x11a436987190e3e 0x208e05f85d10b92 0x11e418a82f91331 0xd7c099810b08f6)) (q (w 0x3b405842f98426 0x84c1af8133021a 0xc5c23e40b1838e 0x1224256831b11c7) (w 0x1a0c00f802105d2 0x2c423488091046 0x4cc08681350baa 0x115c22a852906be)))) (q (q (q (w 0x260c29e40b185f2 0x1b4c404c29f01aa 0x11a434186630e46 0x25f42ea85c30b76) (w 0x112429480f9021a 0xd7c09982f90872 0x202438946838162 0x1a0c33f86d10cc2)) (q (w 0x17542e185bb0162 0x84c07c810d12fa 0x4cc17c84390892 0x25bc36940b186be) (w 0x16ec23486630e46 0x25bc389467f8b86 0x19f433f86d10cc2 0x2c4468850112d2))) (q (q (w 0x3e410982f90892 0x14a41af8133021a 0x1a7a058c5c30b76 0x25ac27f862703d2) (w 0xbe60b9864a8427 0x1c9a018c03105d1 0x3421afc70b08ce 0x14a62238987014a)) (q (w 0x19fe2ee85eb0de9 0x11ca341c30f0605 0x15c41f9480986fa 0xf3c29c4823876a) (w 0x25f61d8844312df 0x1aa24c1c2970fa5 0x6542c949998b42 0x252c223499b8b1e))))) (q (q (q (q (w 0x1ff62ad87fc9297 0x174a4cfc39308f5 0xc3425749a18aaa 0x12c19849a3862e) (w 0x22824d2c443087e 0x179416248a18bbe 0x26a61a384e4934f 0x134a4d5c5e90ba5)) (q (w 0x26b62ce84e909ba 0x5e00b8313006d 0x16424d7c4bb0a39 0x108417449b18ad6) (w 0x21b24dac4271367 0xe444b3486d883e 0x145c0df89a892cf 0x138c17449b78a3a))) (q (q (w 0xda4dcc88b0a32 0x26ee04a80910022 0x7924dec2fb07ed 0xdaa49fc507127e) (w 0xdb24dfc04b0086 0x1a409a49c180d2 0x271606083da9387 0x11ca4e3c0610259)) (q (w 0x12cc24949c986e6 0x2736224846e9397 0x11ba4e7c2ef07b5 0xa9c16849d188a2) (w 0x181630282e093a7 0x1aaa4eac59f0ba5 0x158c2e9476f8ede 0x1dbe3b786a693af)))) (q (q (q (w 0xfca4ecc0470265 0xd9a4edc3ef0042 0x15f24eec36b003a 0x100c46249df84a2) (w 0x278e0ca82d493c3 0x27962ea820d0a3a 0x11e243bc877134d 0xc141f749e787f2)) (q (w 0x150c2d649e993b6 0x27b6034861e93d7 0x27be1b389dd060d 0x11da4f8c4150f55) (w 0xcfc21f49f3882a 0xa6413c49f5868e 0x27e6086869893ef 0x27ee1a3834308ed))) (q (q (w 0xc0a4fec5670d2d 0x27fe25384a90046 0x12c2500c2ff0961 0x163a3bbc4a70eee) (w 0x6c1b64a038976 0x281e1e2858e940b 0x1ac24fcc2bb13f1 0x180c1704a098bb6)) (q (w 0x150411a85508c07 0x60425c4a0b8a72 0x1a820c0c4930932 0x52c4f6449993ae) (w 0x272e4e585168973 0x111a4ebc4230b25 0xaec34c49ed8222 0x11ec1e4847c941b))))))) (q (q (q (q (q (q (w 0x3dc153828c941f 0x284e053894e9423 0xfba50ac56f0bad 0x12ec28b4a1785f6) (w 0x286e2ed85d29433 0x287609880430269 0xb2250fc9f90d2d 0x56c2434a2184ae)) (q (w 0x5ee0aa817a890f 0x8b2244c15b0911 0x55c0d5422d82b2 0x6be0ab81ae8357) (w 0x5f20d6c1570359 0x564115417d82aa 0x8a60ac82288457 0x25aa3d6c1590f59))) (q (q (w 0x1bc4ae496b8582 0x22660ab889892bb 0x200a06bc15b01ad 0x15ac5014803879e) (w 0x26f62b989bc9407 0x12da4fcc2bf13f1 0xb6c194448d891a 0xea616e83a88653)) (q (w 0x224a242c1530909 0x178c3fe44b785e6 0x84e16082128ffb 0x1e7a3c6c5e70f19) (w 0x22a44a1479f856a 0x22a603788dc9127 0x202206ac15901a9 0x156433948098bce)))) (q (q (q (w 0x237615d824e8ce7 0x672466c5611199 0x11941ed414f829e 0x250e2f5846e833b) (w 0x11b2511c46708e5 0x10044e24a258bce 0x289e2b385d2938b 0x2402c1631009)) (q (w 0x17cc00045f18be2 0x17ce2fb815c8003 0xb820aec5f902b9 0x185c30742e18c02) (w 0xb8630a82e08bef 0x180a2f8c60d0be1 0x17f400045f98c1a 0x5560aa800e8003))) (q (q (w 0x3a0b1c163001d 0x55c007415b82b6 0x5660ac800e82af 0x3a0b0c161001d) (w 0x1a3c00745fd8d0e 0x180e345800e8c03 0x3a306c657001d 0x1a24007460f8d26)) (q (w 0x3e30e800e8c2b 0x5aa003c00702d5 0x340b5400b8016 0x122c16f8484801b) (w 0x12162ef879e82d7 0x1e8a30bc55b0ee9 0x159c4e2461d89de 0x1a1e11f88048caf))))) (q (q (q (q (w 0x22ea344c4f10ba5 0x1a2e27281bf02ca 0x11da347c2bb0d2d 0x10fc4d283cb0946) (w 0xba41d884550a72 0x1c0ac44a3890e 0x97449146938016 0xe441bf85088eeb)) (q (w 0x3423cfc5d708f6 0x1240d647a38032 0x22ee0da81ac900b 0x248e00480a911dd) (w 0x174a4e2c213058d 0x28ae34b8a298aca 0x1e7a516c2990fa5 0xf62251c4a308ae))) (q (q (w 0x2824355479f8182 0xcb445d4a098722 0x22ee2228291051a 0x14fc060825b0f5d) (w 0x256421083cb0c7a 0x1a8434b8553090e 0xec42b486af0ae2 0xec422189f9134a)) (q (w 0x128c34b82e908aa 0x1abc2ec86b0945f 0x1eca518c4a30ad2 0x174a4fcc69713f2) (w 0x23443588a338b3a 0x154c35484f106fe 0x11ec22b89f90ae2 0x128c5178a3108ae)))) (q (q (q (w 0xf0c4b744a38d4e 0x14ec1e2854092df 0x28be44685d2878b 0x174a518c4fd0bad) (w 0x140c2eb4a3589e6 0x269251cc69f146f 0x28ee17484550696 0x145c28e81bf09c9)) (q (w 0x1aa44d686aa837f 0x15bc51d8a38947b 0x28ee17483b10946 0x28fe00e80210269) (w 0x48a520c5491405 0x290e07a8133007a 0x2ea522c2af05a5 0x48c093809b047a))) (q (q (w 0x43084a478262 0x11844cf400182d6 0x292e51386969493 0xa94526c0450359) (w 0x4cc1468291149f 0x294e15085b294a3 0x21fa52ac4fd1429 0x295e005800d000e)) (q (w 0xb4c132825f040e 0x12ec4db4a5985a2 0x27e622b89f894b7 0x43434c85a50ba5) (w 0x1e4c51d89f90d52 0x10fc222888d076a 0x28ec22b833b0722 0x28ec22b847a94bb)))))) (q (q (q (q (q (w 0x292a52eca5d14bf 0x1aa42ce8391111a 0x28ba530c45708f6 0x29843584a638b3a) (w 0x299619d843e94c3 0x299e22b89f3076a 0x29745338a610d41 0x23424fcca3b13f2)) (q (w 0xcec1bf843f076a 0xeec4ae4a5d88ae 0x140c195836b087e 0xc041fb4a6191a2) (w 0xcb4083887f019e 0x29841da894b087e 0x28ec4fc845714ba 0x2902251c4a30ade))) (q (q (w 0xe2c23d49f9883e 0x28ec5048a5e94bb 0x13fc2eb44a38946 0x28ee46186a89413) (w 0x1a624f8c56d13e1 0x13b42e9468f8d1e 0x298600d815494bf 0x21fa534c1450591)) (q (w 0x207423c4a6b808e 0x29be031813494db 0x29b41e08a1f0885 0x21fa50fc81d05d2) (w 0x10fc22180a10096 0xeac538c3f313b6 0x29d62d185d294e7 0x1aa444685a11495)))) (q (q (q (w 0x292c52e89a49497 0x29b420683c10d42 0x1ab440e82e9143e 0x13742d74a1f8946) (w 0x133c0c889e29497 0x175c00f85750956 0x1dd434d49e3826a 0xd5c30f813913c6)) (q (w 0x11ec1c6838b06b2 0x196446886af0946 0x122443f869912ba 0x18f4086810701f2) (w 0x234421f844310e2 0x11e420683c10842 0x207417484a3143e 0xb440dd821486b3))) (q (q (w 0x23d42d7477585aa 0x81c15282d2903b 0xd6420f8a6c91eb 0x15742e9435985d2) (w 0x287e20f847893c7 0x1aa2536c4bb13fd 0x36c0914a77946a 0x741fb4a798262)) (q (w 0x29f60a1894294f7 0xfca0c1c1830919 0x844169448d8192 0x99412f8a5694ff) (w 0x2a0e06483f49503 0x13f417184bd037d 0x2a1e19f8330950b 0x15fa544c0f90885))))) (q (q (q (q (w 0x14e20c1c57b0306 0xea2545c3d90746 0x26629385250132 0x11141db810110fd) (w 0xab400543a9887e 0xd3c01c8328951b 0x156c34b432986a6 0x134a1a7c6af14ee)) (q (w 0x29c219ac339066a 0x5ea19cc3b50ae2 0x15144614a71830a 0x12c418884a89187) (w 0x28961ba8a2494ef 0x1112547c37508e5 0x16743584a91821a 0x1aa21a7c34f0d52))) (q (q (w 0xc041fa4a938b3a 0x8cc1164a958ae6 0xef254bc291051e 0x11ea54cc4450152) (w 0x136c28f4a9b92ce 0x248e0558922953b 0x4740754a9f877a 0x2a0408ec2d101d2)) (q (w 0x2a6c20684789503 0x11f418687589543 0x11123acc4130ae2 0x11442384aa38662) (w 0x2a9e076827a954b 0xb12554c56b0bad 0x116c1744aab84a2 0x84416a4aad88ba)))) (q (q (q (w 0x2ac60678a94955f 0x20c2559c37508e1 0x472194c3290c0e 0x15ac518460784d2) (w 0x2ade2b08696956b 0x2ae635484f30ba6 0x149455dc5ab09a5 0x110c22283a30646)) (q (w 0x1496228865901f2 0x4ca55ccab90d59 0x8c0bd4abd80b6 0x296a55fc4a9094e) (w 0x2ac1164a5b89fa 0x1ab44cc8ab89583 0x2b0e26282e89573 0x2b1620c840f05d1))) (q (q (w 0x27fe253830f13fd 0x108e215842305d1 0x25d2215c26905a9 0xd043b14ac7879e) (w 0x13144ba47638792 0x2a6421f4ac985ca 0x2b2e07e84429533 0xea4196887f076e)) (q (w 0xd3455d80988753 0x8b20c0c18105de 0x2aee145828f014e 0x2b36172831712e9) (w 0x153a567c9e30d59 0xb9c1ac4ad1847e 0x159434b4ad385ca 0x15a42eb4ad58d4e)))))))) (q (q (q (q (q (q (q (w 0x2b661dd854095af 0x2b6e27182090a3d 0x175a56ec3151509 0x138c52b4adf8a12) (w 0x1aac25d848695c3 0x15a42c48a250a72 0x2954243458987f2 0x295a571c5690a72)) (q (w 0x147c30f820f15b6 0x152c236837106ee 0x162451286ab15c6 0xd3c56289f507f2) (w 0x1a822c4cab9076a 0x1a8c2c489f593fa 0x28961da8a888b13 0x1ac4228865913ea))) (q (q (w 0x162422486a31572 0x14e426e89ea8b13 0x27a425d849b0d56 0x1ac4354834b0622) (w 0x2a262b483ef0892 0xce422489eb0b1d 0x27ae35884dd0ad2 0x296c56dc34105d1)) (q (w 0x163c2a48ad505ee 0xfbc54489eb0d56 0x16fc2b48339076a 0xd3c55c89f50d52) (w 0x167451a43398b12 0x28cc35445898d52 0xce42c486b093d7 0x162608181328673)))) (q (q (q (w 0x2ae4251842511c5 0x1ac2519c34f0672 0x28cc2c785431476 0x2ae42b484a3084a) (w 0x11f2519c339069e 0x16c4514a35884a 0x1ac45498a329477 0x13cc51586a69467)) (q (w 0x259c3548a850b3a 0x128c5698a330d56 0x28ae35883391572 0x1094515844908f1) (w 0xd3c19c8ab90946 0xd3e03481328673 0x28ae28182fb094d 0x187c519c0f9069d))) (q (q (w 0x2a2609e81470cb2 0x2a4e1b3830f13dd 0xfd255cc32b1531 0x1a6a3bcc2fd0ef2) (w 0x1e7a25cc36d0972 0xce451c479f8802 0x2b8e2d086889473 0x28e4572c6a70d52)) (q (w 0xdb255bc6ad156e 0xbec3f3877914d6 0x2b9e556844494d7 0x2b92574c0c312b9) (w 0x1ab455b85530ad6 0x29ac05283f495d7 0x5ea535ca1705f6 0xbec281836d0036))))) (q (q (q (q (w 0x15545174aed8316 0x2bc62a2882c95df 0x1abc2aa857315c9 0x2b9655b86ad15d6) (w 0x145c52c849d0971 0x16b441684db0526 0x1514544863d0baa 0x13c435386ad0d62)) (q (w 0x11bc23683711342 0x2bbc35483390d3e 0x223c55b86af0d5a 0x26643518aeb15ca) (w 0xcf44cb449d8d5a 0x20b653186a88973 0x150c54547938f26 0x1dbe35385570ede))) (q (q (w 0x27aa4ccc5490a71 0x1ac451c876515aa 0x28e619f851693d7 0x6fa467c381119d) (w 0x13fc1748387098a 0x26761c3899c898b 0x1a2252cc3b907e5 0x2b82344c6a90b3a)) (q (w 0x14740df854b031a 0x12ec50185970a2e 0x2a2e19587e694c7 0x2ade1b7804b0265) (w 0x27ac19c8a090d3d 0x1a2e19f868a93d7 0x6fa56ac2330451 0x1a2c0c44ae19472)))) (q (q (q (w 0x1a2e34486b08313 0x27ac2b786a70aa6 0xe04262449d893a 0x2bb2262ca4114c6) (w 0xbec51584b10f0a 0x22342cd89e293d7 0x21e043803493c7 0x1a9c281857313d5)) (q (w 0xce434f848913c6 0xba24f5c6ad0d46 0x12c418b801f0752 0x28ac5398a6b07ea) (w 0x1a9c281857305f6 0x27ac1fc848913c6 0x1ac422886590892 0xce434f86a3093a))) (q (q (w 0xecc22143a98d5a 0x15ac25d8abe8767 0x25741c3886293c7 0xeac1db84ff05d2) (w 0x111419584430752 0x1124228865901f2 0x127435883390d3e 0x2fc09843a98d46)) (q (w 0x1a842af83d910c7 0x3e422183a30752 0x114432c86ad0892 0x27ae35186b1093a) (w 0x166c24184f10a49 0x1a8c24e84490d52 0x223c55a8a2e8a4b 0x157c29286a713d6)))))) (q (q (q (q (q (w 0x1ab42cd83a90d42 0x28921d4c6a30d62 0xea422886590892 0x1496351849d0d62) (w 0xeec56549eb93ea 0x12f450284ae93eb 0x21fc17482ff070e 0x110c197832b0762)) (q (w 0x12f62b78503088a 0xbfc281895d06d9 0x20b425e810110fe 0x19641d489f513d6) (w 0x112435186b108a2 0x1e1419c869f093a 0x158c34447858d46 0x149435087850d4e))) (q (q (w 0xc8c51e46898d62 0x1a7c3588445097a 0x131451744bd8672 0x12f408186990b3e) (w 0x1484247850302d6 0x196419c869f13ea 0x112435186b108a2 0x1a9a25ec569093a)) (q (w 0x17dc4fe84bd0d16 0xfe444783fd1062 0xea429286a10d12 0x1a94358844b089a) (w 0xea624e86a30d3a 0x15cc1fa80a5142d 0xc6c3bb44bd85f6 0x41c4ae44c5894e)))) (q (q (q (w 0x1a262b58a368a4b 0x28da345c16b09b1 0x2ba409846a58ade 0x18f43bbc0f90fea) (w 0xea419c869f1512 0x127435884510cb2 0x1db454143a98d46 0x1db6079812e893b)) (q (w 0xfba3c2c45908f5 0x1102416c2f10772 0xd9c1b583df0a4a 0xbd43d384570656) (w 0xce434f83a915a6 0x21b457786ae87bf 0x1ac42cd83a908ae 0xea456982f508f6))) (q (q (w 0x6fa292c3390d3e 0x2b4c17a83590636 0x27ae22b8ab886b3 0x2b4c1ef852506b2) (w 0x148419c869f0752 0xea456982f508fa 0x1e4a1efc3390d3e 0x1a7c212841306b2)) (q (w 0x128c17186b10672 0x11f41d483df0d5a 0xce434f8ad305ea 0x139c56743598752) (w 0x1aa42ce85030d4e 0x1ac419c869f06b2 0x149622b8a9887bf 0x4d23c9c86d082a))))) (q (q (q (q (w 0xeec3b780bf12ba 0x104c3578a0b0d42 0x175456983f9084a 0xd6427f8503090e) (w 0xf7c25183390d3e 0xbc41f7476f8752 0x1dbc24c89fd876a 0x1a9c2ce83df0946)) (q (w 0x175427385030d52 0x1a7c1d486b106b2 0xf3c17443398672 0xba41a3851686b3) (w 0xf7e2b685d68753 0x1ac224cc21f11b9 0x1aa619c86a78bba 0x21b420f84571535))) (q (q (w 0x176435586af0edf 0x1aa435186b10bb6 0xdfc43646a98672 0x1a9c23e86a2940b) (w 0x11e2353c6a90672 0x28be4b38a2588aa 0x17742ed86a30d56 0x1a9c35483390d62)) (q (w 0x1a9e13385968673 0xb44354c3cf15a1 0x42c09946ab8b26 0x153a531c061147b) (w 0x29ae2c8854f8796 0x29ce2e285bd0b5d 0x2a0e18d8191099d 0x552544c5bd08dd)))) (q (q (q (w 0x111255cc01f014a 0x13cc35c49cd939a 0x3cc4074abf8d86 0x2b3e08686b29597) (w 0x2b4e32d89830d65 0x18fa4a1c4511285 0x9743644ae58f1a 0x2bae064863e95d3)) (q (w 0x2baa576c04902ad 0x11ac36488170816 0x2bbe0ff81e295d7 0x11ca565c0f51595) (w 0xb1a579c40108ca 0x167446a4af583e2 0x2bde0f582c691ab 0x2be6230845f05d1))) (q (q (w 0x111a53ac55d14e9 0x2c4074afb821a 0xddc3104afd801a 0x2c06081828e95ff) (w 0x1222581c4f30d85 0x12aa582c4a714aa 0x15bc3bf848903ae 0x13c434b86c1160a)) (q (w 0x139c361888b09ea 0x1ae4187831b05ca 0x75c5384b039606 0x2c0c36241d78036) (w 0xdb2538c6c309d2 0x1ae427a84e70f9a 0x2bf2581c6c309e6 0xf0429c4b05800e))))))) (q (q (q (q (q (q (w 0x1940f14b078796 0x2c2610181e080cb 0x203a585c1f703c1 0x15cc1fb80cf019a) (w 0x41c0618136961b 0x2c3c3c5880e961f 0x2c4455484349623 0x1f343bd832f161a)) (q (w 0x1b0427a869709ce 0xba41e0838b09e2 0x2c0c27486c50702 0x1b0c27986b914e2) (w 0xba41e08870886b 0xdac3b18a710702 0x1b0a581c4e700e2 0x2c0e58186c509d2))) (q (q (w 0x24fe49f817d03c9 0x1b0a581c32f1605 0x2c0e581869709ea 0x110a292c52505d1) (w 0xf241e08b0d820e 0xbfc4078a7105d2 0x2c0c21a84f10d82 0xeec21f4b118d86)) (q (w 0xb9c19584570a4a 0x203c17d8a711622 0x1b0c27886c105fe 0x262a292cb03086a) (w 0x22640f2498b8792 0x2c344074b1183c6 0x1b0c27886c105fe 0xba41e084351606)))) (q (q (q (w 0x10fa589ca710656 0x2c4c58ac4450152 0x13c436082ff101e 0x2c0e58184350d86) (w 0xf243b18a5b0859 0x1b1453885251606 0x13c436082fb09d2 0x78a292c4350d86)) (q (w 0x28fc1814a5b8406 0x1b0453885d70ae6 0x10d429286b909ee 0xf04221443589ce) (w 0x1e41b645258792 0xc3c0108306947f 0x2c0e05288c694e3 0x1e403680730fa2))) (q (q (w 0x4344a98133021a 0x2c4e3b882b90f1e 0x2c5e243853f0ae9 0x2c660848105101d) (w 0xd3a58dc38d08f5 0x99416a4b1d9596 0x2bf2590c20b163f 0x67257ec2af055a)) (q (w 0xbac183856b15d6 0x12c4df836f0712 0x2fc06186bb101e 0x1a409981350f7e) (w 0x2c7432d813d0c7e 0xb42183c5d50aa6 0x2c76156838984be 0xc1a591c2051489))))) (q (q (q (q (w 0x28cc32d430792c2 0xc1e183863f027a 0x203a592c2270519 0xdb44df80a10042) (w 0x17540348133026a 0xc1e18386bd071a 0xdac1b6833d11b5 0x12dc36048db8baa)) (q (w 0x12de27484f10d8a 0x5a593c2ad05a1 0x5e0468091031e 0x24ae20584011255) (w 0x2ca615782ad1609 0x26ea595c4a502f9 0x65e04a8197063e 0x2b62596c18b02f9))) (q (q (w 0x14ea56cc80f0f3a 0x77a597c2250a96 0xa8c5824b3182ee 0x29c1454b33854a) (w 0x19c57f4b35851e 0x15a57fc6970f9a 0x2cde09181250382 0x2ce636283790c41)) (q (w 0x26fe05089bf101d 0x2cee12f82651609 0x175a179c2f305d1 0x2b1c2c74b3d818a) (w 0xfbc55c83f4958f 0x28c00c8158967f 0x2d0e1e484429683 0x111a44bc257112d)))) (q (q (q (w 0x2d0c1744b45820e 0x1ffe06687fe9687 0x16ec5a3c2570589 0x92a5a4c2970ba2) (w 0x33c3ef4b4b84ae 0x2d3e0518158969b 0x111c22283c315b5 0x5940d74adb861a)) (q (w 0x2d46588893f02fa 0x150429c82350451 0x24fc0248b5096a7 0x7940248b1096a3) (w 0xdb43d883f496ab 0xbf43f5877b0f63 0x33c085894685fb 0xfa43ff81350266))) (q (q (w 0x1cc470894696af 0x2d661f48b5700da 0xfdc1f9830f0609 0x2d761da854096b7) (w 0xed429c82350a81 0x2d7c114854096bf 0x141c5ac4b61876a 0x6a454b4b59967a)) (q (w 0x17242e88b4a96c7 0x2d960f88a2c9697 0x2d9e0858107128d 0xb125a1c94b1685) (w 0x2da62e885bb11ce 0x7925b5c16d049d 0xbf25b6c15702aa 0xbf62838079019e)))))) (w 0xdac17d804d127d 0x2ada5b7c50706da 0xab780de 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281160218219458583758716934),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(11,7674741834561635860620),(20,136127569817955574348880391086603411529738),(24,954875282531164297),(50,8781442908838572466311),(67,7379494858986439647366),(76,836884343148369394202361643092),(88,131406740594783),(98,16577724511),(106,106115355795602),(107,16040878255),(140,121508115734677),(142,8154433764214355206280),(167,2170465435547780508135207559380998),(170,91819019944070),(171,94018043199622),(172,98416089710726),(173,124804368777350),(174,14905419600110310195234),(175,92918531571846),(176,95117554827398),(177,99515601338502),(181,194621209362531),(189,95668787273862),(190,126455112851590),(191,12885680192),(192,1213336651434722115686641546041782171391232590902872426775642896982088),(193,7301984406539018407394448899768392),(196,74962293218733705947341000),(203,8597119583838369095820),(206,4353868498943659786262),(209,8596759265629327753272),(213,102266259734699),(214,95669055742090),(215,102266125508746),(223,1085498367650955468),(235,11879637135),(265,8818327372738400362545),(276,102266662445202),(277,133053390684339),(278,133052988022930),(312,7785075503138941591650),(314,136351858401432),(368,14794739153262386675778),(377,1040448076048335047),(378,123709286916303),(380,8486186851289478258712),(382,1108003719726096519),(387,1112502917145215009),(400,1013423729169449105),(404,149741855744630792542147543385095925186626),(410,4501501008774590865485),(412,95663820357678),(423,13892796561),(428,134705007132872),(431,123159127605343),(432,37782879894063338901184538),(452,106115490029721),(463,596759038729692485308101558416),(468,72846562326917117336223944),(473,120960574505107),(482,1108019114164265138),(490,14351864145614343323654),(491,135797337145398),(495,16712057047),(498,33248374904215516744073233),(500,123159665295455),(529,136903761952921),(533,136902151110809),(536,851282596570955932),(538,14563532854),(576,36573806500493921026777110),(578,562985691509096496),(579,1884387),(580,1982691),(582,1108004270019068057),(586,35667370430758769427669039),(587,1695883),(588,4353949547791886106646),(590,1108003719524958361),(593,1094498417932353582),(602,36574175471427834958241839),(603,65289632116534790530621494),(604,121510599155912),(606,1040450275608486035),(610,614092617278964055144870387910),(658,14564368538),(660,8966027431620168048774),(679,134706416525492),(708,12550643854),(758,71939572733228475556675718),(759,117657945956491),(760,14942159955973048975366),(761,14315123789751604543522),(762,15089887040847405711394),(763,3187043),(764,14942313105852063088706),(765,14765154446),(766,1035908187906162790),(767,2028448957264014187361744988487686),(768,1089951383434608754),(769,1080944184179867760),(770,15052993570294320398402),(771,9187473962985214648456),(772,3187027),(774,702641815480746012),(775,1116972981198831736),(778,80273610948714),(779,544971292731129894),(782,4169256927072885227558),(797,684627416971264024),(811,3579091736498079719449),(825,309521584070567438007627341874),(827,1008886590477164598),(829,1116998823077904536),(830,117661569466463),(831,12885958753),(833,977398780709625990),(834,1008927826727501980),(835,73451099055210529446862992),(836,16711999695),(837,876498424257900584413914808362),(839,102266258841646),(841,810746350761476242),(842,4612113896130075885600),(850,16309346511),(851,9187586561773535764649),(852,134706416558269),(853,75264709159087551580479672),(940,133605764030665),(941,8264925050529462878257),(942,864786795631353905),(943,508960089509019718),(944,126457662546031),(945,14832836817),(946,131956831797359),(947,38688024583651682209234961),(948,35667370426252419142180911),(949,4169392038360845123601),(950,86321730314382),(951,136905372737753),(952,11677474879),(953,38690127764709004070862910),(954,8855306451275415355536),(955,113809990819886),(956,74357719529374510963351687),(957,113813011087535),(958,119311240405195),(959,8781627576767011668110),(960,116562259992721),(961,33249260347934903160397866),(962,15101198493),(963,38689795484596856347287584),(964,1204366),(965,10268819591),(966,4169401061505165893649),(967,12482781247),(968,131956831281259),(969,9187568543526802849994),(970,16644751479),(971,16644882551),(972,33249407921889691860066318),(973,38690090776634818042658848),(974,1094477525801844870),(975,35666890770368059538858009),(976,136355885252793),(977,963853893275631759),(978,1108003719860527254),(979,123709622509772),(980,4464621029226829250616),(981,75264709168105197135397064),(982,102266997989522),(983,6604465837232668205078),(984,4990062086944559027944035955425422),(985,15101296794),(986,851266649557827642),(987,963883579619401744),(988,123709018415257),(989,132506252411087),(990,15973802199),(991,14429659278),(992,14429667481),(993,84672663699510),(994,12953518253),(995,13892968602),(996,963850593868234838),(997,12953493680),(998,78620316319790),(999,9187586552975295127721),(1000,657604169670508590),(1001,4722659249834732945440),(1002,132506252411081),(1003,837755852756664378),(1004,123153960140865),(1005,80273610948732),(1006,864771402066083904),(1007,1008886590141939808),(1008,837749804301860922),(1009,869296995013394588),(1010,1013426478418354380),(1011,1040449725382910154),(1012,123709890896079),(1013,9076766473647597731975),(1014,133605160050886),(1015,8264798949191549976654),(1016,8265105195616082903135),(1017,118211057508499),(1018,1286286),(1019,135797740027990),(1020,6825826766117115576342),(1021,1080970025589129360),(1022,544999333096251417),(1023,14429610126),(1024,16616688732438838669006218255830958086),(1025,136355885326525),(1026,95669055742107),(1027,10335953035),(1028,4169401061505165950993),(1029,977380085656101010),(1030,117660630048832),(1031,80273610948662),(1032,106115489980589),(1033,1117010368217661497),(1034,8322474071),(1035,1117015867252219958),(1036,1117015865775882297),(1037,113811198787734),(1038,58337459774754462762958956),(1039,13892796555),(1040,13893066891),(1041,133605160050838),(1042,869293696008290350),(1043,7121294494496553648182),(1044,1071970522580246698),(1045,58337533818464525743546426),(1046,74357903996815247991709843),(1047,963869287847886934),(1048,14315123807345938333762),(1049,98967590600828),(1050,123709622001783),(1051,11745312907),(1052,7084238848719030050874),(1053,10336018579),(1054,12550611091),(1055,103366643761291),(1056,9113529338161618075786),(1057,12550586510),(1058,1008923976758190138),(1059,864771402401169472),(1060,6825826766117115674646),(1061,529875212224760240690902196250),(1062,96217603424395),(1063,864786790262235191),(1064,105562713473087),(1065,136352327721024),(1066,16510476463),(1067,1085473625686343855),(1068,2015343),(1069,684625763676569624),(1070,1228947),(1071,4722803382616874156064),(1072,136352327803005),(1073,1261591),(1074,1013424823445880910),(1075,9187528005075795230806),(1076,136354475286653),(1077,74357830308926940444483753),(1078,136904298930380),(1079,132504104698029),(1080,120960373612683),(1081,85766269542459),(1082,8929061886975671803965),(1083,430850286242682140104818278432),(1084,85769021038653),(1085,927847083804196911),(1086,927847088032440384),(1087,783706608773414958),(1088,968379483135492160),(1089,927821796849270862),(1090,8781492448984833310859),(1091,74962293218737005958398120),(1092,16107036775),(1093,1085498366644265136),(1094,16107552879),(1095,9150548926544216793134),(1096,123156980162656),(1097,9113727496545490886798),(1098,38690238458686994794610744),(1099,28714386540300845317300241),(1100,102266461053066),(1101,1008891537944264800),(1102,15101296841),(1103,8781690624962771140743),(1104,4611978786491785805853),(1105,1532046),(1106,6161743979463638966294),(1107,36876480528639309231087642),(1108,117661636952203),(1109,35667111987164711735386134),(1110,12617998514),(1111,37783433377478385054007338),(1112,1085498367650693292),(1113,36574359754197344006119446),(1114,8892402601955956195497),(1115,11208343687),(1116,14429667475),(1117,8117490733172097663130),(1118,74962293218733703799603368),(1119,14429937817),(1120,3948031106177191690254),(1121,316950433490470860305430569052),(1122,38690090871222504912248857),(1123,115462546604170),(1124,945852139351171210),(1125,11476877451),(1126,4280162592940209168439),(1127,132505379938511),(1128,963883581632667694),(1129,1035951073422786655),(1130,4722929494952654897212),(1131,135804115370086),(1132,1117028512710705267),(1133,74659323799481612492202126),(1134,4353697344013394558998),(1135,102816753819802),(1136,1761427),(1137,128108205899977),(1138,123154832556090),(1139,1116976274834137143),(1140,33249407921889691792883726),(1141,977373487780929670),(1142,9076811512942943707286),(1143,842270998531358858),(1144,2028404384168011861222355525255174),(1145,135797739929686),(1146,132504104689837),(1147,12550815914),(1148,8781587041617827709063),(1149,10335936647),(1150,36876480744837932821069866),(1151,1116998267818156087),(1152,37783433413511580656222258),(1153,6309335946452093329434),(1154,1089994268951330911),(1155,14429569159),(1156,123159127515190),(1157,4243179011357081419802),(1158,33249260347934903093248014),(1159,14765670587),(1160,554661822215434069496056717367),(1161,1654931),(1162,13892763783),(1163,67706118485021866007650355),(1164,8744333220418295660604),(1165,3800457151388492054542),(1166,33249260347934903160397838),(1167,38690090632502035633012768),(1168,1071952928111419431),(1169,116011027513491),(1170,35667554709024130099240998),(1171,9187577545777181294729),(1172,136905774252086),(1173,1112442440247590937),(1174,36876591447815424003498039),(1175,1400971),(1176,34156212967058508525740046),(1177,37783433413511580656353362),(1178,35667554709024130099240982),(1179,32342566131844918475612174),(1180,120960373448851),(1181,34760565345026766501437466),(1182,1071960626908471438),(1183,71939572701685683831554182),(1184,8302003222551595630742),(1185,37782510954694209209368605),(1186,9113529338161618182286),(1187,8265069166818728394847),(1188,14832722062),(1189,14094540954),(1190,4169392028464300826638),(1191,12013748371),(1192,6973445756352802979872),(1193,1532054),(1194,4665508868241111789130602829438990),(1195,35666521691354353029759001),(1196,15101264079),(1197,1085491220020134095),(1198,113809252540462),(1199,10066968622),(1200,13892788359),(1201,614090802156006471751007666320),(1202,8006823787225169404044),(1203,132506252378321),(1204,1080981572138434655),(1205,1080959577744744497),(1206,1080943079768596527),(1207,1108019114164330709),(1208,15101264077),(1209,1117016417008984216),(1210,9187586567272167833812),(1211,15101305032),(1212,10403078286),(1213,74962477708690242424701106),(1214,1108019114164265114),(1215,7896134285344537362527),(1216,9150449786876590481433),(1217,4722659249284238802973),(1218,1035941169227751463),(1219,133605092835482),(1220,1040449725315760270),(1221,123709890961608),(1222,7084252354570109820987),(1223,869297544030929050),(1224,38690090871222506590363704),(1225,316949224417054773988259455001),(1226,1108003719927357575),(1227,121510599164104),(1228,9187586567821520969938),(1229,1121531563521802409),(1230,8892402618450711232713),(1231,123709823754385),(1232,38690127778220902934364222),(1233,9076870067984033980582),(1234,120960373604556),(1235,4464404833902378024992),(1236,15906611372),(1237,36876591438814822623879230),(1238,563012083009732682),(1239,9187564047074940551344),(1240,1121530463204991160),(1241,1013429226861822105),(1242,123709622419609),(1243,1085498367651061968),(1244,72846562326914918312706221),(1245,62871522110316104501043340),(1246,1040449725517127830),(1247,71938761044935444219871286),(1248,1071971074416623761),(1249,13892763793),(1250,4847926741932472767585087111266336),(1251,84672462856331),(1252,38689205319405182030258208),(1253,4888650045273050147465160106459206),(1254,61056436064227560790884384),(1255,35667112131297494145032214),(1256,38690238350587407785787421),(1257,106115422945437),(1258,38690238445171796456489019),(1259,9187586568370404130969),(1260,13624361099),(1261,1108004270019068039),(1262,1071971074416656519),(1263,6825871834553210798184),(1264,38690090871222504845139993),(1265,75264524673637914204553384),(1266,1112521613071884457),(1267,15101296729),(1268,74357424381469331744735432),(1269,8929237559253554290893),(1270,115462278439051),(1271,71939572733229025648525512),(1272,75264635363109005894017224),(1273,1121520017039089872),(1274,133605428011155),(1275,37783433161279211439538218),(1276,9187573055923462873301),(1277,130307229155533),(1278,9076892577736236327113),(1279,609138438975003871660796985550),(1280,74357719596934552620417159),(1281,1121530463808970968),(1282,1121520016837714127),(1283,9187586561773535928531),(1284,16510755023),(1285,9150693079674101858514),(1286,837765192430837806),(1287,15101239504),(1288,106115422896285),(1289,1466515),(1290,16309403879),(1291,9076838534540707905743),(1292,9187564047075276284112),(1293,37783433399998032659595326),(1294,1228939),(1295,136904298954965),(1296,38688024583651132520529945),(1297,4722803380417381130272),(1298,15101264085),(1299,38690127728669760617431095),(1300,38690127728674708889518135),(1301,9076843046387410723023),(1302,4722929468561154244640),(1303,132506252411089),(1304,16510755047),(1305,13892821137),(1306,136904298856649),(1307,16510673103),(1308,8892402627796627202251),(1309,1531919),(1310,1163403),(1311,1071971074416623791),(1312,9187573055923462799573),(1313,120956816359563),(1314,106114684657821),(1315,8117522241875204046988),(1316,123708816728209),(1317,38690238463189494776291388),(1318,95669055742095),(1319,7121294495597475487887),(1320,869297544366506138),(1321,38690238463185095320150045),(1322,16309428455),(1323,810743601982406702),(1324,9076892577736235860115),(1325,8892402596457726746766),(1326,132506252443855),(1327,38690127764709003466760254),(1328,91819019985034),(1329,1187979),(1330,120960373629133),(1331,1121529912979284173),(1332,38688024583651682276286481),(1333,75264709159093598961467572),(1334,5050929130655156665074382561460424),(1335,10067517575),(1336,1035947225669755031),(1337,563013732343996476),(1338,38689869474257676955795515),(1339,9076870067985174831270),(1340,8117544759873340907660),(1341,9076766473643772469383),(1342,3579091739248066830365),(1343,132504104698001),(1344,547234786479624204836165189678),(1345,1117024664621359281),(1346,132506654998729),(1347,130305953980554),(1348,3579091739248066813984),(1349,1040449725382910157),(1350,7121294487350735511691),(1351,38689795628729638756933664),(1352,14765605051),(1353,71939572746743123132670154),(1354,1040450275608019079),(1355,1089973925570625682),(1356,1089992070465749194),(1357,132506252443860),(1358,1085495067505197165),(1359,8929188018558074314926),(1360,132506252443863),(1361,990905181410640010),(1362,38690238350587407248916509),(1363,5719040136093387677746),(1364,16712057063),(1365,6825871803763126665248),(1366,14832697501),(1367,132504104665233),(1368,127008090284167),(1369,38689795628729639025369120),(1370,16712081639),(1371,130855776862347),(1372,116009685147786),(1373,1089974476467503274),(1374,1261583),(1375,13825335350),(1376,133055068405939),(1377,1121528814004502732),(1378,136903762043084),(1379,9187586567272167874776),(1380,9187586567272771813577),(1381,86322065752118),(1382,9187586567271094034633),(1383,10402349110),(1384,134706416484541),(1385,56220806572727744059539488),(1386,103916332540050),(1387,16712098030),(1388,74357904041835846471565366),(1389,114912522723482),(1390,132506655072457),(1391,1108017465165201582),(1392,1085498367650955467),(1393,38689980177242316977455166),(1394,45943350546417413804965905),(1395,111064097464474),(1396,1116928445541433369),(1397,1116975727226069046),(1398,94018647244934),(1399,8781519470032237764750),(1400,4722929499351238279228),(1401,4722803379867624931353),(1402,38689795484596856615600145),(1403,38689795484596856615723040),(1404,123709890822301),(1405,14094516411),(1406,7121294485150973870134),(1407,644068078464188462),(1408,103366643761309),(1409,927826195768303754),(1410,98967590600758),(1411,1108019114164297941),(1412,8892402596457995182222),(1413,8892402596458196713614),(1414,14765670547),(1415,10268860558),(1416,8781487944834846146698),(1417,4362592310),(1418,14765605011),(1419,74962514606684188628893874),(1420,102814740168758),(1421,123709823770769),(1422,106115020071065),(1423,106114684625049),(1424,106114214731921),(1425,106114483200145),(1426,1094478076094660755),(1427,106115221594269),(1428,869298643206905910),(1429,1112498520643133574),(1430,128108541042822),(1431,9187586567821520756917),(1432,8781690607368437842089),(1433,869298644482064438),(1434,103366643761299),(1435,66498447057536491931697290),(1436,1080943080842584118),(1437,869296444452053046),(1438,15973744735),(1439,9076770979995400331402),(1440,98416425296010),(1441,119311106113690),(1442,14094516371),(1443,38688024583653881769361433),(1444,28714386558319641873326105),(1445,3505174138220519301142),(1446,8265109701964690702432),(1447,98416425255046),(1448,589328979572258664293644484742),(1449,9076892583233458749586),(1450,8781487944834846253198),(1451,123159127900255),(1452,15033819231),(1453,74357424376962983069401222),(1454,1108019114164281522),(1455,1108019114164281525),(1456,9076892583233794293906),(1457,8929066401023344656523),(1458,38690238422629056958955537),(1459,1008919576631623775),(1460,74959009054183119290556448),(1461,6161743979463571816470),(1462,8781438389294415822982),(1463,64987437582162320977649798)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573951,get4 s2573951 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573951 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x129c258818b02f5 0x2d2609d8b4896e3 0x260e0f4813f1305 0x226a5b9c1450ed5) (w 0x95c534489b8216 0x16ec09880c30c92 0x1d43f786bd0ba2 0x1a431581e90696)) (q (w 0x1fbe0998b590d46 0x192244fc503113d 0x1d409a80c71692 0x3e444d86d50cca) (w 0x1fbe3f786bd021a 0x199403189830c55 0x43407c8b670daa 0x260e5ac86a30b76))) (q (q (w 0x261c48289171695 0x19244a38047008a 0x33c06480cd1212 0x2d5c4c18131017e) (w 0x8b23f7c7ef07d2 0x245e14782910546 0xd7a4c1c79906bd 0x1ca42eb84fd12aa)) (q (w 0x2d6435180c50eb6 0x1b54030890900b6 0x1140238987122e 0x3345ab80cf128e) (w 0x1fbc37483e90262 0x17342e8898292ab 0x1b544aa8b590d46 0x11c0228987122e)))) (q (q (q (w 0x4c406780cd128e 0x1ba45ab805b07d2 0x24dc48447ef8fde 0x1ca42eb84fd11a6) (w 0x16c5ac86a30eb6 0x2d9c031810d0daa 0x7345ab87ef018a 0x1a8c2e685d10342)) (q (w 0x43436a805b16b2 0x1d6e3938b570fde 0x2d6435183610e5d 0x23943fa866501da) (w 0x111a3f7c1330e4e 0x4c40528b3d06ca 0x1bc03a87df1136 0x1f823adc75b0fde))) (q (q (w 0x17f452881731182 0x257428181590c2a 0x4c400c805b00de 0x13f4498870c8fdf) (w 0x17440d0891b11a6 0x119c5ac869f0b9a 0x245c368835f0eb6 0x220c03080450c4e)) (q (w 0x1fc44c386770fde 0x119c5ac8447014a 0x4c400c805b0eb6 0x1c1406689468fdf) (w 0x643f78365008e 0x1d6c23384650262 0x19dc49d835e8fdf 0x741fb83b5120a))))) (q (q (q (q (w 0x1c1434f8b670da2 0x119c2328b59018a 0x41c08680ed0eb6 0x25321afc7ef0256) (w 0x1f8430a86030342 0x1a403a84ff001e 0x42c083835f12ba 0xd7e02d87ef021a)) (q (w 0x1a7e08687990fc1 0x32431d88970ced 0x18540a5869f0262 0x17444ae800f0fe2) (w 0x1bc02d875b0b9a 0x84c489807500d2 0x119c5ac806906ca 0x1a7e1af817f0eb6))) (q (q (w 0x85c10f82910da1 0x1144c38b4b120a 0x220c33b8645008e 0x4c405f80190192) (w 0x1c14470835f02fe 0x1d6c23284670d3e 0x50c14b89c48cef 0x2d9c368866100c6)) (q (w 0x1a7c33b810d01f2 0x17442dd835f02fe 0x2cf43ad846716b2 0x191c066863a86bf) (w 0x1a7e17d84b08cef 0x4d23f7c8130591 0x22ac38c47f186be 0x17242e88b3d0a06)))) (q (q (q (w 0x11945ac86a107d2 0x6843c148978eb6 0x140c422871b0e32 0xb542eb810d03ce) (w 0x174412889110266 0xfa41af80c50b9a 0x1d6c2328b590d42 0xfa605f80c7112e)) (q (w 0x21161b78adb06d5 0x28f43e483e90d75 0x1fc41af875b08ca 0x684485860087d3) (w 0x3b408687e116c2 0x203c0ad81330c2a 0x1d6e0678a3d10fe 0xfa244bc2f705d1))) (q (q (w 0x2d6406287f10eb6 0x3161af878906be 0x188a1afc2fb16e1 0x7ac51043e983da) (w 0x26243d889bc8eb7 0xbec25747b185f6 0x1fc60d08278895f 0x230600d801d0961)) (q (w 0xfdc1f982f71685 0x41c052813685ef 0xef41e1844491a7 0x87c33948e593da) (w 0x24161e183bc8ce7 0xdb2484c1730e49 0x13fc1c381bf0622 0xe1e25d84a8837f)))))) (q (q (q (q (q (w 0xaec10c829b04f1 0x22ce06088b28433 0x225244fc075113d 0x11ea44ac5c90b76) (w 0x31423c890b940a 0x5e00b83209223 0x23c2190c0f50265 0x149a027c04f00a2)) (q (w 0x1462e185c90906 0xd4a478c5db13a9 0x213c35a491385de 0x179c54747718ee2) (w 0x242648486bc909f 0x4c23cfc5670f3d 0x17a43a8491b81ee 0x24ee1da8538926f))) (q (q (w 0x27da4a3c10d051d 0x1c300494d8b3e 0x7cc00349558016 0x6d40d7498383f2) (w 0x2c00387e0938b 0x27de15d87e093ab 0x4cc063806d0fa2 0x4d2534c1c70262)) (q (w 0x2b6e0638a8f80e6 0x42c4fbc9f7101d 0x2d0e5348adb167b 0x28325a5c1071075) (w 0xaf434b4a0d857e 0x5f2413ca0d104e 0x2d5e0f081dd0a0a 0x1c0ab815503bd)))) (q (q (q (w 0x1b45ab4b598016 0x56447b4b678352 0x20f456d8b6702ae 0x2dc628389a496cf) (w 0x7840ef804314c1 0x2d9e1328b6694c3 0x2ccc15282bf14ad 0x99412f8b6705a6)) (q (w 0x2d9c41382d296cf 0x29a641d8a68904f 0x41c5b38b43104d 0x209e5b3882714d2) (w 0x1a5a534c00d13a9 0xaec15e8b3b03e6 0x4b40ea8b3496cf 0xa225bac0c3020a))) (q (q (w 0x4cc0ea806d02b2 0xb2c0868b7515b6 0x2dd64138b671056 0x295c5bbc1b3128d) (w 0xafc5bb8b3a96f3 0x2d9c4158b7516f2 0x99412f88270596 0x20ae59a8a60904f)) (q (w 0xa3a59ac00d16b1 0x2d660d2882b9056 0x2d9e29d83c50f41 0x77a5bac0730fb9) (w 0x2b6c41c4b798a02 0x209c3b886b50576 0x1b40398162904f 0x2dd60368b749073))))) (q (q (q (q (w 0x78c0d3807302ad 0x2dee0fb8b790a02 0x2df608281090fb9 0xc0a5bfc37708e1) (w 0xaec35a4b8194ee 0x1bac17786e69707 0x2e0e5c186cc970b 0x77a5c3c2370515)) (q (w 0x4da5c4c18d030e 0x1f440994b8b80e6 0xae409880c70186 0x2e1a5c6c827056e) (w 0x61c0ee4b878462 0xad45674b8f831a 0x209e5c68827056e 0x2b3e1bb837d0e19))) (q (q (w 0x1b5408481050fbd 0x2e4608587e0971b 0x14725c9c0d70a75 0x9c0274b9592ce) (w 0x2e5e28285d6804f 0x27da3c7c78f1705 0x2c125c1c07300da 0x2d5a4eac9d50576)) (q (w 0x33c59e4b99916e 0x4d409980cd167b 0x1cc47087d09737 0xaec15e86971736) (w 0x1cc0c3817c9737 0x5aa5cec1e103be 0x4ca308c5f50c22 0x1244494b9f928a)))) (q (q (q (w 0x33406789f71743 0x2e0a4fbc1350266 0x27de4fb8ba391c2 0x22e25d2c5710bad) (w 0x33c5c84ba781e6 0x2e8c09a8133019a 0x2e6e5cd86b3141a 0x2d5a5adc3b916b5)) (q (w 0x41445c4b8f971e 0x19c036800e9173 0x33c5c54ba380e6 0xedc46487fe9717) (w 0x6a40868b8b02ae 0x98413380068fff 0x2dd415b87d09193 0x2e6a5d4c1c700e6))) (q (q (w 0x228c5cd4bab8ffe 0x2ebe0868b9a975b 0x2ebc0988b4f0521 0x2eac5d6807300da) (w 0x4345c54bab9736 0x2ebe2568508975b 0x21fe43f82bf101d 0x2ec631b85450c65)) (q (w 0xa3a5d9c0cf12a5 0x2ed60848133008a 0x2e6a5dbc4fd090d 0x14a41164bb39766) (w 0x11c41388df0522 0x4240988133008a 0x22e45d58bb310fe 0xafc35048df9736))))))) (q (q (q (q (q (q (w 0x2d041464bb38d76 0x17c1a94b418266 0x2a262e88a889773 0x29425ddc4830d81) (w 0x17bc00c8bbd969e 0x1dc408681310266 0x245a5dfc82711be 0x2f063b8887f008a)) (q (w 0x645e080a314a1 0x2f0e3b881310266 0x2a02528c22714a1 0x118c17489b50066) (w 0xfe42c9888e8067 0x115c35181411512 0xf0c29a85330066 0x11144f6861f0892))) (q (q (w 0x11402380610522 0x2f0c528887f01a2 0xa94151865914ae 0x645df8771054e) (w 0xce1e981310266 0x261a299cbb51681 0x21fc5e0861f808e 0x4c409980191172)) (q (w 0x1a0c5d785d68cb3 0x27b408e85370a6a 0x17bc5e08291088a 0x24022804700de) (w 0x4cc0eb818f0032 0x2efc16a8191041a 0x2ecc01982bf1666 0x4c429987710cb2)))) (q (q (q (w 0x4c40998019177a 0x17c31040338ee2 0xce08680328cb3 0xb4074880b01c5) (w 0x1cc451402d818e 0x202e15182d08d07 0x38a341c6830065 0x424099487f831e)) (q (w 0x7540ac8290911f 0x2ea408682d500da 0x228c41e8033104e 0x295e581813094a3) (w 0x2a06082807900da 0x18ea544cb4f0261 0x2944019806d1502 0x4140994a818d06))) (q (q (w 0x2944447863a9683 0x2a045a08a810d06 0x4941a480568d07 0x2eac068488f8242) (w 0x34c01980730262 0x1a0e08681330d06 0x29461518b8705a1 0x1a0a540c56f162d)) (q (w 0x2452b4b419682 0x1e4341810514af 0xb52019c0331682 0x1404458468384ce) (w 0x2ea621c853e9683 0x2d9a5d5c17903c5 0xe641744b678baa 0x7c0f14baf8726))))) (q (q (q (q (w 0x1140d74bb58032 0x5945c48bbd83c6 0x2a125dfc18d030e 0xb5a542c2e512ce) (w 0x146216bc187030a 0x7825e0c4bb09fa 0x13f42664bc380b6 0x11da5e2c51b0a3e)) (q (w 0x14042eb4bc792ce 0x2f2e1cd82e89793 0x14725e6c1030885 0x178c3ab4bcf89fe) (w 0x1ba2434c8690e5e 0x39a33fc67f0fb2 0x100c32047d9904e 0x15cc4fb4bd18dc2))) (q (q (w 0x100c31f49f78d76 0x9dc4fb8bd38d92 0x27de15e82bb0d2e 0x2845b6801f173d) (w 0x175409a81330bde 0x244c3e64b9f8ada 0x11f41b88b9f00b6 0x1b0431f892b0d7a)) (q (w 0x1a5c4fb856b1252 0x17442e7827707f2 0x1b2a489c2bb057a 0x7cc16982930b62) (w 0x99c1308543160a 0x16f418b85970b1e 0x11f423c84490b8a 0x143428287aa8b8b)))) (q (q (q (w 0x19c1d049298b1e 0x2e7449e84bb00f2 0x7cc16981b51252 0x163c2c98261160a) (w 0x171417483cf1336 0x17164b8847d08f2 0x1004494cb9b0d75 0x1ad41fc85c50d7a)) (q (w 0x9dc15e8697056a 0xc5c26745c58576 0x17145e989289337 0x244c15d82770c7e) (w 0xffc20186488b8b 0x194c200872c9227 0x102c32349139226 0xc5c1ac49298e2a))) (q (q (w 0xd6623e897108f2 0x11dc17282e70741 0x5524bacac712ea 0x1c824fbc1070216) (w 0x1102489c9131252 0x27a2494c457065a 0x1932563c3ef0622 0x1caa5cdc7270802)) (q (w 0x2cd25cfc6510802 0x1140ef4bd58386 0x2bac493803497af 0x8f411f87d901d6) (w 0x209c1fc86bd160a 0x7e40f981ff15b6 0x1a5c3c782d105aa 0x209c15d82bd04ee)))))) (q (q (q (q (q (w 0xc6401a47d98b8a 0x4740fc81ff124f 0x1e3c23e847905aa 0x1a5c575c82715b6) (w 0xaf413b83f90fb2 0x2dba2e2c5c50576 0x2f5c0f147d980e2 0xb8c4da87d496df)) (q (w 0x2f660668b6c97af 0x15020dfc2e3037d 0x131c4584bdb8ad2 0x2d762b88b5c97bb) (w 0x18525efc26905a1 0x984464800b001a 0x1b444248c984ce 0x2f86177819c910b))) (q (q (w 0xa3414781a9169d 0x1aec15b86e697c7 0x2f9e2828a1497cb 0x2c125f4c4490885) (w 0x2c125f5c20d040e 0x1eca5f6c2050416 0x1e9c23e4bef88b2 0x1e6627a879897e3)) (q (w 0x2fce14b8143058d 0x1aec5fac4131315 0x203a5fbc0c508d2 0x3125fcc0c3018e) (w 0x15cc51540b18162 0x2c4e15b8b129457 0x2caa50cc4fd1431 0x177c5164b2b8046)))) (q (q (q (w 0x21ae27e886a945b 0x1a4a5afc57116bd 0x167c10c4693801a 0x2bc62ec8af08433) (w 0x2cc246ac5db11a9 0x31c5374b318a0a 0x2e4e2ea8b9297f7 0x275234fc5030d3d)) (q (w 0x15c441649d5801a 0x2d862b88b60905b 0x12da427c467109d 0x179c55944b7886a) (w 0x195e23286569567 0x24fa461c5a11185 0xc3ec493f8a0e 0x2d962f48b648fb3))) (q (q (w 0x1d6a46dc3c911b5 0x140c1af475b856e 0x250e0a1894286bf 0xb24f0c56713c1) (w 0x41c52b402d82ce 0x2f760b28bdc97fb 0x16b24d0c5d91341 0x179c52f45ad8bb6)) (q (w 0x2ffe2ef85b094bf 0x2882600c2b90399 0xad44a64a21856e 0x25362748a1a856b) (w 0x1e4a601c5e308e5 0x141c5a84793883e 0x301615c878696a3 0x285a603c5d90ba5))))) (q (q (q (q (w 0x13fc4ce4a178ae6 0x2cbe2b48b2e933b 0x1e7a34fc5730d3d 0x15c44fe479f88ca) (w 0x2ace2338ab293fb 0x1ec2461c5e11185 0x1d8c46d47b18a06 0x2d8e0048b6291b7)) (q (w 0xd7a3adc5e90eb5 0x14016435f8ae6 0x26862cd89a0805b 0x2a9252fc46714bd) (w 0x16744a64aa58bba 0x2b8e2ae8ae2929b 0x273a602c5e91809 0x141c36086b90ac6))) (q (q (w 0xddc5dc4c098a0a 0x25ea5dcc46505de 0x6453d497b878a 0x2ffe1508bfe94f7) (w 0x172c1ec83a31689 0x7e457e4b458ba2 0x196c41382d505a2 0x11cc0a381410c7e)) (q (w 0x1e3c2e285d10b7a 0x1a5c033862100e6 0x2bf615d8277057a 0x7722c6c58d0a31) (w 0x3442f7801f138a 0xb54169882711be 0x271609a81330142 0x5045524c0b8f1e)))) (q (q (q (w 0xb44594865b0d96 0x7fc31085d1104e 0xaec15e869703f2 0x1b1457282770f1e) (w 0x17440ff82010c42 0xaf434b878f0b8a 0x772572c2bb04ee 0x2b944e24b999732)) (q (w 0x9dc15e86970f1e 0xaec35e8afd0576 0x2d4079888e938b 0x2d1205ac009055a) (w 0x17441a883230b8a 0x33435d80bf0b9e 0x94013488f8576 0x19d435b808100fe))) (q (q (w 0x25c11781e70d7e 0x275405a865b0272 0x7fc31081f303f2 0xaf434b82770f1e) (w 0x9e3c4805b0576 0x302403fc01f1621 0x17141e980d10bde 0x17445c18135017e)) (q (w 0xaf434b863f004e 0x1aea117c2bb04ee 0x4cc09a822f167a 0x1a5c31f80271706) (w 0x9e15d8277057a 0x8f407180c31685 0x2b6c1688427006a 0x2754013882715d6)))))))) (q (q (q (q (q (q (q (w 0x1e3c0ff81f303f2 0x271415d82bd0d2e 0x223c5c1402784ee 0x9c60587cd00b6) (w 0xaec15e869704ee 0x9c6058b8310ba 0xaec13b82bd0d2e 0x8be4ca81dc804f)) (q (w 0x11ea2e2c275059d 0xdf435e847d11b6 0x80431086c50bae 0xdc428381e303fe) (w 0x7fc1008b388ceb 0x1ae44cacc0b111f 0xaf434b878f0cea 0x19d601382bb04ee))) (q (q (w 0xaf434b8995004d 0x265615d82770f1e 0x8c09a89bf0265 0x265435c850706da) (w 0xaec15e86970cea 0x2f5233ac02706e2 0x140428d851d032a 0x1b1416a82d30f96)) (q (w 0x19c447862106f2 0x9c1b886750f9a 0xaf413b878f0d2e 0xddc31b40278576) (w 0xddc33042bb8e26 0x6e40d742bd8c36 0x2bc233ac1df16de 0xbbc3a1478f853e)))) (q (q (q (w 0x1342f6488f8e26 0x26fe1ba8a22932b 0x29824e2c13d0cbd 0x29dc2674a238092) (w 0x29c09844cf8952 0x17442e589ce94c3 0x29de0368320939f 0x4c409a804302a9)) (q (w 0x41c40d4ae590ba 0x17602e808095d7 0x1c1a040c23f0b21 0x4d257ec62b06f2) (w 0x13444c4b3980ce 0x2ff441c4b3d83ca 0x2c0068b6c9687 0x2d160f981f91306))) (q (q (w 0x1c005800d0c1d 0x12c65c084b097ab 0x6725c0c06d1479 0x15143914c0985d6) (w 0xa8c59a4c0b8e3e 0x2841464c0d854a 0x2016402828c981f 0x56a4e7c403139d)) (q (w 0x3046003800b001a 0x1d32609c00d02a9 0x1b2260ac7510a8a 0x7e41674c178a8a) (w 0x2f4c35d4c1984ce 0x2b4057804e97a7 0x24ea027c1150226 0xed44ed40ad8ae2))))) (q (q (q (q (w 0x14143de40af8ae2 0x4562288ab28227 0x2352081c1030889 0xc3c4cb47bd8542) (w 0x165a49dc3f307ee 0x2fa24cbc317062a 0x153c2cb4be98746 0x99c2b584c31362)) (q (w 0x11e40c7811c9837 0x166c2934c1d85aa 0x261a293c561043e 0x190260fc049009a) (w 0x294a610c0270066 0x2c4327864309ba 0x308e2e185d909fe 0x18640f6891d0c7d))) (q (q (w 0x16c034863d0c9e 0x308c1b68a3f136e 0x17342e884490c96 0x191c23486450c9a) (w 0x230c35286508b9b 0x194a611c64d0892 0x2a143278c230d12 0x115422b82e90caa)) (q (w 0x11f40624c23818a 0xc6c2e68652984b 0x308c612886d061e 0x115417484590c72) (w 0x1736062865508ae 0x1734062845717e1 0x111a2e6c0c50fd2 0x19dc0858c2393b2)))) (q (q (q (w 0x25063238941019e 0x194c321854517fd 0xfb42eb89750162 0x11244a084390262) (w 0x195422c86390b86 0x19445d78397062e 0x1154174830d0fda 0x191c06284570f4e)) (q (w 0x30942e6864508d2 0x191c06284570f4e 0x17362e6864508d2 0x19de1e980cf0ced) (w 0x216e27784ed10b5 0x1c005800d0c75 0x2c00386149283 0x1c0ab4975801a))) (q (q (w 0x1c4414c27801a 0x9f2614c00d0016 0x159424a427d804e 0x1cea24ac4f50906) (w 0xce2615c4f909ea 0x9c3cc468f8d1e 0x1fc601387f0985b 0x1aca54cc77d1531)) (q (w 0x229a617c027057e 0x83434148a78b46 0x30ce02f870e9863 0x30d62d185a10db5) (w 0x92a61bc5650e7d 0x1b0a61cc21f0ac2 0x1f7a61dc6b30342 0x30f6005800d000e)))))) (q (q (q (q (q (w 0x30fe3068141001d 0x31060a0813d0c31 0x4a4092803f00ad 0x9c2b08924824b) (w 0x249601389249887 0x17f2622c00b001d 0x311e005800d000e 0x12a24aac00d12a9)) (q (w 0x24ec2214c4989fa 0x1fb249dc3b51296 0x1fb2188c3110636 0x2b1a625c30d062a) (w 0x126c0518159065e 0x25bc05787ed0a7a 0xc4417484b9079e 0x252c2b8893b130e))) (q (q (w 0x23c2188c3b50886 0x9c13d48f1804e 0x2b1e26186a684f7 0x1c7a626c0270ba5) (w 0x165a627c5610ace 0xd66214859306b2 0x22618c80890069 0x1d764b6875d0ddd)) (q (w 0x25b627d84f50e15 0x105c33184611369 0x314e0ff82d298a3 0x315601380330da1) (w 0x2c2262bc0b10bad 0x8141694b0980ce 0xbbc27b835298b3 0x5d60ba81e298b7)))) (q (q (q (w 0x1f2262ec44b0bf1 0x4c262fc13301ea 0x318607b85338a66 0x23c2631c1c31055) (w 0x101c4e44c65818a 0x11362268c5c880f 0x16224e4c1791401 0x3dc1a74a0180ce)) (q (w 0x3ee07d87c898bb 0x4ca41dc0f31075 0x13a44784c6780ce 0x31ae07a880698d3) (w 0x262636c32f1571 0x9c45e640998c12 0x18261538c6084e3 0x28b2637c1050f91))) (q (q (w 0x12ec4d84c7183ce 0x31d6214859298e7 0x177c63bc0270589 0xe7428d4c798532) (w 0x22be2e388ae98f7 0x31f60fe81f7105d 0x313263fc0d70bad 0x320e2ef8c818b3e)) (q (w 0x2eba642c38d08f9 0x11f4643c47908be 0x322e52489b51913 0x240a646c44911a9) (w 0x4d4099889301da 0x31e43734903804e 0x20ec3314c8f8da6 0x1f240a2813f0c8e))))) (q (q (q (q (w 0x19c039806d0c52 0x292e2a18a4a9923 0x1f2409d8adb0c8d 0x2843fa810b0cc6) (w 0x323c64881350266 0x292c38d4c8f8dce 0x292e2808b930e3a 0x323c40985690bae)) (q (w 0x1b9c14c85df0b3e 0x30c3b64b938da6 0x1b45a587c88edb 0x79c0f04c8f80e6) (w 0x323c15a8a2d0332 0x95c323871f043e 0xad635d86d318f2 0xfe4214884f0e29))) (q (q (w 0x120c29385430b26 0x141c38e87050e36 0x191c15a85d50a02 0x31e4128881304ae) (w 0x1b4c35d871f0dce 0x3b413d42b58e32 0x1aec10f8c910266 0x1b4c14c859f0da6)) (q (w 0xad638f86e7056a 0x23cc293c25918f1 0x4d405f89349927 0x23cc12c8c931922) (w 0x1c7c62780270bae 0x324e05f8b6a926b 0xad424785051269 0x1b4c37386bb1726)))) (q (q (q (w 0x24d65538132856b 0xabc4174aa79922 0xabc132882e9727 0x324658e82d305aa) (w 0x256264ac187105d 0x5b40ef4c97936a 0x1f2c3418b929933 0xb9c4f54c9b85a6)) (q (w 0x2e4e1568b9293d7 0x10c412481b51931 0x92616982d504a2 0x326638284f30e35) (w 0x323e0768c8f0265 0x31439089131805 0x1e45a149138e2a 0x2f9c2eb89031687))) (q (q (w 0x167c0fc81f3105e 0x176c52586d3056a 0x1b4c2cf82010e3a 0x20e43fa4903856a) (w 0xa7c3318c9d816a 0x20bc0ff86d31206 0x240e15a81f903e6 0x327e2a582610b25)) (q (w 0x2372650c29f11a9 0x9ea46ec16d017e 0x9845934c8f991e 0x327664e882e9947) (w 0x7e40f98b43105d 0x3274331829f126a 0x7cc0ff859f004e 0x1c7c10f82b503f2))))))) (q (q (q (q (q (q (w 0x240e36986bb1206 0x92249ac0791931 0x32525a1c0271922 0x1f2c49a81e3127a) (w 0x240c15a82d305aa 0x15bc5ce493589ce 0x31fc4bd4b9d8baa 0xb5415881b5173a)) (q (w 0x1f2c648842b05a6 0x244a63fc2b51206 0x48a489c71506ee 0x4c402b809b08b2) (w 0x3cc489805792e6 0x1cc31487050f92 0x2dbc0f1806700f2 0x2e4c157818704ce))) (q (q (w 0x175a489c2d305aa 0x2e7615881b5173a 0xb5416987cb1226 0x31fe15a890318fe) (w 0x1c7438c85db1451 0x31fc05885010a0a 0x1b4c2cf86bb004e 0x323a514c935056a)) (q (w 0x1b4c38f821f0b3e 0x92263fc2d30526 0x1c7c10f80271226 0x28a463f8c4f0da6) (w 0x92635d82b51206 0x2c42808a1b0e39 0x28a462782491227 0x1b4c2cf86bb004e)))) (q (q (q (w 0x2e72124c935056a 0x1f2c16a82d31922 0x3cc02b87149453 0x1cc31487c9028e) (w 0x99c5b781e300ce 0xb545c982af030e 0x18a202bc64705a6 0xac409c893d00ce)) (q (w 0x15e32380570cc6 0x240c3e582d31452 0x292a514c2b50492 0x28a4280871d0bb6) (w 0xb4c14986d30b3e 0x1b4a514c2b51206 0x1f2c16980571686 0x313c15a82491206))) (q (q (w 0x1aec514871f043e 0x28a462789130da6 0x1b4c2cf86bb004e 0x11f202bc935056a) (w 0x29041744249975e 0xdfc4da42b58846 0x244e5a386469207 0x4c4099806d169d)) (q (w 0x167c13d80ed15b6 0x1b9c14c8057042e 0x1cc06849358da6 0x9c49a89129453) (w 0x1b9c14c85df0d76 0x167c0138aa70da6 0x1b9c14c8057042e 0x8c441749138da6))))) (q (q (q (q (w 0xb4c16881f903e6 0x8cc5098228926b 0x15e4898057126a 0x2cb2114c9b508f1) (w 0x17ac5f949138036 0x29062788718926b 0x11fa525c8130345 0x287c54d447f873a)) (q (w 0x229e01388a6943f 0x11e423d8421175d 0x2d0e21287d4954f 0xb425a3c25105a1) (w 0x2fce4178b9d84c2 0x28b202bc0570e45 0x13d438d4c7f83d6 0x72c1238278991f))) (q (q (w 0x177c0138aaa9923 0xf2c4dc4aab8532 0x31cc27e88b10b2e 0x23cc38c871d10ce) (w 0x323c35049b98aee 0x32460138c90992b 0x219c4fc84fd1729 0x1c8a4fcc7190e3a)) (q (w 0x32540628b959906 0x1b4c02b86e70f2a 0x1c642b28c829933 0xa642cf8c909907) (w 0xe6c15a826c9923 0x22c428e834302d2 0x18a427e8bc117ba 0x7a44dc871d10ce)))) (q (q (q (w 0x68464881e703d6 0x123c5ca8c4f0e36 0x31464c8c951906 0x15c35086bb0da6) (w 0xba2136c6e70e46 0x146c44582b5868e 0x2540e289a88687 0x262c18d831d0a3e)) (q (w 0xe745078a9b08fa 0x12140f381e90c52 0x1c8c0b9861d0e3a 0x2a6a0e2c71b0342) (w 0xe7428d8a0f056a 0x1c7431484fd150a 0x12140f381eb03d2 0x1aec40981c50e32))) (q (q (w 0x1c8c373826d0d42 0x72a0e2c6d300ae 0x11544b342b5804e 0x95c1ac86468737) (w 0x1216479848504a2 0xd240cbc1970a3d 0x11ec4368429068e 0x1c74314839d08fa)) (q (w 0x18760f381eb03d2 0x187415a81730909 0x7142bb871b0342 0x1aec373826d192a) (w 0x1b4c39180570d42 0x9b60138278838b 0x167c13e42b5843e 0x187622b886c890b)))))) (q (q (q (q (q (w 0x67c0b8816f1001 0xa7c45349b98336 0x1c7452a8718972b 0x174c641c4ef09f2) (w 0x1c542ee80c50b3e 0x1b4c02b86a1004e 0x32563ca8c918e46 0x1f2406187fd0c8d)) (q (w 0x4c4099801900de 0xb4412889248ffb 0x229c13f82930392 0x13ec38287fd01da) (w 0x87c38a859f004e 0x1c8c3908c0b0e3e 0x9c3ca8c950ba6 0x167c02b86a10d76))) (q (q (w 0x177406281c50da6 0x2fca0e4c7230e2a 0x326c10682071726 0x3440f3842a8ffb) (w 0x16c00c8bfd0f32 0x175c09981310a06 0x1c6407680270e36 0x1b4c2b486bb0aca)) (q (w 0x7240e280570d42 0x68438d49259922 0x1fd25c9c6a1090a 0x1c6c3cc8bf380b6) (w 0xa7c169866303ce 0x24945c98c918526 0x15c35086d3004e 0x1c6a492c1c50e46)))) (q (q (q (w 0x87c5c9c59f0fe2 0x13bc6324c958e3e 0xa7c33187fd0e3a 0x7244928c4f192a) (w 0x15c35086bb0da6 0xf520e4c1c50e46 0x68441881d102e2 0x16c438d84df0a8e)) (q (w 0x1a0438b86f70b66 0x1764641859f004e 0xba407880ef0612 0x115c22c84550cc6) (w 0x4cc02d87b30892 0x1fe2077c72101da 0x79c09a82d5017e 0x3c60e881cb00b6))) (q (q (w 0x1aec01380ef1095 0x1a840e486d30b3e 0x1362077c72300ae 0x92c0b588010072) (w 0x4d42f980bf0bee 0x16c0b9817102de 0x68401387990396 0x2d1c16981e70e36)) (q (w 0x3bc149829d0536 0x1a0438b86f70f2a 0x1b4c391859f0d76 0x1a840e28c830a42) (w 0x9c078403980ae 0x320c0b9871b0342 0x3c652a871c81df 0x1c646418c810bb6))))) (q (q (q (q (w 0x21b423e40ef81de 0x1c8c62b80ee82d7 0x4c04540ef8ad2 0x7b406881c10c52) (w 0x27e409a87890862 0x326c169842b05aa 0x72c0e881e700b6 0x1c6c0d08c83004e)) (q (w 0x1aec01c80ef0aca 0x1a8436981c9038a 0x9e412381c980ae 0x684391859f004e) (w 0x1aec01c80ef0e36 0x15c35086d3038a 0x11f4230886c84f3 0x91c13f429b88f6))) (q (q (w 0x16c09981c901da 0xa4c16981e70f32 0x3bc38d81a104f2 0x1a8435d80270072) (w 0x1b4c391859f00ae 0x3e40984039838a 0x87c5c9872281df 0x1a8401c86bb0e3e)) (q (w 0x71464886d300ae 0x1a8436980270e46 0x5cc30b403980ae 0x7161ce847a80af) (w 0x14720e4c3c90685 0x9a463a42478716 0xa7624484ac84f3 0x3132184c293114d)))) (q (q (q (w 0xe545e543438bd6 0x83c104882e872b 0x11860138a7487ab 0x2aca26fc5a51899) (w 0x97434a451d8892 0x16ce14c84848a8f 0x1a061c9886d08f1 0x1bde23d861d08f9)) (q (w 0x3002340c68108f5 0x374046471780be 0x1e6609f866281bb 0x1e463c888890e75) (w 0x1c3a3fcc2590589 0x196a3fec74709e6 0xddc42f484b84b2 0x217e23783ff0e22))) (q (q (w 0x2eaa444c1a51161 0x166c3a3492580ee 0xbbc3b449f98b3a 0x70c0dd8bc094eb) (w 0x2e4e03b81e4968f 0x18d25e0c4fb0e0d 0x217e42f846f07fe 0x2f2e27984e90e19)) (q (w 0x319633782bd0f35 0x11443ab82bb0f35 0x18c23cdc85f18ca 0x217e567862706ea) (w 0x2b3e27d84f90e11 0x1b2a632c59d0e4d 0x176c3944c758b3a 0x159c2b186c09903))))))))) (q (q (q (q (q (q (q (q (w 0x188412b86189907 0x1c2c42787449923 0x239c574863e992b 0x239c4c0864295d3) (w 0x1914279864c9303 0x309e0058c269933 0x1a4a48ec4f91239 0x1e1a104c209041e)) (q (w 0x2014145420f84b2 0x1c5e0f48716900b 0x326e27d84ef0e19 0x327631a82590c41) (w 0x329616382c503d2 0x1892543c04d150d 0x1d42653c6e500be 0x165a654c66b0542))) (q (q (w 0x6646004cab8976 0x3ee07f80fa9803 0x3fe16287871951 0x1e1e003800d1889) (w 0x31163a8859f0db9 0x220a107c5e5041d 0x52c30d4cad818e 0x13742d64caf8286)) (q (w 0x1d442ce87448b5b 0x29d62b38a749963 0x48a659c2250519 0xaa44174cb58ec6) (w 0x212e425866e996f 0x1aea40ac8150e45 0x320e64187190aca 0x2c003800d0c19)))) (q (q (q (w 0x32ee15c82c69973 0x180a4e3c0f5138d 0x32f60058007001a 0x22c265fc0f50c29) (w 0x29d2660c5190386 0x174a661c4fb0906 0x152c2c84cc590a6 0xe961d285fe998f)) (q (w 0x309a2ffc1c30a31 0x15843004cc98366 0x2c14003800b001a 0x15842ae86c09997) (w 0x333461b86c6999b 0x333e0b988e8986f 0x30d436f85a50e8d 0x1c7c2d0871a99a3))) (q (q (w 0x33562d0874a99a7 0x1cec3a289910e91 0xbbc1ff819c9323 0x335e1038c10833b) (w 0x336637085a50e91 0x1b6a66dc23f0a75 0x16743714cdd8b3e 0x17743a84cdf8b4a)) (q (w 0x169436145e78bce 0x6843a24ce18d66 0xfa436e4ce38dba 0xcc617868e87d3) (w 0x1acc2ad86e08d1f 0x33961528c58985f 0x339e32781490ddd 0x33a6362855b0e9d))))) (q (q (q (q (w 0x33ae31f85650c95 0x33b632381470c51 0x310431c81470c35 0x195420087229883) (w 0x8141088cbc99df 0x33ce105868299e3 0x33d6322813d0cc1 0x48409383d10175)) (q (w 0x33de10282cc8177 0x1d5266eccdf19b9 0x1d2a4fcc9f919aa 0x282a66accdf19ba) (w 0xabc67b4cdd960e 0x33e626283f499ef 0x33ee2aa85570e7d 0x1d4a546c2af1519))) (q (q (w 0x4042204cfd8aba 0x1c3c1bb863299ff 0x33e617d8cf89a03 0x340e37181a10e95) (w 0x266c50b8c6d0fcd 0x133c17d8a2b098a 0x33ec67e8740898b 0x33ee17d83f498db)) (q (w 0x304a67ec1a104f9 0x1dfa609c00b000e 0x22c2682c2fb0a06 0x5941068d07897e) (w 0x111434284469a13 0xaec22882bc8d0b 0xaf65cd871a8577 0x1b4a5cdc0f5103d)))) (q (q (q (w 0x2b7a685c6410802 0x10043314adf838e 0x42c49d4d0d8c72 0x81c2ff82d29a1f) (w 0x24418c80368bff 0x11c03d4d118116 0x3456157886e9a27 0x345e31a805f0e21)) (q (w 0x222619cc330c65 0x71c3ae40898022 0x2b1e2b58ac68ebb 0x33c233bc0c90ced) (w 0x9c13f4cf18416 0x1ec62b987b084ff 0x316a584c5011611 0x141c5c94c5b88d2))) (q (q (w 0x343e2b88d0e9727 0x2ee2607c0a3181d 0x5a405a4bb989f6 0x306e0b38c1a816b) (w 0x24ea60ec2651839 0x119c203493b8ae2 0x119e15c8766880f 0x22ca3b3c4f714e9)) (q (w 0x16943f848b38ab6 0x26e60a889b88fe3 0x1c5a48ec2bf1239 0xafc1074a7589f6) (w 0xbde2b982f6841f 0x7322bfc5e30afd 0xae41614d1989f6 0x247e15b891e9a37)))))) (q (q (q (q (q (w 0x93a0a8c1511001 0x155c2c04801857e 0x34762798a1a8b03 0x23f2232c4650f35) (w 0x4e4027479b89e2 0x286e2cd8a1a809f 0x28fa347c5d10d1d 0x9c61c4a3f8a0e)) (q (w 0x101e2f184069873 0x278a566c3151599 0x9c49a49e389fa 0x247e2f2891e926b) (w 0x347267cc57319f1 0x16843cd4d1d8b3a 0x13162b984c48f37 0xef41e182e71545))) (q (q (w 0x6e46134aa3918e 0x188c0a386409a3f 0x348e0f68c2c9a43 0x18ba692c05f18b5) (w 0x1902693c6370b3a 0x1902694c6510b46 0x18ba695c64d0b4a 0x338e0d08ce303da)) (q (w 0x10ca696cc6b0fbd 0xe84697c47d141e 0xa7c13e4d3192e6 0xa941518bd49a67) (w 0xa9415189549a6b 0x2a6654c847a9a6f 0x2a6a69cc9b508f9 0x184269dc4790842)))) (q (q (q (w 0xde462d448b8916 0x1b64368861180be 0x34f636986dd0c46 0x259623e89651375) (w 0x1b4e36983ff0da9 0x1d8439e84f70e19 0x1d1c278873e8ec3 0x2906520871a9377)) (q (w 0x249e23e892701d5 0x14ca408c2af1021 0x62c2624d3f821a 0x140c515869f19f2) (w 0x33e61da843e898b 0xe4c5d787a711d9 0x23b627987088727 0x30f25decbbd03bd))) (q (q (w 0x35064178bd507fe 0x1b826a1c5a30db9 0x7e416a46d38da6 0x1b542d287269a8b) (w 0x35260e9828a9a8f 0x6de0f081b71a21 0x189212ec25d1809 0x42c2224d11828e)) (q (w 0x52c5d14d4b865e 0x4045734d4d96ea 0x354608281309a9f 0x354e08280f70c19) (w 0x3556088810f0c05 0x1232688cd110c85 0x41c3ee4d57876e 0x39c47580e29ab3))))) (q (q (q (q (w 0x414084860e91d7 0x3576635860e9ab7 0x357e37584f10dd9 0x2ee63728bb90c49) (w 0x1cea5c2cb850dc9 0x233c1b348ed91da 0x1bd4228865e86cf 0x13c427b870a9ac3)) (q (w 0x16943f048ed91da 0x2a42a04d638c2a 0x52430c4d65814e 0x50c6a94d678296) (w 0x18325becb7d0212 0x5043124d538286 0xe92657ccaf0cbe 0xc8c47e43a5874e))) (q (q (w 0x23f64ac80c4874f 0x9f26b4c32b10d9 0x236c6424d6b8532 0x141c58848db9636) (w 0x1e45b64d6d80ee 0x11c1b64d6f8a0e 0x2408888e49ae3 0x35ce196843e91cb)) (q (w 0x1c421d9c1070765 0x5fa6bac72108d2 0x18546bbcc570f7a 0x11243ed86030c1a) (w 0xe826bcc0c508b2 0xc6c5704d7b959a 0x62627f8a930312 0x1426bec47b0189)))) (q (q (q (w 0x1a7a028c291042e 0xbec25e8b3f02b6 0x35fe1db8938897b 0x11126b9cd731349) (w 0x285a689c5051a26 0x29944d24d818756 0x360e46186c294cb 0x19bc35782a11975)) (q (w 0x5fa65dc5bb0eae 0x96c12c85cd023a 0xba418c847504a2 0x3616062845508ae) (w 0xfe44da88c50b99 0x231606285c90b76 0x15a0c4cadd0311 0x17c6914057842e))) (q (q (w 0x1abc370874f15bb 0x1abe38887490c6a 0x193c654813b134d 0xa8469f86e29a47) (w 0x18626c3c29310e6 0x33c5374d89827e 0x362e0798a4694df 0x19c431c85470cb9)) (q (w 0x363609d88a08a8f 0x5fa5fbcbf70d71 0x2fd40624d8f98ae 0x2dcc31b4d919afa) (w 0x36466c88c249b27 0x11ea6cac4390261 0x36660628d9792ee 0x1b426cdc05b1859))))))) (q (q (q (q (q (q (w 0x11a43894b499692 0x4ec0a2861a9b3b 0x29660668a589b3f 0x193a6c4cd890c71) (w 0x186a6d0c631028a 0x170c5d8863717fe 0x21dc12e8d229763 0x133a12ec5d10a8e)) (q (w 0x56c44f815502be 0x2ec431a4155913e 0x25ac6cf82c8899f 0x21de6ce87228a8f) (w 0x2ec633184690cc1 0x1c3a691c1bd00b1 0x2fda6cec71f08d2 0x342462c2e3118a))) (q (q (w 0x4cc098801917fa 0x145a6d2c10d1b47 0x11242e185bb1232 0x24643d489689233) (w 0x11a438486d1053e 0x175c2b78da50072 0x173412d831b07f2 0x35d46128bf70f72)) (q (w 0x366444e84591762 0x231248ccd91018a 0x227448c8d9d0a8a 0x35d46cc80c5184a) (w 0x21da462cd9110ee 0x11642e68bb11b1a 0x2ba423e889d0826 0x231405887b902fe)))) (q (q (q (w 0x23166cc80c50ba2 0x6243dd49198d4a 0x36444628d99018a 0x28fc03485468313) (w 0x17442dd830f0efe 0x6244628d9905ca 0x173423e80c508b2 0x3a2a3cae9018a)) (q (w 0x1d42944bf7828a 0x10e421b81330262 0x1ee444e84871416 0x366417280c50baa) (w 0x151c294c919118a 0x36640628d7d0f72 0x200c3d082d09afb 0x1d40988b4f162e))) (q (q (w 0x1dfc45484370876 0x1ee444e830f1526 0x35f40bf8c250bae 0xb9406289190a52) (w 0x14a66c888c51b32 0x5ec454c18705a9 0x315c2ba84ab03ae 0x1dfc51f80750912)) (q (w 0x5fc612831b061e 0x23146cc82e50a8e 0x31423d85291b22 0x4cc21d83688a53) (w 0xc3c44e88c506d3 0x151e6cc80c508fa 0x111c491825d1975 0x35e41098d9f020e))))) (q (q (q (q (w 0x1d4034806f06ca 0x11642e68ae90a8e 0x141c058889d02fe 0x366406285290baa) (w 0x1ee40c488c50696 0x1fb20c4c0c51b32 0x11a435c4213912e 0x11a4323425d8d76)) (q (w 0x11a45a445298c8a 0x2caa2a3c25d0072 0x1ee642081af02ca 0x12ec624818517b9) (w 0x1bdc0c4418593c6 0x170c5ff4189818a 0x11d46ca83f0912f 0x20da462c189018a))) (q (q (w 0x2dca48cc06d1742 0x3124f1c17f1302 0x105c23c4b2b88f2 0x2ba43b54b49818a) (w 0x27c25d0c14501a6 0x10541e183cf142e 0x95c15086388787 0x17442dd876b058e)) (q (w 0x6a449f476b83e2 0x1e24068813493e3 0x30962b48aba97ff 0x312c1da897714c9) (w 0x2a82624c189018a 0x624062839712ee 0x116444b866a9977 0x49a44bc0c50892)))) (q (q (q (w 0x269c1498ca901f2 0x1e9c5d783451b42 0x225c5958417081a 0x1b143a78259182a) (w 0x62406285d11976 0x32ec3a841279892 0xf845324127824e 0x174618683ee87c3)) (q (w 0x1443018b63149d 0x33c0868d3f1146 0xc3446688c50dba 0x1b14470818912ee) (w 0x1d342b9873d0906 0x32ec3a280b1174a 0xf845954051818a 0x1d3c60a805107c3))) (q (q (w 0x2e940c48c571976 0x146093817f0162 0x49e3198b730ca1 0x225431a8b730ca5) (w 0x2336093889795d2 0x17345748b73099d 0x25dc5d7830d093a 0x11241a0845508b2)) (q (w 0x31240288189018a 0x9645a48126899f 0x2252527c6c70ea6 0x2ba244ac0c513ce) (w 0x31244ac8951692 0x4fc5b249e78f66 0x225431a86e10cde 0x293c4f3810d01f2)))))) (q (q (q (q (q (w 0x133c53283ab175e 0x1446248189018a 0x22560858600899f 0x2da2267c4cf1b1d) (w 0x18dc09f8d87093a 0x25dc5d78671061a 0x3141a0845508b2 0x364a24ec6cb0312)) (q (w 0x11e432a840d175e 0x9640c480c51692 0x133c365849d0eae 0x1ab224ecd8f00a2) (w 0x1804240810b106e 0x15c4363875311ae 0x9d4218448191c2 0x2642267c2d505a6))) (q (q (w 0x142c2e485bb1186 0x11c46345bb8a8a 0x172608688a3088e 0x6242dd8d851b05) (w 0x246430745bb8892 0x12042e485bb0d5e 0x33c06483ed0b9a 0x2ebc18688c5017e)) (q (w 0x142c0c4845512ee 0x15cc06288e100a2 0x12740c483e1093a 0x1ac448c87da8903) (w 0xc3446284b5019e 0x1b2c0c480c512ee 0xf8447085730e86 0x1d2c3aa87430906)))) (q (q (q (w 0x15c42b984810eae 0x1460288189093a 0x3141bf87a711f9 0x2b32028c0510312) (w 0x3140c489771896 0x14420a84790ada 0x35dc4b44051818a 0x19f443b845512ce)) (q (w 0x31422c80511762 0x1c221f0c1890892 0xe423484030f52 0x25a46c285cd1b4a) (w 0x974062845512ce 0x35d41f0856f0312 0xa9469f425d80a2 0x34f2201c7ad0d26))) (q (q (w 0xa4446881ed185a 0x4cc497883700b6 0x100c0638ba912fe 0x1e8412f80bd01ca) (w 0x121c12e8c1d023a 0x25dc18c84750ade 0x1ef40bf83e117fa 0x259c4b48baf0f6e)) (q (w 0x2ec433e887708aa 0x314224845900a2 0x230c6ce425d8312 0x21dc4b3896904ba) (w 0x1124028867d1aea 0x1f9406284550312 0x624062834108aa 0x31c1b0895e84bb))))) (q (q (q (q (w 0x2cac44e83c10866 0x2ec44bf84690da2 0x41c07c810b0072 0x29944f380ed021a) (w 0x19f412e8189018a 0xd86028887700a2 0x24521f0ca810a79 0x128c5c98403803e)) (q (w 0x3141c281990342 0x19ac14f827d0312 0x3b408680f90dba 0x1d142e183b10886) (w 0x21941d98d4b0c06 0xdfc1c282e90696 0x3141b0838b04ba 0x325c32744818312))) (q (q (w 0xe2c362837f04b6 0x1b7224ec189018a 0x1d3424e86731146 0xecc30180750902) (w 0xd2c12e88651a96 0x1b143a780510e3a 0xdfc1c2838b05d2 0x1206062818906c2)) (q (w 0x3141b0838d1199 0x127612c84810312 0x186431c813f0ed5 0x367c34a86228947) (w 0x110c07c84a316e6 0x624062838d0762 0x3141c2837f05d2 0xd8424082590312)))) (q (q (q (w 0xecc06a44a384ba 0x10cc1e083cb162e 0x14462b8b2b0d4a 0x6240628361070a) (w 0x2dcc31f44b584ba 0x5fc57484a30c42 0x3141b0838d096a 0x325a251c4810312)) (q (w 0x16ee062818906fe 0x278a251c3610946 0x18d42dd8653096a 0xd841c684a30d92) (w 0x128e2408189018a 0x2ba45e88673024d 0x3141b0838d093a 0x14401c84810312))) (q (q (w 0x34400f84aa893b 0xd5c26781351506 0xecc21f80f906b6 0x15d421983c10a4a) (w 0x1440588c571656 0xd841c2838b04ba 0x2c62448189018a 0x12740938bd3112d)) (q (w 0x144058817f15d2 0x6240628361071a 0x2caa093c4a30902 0xe141bf825d1366) (w 0x49c062818906c2 0x194c05889e2824f 0x18d436484a30902 0x3141b0838d024e)))))))) (q (q (q (q (q (q (q (w 0xecc30789610312 0x3140c4812705ea 0x49e12e83611a96 0xe3431b8ba10901) (w 0x49c1b08189018a 0x5fc25a80b086af 0x2584093865506ae 0x49c17a83b30fb6)) (q (w 0xd846a580c50312 0xd6c09940b184ba 0x2c40868127888a 0x2c60c4836104ba) (w 0x198407c845913cd 0x11a406285290a8e 0x244212ec0510072 0x62406280b10fd2))) (q (q (w 0x6243f480c486af 0x9761ab825c86b7 0x259c5d88ca112d1 0x624224845508b2) (w 0xd86028867d018a 0x107c62b85691531 0x21dc368836108f2 0x14401c84690162)) (q (w 0xd5c062825d02fe 0x4340288da284bb 0x6241ad812686c3 0x49e12e8361021a) (w 0x25a43de860702fd 0x2ec417489670632 0x1440c4867d10ee 0x116422a844912e2)))) (q (q (q (w 0x49c058842908f2 0x201a028c357018a 0x1d409b40b18212 0x8a2093c0cf018b) (w 0x5fe1cb839112ee 0x1b0a0c4cd9f1b11 0x1442e9425d8ab6 0xd6e4c086b486af)) (q (w 0xd862f085d90ea1 0xece5e584ed0e89 0xfd221fc1a11a31 0x1d3a234c01d0032) (w 0x1baa240c5d90bb6 0x331224ec6b50aca 0x15c452c44a380a2 0x1b940a58626896b))) (q (q (w 0x52c31745298e0e 0x15d602888f08a8f 0x16ee37681490c99 0x1d22237c05108dd) (w 0x82c04a425d84ba 0x17260678b4e8b87 0x1c9a2e6c7d515f1 0x1445bf45478a8e)) (q (w 0x19240a2862a8ba7 0x31c428d46079ace 0x1b9427986ec8ce7 0x1b9427b86ea8cfb) (w 0x2f2c1d9870a8d2b 0x1ac61cc847c8d5f 0x18523b5c0511899 0x159436147a180c2))))) (q (q (q (q (w 0x28c3d647a98e76 0x176c2ef86ee8f6f 0x163c24d85388f7b 0x1cf42b286c48fcb) (w 0x99c3e7868290ef 0xd861b087568f9f 0x1a0a238c05108e1 0xbc04a489783f2)) (q (w 0x17c48e48c3978a 0x23361328d44918b 0x15022ddc5bb0e4d 0x15c41f98b530146) (w 0x1c1c279872691a3 0xd0e028834291e3 0x1ba247ec29718ed 0x1af2488c6071a22))) (q (q (w 0x179437a49198aca 0x18622f2c8610eae 0x4ec09f863b0162 0x4244038d9e90c3) (w 0x218643086390c1a 0x33c09a80630311 0x2bda430c8b910c2 0x12041b0492f8572)) (q (w 0x18b40b9862086c3 0x13f40b28d068903 0x32e0658a9492bf 0x23ba032c17900c9) (w 0x3dc3e049698f3a 0x246648c872492ff 0x1bd24c0cae91a35 0x55a3dec7bd126e)))) (q (q (q (w 0x5cc36249378352 0x320439749918e7a 0xf3c3d549b38bce 0x19ac0a187288f57) (w 0x156c2b0875293c7 0x1b1c2aa86c893cf 0x13cc3a44a4f93ce 0x13cc3a54a598e22)) (q (w 0x1442394a658e26 0x1e36028878c88e7 0xf6a236c05108d9 0x1441ee43db80a2) (w 0xf6602883d887bb 0xd4a1a8c05106a1 0x1441aa435380a2 0x2026028880886ab))) (q (q (w 0x289a4d0c0511341 0x1446034a2780a2 0x2a0e0288aa49503 0x1182194c0510651) (w 0x14419c446180a2 0x250e02889428673 0x2b8a4a6c0511299 0x1446014aa580a2)) (q (w 0x137e02884de95c7 0x347253ec05114f9 0x1446344af780a2 0x286e0288a1a962f) (w 0x1dca4d5c0511355 0x1444e8477380a2 0x14602889cc93a3 0x28d24e6c5dd0ea9)))))) (q (q (q (q (q (w 0x160c51c4a358716 0x28e61c584ff10da 0x27bc51c897712b5 0x13fc2b6856b146a) (w 0x28644f74a358716 0xe2c6cb49ef868e 0x28e42128ac89473 0x2b244bb4a35946a)) (q (w 0x345465189549473 0x131c3534b2b9862 0x15ac62d873e8d4f 0x1c3c2bb85d70fee) (w 0x1fde37b8371146a 0x30c4169893d12a9 0x17c19c82010f96 0x177c37887f700b6))) (q (q (w 0x1bdc1ce86330eaa 0x1bde51a870f0b7a 0x24c2128013006d 0x30c4215813508fa) (w 0x16c6198211073a 0x1b1c66786de8027 0x30c41698955054a 0x1d1c2de85b90f96)) (q (w 0x1ab400984fd0e7e 0x4e51a86f70a02 0x131c1338a6b0d4d 0x1aa42c8403782ce) (w 0x11ec4aa826105a2 0x4c288850f040e 0x4e37b85d5006e 0x1d5201bca9f121d)))) (q (q (q (w 0x4e00986f10bbe 0x16dc5c284930dd5 0x177c37344938b72 0x35a4549450f8e46) (w 0x144620a84ff0716 0x1bde32185df0ca9 0x1fde2db80c107b5 0x732400c1731001)) (q (w 0x28d62de85b91a06 0x177c389805f0c6d 0x177c3724a6b994e 0xe8c1ee4a9f8e26) (w 0x2a6c20f84769693 0x163c28685d696cb 0x2a6c20f854916ca 0x147a009c0130ad2))) (q (q (w 0x163e0b2818d1352 0x4c4d4cb4312ed 0x2d0e2b48c9e8027 0x28e23eac7d512ed) (w 0x4c29085d50c3a 0x143450389a49473 0x17545e3847705ce 0x105454c450d89fe)) (q (w 0x28e4286841f140f 0x14362eb80130a42 0x11f435485150b31 0x148416882d5143e) (w 0x5f23b7c76f0026 0x1f5450f401b8036 0x1436286876f0b0e 0x11da2c3c2ef0fed))))) (q (q (q (q (w 0xbbc1ed476f92ee 0x99c1308b348fef 0x2de448981e09473 0x16f42dc81cc9227) (w 0x32f42ed88329533 0x2da6133826116cb 0x2b142448b3f0d3d 0x154c19782fb0656)) (q (w 0x2dce61b8c4f13ce 0x18ca5bcc4690979 0x19441c1874d0f1a 0x1074562872b06ce) (w 0x279c1fc8415081e 0x2dcc3f382fb0a06 0x2de21b3cc4f186e 0x2dcc4c4836700de))) (q (q (w 0xd9e61b8c4f0aa6 0x4c40548ab10c01 0x154c064848d143a 0x279c627841d186e) (w 0x33c06686008707 0x22523c6c321026a 0x4d409980cf019a 0x42c68985d6912b)) (q (w 0x225447084490c02 0x1054404872a943b 0x1f450e846907f2 0x279c1b38c370aa6) (w 0x180250ecc4f112a 0x18cc5b9ca6300c6 0x313c4708895143a 0xd9c559870e912b)))) (q (q (q (w 0x2b344bb4367912a 0x225620a847d08f2 0x313c2a983670e56 0x116423c436793ce) (w 0x1cac3368415143b 0x22525bfc1490276 0x22564f38c4f0aa6 0x328c6798b231995)) (q (w 0x51c09e86330cda 0x2dfc37888950e56 0xe0c32889e706ce 0x28c461b4367989e) (w 0xd9e1b3874d0aa6 0xe0e1c283c305e9 0x11f21e1c4590cd9 0x140458548958392))) (q (q (w 0x28c61b8847293cf 0x1b1a4d7c4fd135d 0x3cc300436786ce 0x271c5fd8b0b8262) (w 0x94c14a82c296ff 0x66c0cf85f102ba 0x73c0e6816f02e2 0x13bc1ab415d856e)) (q (w 0x52c5bf86328337 0x52432881430cda 0xa561b38356833f 0x30c0638c6b0c01) (w 0x19443368633033e 0x67e0a481430296 0x178e2f183ff08d9 0x255448e8c1b0e7d))))))) (q (q (q (q (q (q (w 0x328c16881e70376 0x178c3a982690856 0x2e41de8cfe8bc7 0x1c7c2f184491486) (w 0x340432880c90d8e 0x1bc02381470d5a 0xc84319805b00da 0x67c378800918d6)) (q (w 0x31c06186008bc7 0x18cc5b987f48be3 0x178c2f88651028e 0x48404182d2923b) (w 0x33442ee835696ff 0xd9c5bf82a70eaa 0x19c35684fb057e 0x1b1c099834f0e1e))) (q (q (w 0x18cc48e809b0142 0x178c2f88651028e 0x17c20cfc19f0de2 0x504328863314c6) (w 0x67e0cf866d027a 0x4c22f1c20b12a9 0x41c5b9491d833e 0x3e433681410c66)) (q (w 0x67e0cf891d026a 0x4d409880f316e5 0x2c9c2f182d4923b 0xb2c09045e39646) (w 0x47c04a4b7f8106 0x1b7a08fc39d038a 0x47c153874d0aea 0x1f2c4aa87550326)))) (q (q (q (w 0x26c27d8b7f05a6 0x1a45b986ad0e1e 0x2c8c1b3812b00ce 0x1cac48e87f50bc6) (w 0x2f34668411f833e 0x67c3c2872a8bc7 0x2ed41568b448f0b 0x4d41e680d1024a)) (q (w 0x1e41bf82f50f12 0x49640887630a0e 0x2044651889712a9 0xc540928d3086ff) (w 0xd146c58600824b 0x1e9c206806d00e6 0x1cac1bf81250f1a 0x1d8c285811f033e))) (q (q (w 0x3e452341258f0a 0x1cac3d3840d068a 0xdfe3c28763033e 0xf3452180f9166d) (w 0x1cac4b984330f1b 0x1e1418a8763033e 0x1d1a18ac37f023e 0x291c07b86df185a)) (q (w 0x107c50283451866 0x1d8c0cf872b10da 0x49435681ed0f0a 0x49618a811f0c66) (w 0x2a8454d89730f19 0x1cac092874d1656 0xb5208fc11f033e 0x47a092c20d0b1e))))) (q (q (q (q (w 0x47e0cf872b08b2 0x11e40cf84590e55 0x47e0cf872b023e 0xc5601380330dbd) (w 0x4e43198a25175d 0x1cac328811f0cda 0xc5414a437f833e 0x10cc4878cd08867)) (q (w 0x2ebc1bf87630782 0x4e4319819f0e56 0x13b4328811f0cda 0x170c69b437f8e1e) (w 0x115c18e853300b2 0x33944c5810d14c6 0x19b409c863319a2 0x11ec23e811f0ca2))) (q (q (w 0x10ca299c19f0e56 0x1c3c1bf853309da 0x170e2ed875486ff 0x341428185ef02a9) (w 0xd9c18a87730e7e 0xd2400b41558a16 0x14cc0aa886d067a 0x236c3c48135141e)) (q (w 0x1a41c68c851636 0x67c39585c306fe 0x47c33681390c66 0x65409240178ca2) (w 0x7044b2412585aa 0x29fc3e5812512aa 0x1d34108839d038a 0x19b409c8633002e)))) (q (q (q (w 0x67c3958651023e 0x1cac5eb8d96802f 0x279a08fc017033e 0x5fc08f415580da) (w 0x5e00b819f0e56 0x46623c811901c9 0x1d5408fc94d0e8d 0x27e41ab417f86ce)) (q (w 0x1d3418a817e86ff 0x25da00bc01702ff 0x4fc1e145338732 0x5c378819f0e56) (w 0x1e1653185c38c66 0x1b7c0f5815d0d8d 0x25c082805b0d5a 0x180409a81311672))) (q (q (w 0x1cd427687850be2 0x2fec2ef868d0dfe 0x5c37887550b86 0xfc06e8c84812f) (w 0xe3409981350be2 0x1cac04b870f00d2 0xd5a01fc5c3033e 0x964363409789da)) (q (w 0xe7423e84290ea6 0x67c395803f0e9a 0x5762e180170de2 0x79c1018d1b0d59) (w 0xd1c1a4815d1186 0x19b421489b50542 0x2f5c1ce8c8b08fa 0x177c2e1803f0e9a)))))) (q (q (q (w 0x1bc40cf872b0eaa 0x24511403f802e 0x67c553872a82bb 0xd1453c4347807e) (w 0xd1c319813f0cda 0x1cac01f8479136a 0x11ec00b86f1033e 0x3e401f819f0e56)) (q (w 0xd1c319813f0cda 0x1ab201fc0170de2 0x9c15c86df1402 0x147c02a84e4868f) (w 0x2be418e831b012a 0x29241ce81c50b9a 0x1d542ef83568693 0x19b41a3836709ce))) (q (q (w 0x19440a286330276 0x170e00b86f1007e 0x4ec33683470529 0xfc32881450c66) (w 0xa5600b86f10bbe 0xa5427d89c10e1d 0x2be45d786b1061e 0x18cc0cf872b08be)) (q (w 0x194409d866d028a 0x170c00b86f1007e 0x1d34277829488bf 0x67c395845f038a) (w 0xfc32881450c66 0xa563aa80170de2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282281160218219458583758716934),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,1121528813466951794),(11,133053859905569),(13,126455112851599),(19,516155),(20,136127569817955574348880391086603411529738),(22,828755250638954631),(24,954875282531164297),(25,1531967),(27,8929215041255417274542),(28,14362820694),(31,133051175551009),(39,136128234229114510654125435729395507666950),(40,7453178230496528367648),(43,6604479370572142665775),(46,24181431194046605044023303),(50,8781690607368437637255),(63,71937949244078813296541831),(64,9187586561771723751605),(67,7379494858986439647366),(68,114910240563337),(75,4722915986902954401854),(76,963154227155478182242072313940),(86,134156727894231),(87,133605160050823),(88,12550545547),(90,869294244422115472),(93,56826155056903920744022156),(98,113809789468807),(101,1040450275608043655),(106,106115355795602),(107,16040878255),(110,65591900248762061748813964),(119,1286294),(120,1094501717406253142),(125,7896048723000072126550),(127,594258371686606753423436406816),(129,120959836577949),(137,15503909039),(138,4612194978516896579613),(140,68010047157495888950247560),(142,8154433764214355206280),(143,8928787146507681669182),(146,8892326053407815499945),(147,118211392782471),(167,2170465435547780508135207559380998),(168,2028404386284037923462673126735878),(170,1085463729074946187),(171,94018043199622),(172,98416089710726),(173,124804368777350),(174,1071953480082743435),(175,92918531571846),(176,95117554827398),(177,99515601338502),(181,136904298856652),(186,8781442908838773768327),(189,95668787273862),(190,126455112851590),(191,16242311282),(192,1213336651434722115686641546041782171391232590902872426775642896982088),(193,7301984406539018407394448899768392),(194,75264709154593298808848558),(196,702645114417717281),(203,72846488431829688402452620),(205,4722915986902954262575),(206,36574359938868021761269782),(207,133048558166049),(209,8596759265629327753272),(213,102266259734699),(214,95669055742090),(215,102266125508746),(219,4827649293459813953034050209955974),(223,132505044328590),(226,132506252443793),(228,8892402621749917253808),(235,11879637135),(260,1085466478256726161),(263,4464621008333423632416),(265,8966158070098450612428),(268,562982392705753130),(276,123709823746201),(277,133053390684339),(278,133052988022930),(279,609131486839636622279615561863),(291,8892402627797768069296),(292,123709555376273),(302,16643973226),(310,549472143847866410),(312,544750140360461448047842189410),(314,136351858401432),(316,9187586568371209511065),(317,549472143847866394),(318,549472143847800858),(319,549471593488007194),(330,1089938187683749921),(333,136904298856605),(334,9076888082933775646886),(346,4501523500931586908202),(349,7600761199081552584785),(350,1008923974476578905),(363,106115489931431),(368,14794739153262386675778),(377,1040448076048335047),(378,123709286916303),(379,1040449725516693654),(380,8486186851289478258712),(382,1108003719726096519),(387,1112502917145215009),(388,851243555451494426),(392,133606300901530),(394,16241279039),(400,10537255051),(404,18279035125073978580615125630349525058),(410,4501501008774590865485),(412,11677450286),(417,4501537039220809932859),(419,8928931276539164106815),(420,1085491217066860689),(423,13892796561),(424,495439944778072078),(425,495439944778039310),(426,495439394686681102),(427,576527830432464958),(428,1121531562246471833),(429,1116998270905221177),(431,8523413693780991524998),(432,16644964481),(435,16241320050),(436,995409880751325326),(447,1089941486487584830),(449,75264487721597473333584079),(451,75264709154593298808848550),(452,106115490029721),(457,9076811512392784724113),(458,132505379938449),(461,132506252452049),(463,596759038729692485308101558416),(466,19109680895795185690677187267669344262),(467,61357486868970853215559722),(468,72846562326917117336223944),(473,131955220668495),(481,1089994819713777692),(482,1108019114164265138),(490,8892294512816187121750),(491,135797337145398),(492,531473140380483606),(493,531473140380385302),(494,531472590289027094),(495,16712057047),(496,9150684072474041794738),(498,33248374904215516744073233),(500,8855274904080005603375),(513,13892903047),(515,544988886527975456),(529,136903761952921),(533,136902151110809),(536,851282596570955932),(537,1089941486756053102),(538,14563532854),(543,32341680539510592244146190),(550,122408351372412926619615298),(560,576523981604839483),(562,614080524921291509471438888992),(563,4722659247634904252433),(564,1108004270018519175),(566,576514084792107088),(567,576514084792107040),(568,576514084792041504),(569,576514084523606048),(575,1085491220020134033),(576,1035907082286850064),(578,562982942729912346),(579,1884387),(580,1982691),(581,34458149440692921592774690),(582,1108004270019068057),(585,569517103203547629536714440768),(586,4243233079294842822703),(587,1695883),(588,4353949547791886106646),(590,126456723071040),(593,74960484942359143194820670),(599,74357719601440901564063910),(600,609138438938087858917432672390),(602,133605160050835),(603,7637857344815096487990),(604,121510599155912),(606,74357461274957478961954950),(610,9150666051479267893455),(615,9150454357554413928600),(623,576525630872313915),(646,1121528813467476097),(647,117660630130774),(648,9187564042676491460815),(654,995357646566055968),(658,14564368538),(659,4612230989720387510304),(660,8265069192107898028065),(665,123709890896017),(675,1008885488482263073),(679,134706416525492),(698,563014832191553595),(703,4464643554371925901368),(704,4722911475606074622008),(707,38991658108215576318369817),(708,12550643854),(710,75264524673640662379733168),(711,8892375600151548862633),(726,4612235521361185693788),(729,562985691508981786),(733,1008911879848673313),(737,1090002509651394593),(738,9150454358653925695640),(740,118209513709706),(742,1085491220087242909),(744,9076770979996205981897),(745,4722803382616336891921),(753,1089992070196863099),(754,16644571265),(755,16107184225),(758,71939572733228475556675718),(759,117657945956491),(760,1089955232597753970),(761,14315123789751604543522),(762,15089887040847405711394),(763,3187043),(764,14942313105852063088706),(765,14765154446),(766,1035908187906162790),(767,1085498367650832557),(768,1089951383434608754),(769,1080944184179867760),(770,15052993570294320398402),(771,1008889889078911009),(772,12953542813),(774,702641815480746012),(775,1116972981198831736),(776,4169428079254035619857),(778,80273610948714),(779,544971292731129894),(782,136904298963161),(783,1094492917286953099),(797,684627416971264024),(811,436896997308817433),(812,648561780674912271),(825,596759038729620383174513614880),(826,8781717634463827353766),(827,118207634554904),(829,1116998823077904536),(830,113262583472192),(831,15033958529),(832,136904298954897),(833,136902151110825),(834,1008918480274292890),(835,73451099055210529446862992),(836,16711999695),(837,876498424257900584413914808362),(839,1425471),(841,98968060395688),(842,1035941176878686272),(847,1040455773166624934),(850,16309346511),(851,9187586566721338089641),(852,134706416558269),(853,75264709159087551580479672),(855,16107815023),(856,123709555286161),(873,9150593984536695742522),(891,105563317870616),(907,4058639516323945988113),(940,133605764030665),(941,4169256924873861890073),(942,1080969473349263407),(943,508960089509019718),(944,131956832059503),(945,14832836817),(946,131956831797359),(947,3800470679781707800623),(948,35667370426252419142180911),(949,576527830432464955),(950,86321931640974),(951,123709555343560),(952,12886327359),(953,4722915986902954598462),(954,8855306451275415355536),(955,113809990819886),(956,74357719529374510963351687),(957,113813011087535),(958,119311240405195),(959,8781627576767011668110),(960,116562259992721),(961,33249260347934903160397866),(963,810742502202146832),(964,1204366),(965,10268819591),(967,4612231017210392829981),(968,16108011631),(969,1121529363223486666),(970,16644751479),(971,16644882551),(972,7895909072372920229905),(973,517972787932512298),(974,1094477525801844870),(975,436896998114123801),(976,657605269786771562),(977,963853893275631759),(978,1108003719860527254),(979,123709622509772),(980,15436013674),(981,616568497357498781399420412104),(982,102266997989522),(983,6604465837232668205078),(984,1040449725315334286),(985,15101296794),(986,851266649557827642),(987,102266997989527),(988,74658512003110437374771338),(989,132506252411087),(990,16107700353),(991,14429659278),(992,14429667481),(993,84672663699510),(994,12953518253),(995,13892968602),(996,963850593868234838),(997,12953493680),(998,78620316319790),(999,1121531561642565801),(1000,657604169670508590),(1001,4722659249834732945440),(1002,132506252452056),(1003,837755852756664378),(1004,968388282986913931),(1005,80273610948732),(1006,864771402066083904),(1007,1008886590141939808),(1008,837749804301860922),(1009,869296995013394588),(1010,616568497505131286281810755783),(1011,1040449725382910154),(1012,123709890896079),(1013,9076766473647597731975),(1014,133605160050886),(1015,5030567478075590503226951418118176),(1016,481918149437308975),(1017,118211057508499),(1018,1286286),(1019,4353895520541424082966),(1020,38690090632502035968614432),(1021,1080970025589129360),(1022,133054732320879),(1023,118210050777259),(1024,4353895502396998934550),(1025,136355885326525),(1026,846779546229653676),(1027,10335953035),(1028,508960090112655377),(1029,106115422945461),(1030,117660630048832),(1031,80273610948662),(1032,106114617548957),(1033,1117010368217661497),(1034,14362312823),(1035,1117015867252219958),(1036,1117015865775882297),(1037,113811198787734),(1038,58337459774754462762958956),(1039,13892796555),(1040,13893066891),(1041,133605160050838),(1042,869293696008290350),(1043,12416393279),(1044,1071970522580246698),(1045,8781496958631842013354),(1046,8966090515553747280019),(1047,963869287847886934),(1048,14315123807345938333762),(1049,98967590600828),(1050,123709622001783),(1051,11745312907),(1052,99517547561103),(1053,10537345171),(1054,12550611091),(1055,103366643761291),(1056,9113529338161618075786),(1057,12550586510),(1058,1071970524324905102),(1059,864771402401169472),(1060,6825826766117115674646),(1061,1116978473857392668),(1062,96217603424395),(1063,508960090113040416),(1064,105562713473087),(1065,136352327721024),(1066,16510476463),(1067,1085473625686343855),(1068,2015343),(1069,684625766025912344),(1070,1228947),(1071,1080977169931051089),(1072,7932942210597533524001),(1073,1261591),(1074,1013424823445880910),(1075,9187528005075795230806),(1076,16644833409),(1077,9076883578782177681577),(1078,136904298930380),(1079,132504104698029),(1080,120960373612683),(1081,85766269542459),(1082,8929061886975671803965),(1083,131956831346800),(1084,85769021038653),(1085,927847083804196911),(1086,927847088032440384),(1087,6789199049178161004692),(1088,968379483135492160),(1089,927821796849270862),(1090,1071959527463968907),(1091,74962293218737005958398120),(1092,72846562326898423222362283),(1093,1085498366644265136),(1094,16107552879),(1095,1035941172315086919),(1096,123156980162656),(1097,9113727496545490886798),(1098,8892402623949208944816),(1100,102266461053066),(1101,123155705282656),(1102,15101296841),(1103,127007553347719),(1104,4611978786491785805853),(1105,1532046),(1106,6161743979463638966294),(1107,517946946456313882),(1108,106114684625063),(1109,35667111987164711735386134),(1110,12617998514),(1111,37783433404501632085671978),(1112,1085498367650693292),(1113,4464503913093844484121),(1114,8892402601955956195497),(1115,11208343687),(1116,14429937811),(1117,8117490733172097663130),(1118,74962293218733703799603368),(1119,14429937817),(1120,9076870067985174356103),(1122,3800385093794521276433),(1123,115462546604170),(1124,1121502422503882858),(1125,11476877451),(1126,106114617516185),(1127,132505379938511),(1128,8966135552100313743546),(1129,14161174670),(1130,563012083009683516),(1131,135804115370086),(1132,1117028512710705267),(1134,6161892629037869097010),(1135,14429921343),(1136,1761427),(1137,128108205899977),(1138,1089988771125354635),(1139,1116976274834137143),(1140,33249407921889691792883726),(1141,55616786497414924738887814),(1142,15436726383),(1143,842270998531358858),(1144,123159127646304),(1145,135797739929686),(1146,132504104689837),(1147,12550815914),(1148,8781587041617827709063),(1149,10335936647),(1150,4722659249284775673885),(1151,1116998267818156087),(1152,37783433413511580656222258),(1153,1013429227197423769),(1154,1089992620221554834),(1155,14429569159),(1156,1035951066040360999),(1157,1121520017039106255),(1158,33249260347934903093248014),(1159,14765670587),(1160,1008911879848984609),(1161,72846562331425662349729962),(1162,13892763783),(1163,8929093429219252453522),(1164,126458870554720),(1165,12550643862),(1167,544971292731113504),(1168,1071952928111419431),(1169,116011027513491),(1170,8781690624410935222407),(1171,557138306461838821665126088838),(1172,1013425378637856907),(1173,1112442440247590937),(1174,36876591447815424003498039),(1175,4722875425365692899360),(1176,34156212967058508525740046),(1177,37783433413511580656353362),(1178,436884901942657053),(1179,842269349062525062),(1180,120960373448851),(1181,133605092442262),(1182,1071960626908471438),(1183,8486434615247936536710),(1184,810742502202212376),(1185,563003285641371677),(1186,9113529338161618182286),(1187,12617998506),(1188,14832722062),(1189,14094540954),(1190,563014832191529022),(1191,12013748371),(1192,6973445756352802979872),(1193,1532054),(1194,1089970077414260850),(1195,35666521691354353029759001),(1196,15101264079),(1197,1085491220020134095),(1198,113809252540462),(1199,132506654736553),(1200,13892788359),(1201,614090802156006471751007666320),(1202,68009751991583457846370444),(1203,132506252378321),(1204,8965959888621007880326),(1205,1080959577744744497),(1206,13825335343),(1207,1108019114164330709),(1208,15101264077),(1209,1117016417008984216),(1210,98967590600810),(1211,15101305032),(1212,10403078286),(1213,9150693079674101596338),(1214,1108019114164265114),(1215,118210050629785),(1216,74959009202801906993725487),(1217,869293696008708231),(1218,1035941169227751463),(1219,133605092835482),(1220,1040449725315760270),(1221,123709890961608),(1222,7084252354570109820987),(1223,869297544030929050),(1224,1080990361922691111),(1225,316949224417054773988259455001),(1226,589328979830607654717857292422),(1227,1121531561172869304),(1228,9187586567821520969938),(1229,1117024664621293736),(1230,1085485721589465289),(1231,123709823754385),(1232,563016481593212990),(1233,9076870067984033980582),(1234,120960373604556),(1235,4464404833902378024992),(1236,136905372737757),(1237,4501537040870949789758),(1238,563012083009732682),(1239,1121528813870252208),(1240,1121530463204991160),(1241,16107962497),(1242,123709622419609),(1243,1085498367651061968),(1244,247607957310063223079140941863),(1245,133056342933615),(1246,1040449725517127830),(1247,4722875442959758254112),(1249,13892763793),(1250,7084252339176946802713),(1251,86321730297995),(1252,74357719596934552620490887),(1253,4888650045273050147465160106459206),(1254,133049564938337),(1255,36573806464478319221088278),(1256,4722929486155286315037),(1257,106115422945437),(1258,837768498281513023),(1259,9187586568370404130969),(1260,13624361099),(1261,1108004270019068039),(1262,1071971074416656519),(1263,6825871834553210798184),(1264,4722911482202070376473),(1265,8855446047466539458593),(1266,1112521613071884457),(1267,1085463729074946190),(1268,74357424381469331744735432),(1269,1089994819244777677),(1270,115462278439051),(1271,41377110018846246344221211236064903368),(1272,69520872422157040416284806),(1273,1121520017039089872),(1274,133605428011155),(1275,11208450182),(1276,1982587),(1277,130307229155533),(1278,1094493471136932041),(1279,609138438975003871660796985550),(1280,102816082534545),(1281,1121530463808970968),(1282,1121520016837714127),(1283,9187568543527004217556),(1284,16510755023),(1285,9150693079674101858514),(1286,102266258841655),(1288,106115422896285),(1289,1466515),(1290,16309403879),(1291,1040450275608510671),(1292,1121528814205984976),(1293,4612217506412920422462),(1294,15101264029),(1295,136905372737756),(1296,4722659247085215547417),(1298,15101264085),(1299,4722915982503162921015),(1300,7895994677055496274063),(1301,1044962122311327951),(1302,562985691509030944),(1303,132506252411089),(1304,941322697374892064),(1305,13892821137),(1306,6862769827944826527758),(1307,16510673103),(1308,75264413790486196592697516),(1309,1531919),(1310,1163403),(1311,114363102445743),(1312,126458199400534),(1313,120956816359563),(1314,106114684657821),(1315,8117522241875204046988),(1316,123708816728209),(1317,5030614526448536727981267302121558),(1318,95669055742095),(1319,16644980855),(1320,106115422920874),(1321,38690238463185095320150045),(1322,16309428455),(1323,13825687699),(1324,136353267253359),(1325,8892402596457726746766),(1326,132506252443855),(1327,4501537040870077489214),(1328,12013715603),(1329,1187979),(1330,13825441903),(1331,1121529912979284173),(1332,837768498281513018),(1333,7600923328670285029391),(1334,5050929130655156665074382561460424),(1335,14429593735),(1336,1035947225669755031),(1337,563013732343996476),(1338,355820107844632593),(1339,11745337483),(1341,1108003719927160967),(1342,436899747295928349),(1343,132504104698001),(1344,4612235524110300332094),(1345,563003285104230429),(1346,132506655137993),(1347,130305953980587),(1348,98416626581638),(1349,1040449725382910157),(1350,869298643206905995),(1351,11745280135),(1352,14765605051),(1353,71939572746743123132670154),(1354,1040450275608019079),(1355,1089973925570625682),(1356,580990743364321294),(1357,132506252443860),(1358,1085495067505197165),(1359,113262583619662),(1360,132506252443863),(1361,8929188015255713890442),(1362,576523981403512894),(1363,123709823328401),(1364,16712057063),(1365,833234654902837280),(1366,14832697501),(1367,132504104665233),(1368,127008090284167),(1369,508960090381475872),(1370,16712081639),(1371,130855776862347),(1372,116009685147786),(1373,1089974476467503274),(1374,1261583),(1375,13825335350),(1376,133055068405939),(1377,1121528814004502732),(1378,136903762043084),(1379,1121523315305357481),(1380,9187586567272771813577),(1381,86322065752118),(1382,1121531563387527369),(1383,126457662529583),(1384,134706416484541),(1385,56220806572727744059539488),(1386,103916332540050),(1387,16712098030),(1388,74357904041835846471565366),(1389,11745304711),(1390,4169446089253156413457),(1391,1108017465165201455),(1392,1085498367650955467),(1393,544988887132012576),(1394,11208409222),(1395,111064097464474),(1396,136349642924089),(1397,113811198754963),(1398,94018647244934),(1399,8781519470032237764750),(1400,563016481593065532),(1401,4722803379867624931353),(1402,38689795484596856615600145),(1403,4612217505313005887550),(1404,123709890822301),(1405,14094516411),(1406,8265069165717538734161),(1407,644068078464188462),(1408,103366643761309),(1409,927826195768303754),(1410,98967590600758),(1411,1108019114164297941),(1412,132502896590993),(1413,8928931279289554354290),(1414,14765670547),(1415,10268860558),(1416,8781487944834846146698),(1417,532543),(1418,14765605011),(1419,563014832191529019),(1420,102814740168758),(1421,123709823770769),(1422,106115020071065),(1423,106114684625049),(1424,106114214731921),(1426,1094478076094660755),(1427,106115221594269),(1428,869298643206905910),(1430,128108541042822),(1431,1121529913046163637),(1432,1040428282691272873),(1433,869298644482064438),(1434,8781460923787441963176),(1435,66498447057536491931697290),(1436,11745280145),(1437,869296444452053046),(1438,71938576482931211188355214),(1439,9076770979995400331402),(1440,1085495065357705388),(1441,1121529912375124149),(1443,1121528813870096557),(1444,950324398400258070),(1445,1253523),(1446,8265109701964690702432),(1447,98416425255046),(1448,69520872417653441661354118),(1449,9076892583233458749586),(1450,8781487944834846253198),(1451,6494042137350315819142),(1452,8781496958631842013357),(1453,609139950058419345058776113286),(1454,133605831139506),(1455,133605831139509),(1456,1094498968694898834),(1457,1089973925906169995),(1458,1080962878159519873),(1459,9150679566676196270258),(1460,9187559518733214253185),(1461,6161743979463571816470),(1462,8781438389294415822982),(1463,1071953480082833547),(1464,1076481271315136687),(1466,864787345521631296),(1467,103366643818669),(1468,74357461274957478961995914),(1469,1085463729074913426),(1470,7084391982655930638369),(1472,1433739),(1473,837765747757408319),(1474,8486466157489234174016),(1475,102816753819818),(1476,1071958427885191337),(1477,118209245298823),(1478,1008891537675518010),(1479,6826088037025628405894),(1480,837754752641056826),(1481,932341341542989959),(1482,4612203964823819755546),(1483,16510673071),(1484,792729753094520974),(1485,13892821131),(1486,136902151209141),(1487,8929233021562488823895),(1489,96217066496016),(1490,16309403863),(1491,14429692051),(1493,8781690607368437612679),(1494,118210050777223),(1495,123709286916241),(1497,117659421818943),(1498,1071953480082710663),(1499,16175194339),(1500,510089329938044392780948045871),(1501,1035891143395270710),(1502,8781487945385206186150),(1503,1071958978312134825),(1504,1008919573678522415),(1505,1071953480082866191),(1506,74962293209714411527602344),(1507,1085491220020134100),(1508,16510754991),(1511,1085495067505451184),(1513,1117010365533331510),(1514,1116991675178483832),(1515,132506252288153),(1516,71939019155235088450535558),(1517,1121529913046352050),(1518,1121528814339752105),(1519,136902151209113),(1520,35667112144808293027143702),(1521,6936818041062713122950),(1522,117660629778495),(1523,16309346479),(1524,10335526995),(1525,1085473625149415478),(1526,869293696008462390),(1527,15100780698),(1528,123709488234700),(1529,1286159),(1530,123709890961623),(1531,44131105699797613446176793),(1532,84122774093878),(1533,10268844167),(1534,1687699),(1535,117657945882758),(1536,6309281904905026920462),(1538,508942495779250208),(1540,7342335619424651501590),(1541,1089988765688963158),(1542,71938207561566033504755880),(1543,103366643605651),(1544,124806650757288),(1545,98967590600871),(1547,1116961434917298230),(1548,1121502422705234089),(1549,1121529363625943209),(1550,1013428676367556761),(1551,133605092581515),(1552,10201063448),(1553,14094123147),(1554,9187591041181961060522),(1555,98967590625448),(1556,927840490828922958),(1557,15435948079),(1558,481917598943272974),(1559,136351925067834),(1560,136905372475561),(1562,12483256435),(1563,16242229367),(1564,517946396499173398),(1565,102258205646891),(1566,1008905284121591904),(1567,47153494062834282639663137),(1568,702645114417979425),(1569,517946396499173414),(1570,131953878589552),(1571,1035926881885814886),(1573,133605092892873),(1575,133055269232695),(1576,8302030247994227081244),(1577,106115489980561),(1578,13825065023),(1580,106115489964177),(1581,463918595744325646),(1582,113812004118673),(1583,7895913608963064643670),(1584,12617998493),(1585,71939830866031273309479082),(1586,123153691926624),(1587,11745312913),(1589,10537279627),(1590,136355684073591),(1591,7896048721899419648086),(1593,1121530463808970936),(1594,8255266870),(1596,562985691509096480),(1597,8892402629996791070865),(1598,8892294512816187367510),(1599,4612194960923368480800),(1601,15436791927),(1602,123709555335313),(1603,1013428677441200273),(1604,123709554925713),(1605,123705595469969),(1606,995364244709793852),(1607,117655193960495),(1608,684626312560058384),(1609,6161892629038070423602),(1610,8855364955184449650720),(1611,123708951330969),(1612,113259899117592),(1613,131955220668463),(1614,1116971876787626000),(1616,4612194984015327354909),(1617,136902151151773),(1618,614061785537713993934566711328),(1621,9187586566722344911032),(1622,7600747692134249873486),(1623,864776900026572833),(1624,16107135088),(1625,1094478076094881946),(1626,8006828266634064593036),(1627,64684505060910222651138134),(1628,810742502202245148),(1630,1080962878159519856),(1631,707150363447312490),(1632,1085498367650799792),(1633,34760565381070958293868591),(1635,9187586567821923385525),(1636,98967926169768),(1638,15436013683),(1641,133055269265494),(1642,1523835),(1643,8892353066758370107560),(1644,136351925100664),(1645,9076892583232049422514),(1646,9150693079674101899474),(1647,12483256427),(1648,12483256374),(1649,72542412014223955658661931),(1650,106115422855313),(1651,8855301930079440609313),(1652,136355548946544),(1653,126454038716440),(1654,7895891089862395871265),(1655,963853891463290969),(1656,869293696008462448),(1657,136902151053457),(1658,7600761203479598972961),(1659,869295894763380881),(1660,133605428486346),(1661,9076838534540707881110),(1662,4501487472134567878682),(1665,102262903267371),(1666,8523373161384681005198),(1668,1085498367583723689),(1669,7896044216647773003834),(1670,7895909108658951888924),(1671,133605092409483),(1674,132504104575133),(1675,9150512881256066572303),(1679,130304208887976),(1680,6862873421734660751393),(1681,918831641232777354),(1682,3800421136337515962385),(1683,9664684048),(1684,1089973374606598168),(1685,102264782938136),(1686,8264848490437457002592),(1687,9150598488137800417432),(1689,4612235490020338933786),(1690,9150454359204419666040),(1691,8929093430319905046642),(1692,123709018439833),(1693,132506252443801),(1695,1540283),(1696,74961665921321318558793817),(1697,1080966173405634672),(1699,123157785567328),(1700,6936818042713524265127),(1701,14765645963),(1702,7084337934513203847201),(1703,111064097464459),(1704,12550586515),(1705,47153494035810483368894497),(1706,1080966725309087856),(1707,1108004270018601107),(1708,864776349868408896),(1709,1116995522328051832),(1710,9150292205975515480184),(1711,126456723005504),(1712,864776896872423488),(1713,837749804301860987),(1714,1108019114163789971),(1717,4612235493320014774298),(1718,7637789812264853913735),(1719,932341339932147846),(1720,8781587041621317828747),(1721,120960373604491),(1725,616568497431330787092791394448),(1727,120960708993171),(1728,1040450275608535247),(1738,14832787606),(1739,15101198536),(1741,644073574545883183),(1744,8855121781696299016225)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573951 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x319c050807f0c01 0xce40338b391402 0x19b41a385c3052a 0x19440a286330276) (w 0xa5600b86f1007e 0xfc328813b0785 0x67c39580170de2 0x14c07a8122868f)) (q (w 0xf0c2f182948787 0x11ec5d783cd0782 0x18cc3368c89068e 0xfc32881450276) (w 0x67c39580170de2 0xfe15c89aa802f 0x12341f885730609 0xa560508600833f))) (q (q (w 0xfa182c2a1125d 0x43c581403f89de 0x9c01986cc868f 0x117e2828aa88787) (w 0x213a2e1c04711c9 0xc8c1aa45e38802 0x1bfe1b88ae28d1b 0x1cd60dd81c10129)) (q (w 0x13fc54d833d13dd 0xe4420f8425082a 0x19fc3de85e510da 0x1e3629087928f0b) (w 0x19fc3de85e50026 0x7a401b8a348f27 0xce40e2863714d6 0x4c29085bd0a02)))) (q (q (q (w 0x109425c86f5083e 0x179420a87bd0f26 0x120c4e587850cfe 0x4c2dc85b70e96) (w 0xcfc50c888f0e86 0x1ef443683910f26 0x19fc2f284150a1e 0x234c1de40378f0a)) (q (w 0x1ad40608498867f 0x11040858b1102da 0x177c2db8a910d9a 0x2b842598492877b) (w 0x1a6c280833f077a 0x107c290805b14d6 0x10a437b84150a1e 0xe442128977038a))) (q (q (w 0x1bb4375848310da 0x1ef400980370bbe 0x1a3219fc67f0bca 0x2a7c009878d0b72) (w 0x10545c2833f0f7a 0xdc2ef867f0bca 0x13f42b589fe806f 0x122420a80370976)) (q (w 0x17943de80130a42 0x105443689eb0cfe 0x17943de80130a42 0x11f433f40378cfe) (w 0x19fc3de839b006e 0xde33f803708f2 0x6bc00180711329 0x2e1c55d41ab8356))))) (q (q (q (q (w 0x190c06086b4867f 0xd6e574835a877b 0x11ea249c297114d 0xdc1ab4499975e) (w 0x9c2d183568a1f 0x14040fb8b588bbf 0x19fe2ed87128bcb 0xd5a346c94d0e25)) (q (w 0x1e6437346f78f2a 0x191a3c2c2a30552 0x4fc09c86e70712 0xe7409281c48f1b) (w 0x994323813d0e2a 0xb54153882f0cc6 0x8446728a7f0f96 0xd2433147938072))) (q (q (w 0x1b9c0a4813b0e2a 0x20f43e443498f26 0x1f223cccbfb18d6 0xe441e8bfb0162) (w 0xd261a480b18c8e 0xd241ea82a918c1 0x1e6432342a98072 0x2c21a4c7150292)) (q (w 0xaa433180b18276 0x34fa154c7930dce 0x24e21eac0390546 0x1f2404a80a50a66) (w 0x4c4403806300b2 0x1a0c4b981930266 0xa9c331813d0e2a 0xb54132864705a6)))) (q (q (q (w 0x33941ea882f0416 0x18c04547938072 0x42408280590f92 0x4f438a89730f26) (w 0x9940c986630c8e 0x1a0c16982d5054e 0x33941ea882f0416 0x2c437341938072)) (q (w 0xa4c4c040b18326 0x7ac3e48c0f0d42 0x3224350806310da 0x1624403891b1492) (w 0xaa438e8a011916 0x64c3738039006e 0x198c07b80b10cc6 0x198c1a480390162))) (q (q (w 0x64c01c86e70162 0x198c3b68c5e8163 0x1c5467686290282 0xa9c14741938162) (w 0x10c02280390553 0x198c41d81930f92 0x18a40a586e70282 0x64e058871519da)) (q (w 0x31c09880f70071 0x50467686630326 0x64e05886290e2a 0x31c098810d0071) (w 0x3dc47d85888693 0x191c09c86630072 0xd2605886290692 0x332409c8b010cc5)))))) (q (q (q (q (q (w 0x18a413482610c8e 0xb440c680390162 0x20fc3e443d585a6 0x332401c8349107a) (w 0xb4c168818d0cf6 0x2d406843d587aa 0x1e3433180fb0262 0x18a416883d504be)) (q (w 0x2d601c83490162 0x1bc3828af70e35 0x20d4084871d0266 0x2c7c60e87c9041a) (w 0x1c8c09c8647107a 0x1e141528663105e 0xe401980b5054e 0xd240c980b10c52))) (q (q (w 0x2f5c57c8d3a816b 0x314406d8a4287ab 0x20f409887c9143a 0x4fc323866301f6) (w 0x2d401c86e7028a 0x2c431481930692 0x45c00c80e48163 0x2d601580950126)) (q (w 0x32d207dc2ab196d 0xf4405e4085810a 0x1c6c2b386c2817b 0x20611b8080822f) (w 0x16dc16482430395 0x1c120c9c5c70b96 0x6640c94243946e 0xe435d80b1051e)))) (q (q (q (w 0x16dc05889508327 0x4340c943498b96 0xce20c9c0390692 0x320c2e5819317ce) (w 0x20aa0c9c6bb189e 0xd260d282a503e6 0x20721e8c261198d 0x164440a854309ba)) (q (w 0x1c742df85b704ce 0x64c373879514aa 0x320c35d8c4f0aa6 0x7340cc89468b13) (w 0x3394314878580be 0x1c142c4882f054a 0x2f9c19c85d70a06 0x171c2e5855307a2))) (q (q (w 0x1aec62787951906 0x16260c986e70072 0x1e162e385cb0f09 0x1e3615182a5105d) (w 0xce467287850c51 0x2f9c5ce882f0b96 0x162426182430f1a 0x313c3ca8c830aa6)) (q (w 0x64c37380390d76 0x1a0c37341938e36 0xce452a871d03d6 0x79c35d8c4f0b96) (w 0x2f9c64187950326 0x90e35d8c4f1906 0x1aec6278be71905 0x7ac67286e68987))))) (q (q (q (q (w 0xce40c981ed0c52 0x3c42e580390986 0x1aec6278c83105e 0x20440240f18486) (w 0x1626112816910ce 0x1b9c3c68261059d 0xce4078858903d6 0x64c0f382430986)) (q (w 0x172c3ca8c4f0aca 0x3c635d80390aa6 0xd5a0c9c59d06ad 0x2f941ab424381e2) (w 0x6c0ef44c381e2 0xcac179401b83c2 0xbce3c0836b06da 0x90a213c4270d61))) (q (q (w 0x5e45c942439766 0x18a601980388b13 0xd5a3c2c5e11325 0x1c8c2ed859d0c52) (w 0x18a6078871b09d2 0x78c5e7835d0955 0x31f425f81770f27 0xd5a3ccc501105e)) (q (w 0x2f9401b80f11482 0xa240848c6e8f7b 0x20411888b103a6 0x7820e9c50102d2) (w 0x1e644d781a506ba 0x123c47984a718fa 0xa2639084bb0a02 0x26c450189ff03a6)))) (q (q (q (w 0x23cc25484a70046 0x1c8425d8501091e 0x2b241448a6c8047 0x1c84280858b0476) (w 0x22c20e9c48f11e6 0x5a411f82351a92 0x8c0e98cab0a9e 0x123c47984a90072)) (q (w 0x1c7439084bb0a02 0x1fbc37340238c52 0x146463188b083a7 0x247c37342358a02) (w 0x1aec05881e70402 0x292a11dc6290e3a 0x20ac59882350f1a 0x140401c80f10476))) (q (q (w 0x17642bb86290e3a 0x277c42b42898e46 0x204c450435d8f1a 0x129e2bb80b10dce) (w 0x1e40f1849f146d 0x22c4314871d0a02 0x694314871d0a02 0xd74261449f8072)) (q (w 0x12cc24f870509e6 0x69411d895f1162 0x1764605871b0512 0x140401c80f10046) (w 0x334c39186290e3a 0x6940d188b08047 0x80439185d90a02 0x244c0b288b08347))))))) (q (q (q (q (q (q (w 0x8ee10085010036 0x22f412d8b1f0c8d 0x80411d81a50346 0x140401c80f10d76) (w 0x68e2bb86290e3a 0x1c8c2ec8a410985 0x8c66981a30513 0xd765ee801a8347)) (q (w 0x127e0118cd30f79 0x2f7451c878d059d 0xd741008501034a 0x1c8424f835d8402) (w 0x1c7428080390346 0xe20d1c0230c52 0x18a438e850106ba 0x1c8c2a287210f7a))) (q (q (w 0x1c7c66980230346 0x9644d340238912 0x323c01182428347 0x8e66980230d42) (w 0xd5a121c1d706d9 0x143438a435d89ea 0xdc2ec85dd0e42 0x1c740118723093f)) (q (w 0x16741ae40238c52 0x1c6c52081928953 0x2ecc25486a08987 0x191e254871a8a9f) (w 0x1e3407d84a70cc5 0x1c6443384bf0e42 0x1c8c314871d0072 0x127c078864681f7)))) (q (q (q (w 0x129e314871d0e46 0x1c8c24f80f10985 0x3ec24786290e3a 0x22f207dc0390066) (w 0x65451c84c397ce 0x80442b85010bca 0x18a438e8be51766 0x191e07d80390046)) (q (w 0xd5c331c59d0e35 0x1c5632384a68e0b 0xce428085e50985 0x18a438e80230e2a) (w 0x130e32380fb0072 0x1c8407d88570511 0x654314871d097e 0x13e41ab42898986))) (q (q (w 0x18a438e8723093e 0xa2435080f10c8e 0x18a438e84bf0e32 0xa2639186630986) (w 0x20bc261c487165d 0x12ec38a83390bca 0x18a438e8289098e 0x191c07d80390046)) (q (w 0xa262618c7c81f7 0xa2435084f90e09 0x8c07884bb10ce 0x191c01c8723093e) (w 0x130e314871d01f6 0x74a263c4f90f05 0x130c38a83390402 0x2c432380fb03ce))))) (q (q (q (q (w 0x18a438e8723093e 0x74e48f872081f7 0x74a261cbe70045 0x80437384c30512) (w 0x18a438e86bb0162 0x153c0f380390046 0x1c8c314871d093e 0x129a011c71b01e2)) (q (w 0x8d2078c6bb057e 0x1c7407d85011112 0x3c435080230c52 0x176436540238072) (w 0x72423d40f18d92 0x171207dc38b0baa 0x27ec64b84e50386 0xe2c2ea851b01f6))) (q (q (w 0x145c18d8d9681f7 0x74e3dd838b0baa 0xe2c2ea89b708f5 0x3ee07d81d30a26) (w 0x256c21a8b1306ad 0x196a0e9c0f10aa6 0x74c224845914a6 0x3c426d86cb0b3a)) (q (w 0x8d607d86b50d86 0xc7c42884b706ad 0x16740e98977037e 0x1b0c07885530d96) (w 0x145c07d86b50696 0x3ee2ea838b046a 0x6fe01380330d65 0x279468a8b1d1609)))) (q (q (q (w 0x1ad4362863f0cb6 0x52c1be81470282 0x11bc1b883070c42 0x338c1f441d388da) (w 0x18120e7c1cf03a2 0x2a0211ac3fb07fa 0xed41164289804e 0x74c1984307876e)) (q (w 0x1b120e9c133008e 0x1af461680fb03da 0x2f4c47781d30d66 0x10ec2248bf9169e) (w 0x16c2b9856b01e2 0x1a4310807900ea 0xcf4198834b0f9a 0x10ec4a481310d86))) (q (q (w 0x3ee21d89d90bae 0xb4c168818d1991 0x74e2ee89d0831b 0x177436541ed8d96) (w 0x3345b1880e8663 0x224a1bec571019e 0xfa60d48b630ade 0x15a41f08803121d)) (q (w 0x17b427883a687f7 0xa440cc85d50d82 0x2941fd86c70b42 0xdf45f18b4f101e) (w 0x206c03c83e90d86 0x3ec422437d9632 0xdf448783a78baa 0x206c1f4880f014a)))))) (q (q (q (q (q (w 0x2c421bec0791632 0x7c03c85d5021a 0x1e409a87c70006 0x24fc25281e487d3) (w 0x20da1fdc0790baa 0x1e41fd87b90092 0x5f2024c3e906fa 0x5944fb85fb074e)) (q (w 0x1340d7880f1622 0x1e42ea804906de 0x17ea0bec3e906fa 0xcbc2ea880f01f6) (w 0x1241b7817d127e 0x1261f480790baa 0x203a07dc107101d 0xdf63c4817d947a))) (q (q (w 0x1ad409d810d15a5 0x31c31f8133006e 0x196c1be8bb503ce 0x253436543a78baa) (w 0xfa636281bf0d86 0x154c5da83a70402 0xdf609a837d0baa 0x3ea1d3c2c10a1d)) (q (w 0xfee1be807300da 0x203c1fd804914ad 0xdf61be807300da 0xd1409143fb97de) (w 0xff659b847b0247 0xdf61be80f907f5 0x1b121fdc33108e5 0x2ed44958203137e)))) (q (q (q (w 0x196c407863f027a 0x4d43fa80a117f2 0x17540338c6714c6 0x1af419880490d72) (w 0xddc1fd443b86fa 0xdf435e843b0c42 0x1fd2024c0490d72 0x196c5a58adb0fa2)) (q (w 0x71c0a381410c7e 0x5f21fdc37d0d7a 0x18fc5a58adb0fa2 0x18841fd80491256) (w 0xdf435e81c70876 0x5f603989068093 0x29c41b4c36908f5 0xdf6281813508fa))) (q (q (w 0x4d41be83e706d1 0xc3c25c436988fa 0xdf61b5836d061f 0xdb423d830f08f9) (w 0x10941b0430f86d6 0x11ec23e836b92ee 0x10ee3e2803687f7 0xfee394837107f5)) (q (w 0x1b3224fc07303c9 0x262a252c6e104b2 0x129e6428aa7084e 0x2d5a25bc3b5186d) (w 0xbec4358515009a 0x15cc3ec8a2b1312 0x32aa261c06d0006 0x200c22144e58ad6))))) (q (q (q (q (w 0x14bc296828d0a27 0x7a446245178ad2 0x14b62b0876a8a37 0xf82297c5bf115d) (w 0xf8608783bb0a2e 0x1daa2a7c3ff08dd 0x4c3a945a189ea 0x17962ed85d90e9a)) (q (w 0x24c04a803d00b1 0x43c49188c680b3 0x15cc67d40938012 0x7263b181c88bdb) (w 0xb42302c1f70d25 0x1862314c1330506 0x2fa41ec46478802 0x166c328466388de))) (q (q (w 0x157c1b346938caa 0xe1e27e83868d43 0xf0a35dc4ff156d 0x1b9e01b83570572) (w 0x1ca2350c6a107b5 0x186a382c85f15fa 0x155c3b947158542 0x1c860ff82d48e33)) (q (w 0xf2c4458967085d 0x13f463984e5135e 0x1f8401089148ed7 0x2bec08581070ee7) (w 0x1e0e3bd8027088e 0x9c422810b0ee5 0x141c3c188d30066 0x1f823b9c0790ef6)))) (q (q (q (w 0x1f1c09a804b003e 0x141c59e8079004e 0x25e43e3478380f2 0x1e0e3c1878980f2) (w 0x78c01384030fc1 0x141c3c181e1009a 0x1dcc019878900f2 0xcc34c440398aa)) (q (w 0x100e20182bf004e 0x6fa34cca4d0265 0x43440d44038806 0x1e0e43685968ee7) (w 0x1f1a3bdcc090ef5 0x1e3628381ff02ba 0x1e661b7833b06d9 0x1c323dcc19105a9))) (q (q (w 0x1764419467f8cfe 0x1d523e2cbd50f7b 0x176438845e58bca 0x1f3610082d48f93) (w 0x34d23ecca830c19 0x1d223dec2a30f7a 0x169437647ef87fe 0x169431748138d9a)) (q (w 0x298c6b148158c46 0x19742d28668903b 0x82c13282cc9057 0x20fe5318614905f) (w 0x1f6a422cb4b17f6 0xeca428c6150b3a 0x141c41443b38696 0x143628680369053)))))))) (q (q (q (q (q (q (q (w 0x24ba42fc4fd1a11 0x141403248678bd2 0x21ae5b4803680cb 0x552123c4ff048d) (w 0xafc2634155834e 0x131e2818924834f 0x35ca444c5551201 0x17a4182487190e2)) (q (w 0xd1e0048346860b 0x100a2f4c57316f1 0x13e4486488b939e 0x225e28089129127) (w 0x10fa2c7c1950b1d 0x9c1d3443f804e 0x22862af83da874f 0x1fda453c5651001))) (q (q (w 0x17ac49747f78ac6 0xf862b883e08bd7 0x1f920c2c56b0309 0x3240cf47e58ad2) (w 0x22be15c8ca4833f 0x3fa1d2c2dd0749 0x5940db40ff8572 0xae601b84a2836f)) (q (w 0xb1e1608037058d 0xd82251c1c70d1d 0x15a41e8486b90d6 0x22262cd888887a3) (w 0x1c623dec7bd006d 0x15cc25e47198bc2 0x224e15f8892897b 0x6121f0c22707c1)))) (q (q (q (w 0x7d40db418589fa 0x7d61e182b8836f 0x1a15cc41d015d 0x1b0a461c26504be) (w 0x145c29f48c598ea 0x1dc0ba45178a82 0x319439741758a0e 0x234e56b89f88a7f)) (q (w 0x1e400c8bfd10a1 0x335408681330262 0x232c66a810d11de 0x236e66a810d0522) (w 0x23963a4859d0ead 0x1b3e37d85a50d9d 0xfdc083830102b5 0xed42b88d0f1276))) (q (q (w 0x24062838ba491e7 0xbec0018d05167d 0x23061af869f1182 0x221a483c05f03a1) (w 0x4343d9490d8372 0x138e2718bc48f67 0x244e31b85d90c69 0x24760f9893d05a5)) (q (w 0x65e0e081c3032d 0x247e37085d90dc5 0x18c205dc03d0175 0x176c335492580be) (w 0x18443a1492b8ce2 0x18462ed86370e46 0xfec38e8d250e79 0x34321fdc6110c62))))) (q (q (q (q (w 0x18462398cef1506 0xaee23982bb08dd 0x1f92497c7b70a79 0x156c1ab47e58a92) (w 0xee411385409273 0x1294359493f8ae2 0x252646d8356894b 0x1b621e5c3cb0aa1)) (q (w 0x19124a8c6b30aca 0x1b8a4adc6b90eb6 0x21ce439865d0542 0x111a302c1fd0c09) (w 0x353a482c445120a 0x42c6ac4973865e 0x143e1e1850e92f3 0x4344bc810b00fd))) (q (q (w 0x1e42838133026a 0x26060a3847280ff 0x262e35985a30d8d 0xea61e487630751) (w 0x1994374813f0c55 0xdd43724993995e 0xf243d549958dde 0x1eae1d1879e8793)) (q (w 0x26ae06380110269 0x1cf24dfc54905d1 0x26724e0c70d18b6 0x13fc17888cf1ae2) (w 0x2a9c213897685e3 0x2fc43d38c86884f 0x14443b7499d9492 0x18b462d86268a23)))) (q (q (q (w 0xc5c28a84ca8edf 0x1b7427486da9397 0x3a411c80e4939f 0x82c018805881d3) (w 0x16618c80ea8063 0x1f9c1b680470979 0x18d21b6c5730ef2 0x2d6a396c72d0296)) (q (w 0x8940c649d1800a 0x202a4efc28d051e 0x89446d480b84c2 0x217c66b422593f2) (w 0x19240a1864293d7 0x4ec33249ef8c72 0x8dc0e18c3c93ef 0x1b6c24186d893f7))) (q (q (w 0x28065dd86c293ff 0x2bb2501caf908f5 0x319c5848adb0186 0x13443b34a0f9672) (w 0xbbc27a83551126 0x1bb42ce86f489a3 0x187c440893a8ecf 0xed42b88a7b12f2)) (q (w 0xed42b88a7a8c3f 0x28661518cb29103 0x9ee13d89b904f9 0x2eaa4dcc9470c45) (w 0xddc4c04a2380e6 0x3e447d87f49303 0x28d61ff8ae291f7 0x1eea072c3c101c9)))))) (q (q (q (q (q (w 0x132626484cd0636 0x39247cc01911f1 0x17743a540e5878e 0xc03889f09483) (w 0xc5968b6e93e3 0x6c0da81af1162 0x140442b820117ba 0xe4e1c9847c9493)) (q (w 0x286a525ca630c19 0x33744ed4a1b8aaa 0x294e274866893b7 0x11e250dc66f1436) (w 0x183a481c47b1206 0x2d8252bc0cf019a 0x24ec4798107021a 0x2b4401828e91e7))) (q (q (w 0x29ae1da844316a6 0xd9a536c35b18f1 0x159c0118561174a 0x42c1da8c2294e3) (w 0x1e5c2ad88f314ae 0x159c011856106ce 0x18bc0f886ec94af 0x19dc0a3800e94f3)) (q (w 0xe1a53dc0cd019e 0x29c21c3cc131822 0x14541214a7189fa 0x13f417d8a2b0d3e) (w 0x28ae3cc82e88487 0x4f4675841d0919 0x1e5c2b380230aa6 0x234624388d09537)))) (q (q (q (w 0x234254fc41508f9 0x24bc2c94aa7876a 0xeb61d6854907e6 0x159c01184ff1749) (w 0x274255bc56106ce 0x121c5a98bdb0146 0x159c0118553076a 0x1e5c13b856106ce)) (q (w 0x29c655b8a7113a3 0x74a2e8c5d113d1 0x33e455686671536 0x1064562832b0e86) (w 0x9dc4e88aa707f2 0x159c01183b50f2e 0x1594392856106ce 0x274420a88d093a3))) (q (q (w 0xd9c2b38023076a 0x23463cb82770ac2 0x18ba4dec0cd1379 0x26f24e8c70b00be) (w 0x1d4037815b0772 0x42c0ad49bd9a0a 0x252c06780cd13d3 0x2b1454dc3b511e6)) (q (w 0x15841b388d114ae 0xbda553c5670046 0xed45b08107019a 0xd9c13b8aa711a2) (w 0xbde2b380230ac2 0x1652515c2fb1455 0x44c4684595925e 0x122a497c5670046))))) (q (q (q (q (w 0x684297821902a6 0xfba0a9c5610aca 0xfbe56282e90fca 0x4cc41b80730fc1) (w 0x14be50681be8917 0x1f962ea856b0035 0x28360da8b47112d 0x2cd2012c02500b9)) (q (w 0xb543e588f5032a 0x243444b405d8a02 0xe6c5f8490d8a02 0x25c3a6439b9542) (w 0x127e0bc849e954f 0x1802082c1050c01 0xd5a55bc07300da 0x74a55dc72b139a))) (q (q (w 0x2e740c641d387fe 0x2b4e1538a7e831b 0x2b864e685e50e55 0xd72571c4291839) (w 0x34ea574c367062a 0x2ba2576cbd712ee 0x26a450f4ae98bca 0x1d1c27a8aba9353)) (q (w 0x2ba41b389f9062a 0x1ab6356874713f2 0x10ca44ac89508f5 0x17c45854abb93f2) (w 0x2bf64e6843295d3 0x1ab456d8a7715d1 0x18cc2808a5a95d3 0x1c3c42789810e9a)))) (q (q (q (w 0x23e2319c9cd0d5a 0x2e7c31985071462 0x1cc067801f0e3e 0x273423580170d5a) (w 0x28fa319c5f10ca2 0x11cc350837105d6 0x273405f80170d5a 0x1804066871f173e)) (q (w 0xd1c23585f10c66 0x2a5a2f8c6330c02 0x17c40d481090012 0x7f43c941a98d5a) (w 0x1d3225fc4bf02ee 0x13a447c84ab0a2a 0x1d1c24487fd1376 0x1ab45da801f0042))) (q (q (w 0x1ff403881328be3 0x10ca038c1090d5a 0x6a439580710bca 0xd1c300407193f2) (w 0x179455d443380e2 0x1a860d4872b0c67 0x34dc3a987f90de1 0x2f2425f856b0d8e)) (q (w 0x1a844dd84e90e9a 0xa4c2f284330a0e 0x1c430080a117c6 0x1cac00b86ad062a) (w 0x1c63a384890352 0x18cc03884e70be1 0x1cfa038c1a90e56 0xd5a050c6ad0226))))))) (q (q (q (q (q (q (w 0x7dc4aa41a995c2 0x1ff4274874d097e 0x1ab428284890e8e 0x10ce03c86ac83ef) (w 0x1bc225fc38b061d 0x80455345e59ad6 0x1bc4242829305a6 0xc541b3870f0b66)) (q (w 0x1216570859f0d5a 0xd9c100811f0e99 0x121208fc6ad062a 0x1f2c4aa45b38866) (w 0x16cc0f181771022 0x47c35684850a0e 0x16cc699866c8b67 0x6d400d45b38b3e))) (q (q (w 0xb4c3e582b102ca 0x22a44aa46338d5a 0x10cc0f182d3055a 0x141c13b8633148a) (w 0x16cc08f86ad090a 0x47e3aa859f0bca 0x2ef2219c20105a5 0x13920c5c1650316)) (q (w 0x2e7c1ff875304c6 0x2bf2131c46b07f2 0x17ec300448593f2 0x98c53e84491a96) (w 0x80412186f10e3e 0x1e40fb85890e9a 0x1d1c3fe89bb09d2 0x90e24286ad0912)))) (q (q (q (w 0x8043638a210de1 0x1ab43a384e90e9a 0x79c24289cd002e 0x19b457485898ca2) (w 0x90e08f81990486 0x1ab403887730ff9 0xcbc3bd459f890a 0x1804261871f04c6)) (q (w 0x26ec0fb848906ce 0x2fc3a384e90e9a 0x3b43fe881b0be2 0x1ab42cf86df0486) (w 0x16220fbc48509ce 0x1ff440d81f70186 0x90c07684850d5a 0x1f1a0fbc59f0dbe))) (q (q (w 0x20a40cc811f01da 0x41440d411f8d5a 0x4163568071110a 0x131c082811f0dbd) (w 0x121427386ad1376 0x218c126410583ee 0x121408287fc823f 0x1c7c24780a0820b)) (q (w 0x7de0e485cc8143 0x4cc356815d0529 0x5e428281db026a 0x2aa43a9415d8d5a) (w 0x90e356850504b2 0x194441e8ae910e9 0x2adc12682c50182 0xd9c0b6815d03c2))))) (q (q (q (q (w 0x1ab42828017062a 0x90c16080370142 0x2adc03c8bfc802f 0x1ab4282801703c6) (w 0x1c46a840178d8e 0x2dbc55b81b5035e 0xb4c28281e303be 0x1c635680170de2)) (q (w 0x5e412680bf15c9 0xb54128807102da 0x1b1c356831506ce 0x5fa00bc0170de2) (w 0x5e35680170402 0x1ff43a68079097d 0xc541b3835709d2 0x1ab428281050e56))) (q (q (w 0x5c01b874713f2 0xc541b381a8802f 0x5e00b89bb13f2 0x4ca038c503095d) (w 0x167454040a18176 0x193427884030caa 0x1054329864b0aae 0x191417a87a71516)) (q (w 0xafc31f40bb881a 0x64a082c1130c7a 0x18fc2f084f30ab6 0x175c27e864f0caa) (w 0x193405d84150ca6 0x2532082c1050ae6 0x30841ab415d8aaa 0x34ac144864082ff)))) (q (q (q (w 0x155c05d864d09e6 0x105432981050c96 0xcc1ab41938caa 0x192c2ab80bb09e6) (w 0x19342ce8193020a 0x105432986550bb2 0x33042e288b08177 0x5fa082c5010402)) (q (w 0x167432985570bb2 0x1954325864d09e2 0x20b4178863a82ff 0x2f1c1d585d08327) (w 0x5fc2b680bb13e6 0x2b220d4c0bb0faa 0x14442b682e50326 0x6a41c584ff0ef2))) (q (q (w 0x5fe05d817f0ada 0x13f41c582fb06d9 0x11dc54289768327 0x26920d4c0bb02fe) (w 0x5fc0c989770756 0xe441cb89670176 0x19dc4a9417f8352 0x6a64c380168327)) (q (w 0x114121c987152d 0x4240048133008e 0x312c4bb41938326 0x25ac21f864c84c7) (w 0x1bc03686450c7a 0x5fc51e805b00c2 0xa260c986410c86 0xa2414ac6770261)))))) (q (q (q (q (q (w 0xc564118d2885e3 0x4d21b3c553074d 0x18ea1cbc2890cee 0xd9c23483f30152) (w 0xc54178839710b6 0x64c32082890cee 0x190c0bf864f0176 0x15142d6864c8327)) (q (w 0x195432780170d26 0x11e4224817f04c6 0xa2605d865308fa 0x35ec1308ce51281) (w 0x1f3c1c182630d56 0x5fc05d847d12e2 0x11e4144856d0326 0x98c23c42898176))) (q (q (w 0x11e218ac0bb05e3 0x15b46bd43678176 0x1ac44bb43978682 0xc541b38397074f) (w 0x2ec23e817f0176 0x10fe05d847c86cf 0xd9c21f838308f1 0xbd21b3c0bb02fe)) (q (w 0x289221fc0bb1b02 0x324c14e44778176 0x15cc18683170f4a 0xc5c4b883a0862f) (w 0x5c10f8477175e 0xa243208c210176 0x18fc1b386530ab6 0x2ec178817f087e)))) (q (q (q (w 0xc54230801685e3 0x1904178864b09d6 0x5fc32785e10512 0x2ec23e83670ca6) (w 0x3d407981568177 0x29bc5d3863a82ff 0x17bc4e3428998d6 0xb0451989ee85e3)) (q (w 0x2c0c31d43158c0e 0x181c17888fb062a 0xb044f780f90262 0xb0430389ef0512) (w 0xc565ae801685e3 0xe8c26088890ca5 0x15cc14e844715ce 0x5b40b982eb0c96))) (q (q (w 0x190410f824f06a6 0x195400b89170ac2 0x18f44c3837709f6 0x20dc0238645017e) (w 0x16c03780450262 0x23843fa80f90c76 0x1924144861911f6 0xbc43218c210c7e)) (q (w 0x29bc470863a8513 0x19241448c4114c6 0x18ac69287068513 0xa7638286a30e4a) (w 0xc5e32780c10d89 0x1d221a9c2311159 0x1d143a585d90a1a 0x1d2a1b3ca410e4e))))) (q (q (q (q (w 0x340a1b3c3670bb6 0xd9c0d086d50bba 0x17bc00c807a887f 0x2a8223bc1310266) (w 0x10541b087a708ae 0x12be5288036890b 0x12bc3e2820d0249 0x11d401b836111ea)) (q (w 0x1d02092c1990c3a 0x11d63888d1718b6 0x17644328d250e85 0xdc41ce891308ea) (w 0x8340ca824708f6 0x142c47a87c510be 0x11d601b802306c2 0x61406088ab188d))) (q (q (w 0x23d46088941160a 0x71c01b85bd0b6e 0x242c33f44bf8852 0x18c402f89c08983) (w 0x1ebc14544c38696 0x16dc362831709d7 0x13aa288c2510b7a 0x176c36586550182)) (q (w 0x12fc5b282a50a22 0x94423a842904ce 0x49425785bd0b6e 0x66401b84850046) (w 0x71c0868476897f 0x2d9410584c10696 0x30a2260c429006e 0x614623858714ba)))) (q (q (q (w 0x30c45f58c111282 0xfe40e384290982 0x12140118125095e 0x12fc16a843b0332) (w 0x8343e24125806e 0xb5421d812506c2 0x66401b84af097e 0x12163e48712824b)) (q (w 0x311a257ca2f08f9 0xdc1308b051986 0x16644e5847c897f 0xdc16882d50d52) (w 0x12be09284ae8983 0x35ec3558ce510d5 0x25c423c838304c6 0xdc011856d08fa))) (q (q (w 0xa94612438386c2 0x6442cc44eb82d2 0xb5416884c10d52 0xdc2b584eb10d6) (w 0x176c31844eb86c2 0x86c0a745118c6e 0x92c0b781710442 0x53e2de85b7049a)) (q (w 0x176c39986fd062e 0x1954060814e8437 0x53e10d87390e06 0x86e36585db0d89) (w 0x1aac1288269029d 0xdc00b847909d6 0x86c1c183610332 0x16dc4ab8654829f))))))))) (q (q (q (q (q (q (q (q (w 0x2f7c10d83830b7a 0x2d9421d8251054a 0xd845a185690f9e 0xc5c1254221806e) (w 0x94410b82210bb6 0xa9421d8bdf0516 0x2d0c2b487cf16ca 0xd841c1821b029e)) (q (w 0x16f42db8125095e 0x4961b38199006e 0x247c2ed89a90db9 0xd9c0d081251a06) (w 0x30f42ee8832824b 0x23d4618880b029f 0x26cc4348221806e 0x1ce2092c125087e))) (q (q (w 0x1d0a1b3c7330bb6 0x5a1c1c7250bba 0xa8c0a7443f94aa 0x1af2257c037054a) (w 0x79c54c43318662 0x161e0d38c4689d7 0x2fac60887c5030a 0x79c09281c70462)) (q (w 0xb4401b8207041a 0x176c32a4231806e 0x1edc53087ac8b13 0x21ac0d989470b33) (w 0x8c6118803705a2 0x8c42cfc2d3006d 0x31cc29884888463 0x48c1744531830a)))) (q (q (q (w 0x48e14d899715f2 0x9245d7842912c9 0x8b4141894e8493 0x176c39e429b8456) (w 0xa942cc45b38e86 0xdc34182d516ca 0x8c42e2c3610466 0x48c17387828b9b)) (q (w 0x1f8c053809f0ad2 0x8cc01b8ad50456 0x11dc03a80d08247 0x105421481310c52) (w 0xdc2b482270f9e 0x8b2115c361038e 0x48c141822b129e 0xd845b2820b0322))) (q (q (w 0xdc2e682cb0376 0x1434091c2310466 0xa94136891e8457 0x49401b85b50f8a) (w 0x8c41198293042e 0x11fc59b45cd8456 0x282c4b782e7160e 0x7dc1ce83fc88ff)) (q (w 0x27c23f85d513ca 0xac400480a70156 0x121c0b2823315aa 0x29aa04fc03710be) (w 0x6445380d111ae 0x2c7c0988133017e 0x27c1408283044e 0x121c11882170a42))))) (q (q (q (q (w 0x48c01b85cd10be 0x8cc14d822b01e2 0x14c42c3409f8462 0x6ec1068beb0f8a) (w 0xdc04f81e70596 0x8c41198125038e 0x1774371409f8246 0x2d1c0a741238daa)) (q (w 0x8ae434803710be 0x85c2da826d0245 0x26cc43482210526 0x27e0928231013e) (w 0x88601b8c3110d1 0x47a118c5b50569 0xb54128827d01da 0x5cc2de85b70b6a))) (q (q (w 0xa4c11084af0246 0x47e0928331006e 0x47c0dd8cdb029d 0x49411880170ad2) (w 0xa4c1988869013e 0x12bc091848f090e 0x204115411f8442 0x47c1c1856b0976)) (q (w 0xf44244411f90d2 0xe0a115c4bb030a 0x79c0e3822b034e 0x47c4348261059e) (w 0xa0e1988125006e 0xdc110886f029d 0x5a08fc283023e 0x70c118888716ce)))) (q (q (q (w 0x1f2c07887c5123e 0xdc58f82d50856 0x121c149809f024a 0x2d9c4584221891e) (w 0x9d41188195002e 0x27c09280f104e6 0x47c4d4848f090e 0x247a141c2370526)) (q (w 0x88408f82831352 0x287a110c03705aa 0x28ec0e841c98392 0x16e41338b3302e6) (w 0x49411082d50b7a 0x241c242429b806e 0x244c0b98195048e 0xb5414d80f10f7a))) (q (q (w 0x16f42dc8221054a 0x88608f8125006e 0x91e3a185d90e81 0xdc15287bd10be) (w 0x7243dd429b8a1a 0xad436041c989fe 0x148424481850db2 0xa4c09285b50026)) (q (w 0x71c08f82210536 0xdc57684ce8597 0xab415787c48707 0xb2c123885f0706) (w 0x47c01b82210536 0x2c7c14187428443 0xabc3da883310be 0xdc16a87cb0582)))))) (q (q (q (q (q (w 0xac455084748537 0xb2e08f81650b1e 0x47c1658aed04e5 0x30c40cb88328707) (w 0xb5414d83830856 0x8841ce80370f96 0x2a7c011429b823e 0x26bc16a8c29097e)) (q (w 0x1f144ba80130392 0x72608f839d006e 0x13321c1c7cb006d 0x147c18f84fd0856) (w 0x70c0cb873518f6 0xe0c1ce80370392 0xb2a0e1c11f0442 0xe7401b82d51862))) (q (q (w 0x70c08f82210706 0x1d0414186e08393 0x176416a8c31163e 0xa9c0e1885f0536) (w 0x70e2cf80370392 0x1d220e4c9a9023d 0x2012110c74b0bb2 0x70c103820d0f7a)) (q (w 0x72404f81c7006e 0x91e0d382468507 0x91a14dc541002d 0x70c078812503ce) (w 0x16e41f240f18392 0x244c09281e70b7a 0x72401b81c30422 0x11ec6cd837c848f)))) (q (q (q (w 0x91c242838b0f76 0xa0c48f80f109fa 0x70c0f381c90442 0x49427540f1823e) (w 0x70e50a8016823f 0x1d120e4c11f0b3d 0xe5a110c74b0bb6 0x105423e84790fda)) (q (w 0x13a123c9b306c2 0xa2027c5a70b52 0x32f44958ac707f2 0xdc15282a3054e) (w 0x1bf4288836706c2 0xa619283270c9e 0x1b7410f821d0001 0x53412082450052))) (q (q (w 0x86c0b985b302e2 0x2a42000c3270dfa 0x32f4563842512ee 0x9b436e82a50546) (w 0x135c26a83230002 0x49401b85b90b6a 0x8844d983610526 0x19fc10d81730b66)) (q (w 0x25dc45d400181e2 0x13c212886d01da 0xa9c65e892b158e 0x71c01b82a50546) (w 0x5341b38361013e 0x5cc2d9817102de 0x1bf428889b30436 0xa607887510c9e))))) (q (q (q (q (w 0x87c2fb803b0d15 0x9f413685f302a2 0x138401486dd0432 0x16d437e87510002) (w 0x72414981250b72 0x5bc0a6822106ce 0x5cc2d98a3702e2 0x24c42ea80f10436)) (q (w 0x144409285bd0b72 0x1154124400181e2 0x21ac0e086810053 0x408f82d50d06) (w 0x26cc1b081c9006e 0x2f6c00b400181e2 0xc5c06085888077 0x26fc355404f8436))) (q (q (w 0xdc2c9847912e2 0x40e8409f8baa 0x609285bd0b72 0x10a42cb88e3013d) (w 0xd844d9800104d2 0x62ea80f1006e 0xda204fc0f106c1 0x144402f867f140a)) (q (w 0x1754078820b0f9e 0x27c01b800100b6 0x27c01b826705aa 0x1a0430e8592823f) (w 0x2d941688775047e 0x47c0a6c03710d6 0x27c2ea80f1038e 0x28141e48478823f)))) (q (q (q (w 0x140c1b4838505ea 0x70401441518baa 0x14443408c59040a 0xdc0a8867f00be) (w 0x27c000805b01e2 0x3c44d9811f02ca 0xa656b80168003 0x27e078836b1365)) (q (w 0x175c62d856b0b65 0xc3402f82470046 0xdc43f489770cfe 0x26cc000809f08fa) (w 0x27e078836100fa 0x433f8aa907f5 0xd8420a807d0bce 0x11ec50280f11366))) (q (q (w 0x26cc1b0809f08f2 0x69c2d9400181e2 0x86c1b081251362 0x160c0a6407d81e2) (w 0x26cc1b081c700fa 0xb4411f82d503ce 0x3c45b2803710d6 0x27e2b584c080fb)) (q (w 0x8fc03e8b430b26 0x1a044358b6505a2 0xd8401b80010a22 0x259203ec0f11366) (w 0x81413481c10a66 0x1a0403e843b18b2 0xd840008511006e 0x144467980f11366))))))) (q (q (q (q (q (q (w 0x3c41b080370002 0x1b742ed86e28003 0x3c6151818c80fb 0x16dc23c88490d55) (w 0x86c10f80370b7a 0x9cc21d411f802e 0x83458f41258f8a 0x99c130814e829b)) (q (w 0x130c3864151806e 0xb4c02e8cc082e3 0xce43e6836080bb 0x69e01b85bd0002) (w 0x69c0ca8b1f0209 0x16f400083390402 0x492082c361006e 0xce41b082010f96))) (q (q (w 0x41401b85bd0002 0x416434836115da 0x249a092c0370856 0x10a45ef823d15b6) (w 0x7cc0ff89b316ca 0x9a4092820103f2 0xdc2de80010672 0x27c23c4125820a)) (q (w 0x8fc0828b430b26 0x110204fc03705a2 0x11ec098833b014a 0x21b441c8977020e) (w 0x2d94435809f084a 0x8044d981f903e6 0xdc2de80010672 0x1a1c50341a7820a)))) (q (q (q (w 0x2ffc00f81e512ee 0x107c21281a7026a 0x21ac168809f082a 0x7cc0ff89b316ca) (w 0x419c820103f2 0x49408280370b7a 0xce43418b98834f 0x41401b85bd0002)) (q (w 0x86c2db88a48383 0xfe445041c98b7a 0x16cc00b82ef023e 0x77c28280d70a82) (w 0x29406680230392 0x20a433f85c5017e 0x41434187e504a2 0x5842cf82a500fa))) (q (q (w 0x21ac0e0807300da 0x419c89b305aa 0x58442e80370b7a 0x21ac0e0807300da) (w 0x16f4000833905aa 0x6a03ec1a7006e 0xb4c6188a39168e 0x69c082803705aa)) (q (w 0x419c807d0a02 0x2f9c00b407d8b7a 0x7e404f8cc8823f 0xce40da886b05aa) (w 0x1f401b85bd0002 0x41401b818d1366 0x1a9c0a7409f80fa 0x143401b85691686))))) (q (q (q (q (w 0x12ba0a7c105013e 0x140401b820117ba 0x14342de80010672 0x8c4091418d820a) (w 0x6d40a78017031a 0xcc403e81990526 0x53e082809f0a1a 0x347c28c85850bad)) (q (w 0x53c42b8c1904c2 0xdc04f82010a02 0x4142de80010672 0x163442b409f80fa) (w 0xce401b81b50372 0x1f408285bd0002 0x634524414f813e 0x53c0a882cf0ed6))) (q (q (w 0x16f400083390026 0x4e0828521006e 0x167c16a81b510d5 0x1f401b81250026) (w 0xf445f384ca8027 0x7cc4d98c27084a 0x419c820103f2 0x1f408280370b7a)) (q (w 0xb5401b4125813e 0x10a402783da834f 0x16cc33f89b305de 0x4c28285070a02) (w 0xce42db8023024a 0xfe408285bd0002 0x2f244d94013813e 0xce42b48013082a)))) (q (q (q (w 0x27c08285bd0002 0x63415a81228027 0x54419882cf0526 0x16d4280814f0a1a) (w 0xdc2de80010672 0x5c03e8199020a 0x6d42cf40138026 0x1f400981a710d6)) (q (w 0x1f45c088988027 0x16f400083390026 0x7e40f98c2701e2 0xce4082807d0026) (w 0x62de80370002 0x159c009c94d12e9 0x2ccc4198cbd006f 0x7cc0fc80330546))) (q (q (w 0x32f401b8b04809f 0xb441a980331066 0x8c0fc81f3009e 0x13e00086f6806f) (w 0x1f635c8bed0cb1 0x4cc031809301a1 0xdc08684770262 0x41ab403781a6)) (q (w 0x2b41838512813f 0x1754440822e81e3 0x48e0398d5a820b 0x452c8b2506fd) (w 0x4941408948824b 0x1e452c81230066 0x295c03680730c1e 0x23da092c0010d92)))))) (q (q (q (q (q (w 0x494055c8c70156 0x1cc30780790246 0x1e744fc412380da 0x496004800511b6) (w 0x1bba0a7c5c31545 0x54637a86ed02ba 0x7c453c815d0c6d 0x19342ce865482bb)) (q (w 0x1c4c2ce870a831b 0x7062ce873a834f 0x7260d382ef111e 0x18ea0e8c2f10c85) (w 0x253436e41df828e 0x25a0f2c6e30db6 0x429640978002 0x8662b380228417))) (q (q (w 0x18da10dc9250e19 0xafc103821b129a 0x814317816900fa 0x1a34385421d80be) (w 0x814103821b043a 0x8760b4807d057e 0x72a110c1bb16ed 0x68415f815302de)) (q (w 0x1c4c11086d102a7 0x326c0d881e70e16 0x5a403e821d0436 0x26e20b7c207040a) (w 0x17c317863702a6 0x6c40f3821d02de 0x5a403e81bb0366 0x814103821b1936)))) (q (q (q (w 0x54e00085de80fb 0x5a0b7c0011271 0x15c400b41b1876a 0x86e2b480168367) (w 0x5a10ec54b002d 0x14e400b42218a76 0x8c629e8016845f 0x1222120c79d002d)) (q (w 0x14dc00b42458a42 0x92600082c8848f 0x8b2136c0010585 0x4239422d8a42) (w 0xa0e000846e8503 0x15f215ac0010af5 0xec400b42bf8002 0xb261dd80168587))) (q (q (w 0x5a165c3b9002d 0x42d742f18a6a 0xc7e0008470861b 0x16c2192c00108d9) (w 0x15bc00b43318002 0xd5e290854c86a7 0x5a1b0c549002d 0x41624227844e)) (q (w 0xd9e00087d2858b 0x5a1b4c97d002d 0x4513436b9416 0xdfe533801686fb) (w 0x27820c1c0010305 0x25bc00b43838002 0xec61e28016870b 0x2b321dac7ed002d))))) (q (q (q (q (w 0x423043b98a42 0xf1658380168777 0x5a1e4c9fd002d 0x2d8400b43d193ea) (w 0xfee5af801687cb 0x5a20fc0011441 0x148448b443b965e 0x11862908b628883)) (q (w 0x5a236c52115a1 0x1484354446f95b2 0x11ce0008aa488e3 0x5a23acb25002d) (w 0x426f447f92f6 0x2be0578016890b 0x306a056c0ad002d 0x2e9400b44898a42))) (q (q (w 0x12fe3528016895f 0x5a260cb53002d 0xc4400b44c3983e 0x133662580168623) (w 0x119a26ac93b002d 0x423244678002 0x135e000858088cb 0x5a26fc52118d9)) (q (w 0x14846bd44e18eb2 0x146000805089d7 0x293a286cd65002d 0x42e945118a42) (w 0x147e67c80168a27 0x5a109c213002d 0x25a400b44b5896a 0xcfe290833e8a5b)))) (q (q (q (w 0x23f2298cb43002d 0x445745358002 0x14e60008af28a6f 0x12a21f0c3e1002d) (w 0x42a744a98002 0x14f600086628a77 0x18422a0c901002d 0x148454b45498002)) (q (w 0x153629089f88a97 0xaea15cc2b9002d 0x145c00b42bb8002 0x3fe00080fe8a2f) (w 0x24122a7c999002d 0x277c00b45698a42 0x15c6290898a8adf 0x16822bdc00115e9))) (q (q (w 0x24fc00b457d8002 0x160e50c80168b03 0x5a2c3c8f3002d 0x40cd4589937a) (w 0xfbe1f780168337 0x5a2c6c595002d 0x208c00b43ad875a 0xd76000835c8b1f)) (q (w 0x5a2cac5211581 0x44c0459f93b6 0x168654d80168003 0x5a2d3c61f002d) (w 0x98c00b45a99102 0xe5e290839684c7 0x5a078c0f1002d 0x14840a74017820a)))))))) (q (q (q (q (q (q (q (w 0x53e2ae809e820b 0x240028ac50979 0x1a40798992897b 0x1ec2290c1350262) (w 0xadc1e1455d80f2 0x1404100805c856f 0xf0e0b288b480bb 0x11d623a8937051d)) (q (w 0x47c24380f108fd 0x2eb40d9858308ea 0x11d62a6809e81e3 0x206c28389f117b1) (w 0x2aa2d7cbad00f2 0x2ae3ff844108c2 0x2aa2d7c0f10b5e 0x3c412285af098a))) (q (q (w 0x13ac13140f180ba 0x10544b8847908fa 0x1f62275c56d18ce 0x1c14055856f054e) (w 0x319c3ed87df14f6 0x2eb441b88b90262 0x2ae02e80f109d6 0x2aa078c5430661)) (q (w 0x27a055c10d0f8e 0x13cc04f44eb8ac2 0x35bc44180ab056e 0x6c446340ab975a) (w 0x2eb405586148adf 0x95c16240ab9172 0x22e408985fc8b5f 0x2ae5d680ab0aca)))) (q (q (q (w 0x2eb405588b9101d 0x35bc2a6856e8157 0x4345d680ab1172 0x1b92055c10d106e) (w 0x3d442645138a26 0x35bc02688288b63 0x1b6a026c0791312 0x27a2d9c6d109e6)) (q (w 0x100c04f45b58a22 0x173c27a83388b6f 0x1b6424a86b28b73 0x112414144958db6) (w 0x170e5378d2c8b7b 0x27a2e2c84f0d71 0xa0c35e45cd911a 0x17461bb82808b9f))) (q (q (w 0x7b2186c4db0619 0x105431f86bd027a 0x7b632d83f9083a 0x136e0df843508e9) (w 0x18820f6c1ed0a22 0x136a2e9c139133e 0x7b60f680230abe 0x2fec5a58a63101d)) (q (w 0x50431f862109b7 0x10d404f45d9827a 0x6fc04f45db837e 0x176e41a85da8bbb) (w 0xd161748345148d 0xf342f78085166d 0x4c41a282e7081a 0x116444e847b0266))))) (q (q (q (q (w 0x7b42ed808581f2 0x176e4d086c8879b 0x176a1e6c54d0799 0x2ca416945db886a) (w 0x177e0a486b519e6 0x14140fd806703c5 0x24d432d41fb82ee 0x2e9c635880e8bc3)) (q (w 0x6fc4a645e594de 0x2a4467045e78d96 0xcec41a809f0be3 0x174c23d84350c7e) (w 0xcee32d81bf12e2 0xcec2e9c5d90d79 0x243c267433b8cb6 0x1a0423c84990782))) (q (q (w 0x136c31f813d0d7a 0x33840cd43c18cb6 0xf040ff80370d2e 0x1a0420686c50f2a) (w 0x12640e28b1b08f2 0x136c31f813d0d7a 0x1af20e2c65b037e 0x4e40a0863f0452)) (q (w 0xcec32d81c50c42 0x8a62e9865a838b 0x115c0e2433b884e 0x14cc0b543c18452) (w 0xf0411481c50a67 0x11541cc80308ba7 0x174c13a827312ee 0x8a40e282d50f96)))) (q (q (q (w 0x1aca018c3c10676 0x13bc3ca80370aea 0x23403486cb0d8a 0xe64691831d0826) (w 0x7144bb8a630d62 0xf0419d863f0452 0xc40ff86970422 0x8a40e283c10a66)) (q (w 0xd4044878a8063 0x9a423e811d0632 0x2fe201acae30852 0x18fc09a81330216) (w 0x196c01886210272 0x18fc22b8d38806f 0x8a401886210272 0xfa213ac65b038a))) (q (q (w 0x8a401a879515da 0x188409c863f038a 0x1f0a18cc65b0062 0xc641e980c90232) (w 0x3074044811d04be 0x18fc01b82750ec6 0x71401886210272 0x18fa018c2290cb6)) (q (w 0x4fc310813b084e 0xc435a81430d7a 0x2fe407140318cb6 0x184031880e806f) (w 0x290c0c780368113 0xc41688b29163e 0x4a40de82d2806f 0xc401b8b3b055e)))))) (q (q (q (q (q (w 0x1ae42f88096806f 0x1b1421088350efa 0xf5423c847b1206 0xdc35a814b0d7a) (w 0x136c3108031037e 0x52c22c86bc806f 0x136c31080310d6a 0x207c4074037806e)) (q (w 0x20ec04bc9611596 0x2b74361411d8062 0x63e359820d0d8a 0x48459482a7163e) (w 0x3d41908697007a 0xdc08e86b914ee 0xde26d86210062 0xdc01ecbf901dd))) (q (q (w 0xf401840378062 0x52c50e86bc807b 0x4c406d84db0c42 0x36e01880f5006e) (w 0x274c16a818f1651 0x36406d86b505a2 0x29dc07a86970262 0x136c3108031007a)) (q (w 0x2cc04b86b9006e 0x21401bc031006e 0x1e542ee403d8062 0xc401e8a1c812f) (w 0x7ec0cd8696807b 0x1e540df87190d82 0x338459486c90bca 0x2fb42ef867b054e)))) (q (q (q (w 0x52435a81470c42 0xdc31f803d0d7a 0x179404b40d98062 0x177c33d82a719c2) (w 0xc40a3862117da 0xf435e81490d6a 0xf0a04bc0370c7e 0x364362809709ce)) (q (w 0x177c33d8b2905aa 0xc40a3862117da 0xf435e81490d6a 0x1ad204bc0370c7e) (w 0xdc31f81490f96 0x20c09040d9812e 0x2c9c11c80f90fea 0x36435a8621055a))) (q (q (w 0xc435e8149028e 0xc604b80370c7e 0xc201bc0f917dd 0x2c5c3594031807a) (w 0x20e1a585b6807b 0x27a04bca71185d 0x1cb437940d99122 0x47609f800e81b7)) (q (w 0x63e37485130c49 0x3aa0dec3710a71 0x2a015c8c30056 0x5ea075c25f04ca) (w 0x348436a417b85ae 0x31ac53787dc838b 0x3345a64229974e 0x9d60a489f68473))))) (q (q (q (q (w 0x74413a89c50dd1 0x298c47087de84eb 0x15f439342a794de 0x50465c42d78d46) (w 0x50431743198f0e 0x152a1e0c6690677 0xf0e08484610d32 0x108634d84fb0a1d)) (q (w 0x10842b085a71019 0x211c5ba86b50ece 0x143405184d48843 0x28e0d983e5062a) (w 0x121c1b48ac506d5 0xf960d8894b0366 0x1b143108209011d 0xc418f837506ee))) (q (q (w 0x1af40b5836a811f 0x1ae40238041011e 0xed41e4880f0626 0x112426683e5015e) (w 0x110c0d4894b05d2 0xfec0d881b306d2 0x121c0518315044e 0x6c420a836a8083)) (q (w 0x28a047c1b3078a 0x1020b5c1b1121e 0x6c44a58ac50426 0xfe404785ce8083) (w 0xc4088846f015e 0x23e22480a30366 0x6c41c2804106d5 0x1060b5808f0366)))) (q (q (q (w 0x6cc1fb8301090d 0x3ec06780410362 0x6c428f84430096 0xc45fa85ce8097) (w 0x12e025844907f2 0xed425784a1090d 0x203a020c0410096 0x1dd2025c973162a)) (q (w 0x2c7424482d517da 0x1f9c217842d04d2 0x31fc0a786b50d82 0xb9c17184350062) (w 0x1b2c2cd850b0d2e 0x117408186b3079a 0x12a047c32b03da 0x1174195838113ba))) (q (q (w 0x12e27f81ed05c6 0x9c207dcac50bb5 0x1e6c2698c3b0b56 0x112407d8a930646) (w 0x1b046668a010506 0x7b421a83f90062 0x13fc2cd83cd0d7a 0x60a025c04b0d86)) (q (w 0xad418585f90c26 0xa0c14083370896 0x6143648511182e 0xc435b86bf091e) (w 0x1b141e686bd07f2 0xdc414040fb848a 0xc436280fb0096 0x71c1e686bd07f2))))))) (q (q (q (w 0x144456280228097 0x6fc21a809f0abe 0x128c2ed41038a9a 0x17120b5c6cb0d2e) (w 0xa041b88103011e 0x1af41fc8031011f 0x3ec5004183879a 0x1b02104c1830d96)) (q (w 0x15dc36180fb0302 0x1134309820902d6 0x1ae41b982e10c16 0xa0434b81830096) (w 0xfe4141844b0d7e 0x1af42a684350062 0x40c19986cb079a 0x3ec365404b8d6e))) (w 0xfe4047804b199a 0x12e1e686bd0062 0x12c29786090ee1 0x23e0be804b83da)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,436897547668365329),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,54408008319293133742284862),(11,591800326289641298431027765362),(13,8781686103768810471592),(17,1753174),(18,24181431194046605580967943),(19,516155),(20,16712056946),(21,65289115477105685801607303),(22,828755250638954631),(24,442401),(25,1531967),(26,9187491980132503199888),(27,1843357),(28,14362820694),(29,1121520566123511922),(30,6862751810252144730166),(31,549504033309073455),(32,14429339702),(36,16577323062),(37,119308689498166),(38,69823399115038421580660870),(39,1117010363520237630),(40,909811793634459680),(43,6604479370572142665775),(44,7969934802677914607764),(46,132504104689839),(50,1040428282691068039),(56,9076843046386672459942),(62,7600927850414807048207),(63,113812339810368),(64,1121531562716274869),(65,113807641722990),(66,123709622034584),(67,7379494858986439647366),(68,80274080784438),(71,977399325700022326),(73,113262248444051),(75,1117025211222253623),(76,963154227155478182242072313940),(79,67078129041470),(80,56826155056903920744022155),(81,124259243868274),(85,14429937839),(86,134155586953330),(87,118761685311602),(88,14362001441),(90,534852967607865303783185719431),(93,123709487775768),(94,995394484165582994),(98,113809789468807),(101,1040450275608043655),(106,106115355795602),(107,16040878255),(108,8264925038435170517054),(109,9150593972439249518625),(110,65591900248762061748813964),(114,959382729375531144),(116,972877035583225992),(117,869296444452053131),(119,1286294),(120,1103450636370542652),(127,8855139752660340957216),(129,119310702764086),(130,64685132250198831694733427),(137,15503909039),(138,4612194978516896579613),(139,14362271850),(140,68010047157495888950247560),(142,44131105699797613446176797),(143,15503581298),(145,1116995523670302840),(146,12550561915),(147,118211392782471),(166,132504104542361),(167,549502383840616510),(168,8855301913037211435070),(169,64878904459323),(170,132502896615563),(171,94018043199622),(172,98416089710726),(173,124804368777350),(174,475412500879722194133181775921),(175,92918531571846),(176,95117554827398),(177,99515601338502),(183,549505682375163959),(184,594280739692317511422292131887),(186,932341891634372743),(189,869298093853827206),(190,14429839495),(191,94018781536390),(194,1121528813870399662),(196,702645114417717281),(197,8781699620065317871785),(198,10201554968),(199,67707446821747901585686560),(201,1013428126544494616),(203,72845455328593169156866193),(205,549504033309048879),(206,36574359938868021761269782),(207,65289927305010855409819782),(209,4464404833902378016800),(211,13825433678),(212,118211057238130),(213,71939572733228474483179691),(214,95669055742090),(215,102266125508746),(216,14430134386),(217,16577650802),(219,71937543406702542388838534),(222,941305654273114137),(223,516150),(224,126452226809958),(225,15973802098),(226,8264979098125117898785),(228,1035941172247978055),(231,594267439220752335483579973646),(232,1008911879848075288),(233,4612231007314452414493),(235,11879637135),(239,45944568216195854193926161),(242,1080966173069656122),(246,119307481538614),(250,1116998268892332096),(251,8892402623949208682653),(253,127005338443921),(261,549502383840256055),(263,4464621008333423632416),(265,8523368657785053610098),(268,14362271799),(269,16712130674),(270,136905640812658),(272,1108019663919792242),(274,12550840443),(275,102816350888050),(276,968379483538202688),(277,9187564043224099496110),(278,98968060182643),(279,1108019663920054386),(280,1108019662846050418),(282,123314123386405015691821122),(284,1008924524165546080),(285,1085493966986928298),(288,842271545871089778),(289,7933009781635583000722),(290,1859699),(291,124808731189362),(292,292768064398032928),(302,16643973226),(305,1013431426623348850),(310,292768064666533936),(314,1008911880117485601),(316,9187586568371209511065),(317,2474701579602850766449388749643802),(318,549472143847800858),(319,549471593488007194),(320,53332220182560),(321,53332488683552),(324,1008924524231794712),(330,118207835881496),(333,1108009767241400434),(334,594280740356679555341418758231),(339,123159731904608),(340,869297543829495962),(347,12885418039),(348,1121514514984001650),(349,7600761199081552543776),(350,1008923974476578905),(351,545000433883349048),(353,14295916658),(354,292768064666533920),(355,292768064666468384),(356,14161174642),(357,118211661160562),(363,8264925038435170517051),(376,135803847467122),(377,8781690627161794420878),(378,123709286916303),(379,119304998051895),(380,8486186851289478258712),(382,1108003719726096519),(386,4612194960922563051549),(387,118211661430963),(388,851243555451494426),(390,1067421839351775292),(391,1071980420332642446),(392,128107534303346),(394,124259243802738),(395,1080947480969535511),(396,54408008319310177917214753),(399,53332488618016),(400,10537255051),(402,53332488683600),(404,18279035125073978580615125630349525058),(408,563017031415988284),(410,4501501008774590865485),(412,11677450286),(413,648576626967453725),(415,846779546699382899),(417,4501537039220809932859),(418,66498742439654141279289496),(419,113262248255635),(420,1071962826737049773),(423,13892796561),(424,495439944778072078),(425,16577781874),(426,495439394686681102),(427,136355884990579),(428,1121531562246471833),(429,136352327991353),(430,549504032906395695),(431,8523413693780991524998),(432,136905641074802),(435,292766965087731744),(437,9150693070327313481842),(438,71939609635728220680216774),(446,549499633517707319),(447,1121520016703463538),(449,544999332425162777),(450,1108009767979884658),(451,75264709154589447095156904),(452,106115490029721),(457,9076811512942943191185),(458,132505379938449),(459,616566683267725524062543413363),(461,132506252402892),(463,596759038729692485308101558416),(466,2332724718724998253256490438705158),(467,123709890953361),(468,8892402627797499715784),(470,75264709041990662532579442),(472,1108009767442727026),(473,16107036751),(474,118761685827698),(476,1121531561172869235),(477,63229301415995),(478,864774697177841687),(480,702640713821331489),(481,842267698117304435),(485,136355885293748),(486,123709621690422),(488,120956816351346),(490,132506251927705),(491,135797337145398),(492,531473140380483606),(493,531473140380385302),(494,531472590289027094),(495,16712057047),(496,1117028509824475250),(500,16107094070),(503,616568497025389828030118559858),(509,124259243827314),(510,68010194627865137105731722),(513,639039),(515,544988886527975456),(527,292764215570333721),(528,105562915332160),(529,136903761952921),(531,15100747921),(533,136902151110809),(536,851282596570955932),(537,132504104698031),(541,1121520564580032626),(543,16175128690),(544,7121285479051029528691),(559,16711999663),(560,842269347921617011),(562,74961001577306090384318496),(563,292764765259038737),(564,1108004270018519175),(566,134704403030131),(568,134705007009907),(569,63229100089406),(570,64878904459326),(571,7896134300738774040720),(575,9150693070325165736050),(576,1035907082286850064),(578,64878568890427),(579,1884387),(580,1121523313761656947),(581,837765748294303802),(582,1108004270019068057),(585,4243043903368260198426),(586,8486340006665983049775),(587,1695883),(588,123709823811729),(590,126456723071040),(591,1071983716652630151),(594,1116998273186873401),(595,123708950913169),(596,563014831788507183),(599,15973671026),(600,609138438938087858917432672390),(602,118761685409906),(603,126458267328631),(604,121510599155912),(606,9187518998432672481427),(607,15503843442),(608,9076816013242089488498),(609,118208976740466),(610,9150666051479267893455),(611,1040445325188653191),(612,9150634525732053311656),(614,118211527385202),(615,9150454357554413928600),(616,32342566095827116572925966),(618,118207835979890),(619,544992736429408312),(623,136354877857907),(624,123709488177266),(625,614091104940949280307501441192),(626,1121528813870317752),(629,549502383840280631),(648,16643973235),(651,8338874180054748971122),(653,3800385099292549177361),(654,995357646566055968),(655,120960709116018),(656,8265073695707928616993),(658,14564368538),(659,4612230989720387510304),(660,8265069192107898028065),(662,6899865994574192230514),(663,12483674175),(664,1121515067424546930),(666,292766415130460189),(667,9150233614644433772576),(668,436896997979717657),(669,544988887400505376),(670,46547997923662166885662742),(671,15033393248),(672,118211392954482),(675,1008885488482263073),(676,7895909108658951815200),(677,842266599142604915),(678,1007731),(679,9187586558474799693938),(686,1040449725315539094),(692,963881381267652723),(695,968387179918213234),(696,102262836715574),(701,4169256928723025002513),(702,549504032906371119),(703,4464643554371925901368),(704,1017931725836279922),(705,869297544567668850),(707,127008022642802),(708,69823841881953629843873906),(710,5050929131561629601293677544792178),(711,118761685434482),(714,116010557792371),(716,12483764403),(719,74962477632123001310863474),(720,1040456322922422386),(724,118207097659506),(726,4612235521361185693788),(727,2398355985748178763801),(728,96217804750987),(729,113262180819002),(730,1116959785515597886),(732,11677851755),(733,1008911879848673313),(734,121502545149984),(737,8265109705263225643104),(740,118209513709706),(742,1080959576268783678),(744,436897547668422673),(752,5755821035899322810416),(753,4169401057656271274009),(755,64878770217014),(756,8523368657784717566090),(757,4169401045560368422944),(758,1040450275608486038),(759,117657945956491),(762,15089887040847405711394),(766,1035908187906162790),(767,1085498367650832557),(769,1080944184179867760),(770,1085466478256726191),(771,1008889889078911009),(772,12953542813),(774,702641815480746012),(778,80273610948714),(779,544971292731129894),(782,136904298963161),(803,5608458770086332391440),(811,436896997308817433),(825,596759038729620383174513614880),(826,8781717634463827353766),(827,118207634554904),(830,113262583472192),(832,136904298954897),(834,1008918480274292890),(836,16711999695),(839,1425471),(842,1035941176878686272),(847,1040455773166624934),(855,16107815023),(861,132505044304011),(871,12483256387),(873,9150593984536695742522),(883,864758206584176687),(895,941318849084194848),(898,1080987069696835665),(906,5756032738067560767504),(907,4058639516323945988113),(908,549505682576826430),(912,106115221545105),(941,4169256924873861890073),(942,1080969473349263407),(943,508960089509019718),(944,131956832059503),(945,14832836817),(946,131956831797359),(947,12885909568),(948,35667370426252419142180911),(950,86321931640974),(951,69520835334965726346870798),(955,113809990819886),(959,8781627576767011668110),(960,116562259992721),(962,36574359997423614083653657),(963,810742502202146832),(964,13892968595),(965,10268819591),(966,932351237483012235),(967,4612231017210392829981),(968,16108011631),(970,16644751479),(971,16644882551),(972,1071970524526592142),(975,436896998114123801),(976,657605269786771562),(977,963853893275631759),(979,123709622509772),(980,15436013674),(981,950312853528043545),(984,1040449725315334286),(985,15101296827),(988,128106058154153),(989,132506252411087),(991,14429659278),(992,14429667481),(995,13892968602),(997,12953493680),(998,132504104665263),(999,1121531561642565801),(1000,657604169670508590),(1003,837755852756664378),(1005,80273610948732),(1006,864771402066083904),(1007,1008886590141939808),(1008,837749804301860922),(1009,869296995013394588),(1011,1040449725382910154),(1012,123709890896079),(1013,9076766473647597731975),(1015,1116950988214444119),(1016,481918149437308975),(1017,118211057508499),(1018,1286286),(1019,463919145969901590),(1021,1080970025589129360),(1024,4353895502396998934550),(1025,136355885326525),(1027,10335953035),(1028,508960090112655377),(1029,136902151200949),(1030,117660630048832),(1031,80273610948662),(1032,106114617548957),(1033,105565599522880),(1034,102264246067216),(1035,1117015867252219958),(1036,1117015865775882297),(1037,113811198787734),(1038,837749804771623035),(1040,13893066891),(1042,869293696008290350),(1043,12416393279),(1044,113811266068650),(1045,102265051373596),(1047,869298093518168209),(1048,14315123807345938333762),(1051,11745312907),(1053,10537345171),(1054,12550611091),(1055,80274080710762),(1056,9113529338161618075786),(1057,12550586510),(1058,10268844138),(1061,1116978473857392668),(1062,96217603424395),(1063,508960090113040416),(1064,80273610948731),(1065,136352327721024),(1066,16510476463),(1067,1085473625686343855),(1068,2015343),(1071,132506654875817),(1072,7932942210597533524001),(1075,508942496047685664),(1078,136904298930380),(1080,14765670539),(1081,102265050898493),(1083,131956831346800),(1084,85769021038653),(1085,927847083804196911),(1086,927847088032440384),(1087,6789199049178161004692),(1089,927821796849270862),(1090,1071959527463968907),(1093,4464575984432314523670),(1094,16107552879),(1096,123156980162656),(1097,463901001343385614),(1098,1085498367181193392),(1099,8892380108696830992554),(1101,123155705282656),(1102,15101296841),(1103,127007553347719),(1105,1532046),(1110,12617998514),(1113,4464503913093844484121),(1115,11208343687),(1116,14429937811),(1118,74962293218733703799603368),(1119,14429937817),(1120,609138438938087859467591475374),(1122,1007670),(1123,115462546604170),(1124,1121502422503882858),(1125,11476877451),(1126,106114617516185),(1127,132505379938511),(1128,126451823632439),(1129,16712056955),(1130,563012083009683516),(1132,1117028512710705267),(1133,1458299),(1134,6161892629037869097010),(1135,14429921343),(1136,1761427),(1138,16644006008),(1139,1116976274834137143),(1140,33249407921889691792883726),(1141,55616786497414924738887814),(1142,15436726383),(1143,842270998531358858),(1144,123159127646304),(1146,132504104689837),(1147,12550815914),(1149,1286279),(1151,1116998267818156087),(1156,1035951066040360999),(1157,1121520017039106255),(1158,614091105863399060789456642216),(1159,14765670587),(1160,1008911879848984609),(1162,13892763783),(1164,126458870554720),(1165,12550643862),(1166,1071962825931726990),(1168,1071952928111419431),(1169,116011027513491),(1172,1013425378637856907),(1174,36876591447815424003498039),(1175,96215253868599),(1177,37783433413511580656353362),(1182,1071960626908471438),(1184,810742502202212376),(1185,563003285641371677),(1186,9113529338161618182286),(1187,12617998506),(1189,14094540954),(1190,563014832191529022),(1191,12013748371),(1192,126456320417850),(1193,1532054),(1196,15101264079),(1197,62265288029301453409869856),(1198,113809252540462),(1199,132506654736553),(1200,13892788359),(1201,614090802156006471751007666320),(1206,13825335343),(1208,15101264077),(1210,98967590600810),(1211,15101305032),(1212,105563519238208),(1215,118210050629785),(1217,869293696008708231),(1218,1035941169227751463),(1222,7084252354570109820987),(1223,869297544030929050),(1224,1080990361922691111),(1225,1008911880117420065),(1226,8855365002463449587776),(1227,1121531561172869304),(1229,1117024664621293736),(1230,123709487816849),(1232,563016481593212990),(1233,9076870067984033980582),(1234,120960373604556),(1235,4464404833902378024992),(1236,16712081633),(1237,10268778631),(1238,563012083009732682),(1239,1121528813870252208),(1242,123709622419609),(1243,1085498367651061968),(1249,13892763793),(1252,74357719596934552620490887),(1255,131953878491194),(1256,927820695189446671),(1258,837768498281513023),(1259,9187586568370404130969),(1260,13624361099),(1265,8855446047466539458593),(1267,1085463729074946190),(1268,124804972822662),(1269,8892371099849449701553),(1270,115462278439051),(1277,8744765601171123798112),(1279,1035930176594927674),(1281,123709018407069),(1284,16510755023),(1286,75264524651096822968082605),(1287,132502896451729),(1288,106115422896285),(1289,1466515),(1291,1040450275608510671),(1293,74959156763271189135605788),(1294,15101264029),(1297,1071983716719779975),(1300,7895994677055496274063),(1301,71939609631222971718238350),(1302,562985691509030944),(1305,13892821137),(1306,544988887064903712),(1307,16510673103),(1308,75264413790486196592697516),(1311,114363102445743),(1317,702641815950508060),(1318,95669055742095),(1321,85769491177500),(1323,16643973175),(1324,136353267253359),(1327,4501537040870077489214),(1329,1187979),(1330,13825441903),(1332,837768498281513018),(1334,74960485050447180499214368),(1335,14429593735),(1336,132499137585207),(1337,563013732343996476),(1338,355820107844632593),(1339,11745337483),(1340,864770300876505137),(1341,7932780074412939157537),(1343,132504104698001),(1345,563003285104230429),(1346,132506655137993),(1347,130305953980587),(1348,98416626581638),(1349,1040449725382910157),(1350,869298643206905995),(1351,11745280135),(1354,1040450275608019079),(1358,1085495067505197165),(1359,136904298914000),(1360,132506252443863),(1364,16712057063),(1365,833234654902837280),(1366,14832697501),(1367,132504104665233),(1368,127008090284167),(1369,508960090381475872),(1370,16712081639),(1372,116009685147786),(1374,1261583),(1375,13825335350),(1377,1121528814004502732),(1378,136903762043084),(1379,1121523315305357481),(1381,86322065752118),(1383,126457662529583),(1385,1085473625619013777),(1389,11745304711),(1390,4169446089253156413457),(1391,1108017465165201455),(1395,111064097464474),(1397,113811198754963),(1398,16175079577),(1399,8781519470032237764750),(1400,563016481593065532),(1403,4612217505313005887550),(1405,14094516411),(1407,644068078464188462),(1410,98967590600758),(1414,14765670547),(1415,10268860558),(1416,8781487944834846146698),(1419,563014832191529019),(1422,106115020071065),(1423,106114684625049),(1424,106114214731921),(1427,106115221594269),(1428,869298643206905910),(1432,1040428282691272873),(1434,8781460923787441963176),(1436,11745280145),(1440,1085495065357705388),(1444,950324398400258070),(1445,1253523),(1447,98416425255046),(1448,69520872417653441661354118),(1450,8781487944834846253198),(1461,6161743979463571816470),(1462,8781438389294415822982),(1464,1076481271315136687),(1469,1085463729074913426),(1470,7084391982655930638369),(1472,1433739),(1473,837765747757408319),(1476,1071958427885191337),(1477,118209245298823),(1478,1008891537675518010),(1479,6826088037025628405894),(1480,837754752641056826),(1482,4612203964823819755546),(1483,16510673071),(1485,13892821131),(1489,96217066496016),(1491,14429692051),(1495,123709286916241),(1499,16175194339),(1500,510089329938044392780948045871),(1502,8781487945385206186150),(1503,1071958978312134825),(1504,1008919573678522415),(1505,1071953480082866191),(1508,16510754991),(1511,1085495067505451184),(1518,1121528814339752105),(1520,35667112144808293027143702),(1528,123709488234700),(1529,1286159),(1530,123709890961623),(1531,44131105699797613446176793),(1532,84122774093878),(1533,10268844167),(1534,1687699),(1536,6309281904905026920462),(1538,508942495779250208),(1540,7342335619424651501590),(1542,71938207561566033504755880),(1545,98967590600871),(1555,98967590625448),(1556,927840490828922958),(1557,15435948079),(1558,481917598943272974),(1559,136351925067834),(1560,136905372475561),(1562,12483256435),(1564,517946396499173398),(1565,102258205646891),(1566,1008905284121591904),(1567,47153494062834282639663137),(1568,702645114417979425),(1569,517946396499173414),(1570,131953878589552),(1571,1035926881885814886),(1577,106115489980561),(1581,463918595744325646),(1582,113812004118673),(1584,12617998493),(1587,11745312913),(1589,10537279627),(1593,1121530463808970936),(1596,562985691509096480),(1599,4612194960923368480800),(1601,15436791927),(1606,995364244709793852),(1608,684626312560058384),(1610,8855364955184449650720),(1612,113259899117592),(1613,131955220668463),(1614,1116971876787626000),(1616,4612194984015327354909),(1617,136902151151773),(1622,7600747692134249873486),(1624,16107135088),(1630,1080962878159519856),(1631,707150363447312490),(1633,34760565381070958293868591),(1638,15436013683),(1642,1523835),(1644,136351925100664),(1647,12483256427),(1648,12483256374),(1651,8855301930079440609313),(1652,136355548946544),(1655,963853891463290969),(1656,869293696008462448),(1658,7600761203479598972961),(1659,869295894763380881),(1662,4501487472134567878682),(1669,7896044216647773003834),(1674,132504104575133),(1682,3800421136337515962385),(1683,9664684048),(1687,9150598488137800417432),(1692,123709018439833),(1695,1540283),(1696,74961665921321318558793817),(1697,1080966173405634672),(1699,123157785567328),(1702,7084337934513203847201),(1705,47153494035810483368894497),(1706,1080966725309087856),(1707,1108004270018601107),(1710,9150292205975515480184),(1711,126456723005504),(1712,864776896872423488),(1718,7637789812264853913735),(1719,932341339932147846),(1727,120960708993171),(1738,14832787606),(1744,8855121781696299016225)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573951 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23c53b8ba7101d 0x4da047c04b03da 0x2b6c57f8bf91596 0x23c217828114ee) (w 0x1af40f6803107f2 0x40c17382e3079a 0x1f7a025c04b038e 0x23e03680731a9a)) (q (w 0x1b1207dc5450705 0x424230410389da 0x1c0bc8b7a82d7 0x354c3ee4007800a) (w 0x1f7c0a587dc8303 0x191c3154183801e 0x9b612c826c8413 0x12ac28a81911335))) (q (q (w 0x131c0bc889f05fe 0x141412287891ade 0x27220b5c16b0ad6 0x5ac5cb42718a0a) (w 0xad61a380d082d7 0x804219885f1819 0xad409842e18a0a 0x1cc5988285163e)) (q (w 0xa8c0b58505166a 0x32f40198012856b 0xa8c15a81f9104a 0x228c17080230abe) (w 0xad619f82d08027 0x4c15a81d505a5 0x165446340139146 0xb860868104856b)))) (q (q (q (w 0xa3417082230569 0x88e036816b021a 0x434148894f0a95 0x4161428104851b) (w 0x12cc15f883d06b5 0x1bd40a885451682 0x181c0fb83fc82a3 0x20f404d81891b42)) (q (w 0x9b40ae82c50262 0xadc082815104b2 0x154c2b580490246 0x75414282450962) (w 0x14141118293051a 0x1b4039801302d6 0x76c4a3401380ce 0x26c11988f68137))) (q (q (w 0x4c0bb81db1826 0x1a3c19c40139146 0x1902009c0130137 0x3ee01386e101f6) (w 0x2e42082cb4b0915 0x57656d8151820e 0x1f8a0b5cb950cdd 0x1bd20eac2d1047e)) (q (w 0x27a0edc873131a 0x224c40741f789e2 0x2574037801900b6 0x28dc2b483528447) (w 0x6841118c470d3e 0x56c1488a690c2a 0x55c0b0816302be 0x1bc4ae8ab9169e))))) (q (q (q (q (w 0x1be21b80a50032 0x1b32111c3ff1811 0x28aa0edc1db10e6 0xfb455c85e91346) (w 0x140c1f583e306da 0x1f84241892c8467 0x2542136c6150bfa 0x159c1ee428591a2)) (q (w 0x1ba454186f4851b 0x107c32a42b58cbe 0x1d421e8132857f 0x9b2170c0a501a2) (w 0x35bc4078ccd11de 0x10f42a682330b92 0xe8c0d883ab065e 0x8ce17080cf014a))) (q (q (w 0x55c47b84850fc1 0x2d3c6b786150b72 0x31c197880f0ace 0x8cc0648023014a) (w 0x9b625b8c828467 0x8cc222806f0265 0x9b466a808280df 0x8cc1b784e70a06)) (q (w 0x20e037810d0256 0x84011828d101d 0x42c04182eb07d6 0x2941d180bf00de) (w 0xf9c208877e8043 0x14044088b3480df 0xb8c10384e28107 0x4ae2c28518814b)))) (q (q (q (w 0x27a119c22519a9 0x30f405288cf11e2 0x9c3e5842b163e 0x29617386bd14e2) (w 0x72c10f843f1211 0xce444881a10fe2 0x1c9c05281e70402 0x1af4332829f004e)) (q (w 0x351c10080d8814b 0x1b5435e8a71004e 0xa4c0768cfc81b3 0x1af453882d684db) (w 0xb545df8b34851b 0x140468a82d78f96 0xe7c052827285c3 0x17fc03c8067141a))) (q (q (w 0x1cbc61e893d13f6 0xa3428087cb05a6 0xa341708501177e 0xb5406c8d470daa) (w 0x15840e140a581b2 0x36635e89190a0a 0x1b52146c05d0149 0x13a404f80270066)) (q (w 0x36429f828d0e52 0x12bc01140d98e4e 0xba64d68702851b 0x1c0c16e82df1265) (w 0xb762ad843f0a9a 0xb7616e8ab50e01 0xbfe50b80210bd9 0x1362ae80cd0099)))))) (q (q (q (q (q (w 0x13640cc8bc306a9 0xb7c16d82d90d9e 0x2b1417f430b89e6 0x233458e80828627) (w 0x1da434e40838402 0x80402e830a865f 0x231a02ec5010df6 0x221408685d705e2)) (q (w 0x236c2a682250c0a 0x17415b81f70d9e 0xb7437c85650696 0x1c0a02ec5010df6) (w 0x159404f86fb0b3a 0xb7437c86fb09e2 0x13c4197805d0806 0xb7437c85650df6))) (q (q (w 0x1bea02ec2df05b2 0x1bf416f82db05d2 0x15340e1405d80ba 0xb6614b836683ef) (w 0x1dfa0fec1fd03c5 0x140c17d82ff081a 0x17602e86b685b7 0x7f216ec4631349)) (q (w 0x35720fec50502ee 0x309a16fcba714de 0x44466a42e9836a 0xfdc053830102b2) (w 0x6cc46d81b109aa 0xc040d883f68617 0x1e5c37343018366 0xb060e387650582)))) (q (q (q (w 0x133a197c8270f99 0xcce10089a9006e 0x19c54381c500a1 0xac40f1851901f2) (w 0x5940c381951712 0x342c28084030696 0x65601386d511be 0x27541398a0d0bfd)) (q (w 0xb4c3e582d5032a 0xcbc19982010a02 0x1a3a0cac68f0066 0x7e44ea432f8156) (w 0xd5c5b883de83f3 0x11b411f82e70756 0x16443dc84ca8667 0x6542b685930832))) (q (q (w 0x2e0a19bc11311be 0x1e1219cc7bf1696 0x1b742e586e10a8a 0x1b6432086b3032a) (w 0x11c4199433f804e 0x1b8c089833f066e 0x1a3c1978339004e 0x7e2197c8df05a2)) (q (w 0xe920f9c52f03e6 0x148c17689ad064e 0x11e41fc83d907b6 0x114c22886d5004a) (w 0x137446a8a730892 0x1b8c36b86790b96 0x1acc19780230182 0x9c36e840306f2))))) (q (q (q (q (w 0x197436d8139032a 0x7fc0f98623164e 0xb4416a829303ce 0x9601386410a5e) (w 0xcbc01180fb0dc5 0x77207dc0270d66 0x122c5c18151116e 0x275416981b517fa)) (q (w 0x3ec130826703e6 0x9c29784030696 0x5740824025804a 0xcc013852f004a) (w 0x9408f852e804b 0x172c5a440fb8066 0x30420186d905de 0x8c01386b30c82))) (q (q (w 0xcc07d84870146 0x222c3704105804a 0x30408284c10436 0x9c36c86b30c82) (w 0x3ec24380a30046 0x2b6c0198005004a 0x122a012c0330a5e 0x100c1a5802717fa)) (q (w 0x940a880330a5e 0x6fa012c0270066 0x27c012c025056e 0x822019c8ed004f) (w 0x3ee2a482bb06ee 0x1bba082c0250495 0xdc4192415d83fe 0x946a1809e832b)))) (q (q (q (w 0x7762b086c4837f 0x1c742b7894b0979 0xb243628ce90ace 0x21dc083800903ba) (w 0x41c06684d483bb 0x8c42cc859283e7 0x1d4414f80f10436 0x252c22c886d0cd6)) (q (w 0xb2408384430892 0x1ea078ccd50dba 0xa467881d906ca 0xa6437787f505a6) (w 0x1d4423183310526 0x142a183cf043a 0x1124223894b0012 0x76616481070886))) (q (q (w 0x140ec8a890461 0x1b7408382c90012 0x3c6078821b19aa 0x231c3c4888d009d) (w 0x9416481070012 0x13e07881f3188a 0x145c243811f11dd 0xb2402780050482)) (q (w 0x1732027c009020e 0x2d3c57540f1804a 0x153407880050012 0x4a078c04f03ba) (w 0x41c0e38291034a 0x23ba0ecca13009e 0x41c00481d901e2 0x15340ee85cc81e3))))))) (q (q (q (q (q (q (w 0x2dac58841d9809e 0x7e6239873c83e7 0x7ca0ecc02503b1 0x2440d8079017e) (w 0x764283810703ba 0x9402786dd043e 0x7ce3c8802683b3 0x7e20ecc1d90d89)) (q (w 0x13c0ec874501e2 0xd7c0fc40f1804a 0x13c12280050f12 0x3c601280f10e8a) (w 0x27a0ecc0250b5d 0x1c340ee83b3024a 0x6fa04fc02501e2 0x13e027809f03ba))) (q (q (w 0x13a04fc02506f9 0x68a027c0f10d5e 0xbd41d040f1804a 0x25c44cb8361175e) (w 0x10a4134827908fa 0x27c36241a38436 0x73601281cc837f 0x9220e5c0250395)) (q (w 0x9416341dd804a 0x826012824c83f3 0x93a124c0250589 0x944d3424b804a) (w 0x93e01289a0849b 0x20c213cc02514bd 0x17419442b780ba 0xb16012894c8577)))) (q (q (q (w 0x2bda163c0251165 0x9438c42c9804a 0x73e01281ce85db 0x12a211ac05d0469) (w 0x942bd42ef804a 0x5be012816e864b 0x66a02ec05d04f5 0x9450d419b804a)) (q (w 0xc9e012835c84f7 0x16d20f2c02503c9 0x940a74329804a 0xcbe0128474829f) (w 0x13aa198c02511d1 0x26441044025804a 0xcce43b86c50136 0x180c0d889d913d9))) (q (q (w 0x9a19bc04f1aaa 0x33c098433989ce 0xd1e10b8104867f 0xcdc08680cf09a9) (w 0xd563578026866f 0xf82038c57300e1 0x86c2a743578436 0xd962b5838686bb)) (q (w 0x92a0a7c4f1029d 0x15b41c943678ace 0xdb64f5848686d3 0x15f20cec5570339) (w 0x158c5f0436f8ac2 0xde610d858c86e7 0x2821bec1b30b3d 0x13cc01340098012))))) (q (q (q (q (w 0xe062af80268143 0x9a1c3cc2b004d 0x149c3a443938b3a 0x1d2c36186ed0db6) (w 0xe8666a8026873f 0xe9666680a31905 0x28a1e2c1b10885 0x33bc1b943c98b02)) (q (w 0x1c8c32a80c10e46 0x30c08587da86e7 0x26c56d81350266 0x316c02d83771a4a) (w 0x1b2c1b9872306ee 0xf36567802686e7 0x92a1e7c96d004d 0x51c32543d9817e))) (q (q (w 0x77c00743db8c5a 0x19c03c862683bf 0xf8645b8d6e87bb 0xf7431387891736) (w 0x34543e5878687c7 0xf6c31881770402 0x31041f184f709da 0x51c069846b1222)) (q (w 0x1940bf813287b7 0x7841a587cb0d2a 0x19f2032c06709ce 0x1cf20bfc34b0292) (w 0x5de0c38177155e 0x5dc59a8d150765 0x524273806502fe 0x19627684f707b6)))) (q (q (q (w 0x19a20aec20302b9 0x13cc276815d00ca 0x1961ed8149027a 0x5de4e1801f1add) (w 0x197c67a87890f1a 0x5fe0a4813d01a6 0x5de3c48b9b02ed 0x22c096811b14fd)) (q (w 0x5e400a801f0ec2 0x560bb81ff00ce 0x1f2c0c38a3904e5 0x7fc00a81b705aa) (w 0x1b9200ac06709ce 0x5fc00a808b80fe 0x52406983db00ca 0x574276808a802b))) (q (q (w 0x139c03381e303fe 0x1f1c07b8b5480cb 0x51c27383dd0c4e 0x52400a80651882) (w 0x13cc317408b81a6 0x51c00a80650116 0x99c1b240158292 0x1944af827280cb)) (q (w 0x84468a8aaf0f96 0x28cc386406581a6 0x26c27784fb00ca 0xe3c08d809080cb) (w 0x84453f8069069e 0x13ec03287650e12 0x19a4032c09b09f2 0x16ec00a85b9027a)))))) (q (q (q (q (q (w 0x11ac00a85b901a6 0x51c00a85b90c5e 0x193441d8614802b 0x23ec2dc8b9b002a) (w 0x3dc00f8d6c8117 0x1e243e381351ade 0x7e5cd808b00f2 0x80468a87cb1281)) (q (w 0x26c325864f03fa 0x191427d84f709da 0xc8465681348117 0x34e3b6809b09f6) (w 0x22c06980830d5d 0x220c27686028117 0x20c03680731696 0x2c740a68c2880db))) (q (q (w 0x26c27d8c9b1a2a 0x7c0458c9900da 0xab43c3401f802a 0xf7448e406d855e) (w 0x139c31785b909e6 0x13cc41486608107 0x20c0a086690b72 0xc6410382d3036a)) (q (w 0x7c620814d04be 0x8c11186ba8107 0x2fc06180c9187e 0x258463988eb0cde) (w 0xcec62086610cce 0x13e418c823f047a 0x26c2dc820709f6 0x20c3e682d505a2)))) (q (q (q (w 0x7c62085c7029a 0x18c4274862e8107 0x294c335408b8106 0x7c041808b0282) (w 0x23ec5a5800e803f 0x1482041c99314ee 0x2e6c4b0800f0186 0x26c27d86271326)) (q (w 0x7c00a81d10106 0x3bc4c9408388d6 0x2e6c53b887c8117 0x22c06380c30fba) (w 0x7444c980830296 0x7e00a846b003e 0x13ec04d806716d9 0x9fa041c4e71106))) (q (q (w 0x932069c6171242 0x11c0ad411b8532 0x23ec30484470146 0x23840d880f90fea) (w 0x31045378a4a825b 0x57609e88e1025a 0x5de53788e11495 0x5bc31a417f9882)) (q (w 0x61c0b782de830f 0x51c00a80310a9a 0x57609e817f02ba 0x1c6104816d00e1) (w 0xcba0bfc40f0759 0x6de09681878ac2 0x4f40bb80150062 0x4d41908a7a82ef))))) (q (q (q (q (w 0x78e2b0812c83c3 0x122410f84810495 0x24508806d038a 0x4c40ef822d017e) (w 0x78c07c88fb025a 0x2e9c0f08ba30136 0xc40bb8c411946 0x1b60ae814708d6)) (q (w 0xa220a3c56102a5 0x1922036c46b00da 0x2e9c2e1415d8176 0x8e448a87de82ef) (w 0x1ca20e2cba71736 0x1b5439380a515ba 0x29dc04d81770c56 0x1c1c07c81310472))) (q (q (w 0x114154806d038a 0x3e409881330472 0x201c3ef41c580da 0x29bc13b88b9171a) (w 0x4e4153862a83bf 0x1b40ae81c50cca 0x168c1b78614838b 0x23840a8815b0146)) (q (w 0x28a0f0ca6f0062 0x1f8444184fb028e 0x4cc066806902b6 0x29bc01881e10262) (w 0x23dc2e48130828f 0x22e40f0c157021a 0x51e531814714de 0x78e31181390cb9)))) (q (q (q (w 0x13220feca57004d 0xea425c820d0fce 0x2a8444a8413082a 0x81e1c587bb09fe) (w 0x83631881390cd5 0x1f9c31a82ed0c59 0x11f440a833d082a 0x2562111cbf108f6)) (q (w 0x88c11cc2f5081a 0x19bc17686668447 0x20ac19e84150fce 0x8e45f8847b08fa) (w 0x81c10682230272 0x51c0e2806d02ba 0x186c56e86688447 0x5740a381e30cc2))) (q (q (w 0x18d211cc22300da 0x98c1cb86370f1e 0x9ce23c847d0892 0x4e4139841512c5) (w 0x7140e3850b0472 0x1b40ae814703c6 0x25c41cd42238446 0x88c1068aa117ea)) (q (w 0x51c0e2806d02ba 0x2160428a1c828f 0x19c20a3c1c5028e 0x782111c6370272) (w 0x6a20f0c10d067e 0x78402280470882 0x51c45c810d0266 0x19bc09c8634828f)))))))) (q (q (q (q (q (q (q (w 0x15b41dc897683c3 0x8343c7827a8473 0x8e40f084cf0402 0x2140f182630446) (w 0x5740a3809b0156 0x11e4224847d00da 0x2fd423d41e3838a 0x19a211cc1c503c6)) (q (w 0x88c162862f0272 0x295c11c8391041a 0x2140f184150f4e 0x714036815d0062) (w 0x10c40da8b8e80db 0x314c0ff8067133a 0x2ac0368a6f0e42 0x1b60e281470136))) (q (q (w 0x11e20a3cc9b004d 0x1bc17f415d84c6 0xcb4573406f8f62 0x2c7c132887e838b) (w 0xc52006c09d001a 0x10c006815b02b2 0x56c0ac847e801b 0x78e2d487be813b)) (q (w 0x3243e0800d0f7d 0x8c2006c06d03c6 0x29c25a841d0796 0x78c00681610596) (w 0x6cc3e087bf0086 0x26ac043400d80da 0x8f407380e30836 0x3243df87cb05a2)))) (q (q (q (w 0x21e036825f02ce 0x2e540a8400d801a 0x3bc076860d021a 0x2384018800d0fb6) (w 0x3243e087bf0086 0x216412740a780da 0x38c2b983cc81c7 0x1b82071c54d0ac2)) (q (w 0x38e07680e302d6 0x19c208cc4170231 0x18dc397814101de 0x29c008811914de) (w 0x1f0406480870f7e 0x9a4071416780da 0x1f0408680f90fc6 0x1cc04d80c9122a))) (q (q (w 0x21c05381670f7e 0x36018806d001a 0x1bd431b814b0e5d 0x264c06780ee80db) (w 0x22a043c00d00c6 0x44031800d0232 0x21a045c0cf0262 0x33c04580e9082e)) (q (w 0x52c39240118022 0x9a043c6eb0c5a 0x4409a408b850a 0x2a840a34011819e) (w 0x1d4488809b17ea 0x158409a806300e6 0x2ac4008800d0062 0x33c18040a7819e))))) (q (q (q (q (w 0x153418540a7814e 0x11e2053c0cf014e 0x38e06783f11b2a 0x38c20a84df065d) (w 0x1d4488809b159e 0x340318073003a 0x33c09a80a70022 0x1034243836a803b)) (q (w 0x24442c781b1082a 0x29c00e81b314de 0x4600680cf0022 0x78200ecb110135) (w 0x2ebc1cb822315e2 0x11541cd87e904c6 0x11e44b8847d0892 0x6243ee40a78176))) (q (q (w 0x1e9c5fa84991252 0x238400880a7081a 0x3409880c9010a 0x4c4064808503b6) (w 0x124c05140a7801a 0x5440ad860d0062 0x3b408580f912f2 0x2384008800d014e)) (q (w 0x18342498030814f 0x42c07c897902a2 0x2384008800d01da 0xa52071c0a70362) (w 0x2384008860d0276 0x1f04531818881d3 0x298c31240e981d2 0x1f743e080bb0272)))) (q (q (q (w 0x4400680e90cbe 0xd1450140bb91c2 0x3a63e08459113a 0x2ea08cc0c901dd) (w 0x29c1d580e301d2 0x52433b80ee814f 0x4400687df0fba 0x2f0205dc0a711c2)) (q (w 0x26c0e88187002a 0x232071c49714ee 0x121c2668213063a 0x28c22d845d155a) (w 0x14c01880e3078a 0x2ec08c891100c2 0x1f7a029c0a7001a 0x32409780610302))) (q (q (w 0x3402982751326 0x14e05388e10022 0x42c07c81811135 0x3447080a700a6) (w 0x58c13740538022 0x3941d780e7005e 0xe645d7819f078e 0xda4008800d071a)) (q (w 0x105c23e80c9082e 0x186035809a805f 0x26a035c0ed0611 0x22e4121408d8406) (w 0x4cc023804500a6 0x2502053c0530212 0x57c0b081450f7e 0x2ac007807b02c6)))))) (q (q (q (q (q (w 0x3402988b90fba 0x2674430400f8022 0x14c45c87dd005e 0x29c0078011001a) (w 0x31745fb8676801f 0x3c41087dd1236 0x4400680531172 0x1834017811c814f)) (q (w 0x20843ee80a710c2 0x22e4008800d001e 0x2df4098400f80a6 0x9d44c980c903be) (w 0x3c0298011001a 0x5dc0a482288023 0x444bf81d11222 0x360068053001e))) (q (q (w 0x22e40ab85c911ed 0x3e635891b019e 0x6dc0328d6f0105 0x29bc5d3880f0cee) (w 0x822008c0ef18d6 0x19dc0b9802f84ae 0x4d446885fd017e 0x35bc034835f0136)) (q (w 0x29bc0ad87e1101e 0x56c2a680a280a7 0x203c2b080a280cb 0x14c041802702b6) (w 0x31ac03280110452 0x3e0078a6f174e 0x1824008ca630781 0x4c4063864c80a7)))) (q (q (q (w 0x14c086813d0c2a 0x236c11386090cd2 0x284c06a40538a9a 0x14e46d805300cb) (w 0x20e5a588fb1039 0x89c053c8fb107d 0x151c0a186690106 0x153402986ed0b76)) (q (w 0x29a029c46b11b6 0x1852041c1310186 0x23ec04180f501e6 0x16ec2a381430cd2) (w 0x1e82041c46b0dda 0x9e43a240a78032 0x2ee3c083950e16 0xab41578b2112e9))) (q (q (w 0x2c744ba40e38106 0x20c071882f00aa 0x270c05380dc80ab 0x33dc0158cbe814f) (w 0x29c13c870a8057 0x484094802b0ec6 0x25d410880b70e8a 0x45c0298cf7059a)) (q (w 0x20c071882f001a 0x38404a402b80aa 0x10c30a40a78ec6 0x29c0ca8091016a) (w 0x15409081290892 0x2c4134874907fe 0x97c4ba8205001a 0x20c071882f0056))))) (q (q (q (q (w 0x37c05d80948123 0x25d410280910172 0x45c029802b04be 0x20c071882f001a) (w 0x3f4090402b80aa 0x38c02a802b0166 0x15608b80268057 0x19340068053002a)) (q (w 0x7c013402b8056 0x45c029802b0107 0x46008802b801a 0x2ce404d896d013d) (w 0x4430a80c31386 0x1b0c02980b117f6 0x18bc09e864d001a 0x4601586690282))) (q (q (w 0xae46d8b4b01a9 0x25845a584970c29 0x4414083770e16 0x1c2a029c8450c5e) (w 0x8fc4ba40918ba2 0x25616885930f9e 0x25843e3807916a1 0x29e61588ed0136)) (q (w 0x15cc2b587ef0e35 0x10c05486148167 0x12343e08a950087 0x252054c7bf0192) (w 0x9a421582d10376 0x1c6c1ff8749012b 0x29c1fc80b30152 0x10a029c27700a6)))) (q (q (q (w 0x1efc24687c108d2 0x2543a483ff0e36 0x14c013404387f2 0x1852015c2770056) (w 0x6ec1e18975005a 0x10ac405821b05a2 0xb6304883d04d2 0x1d241ff88bf0e35)) (q (w 0x1b6a016c043005a 0x10e063802b12a6 0x20f430a88210121 0xac36d802d0086) (w 0xae422862f0022 0x45c12e841d0151 0xae01585530f52 0x1d7a016c0ab0145))) (q (q (w 0x14ac191824b0922 0x21341d18445017e 0x10e2a688710216 0x19a4175844f0575) (w 0x2e2c06780f907ea 0x3341f940538e62 0x10c0298615076e 0x112405586db043e)) (q (w 0xb41ba8011063e 0x1cec3d487450e16 0x2f24273850701ae 0xfe436183df0226) (w 0xaf42b68409080a 0x1934205874908d6 0x2f243a2402d8056 0x1c2c0168011109e))))))) (q (q (q (q (q (q (w 0x14e1a388da8087 0x141c39d8be10e15 0x45c016802908be 0xac326871b0182) (w 0x215402140918d86 0x1d14404862e8087 0x256008820103fe 0xd246068a39059d)) (q (w 0x6e40958856814f 0x6c2ea81af036a 0xcbc3c88bdd014e 0x10c2ea856b012a) (w 0x2e0401681170122 0x2f242838c948037 0xb42b6801107be 0x1bfc5e7401b8036))) (q (q (w 0xbb43a2802711da 0x1d2412e80950e76 0x10e008802d0036 0x1cec02184b309ad) (w 0xac326874904b6 0x44c016801b0d86 0xac3cf864c8087 0x1cc4a240918d86)) (q (w 0x2c3430a8179021a 0x2e0404883a30886 0x16f45cb80430e36 0x6aa048c02d0022) (w 0x29e44b818b121a 0x19d4054c16d058d 0x22f2053c0a70a32 0xd5c1a4861502ea)))) (q (q (q (w 0x1c2c2eb88d9014e 0x25417687f70e8a 0x1c6c06080910e76 0x2e0401683390086) (w 0x193400d874904ba 0x412016c6c30056 0x96c021c71b0182 0x85c361802b0c9a)) (q (w 0xa1c2b7409191b6 0x6c42578541002e 0x89412089830122 0x6c12e87491702) (w 0x5e016854d11b6 0x97400b80a30085 0x193400d874904b6 0x85c2a686c30056))) (q (q (w 0x47c243802d11b6 0x15200bc02d0a9a 0x6f44d7401b87be 0x30ac0c2822b06da) (w 0x44469801b111a 0xf7c38d80170136 0xce200dc02b0c9a 0xb600d85030f52)) (q (w 0x30438d83070fd5 0x90412586c3017e 0x3354112854d092e 0x5cc015864d0baa) (w 0x1b0c00b809b0e76 0x85c00d85030f52 0x276200dc02d11b6 0x2bc57d8615021a))))) (q (q (q (q (w 0x236c1fc82bd060e 0x33542a68125044a 0x2b144648596805b 0x130c4a58311131e) (w 0xc1c2a6821b0222 0x10e66a822511b6 0x6c021810d0add 0x231a021ccd50a9a)) (q (w 0x17bc42140558f56 0x4340288055008e 0x335401680430e36 0x1934361801108d6) (w 0x26ba016c01b0056 0x1d141b8822b19e2 0x213c140873b0c5e 0xaf406087f70002))) (q (q (w 0x1b0c008846b0e36 0x6c385802b0c9a 0x2b4c3344043802e 0x18bc3a2874b08a2) (w 0x44000884f0506 0x6c385802b0c9a 0xfbc17282128003 0x130c4c74055958a)) (q (w 0x2b1c30a8975021a 0x15843d480af0a62 0x41fc80270d86 0x26c00d896d0126) (w 0x60168043002e 0x5c04d801b079d 0x1684109401b805a 0x5fc016c56105ee)))) (q (q (q (w 0x6c2b087a90146 0x10c2b680010db6 0x3d400440018d86 0x10fc6154009951a) (w 0x26c0138c39111a 0x2fc30486db19aa 0x97400b80f90262 0x43a486c304b6)) (q (w 0x5e334802b0c9a 0x14a00dc5450afd 0x11443a5404384b6 0x1d242058283002e) (w 0x44015864d0002 0x5e0d2809a8003 0x762015caab09c9 0x1fdc37540538532))) (q (q (w 0x256161835c8123 0x26a053c16d0411 0x13c436140af93ce 0x1d44274874a8167) (w 0x196c08a86c4816b 0xb1436240b78d72 0x2ee64180268173 0x19ca066c09f0161)) (q (w 0x33e2a28299061a 0x35e1fc82ff0da5 0xffc06ec2ff0071 0x7c40ee40df87f2) (w 0x38e2be809a81c3 0x3c2072cbc90135 0x40c35c40e783b6 0x3be282809a81d3)))))) (q (q (q (q (q (w 0x1dc0bc884104e1 0x1d24274874e80ef 0x3ce08f809a81e3 0x3d63ca855b0081) (w 0x115422b8bf50425 0x3c429380b481fb 0x40e58b86ee81e3 0xe82082c54d06a9)) (q (w 0x40c37a41098d5e 0x1b02081c6cd0dda 0xdcc31b40b38166 0x44e280809a8217) (w 0x56208ac797004d 0x31e208bc29b10e2 0x357c013411d9032 0x4861c08038823f))) (q (q (w 0xb8c17284190425 0x40608081c48253 0xae025802b0d95 0x11e2095c16f0dc1) (w 0xdfc02a412f874e 0x26a02ac56b0362 0x10742c740d981b2 0x4ee2b883288273)) (q (w 0xb4209ec1530d65 0x275a0a0c2691652 0x6d45de414386c2 0x4061718100828f) (w 0x15ac1228bc90309 0x33600680cc8293 0x52e4ac89771215 0x4be097861d0d01)))) (q (q (q (w 0x54e2dc80111121 0x1c9a008c0110e4d 0x53c36040018002 0x28605086d0829f) (w 0x26da0b3ccd503e5 0x26a423d8d2f0636 0xe2c576820712b2 0x804267416b89fe)) (q (w 0x1e241f08b5482df 0x5d628387c700f2 0x2fc168806b0261 0x87c621824b04a2) (w 0x4cc13682d280d7 0xcc40e5805b03ce 0x19446d41778342 0xcac1a0851e80cb))) (q (q (w 0x158401c83131516 0x6061428a570ace 0x125c0ba85b90001 0x6060328181004e) (w 0x4362803d0d95 0x61624383a4807b 0x376025855f01b9 0x203a0c4c185097e)) (q (w 0x112432d88fb07a2 0xf5c364853b03a6 0x1b2c0a785d70052 0x19627f8065092e) (w 0x41c09880bf0a79 0x28d41b8889f101e 0x1b2417f8039102e 0x19425f81490096))))) (q (q (q (q (w 0x125c0008189007a 0x9a01ec1810d7a 0x19c57740658166 0x4c454781508167) (w 0x8445fd84ce820f 0x2cd20a4c8fb08ca 0x220c27d809b0402 0x57e0af816102c6)) (q (w 0xb420c0c2011445 0x17fc1b282610102 0x2062b58c310976 0x15342b0803d06a9) (w 0x122c0be81508313 0x26415b415191c2 0xc7c1df8579066a 0x2a7204cc54d0502))) (q (q (w 0xd3431184d30422 0x12cc04c837106ee 0x54404d84950ed2 0x101c4ff86d90dae) (w 0x41e9854d0ac2 0x1b8436888ed014a 0x26c05f81068133 0x26401c8cc3033a)) (q (w 0x436886d90dc2 0x51c1694099814a 0x5b410085010476 0x2641b7806b0136) (w 0x1ae2b0854d0002 0x8ec3e582e905a5 0x153405040998402 0x26404d836f0ac2)))) (q (q (q (w 0x1534000806b1862 0x28610082d680d7 0x5540b78b4b02bd 0x8040c080a105c2) (w 0x13f404081870b72 0x624000803d00d6 0x2fec531860280d7 0xf435781fc8143)) (q (w 0xa14162410799aa 0x121c2d082dc828f 0x5fc09680a30362 0x159c084412d8436) (w 0xf4083812d0072 0x26140bb410780d6 0x2c746a041098da2 0x2fc068853d029a))) (q (q (w 0x4b668a80f90262 0xb5411b81610561 0x119453f821114c6 0xe401e8149025a) (w 0x311c02d84d0825b 0x65a0a4cd150fea 0x250453f8211072a 0x5240ea826901f6)) (q (w 0x26c10e879f0212 0x2f241d882210746 0x4b410d8c310076 0x121c47683150072) (w 0x2ff421f80d5050a 0x41c0528cd50002 0x20201dc03d00d6 0x240b0406b89fa))))))))) (q (q (q (q (q (q (q (q (w 0x2ac45d38b050282 0x144401c84891946 0x2dc05c8ccd0abe 0x12c01e80010d7a) (w 0x1b22004c03b0d96 0x264071404b849e 0x12e0258c3100d6 0x12c666806b0a21)) (q (w 0x435986cb0012 0xf401d8abf19c2 0x12e56e86208013 0x1fd447d87d10112) (w 0x1b2c05b86b917fa 0x435e86b30d8a 0x2afc67080268103 0x612044c03b007a))) (q (q (w 0x2040448099887e 0x2601e803b0012 0x10a01dc0770c05 0x3354045403d8182) (w 0x5dc4e881ce8103 0x10a401a84788113 0x22e0ff809a806b 0x52a052c28502cd)) (q (w 0x4ca05bc959084a 0x11e421c81311452 0x130411081d50b16 0x28c2848bfd01aa) (w 0x2e6243821b0052 0x2466a816b0065 0x26a071c0a5050a 0x1cc04d40fb82f2)))) (q (q (q (w 0x1ee0e3807a80e7 0x6b2083c2010135 0x71c3b24109838e 0x19e033809a825b) (w 0x142203cc0790135 0x71c10a4141838e 0x52e0e3888c8293 0x26a0a8c1c70ff5)) (q (w 0x71c491415f927a 0x5de17e809a82cf 0x26a0bcc1c706bd 0x206c04d417d95b6) (w 0x60651f809a82ff 0x26a0c3c1c71499 0x71c4774189906e 0x6560e3852c8317))) (q (q (w 0x26a0cbcc670135 0x1f1c04d415582aa 0x126024809a833b 0x26a049c1c70125) (w 0x71c460419f923a 0x1fe03f809a834b 0x26a0d5c92f0135 0x29dc04d41ad941e)) (q (w 0x6de0e3829c835f 0x11da091c1230135 0x71c0bd41b9838e 0x6ee2ae809a82f7) (w 0x26a0dec1fb0135 0x127c04d4007800e 0x72e6b7809a838b 0x26a055c0ab0135))))) (q (q (q (q (w 0x23c04d41cf8b62 0x746170809a811f 0x26a0e9cb550135 0x117c04d404d809a) (w 0x7660e3833283ab 0x54a0b7c16f0135 0x2cc04d4153838e 0x5d60ba809a8167)) (q (w 0x26a01dc03b0135 0x34c04d407780ee 0x2c600680b08137 0x9a069c49702e9) (w 0x159c5fe80d511b6 0x2406988ed0162 0x13d466f802681ab 0x71e05885670002))) (q (q (w 0x304a06ac0d50012 0x19c05987cb033e 0x20c07781bd0116 0x159c07781f701b2) (w 0x20e06a80090162 0x4ca03ec07d1859 0x22e00681310f46 0x20e00481c70105)) (q (w 0x2604180310011 0x1d2c05b824f0e91 0xdbc05b812a8107 0x7dc25f81750106) (w 0x38c2818009092e 0x2ce04f80228107 0x35605885670741 0xb2436e40838106)))) (q (q (q (w 0x38e576800881b3 0x92095ccd503f9 0x86406c419f99aa 0x4ac052819f00aa) (w 0x1b4436d86e30012 0x17404440d98106 0x3cc02a81b901da 0x1d2c334829f004a)) (q (w 0x29466a80830e62 0x4bc01a808501b2 0x82a012c0090256 0x1f40a4405d99aa) (w 0x9f414982d303ce 0x6e43f180ed04ce 0x3cc02a81510342 0xd4042802500ba))) (q (q (w 0x29466a8083025e 0x26a406c80090256 0x273c012c12b0012 0x2fc0b68366806b) (w 0x131409a81d30046 0x1abc1228079033a 0xd4273821f0296 0x70a01ac0250f22)) (q (w 0x1aba02ec79109ce 0x2402e8035016e 0x240b58035804a 0x744071816e80bb) (w 0x9402e896d020e 0x2401a89a9006a 0x11243c786ca804b 0xdc32d81ed08f2)))))) (q (q (q (q (q (w 0x1e5c6708064806b 0xeec359405d804a 0x323423c40658d82 0x2e203ec03703da) (w 0x1acc14f807d0346 0x1b1436580370cb6 0x2402e80250d86 0x26a402e8009016e)) (q (w 0x12fc02ec00900ba 0x2435986c9006a 0x3d4164407d804a 0x1f435c86c30d92) (w 0x1acc36280350d96 0x1f601286c90012 0x1f427e80350385 0x2401286b30d92))) (q (q (w 0x3284365403580ba 0x196c0f684790892 0x1b0c03586c5006e 0x2405b803480fb) (w 0x4bc02580f28107 0x1b0c03e80830d72 0x17401a806b0d8a 0x2600480250d66)) (q (w 0x26c05f80ed02fd 0x14d433840259872 0x20ec4c9403584b2 0xe2c03c830e8097) (w 0x198409f862680bb 0x50c561859680d7 0x189203ec4230436 0x168c0fe4083801e)))) (q (q (q (w 0x2262f781ce810b 0x6bc0be883b0fb5 0x2de0ed824c8137 0x2e6338813f0c6d) (w 0x21600480850d99 0x36661a856103e5 0x222071c41d1aad 0x125c01d40898eee)) (q (w 0x12c488403b809e 0x1bb2025c067011e 0x339a033c6ef09d2 0x13a439489e30eee) (w 0x23e03386af0022 0x67409a88dd03a5 0x1abc4e7821f00f2 0x3642b080ef033e))) (q (q (w 0x3b60a5802681b3 0x3662b08c3501b2 0x1e417d87990625 0x3e41e2410781de) (w 0x1124228865d0293 0x1b5408386d11566 0x30bc36e86e301b2 0x7944a885670046)) (q (w 0x2544617802300aa 0x41e06c81e50ace 0x6920a8c58905fd 0xc4c17f82e70b12) (w 0x5220b5c21b0a06 0x17ac55981db0892 0x2544011816b0da2 0x83c37082c50ace))))) (q (q (q (q (w 0x1b6c06c86d50dc6 0x41c36e80090d9a 0x1b8c0a386da8293 0x5be02a8022828f) (w 0x1b840a3819b0ace 0x41c0a48cd5041e 0x1b7400486cd01b2 0x2fc05381d2820f)) (q (w 0x273c06a8106814f 0x41e52b81f281ab 0xa5c41580f9032d 0x3014070862f0492) (w 0x31142d282590022 0x354083881319b2 0x36407940e18012 0x23e04780cc820f))) (q (q (w 0x3354076810701c1 0x29c09940e194ae 0x12e004804b026a 0x29e00480670101) (w 0x6ac081c0090205 0x2034013410781aa 0xad20a3c00d026b 0x1b944ca8add0106)) (q (w 0x29c013880d02d6 0x38466a80d501b2 0x1ba403386ed0dde 0x19c0a381070012) (w 0x9a041ccd50012 0x1932053ccd5016a 0x31e4053405380a6 0xbca05ac0d50106)))) (q (q (q (w 0x3bc10d80610286 0x18453c8a2c80c3 0x1abc00480b504a2 0x29405383a109d2) (w 0x36406a80e10106 0x29c1d084e900a6 0x72029c0d50106 0xec24b815b01f6)) (q (w 0x14c027807901de 0x6ac05283a10d5e 0x52c040403b81aa 0xd841bc40538076) (w 0x161c1da802d0936 0x8c17b80a30362 0x36402980270ace 0x52c0708cd501aa))) (q (q (w 0x3b4047402d8076 0x2c42b38cd50012 0x19c0fa402d805a 0x234201dc0091026) (w 0xec081880d00aa 0xb406a80d90012 0x295c07981f28077 0x5d2029ccd501b2)) (q (w 0x3c40954061835e 0xe8201dc03b01aa 0xec06c821b10b2 0x159c0b788d080cf) (w 0x35406c803b00ce 0x4fc334402d805a 0x334016403b8c5e 0x86c42c802d99aa))))))) (q (q (q (q (q (q (w 0xb2029c0d900a6 0x5fa016c0530296 0x19f2029c07903a6 0x19e004808500fe) (w 0x25c03380f3023d 0x1fe004802d1026 0xb404b86ed064e 0x72a041c0091026)) (q (w 0x1e424b8b0f00ee 0x87c0124077848a 0x392012c07904b2 0x7bc51640858ad6) (w 0x239c0d680da811f 0x2252025c04b04b2 0x236089839d011a 0x28e4768c2b01a5))) (q (q (w 0x2402540818102 0xb404b808109fa 0xe842b3828c8097 0x67c016808109fa) (w 0x1b5406b801a812f 0x16cc37186e1094a 0x2404b85c70102 0x299401287568037)) (q (w 0x239c03b8a58804b 0x33540128c7904b2 0x25c016808109fa 0x46a012c01b0106) (w 0x13d43a5874911fe 0x24041801b004a 0x6b4321401b812e 0x12c3748015003e)))) (q (q (q (w 0xb400d801582a6 0xf1200dc009012e 0x5dc0c087630fae 0x2041a982fb05fe) (w 0x7200fc0970b66 0x7c01180890152 0x250c32e87770c82 0x1b8436a80d700f2)) (q (w 0x20427e85b30dc6 0x1fc00d8097005a 0x1bc0f382be803f 0x1e41a98177009a) (w 0x2404d80e6804b 0x14c2f7801c8097 0x12c32a82c702da 0x1d5c03c80250046))) (q (q (w 0xb404084fd14ca 0x7603f801b012e 0x6041ad851500e1 0x5dc026806f017e) (w 0x13f403c81bb05f6 0x149c52c40258b8e 0x961a980250097 0x17d2026c37b1505)) (q (w 0x1344a18235011e 0x212c64e87370d22 0x31e412c825304aa 0x8c5368777035a) (w 0x1fc00f801d004a 0xb404080970036 0x7c00e811d0012 0x74025800900fe))))) (q (q (q (q (w 0x6e04b807f003e 0x6c00ec4f5073d 0xb400a8009012e 0x2da00ac009012e) (w 0x16cc37084a500c2 0x6e00480970d9a 0x29943ab80610069 0x6c00480970dea)) (q (w 0x96402e8a58803f 0x6c00f806718f2 0x20400a809709fa 0x13f402e401b805a) (w 0x7e01680150102 0x20427e801b0385 0x25c004801d005a 0xec279806a8037))) (q (q (w 0x18bc0a2864c803b 0x189c0a28644804b 0x741ea802509e6 0xb4046801f0cfa) (w 0x6c04b80150012 0x34bc253803a803b 0x25b4376838b1406 0x6c006801d09ea)) (q (w 0x2040048015150a 0xb200ac097005a 0x20400a856b01ca 0x6c344896c8037) (w 0x560408015012e 0x6e00a80490bad 0x45200ec01500c9 0x34c00a86c109f2)))) (q (q (q (w 0x33c365401f99aa 0xfc14086c506e2 0x2435a850301ba 0x1b2400f80df0d66) (w 0x34a012c0d3002a 0x1b0c01280f5064e 0x5436486bd19c2 0xb617786f4804b)) (q (w 0x1acc36184f50909 0x5e201ac0d3002a 0xb6c206807502a2 0x15542ac803905fe) (w 0xd4012801f01a6 0x5401880150d92 0x9663f86ca803f 0x1ad463f80150d95))) (q (q (w 0x1b1400480310d66 0xa201ac0d3002a 0x7c27f8cd5029e 0x13fc55480150d86) (w 0x48200fc035003e 0x94362403589de 0xb62012c0150d66 0xe601b865b03d6)) (q (w 0x7c00a80e90275 0x7c074813c807f 0x7546664049802a 0x1af201fc03f0092) (w 0x3c2f04049802a 0x326c61d87170c42 0xfc0f586b90d66 0x1b1400486b5003e)))))) (q (q (q (q (q (w 0x1b142b88035002a 0x3e024803f002a 0x320a01ac0150082 0x5436185e701e6) (w 0x1ad2007c035001e 0x3c00a8009004a 0x5400486b4801f 0x5400786c4804b)) (q (w 0x540c283e8801f 0x1114023807a806b 0x116407c87f511f6 0xd4077801a807f) (w 0x1ad401c86b28037 0x6c00780150012 0x29d2007c0150d8a 0x1ad435c86211876))) (q (q (w 0x6e00f80150012 0x3a01ac0150061 0x1aca007c0150062 0x9400780150056) (w 0xae00a813a804b 0x7e00f8015157d 0x9400e402b8056 0x94051802b006a)) (q (w 0xd0a00ec02b006a 0x2435a86bd19c2 0x922012c0150d66 0xa5c0078aed06b6) (w 0x28c01280370cb6 0x1acc00486b50f2e 0xce42eb4025802a 0x13f400e81c28057)))) (q (q (q (w 0x54018800f004a 0x335404c8342804b 0x2435a801d001e 0x5435e801f0d66) (w 0x4bc00d80e48013 0x94004801d0436 0x42c3a14009801e 0x561518008801f)) (q (w 0x2200dc2410011 0x43c004401d8222 0x960868008803f 0x2201ac0f70011) (w 0xa3c00440398516 0x12e14880088093 0x2200bc0170011 0x89c004404d854a))) (q (q (w 0x176155800880a7 0x22030c8f50011 0x27b4004406582ce 0x1ae21d800880cf) (w 0x22037c9470011 0x1824004407198c2 0x1fe0c5800880ef 0x22040c1950011)) (q (w 0x34fc0044083921e 0x23604980088113 0x22047cd7f0011 0x152c004409395f6) (w 0x2664568008812f 0x2204dc7b30011 0x49400440a38b06 0x29e0918008814b))))) (q (q (q (q (w 0x22054c8f70011 0x2ac00440b596fa 0x4e00980088157 0x2205bc7f30011) (w 0xdf404e4009866e 0x6cc0d883c907f6 0x15441c28870813b 0x2b40d881b3013a)) (q (w 0x3c389409d87f6 0x2d444d400f8e5e 0x33600a8388816b 0x196c36582a103f1) (w 0xca067c6b5006e 0x4cc0398b4f11b6 0x320c0ce81890262 0x304a019c0250156))) (q (q (w 0x1bd200ac015009a 0x1ce37786e50592 0x34e011855f065d 0x122042c0850065) (w 0x582024c07902be 0xcc0778017038a 0x41200fc01f003a 0x7c02480230abe)) (q (w 0x3bc0558013002e 0x1e601980f30066 0x15141c18b4b1931 0x8c0698abf14ca) (w 0x2bc05380ef0092 0x5840558013002e 0x55400f8085000e 0xcc009816902ca)))) (q (q (q (w 0x1e421f80790156 0x55c04b40078066 0x4c400c807a8027 0x5a408440178266) (w 0x7e03f8097045a 0x195432783050c71 0x1ba019c0ff04ae 0x219c0e682930332)) (q (w 0x4a03cc05b0093 0x1c04680971196 0xc002801e8027 0x1fa009c0070026) (w 0x7e0038497169e 0x4ca03dc1e903f1 0x20ec0c1407580ea 0x6403489931222))) (q (q (w 0x1a624b81310266 0x2031c0630265 0x14941f84085864e 0x2dc4a5846306c6) (w 0x56409b8065011e 0x125c00f807700fe 0x2c7a032c127000e 0x640bd801503ae)) (q (w 0x18da00ac1310266 0x23e23382490e2a 0xce3ae8033019d 0x4c40998019003d) (w 0x1ae2009c0250026 0x2200fc64504ae 0x63401340978eb6 0x2ae1c986f4814f)))))))) (q (q (q (q (q (q (w 0x9418f84490789 0x2be0098995001a 0x2de012851d0789 0xc5426a821707b1) (w 0x1594067c173004a 0x10fc24380d38dd6 0x1ad40038013015e 0x14e437440af8dd2)) (q (w 0x1404040d58c86 0x244401a88070116 0x16009800704ea 0x3544ca843f0121) (w 0xef43728013000a 0x1ba405780230802 0x1540a040918c86 0x1560098029000e))) (q (q (w 0x15421f8bb701a5 0x1560098029000e 0x2034376802d000d 0x15604886b500aa) (w 0x24621089790265 0x214c003887b0155 0x300202ac6ed00aa 0x1c09b804b00b6)) (q (w 0x19243ad86bc8157 0x34e0f58048815f 0x240068013016d 0x3400380af0026) (w 0x256c02a80130012 0x1540098009001a 0x27642b740af800e 0x27a05bc0250352)))) (q (q (q (w 0x3562f1863f031a 0x35e35e853f013d 0x35435c81a7013d 0x32c40df409f81ae) (w 0x326c002809f1936 0x160578023000e 0x195a04fc013016d 0x29c4b680270392)) (q (w 0x9a053c00712da 0x25b405380af918a 0x27c6418023000e 0x29e0028013087e) (w 0x1af448480c1005d 0x8c64180a70c92 0x4c003843f013e 0x15ba002c00500aa))) (q (q (w 0xbe012806f0986 0x2b401788030105 0x1be46d8233060e 0x76204fc2930111) (w 0x4c2053c19b062e 0x152031c06301a2 0x1c046808b0066 0x1401b812f004a)) (q (w 0x324428d864a8067 0x10fc047801f04ae 0x23404580550066 0xdc0978025000e) (w 0x1b1200fc0050026 0x17c0f4896d0092 0x1c35c812f0c42 0x10fc64180ae8067))))) (q (q (q (q (w 0x4c00f80410066 0x22c4b6800500aa 0x7e0128007011a 0xce00980fd0789) (w 0xd6c045808f00a9 0x94031803f003e 0x1260028007011a 0x1240c980970081)) (q (w 0x22c00280550026 0x1260128007011a 0x121c04e8063011d 0xd6c024843f006e) (w 0x94046808b003e 0x1c00280550026 0x6d40c38132800b 0x7e01280a90132))) (q (q (w 0xde00984bf0009 0x1bac2b2802d0dd9 0xb601b80070d6a 0x23140c6875b1961) (w 0x95c17c824a8093 0x1b0c2d686c480ab 0x12405380550d96 0x8bc04185430892)) (q (w 0x8c64180bf0042 0x1fc09380c5042e 0x1c01284970102 0x4c10d8a09090e) (w 0x860028037005a 0x9424b81270035 0x6a016c01311b6 0x236c012849700ea)))) (q (q (q (w 0xe1a002c013000a 0xdc01080050f2e 0x14c0454021800e 0x7e0038025003e) (w 0x159c01b8005070d 0x1c01080b10062 0x860e08742800b 0x4a40d8894b07dd)) (q (w 0xd4201bc0130436 0x1441ba8323157a 0x1cbc67787131962 0x4012859d006e) (w 0xa42e08503087e 0x6da024c0050026 0xb405b4051863e 0x30440040538026))) (q (q (w 0x14c011818d0042 0x1c02488db042e 0x85c12540498b7e 0x63402188e480a7) (w 0x16fc009830b017e 0xf447240438092 0xf62df8023031a 0xb40378043090d)) (q (w 0xb60098049007a 0x25dc00c84e101a1 0x9404d81310266 0xb6009802d014a) (w 0xde0598025006d 0x1c002800109ea 0x19405b403d805a 0x2ec0028013004a)))))) (q (q (q (q (q (w 0x427a802d007a 0x12000c007000a 0x452b8007010a 0x640404001805a) (w 0x1c09881330bde 0x139c01b40058026 0x2a7a00cc0130052 0x2ec009841502ba)) (q (w 0x4c01484e70032 0x4c0d9802a8033 0x1200cc01914ae 0x400c8005804a) (w 0x4c0204001805a 0x7a000c0050002 0x12d2000c0010026 0xcf423140058026))) (q (q (w 0xc5400d811700ce 0x415c81b101c6 0x6600980950436 0x7e472820f1961) (w 0x32c00289e90065 0x40098417013a 0xae02f80d2800b 0x2144016c0c70189)) (q (w 0x349a019c025092e 0x214201bc5c10056 0x69c01b8bfb14c6 0x1c3b38cb10066) (w 0x4c21f80a50002 0x4c06485868067 0x1d740ee403d8002 0x1c0a581348083)))) (q (q (q (w 0x9403c81328087 0x1c0a5800703d6 0x1d442b382ee8093 0x15600386c50e8a) (w 0xb624b802d0101 0x8c021804900a9 0x282019c033007a 0x94016403d809e)) (q (w 0xb60008013000e 0xce009843f0065 0x1b44038bfb10a1 0x445a5859d004a) (w 0x9440380808023 0x4009800717f6 0x1a44b080b48087 0x54c00880268093))) (q (q (w 0xcc05880310ace 0x55a008c001000e 0x4055804b0186 0x2019c0130036) (w 0x298c019403d807a 0x7ac0008bfb004a 0x2fec5a58091007a 0xce003812d0002)) (q (w 0xae330802b0c35 0xa4c02d83250edd 0xc1401580710fea 0xae011800f000e) (w 0x2600481710045 0x1ca019c0110065 0x6201ec6ed093a 0xac24380010232))))) (q (q (q (q (w 0x240038705025a 0x440098705007a 0x32c2004c0070066 0x2416081a7006e) (w 0x1c019802d007a 0x2fcc62d40098022 0x21c4c985290e0a 0x2405880490066)) (q (w 0x4e2004c0110002 0x6600980010192 0xae3748d61031d 0x1674693887900f5) (w 0x1c567802b004e 0x4400c800f1906 0x40403e400f8086 0x5c02e800b04d6))) (q (q (w 0x1ac007803500e2 0x10c00480010026 0x260088487000e 0x121c35a80cf0dd5) (w 0x243cb80070026 0xa4c017400f8022 0x10c009800f0a6e 0x1baa007c009000e)) (q (w 0x14da00cc6e91772 0x8c00c8007013e 0x440218009001e 0x12a004c02d000e) (w 0x4cc05f804500a6 0xd40b98131002e 0x2c401880490ac6 0x10c00480871326)))) (q (q (q (w 0x2600080070022 0x2d2c04884210f15 0x1c0218040801f 0x10fc1288001001e) (w 0xd4c000800906b2 0x7c46240118026 0x1c0028795079e 0x4004800f0022)) (q (w 0x2392002c013087e 0x8446d88c500ae 0x50400780290582 0x140008013000e) (w 0x16000800915da 0x12c01c80350565 0x6c0ab816102c6 0x14008c961092e))) (q (q (w 0x160008b4b0026 0xfc05c83930075 0x5e0588567000e 0x3a00cc4270001) (w 0x40038c9b002e 0x2400280190062 0x44000800915da 0x1600080131696)) (w 0x4c00e80a30015 0x6c0544009800a 0x31c5a5801302ae 0x2e00080250262))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,152),(2,192),(3,46),(4,11544101003),(5,138),(6,1761313),(9,115),(10,869286547639443503),(17,1753174),(18,155),(22,207),(38,12953559213),(40,39881505382415718663948908461704994848),(44,7969934802677914607764),(48,16174817453),(59,1581213),(68,188),(73,1720522),(77,1843420),(84,1458346),(94,995394484165582994),(102,12953493657),(117,869296444452053131),(166,132504104542361),(291,124808731189362),(376,135803847467122),(834,1008918480274292890),(898,1080987069696835665),(992,14429667481),(1211,15101305032),(1242,123709622419609),(1329,1187979),(1391,1108017465165201455),(1445,1253523),(1692,123709018439833)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573951 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (w 0xb5400a81910959 0x3e0008005000e 0x91c224830300a2 0x24c22282e305e2) (w 0x11c38280a90d0a 0x298c00480eb008a 0x13406380230016 0x22409887c10266)) (q (w 0x140098077004a 0x2b7a008c0070002 0xb8c1788303001e 0x2a43428093048e) (w 0x240758045008e 0x2c099804d0006 0x4c03b80250112 0x1400680070002))) (q (w 0x2400540038022 0x4001814d00c2 0x162001c02d000a 0x1340758d39136a) (w 0x2c22b8977017a 0x1dc066809b0112 0x40018b4b000a 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h79 h80 h91 h95 h97 h109 h111 h114 h117 h125 h126 h128 h184
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2573951 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1217,Z2230,Z3637⟩,⟨(R Z378 u136 136),Z1478,Z2488,Z3995⟩,⟨(R u109 Z653 109),Z1792,(R u127 Z2841 127),Z4099⟩,⟨(R u18 Z974 18),Z2040,(R Z3096 u188 188),(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z129 65),Z1251,Z2262,(R Z3901 u91 91)⟩,⟨(R u65 Z443 65),Z1516,Z2632,Z4023⟩,⟨(R Z718 u80 80),Z1850,Z2912,Z4122⟩,⟨Z1038,Z2060,(R u63 Z3135 63),Z1038⟩⟩,⟨⟨(R u65 Z227 65),Z1343,(R (R u109 Z2324 109) u111 111),Z3924⟩,⟨Z522,Z1606,Z2681,(R Z4044 u91 91)⟩,⟨Z792,(R u98 Z1942 98),(R Z2964 u125 125),Z4156⟩,⟨(R u82 Z1119 82),(R u98 Z2145 98),(R u63 Z3238 63),(R u82 Z1119 82)⟩⟩,⟨⟨(R u79 Z328 79),Z1433,Z2370,Z3949⟩,⟨Z611,(R u34 (R Z1729 u2 2) 34),Z2762,Z4063⟩,⟨(R u82 Z902 82),Z1996,(R u63 Z3031 63),(R u82 Z902 82)⟩,⟨(R Z1179 u95 95),Z2199,(R u63 Z3269 63),(R Z1179 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1224,Z2241,Z3697⟩,⟨Z386,(R Z1494 u95 95),(R (R (R Z2539 u97 97) u114 114) u117 117),(R Z4008 u117 117)⟩,⟨(R u79 Z658 79),Z1799,(R Z2855 u117 117),Z4108⟩,⟨(R u82 Z999 82),Z2044,Z3111,(R u82 Z999 82)⟩⟩,⟨⟨Z159,(R Z1282 u91 91),Z2268,Z3907⟩,⟨(R u65 Z450 65),Z1532,Z2642,(R Z4029 u117 117)⟩,⟨(R Z723 u80 80),(R Z1877 u45 45),(R Z2935 u185 185),Z4137⟩,⟨Z1063,(R Z2086 u45 45),Z3192,Z1063⟩⟩,⟨⟨(R u65 Z237 65),(R Z1363 u155 155),Z2329,Z3931⟩,⟨(R u79 Z545 79),(R Z1631 u160 160),(R Z2695 u114 114),(R Z4048 u91 91)⟩,⟨Z796,(R u98 Z1949 98),Z2994,(R Z4160 u117 117)⟩,⟨Z1142,(R u98 Z2154 98),(R u63 Z3242 63),Z1142⟩⟩,⟨⟨(R u79 Z335 79),Z1439,(R u63 Z2399 63),(R Z3956 u117 117)⟩,⟨(R Z616 u80 80),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z2808 63),Z4070⟩,⟨(R u82 Z910 82),(R Z2006 u111 111),(R u127 Z3045 127),(R u82 Z910 82)⟩,⟨Z1190,Z2210,(R u63 Z3273 63),Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1228,Z2253,Z3774⟩,⟨(R Z403 u80 80),(R (R Z1499 u95 95) u125 125),Z2610,Z4013⟩,⟨(R u109 Z664 109),(R u98 Z1828 98),Z2895,Z4112⟩,⟨(R u82 Z1009 82),Z2051,(R Z3119 u128 128),(R u82 Z1009 82)⟩⟩,⟨⟨Z186,(R u82 Z1316 82),Z2272,Z3914⟩,⟨Z472,(R Z1551 u126 126),Z2646,(R Z4033 u126 126)⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R (R Z1901 u97 97) u117 117),Z2947,(R Z4143 u117 117)⟩,⟨Z1076,(R u109 Z2096 109),(R Z3200 u190 190),Z1076⟩⟩,⟨⟨Z261,Z1394,Z2345,Z3937⟩,⟨(R Z562 u91 91),(R (R (R Z1655 u80 80) u95 95) u128 128),Z2719,Z4053⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1982 u167 167),(R (R Z3017 u114 114) u126 126),(R Z4164 u126 126)⟩,⟨(R Z1155 u151 151),(R u98 Z2161 98),(R u63 Z3246 63),(R Z1155 u151 151)⟩⟩,⟨⟨Z342,(R Z1443 u91 91),(R Z2459 u176 176),(R Z3960 u126 126)⟩,⟨Z626,Z1777,(R u63 Z2817 63),Z4076⟩,⟨Z934,Z2011,(R u127 Z3056 127),Z934⟩,⟨Z1202,(R Z2218 u111 111),Z3325,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1236,Z2257,Z3895⟩,⟨(R u1 Z426 1),Z1504,(R Z2620 u179 179),Z4018⟩,⟨Z704,(R u98 Z1838 98),(R Z2907 u128 128),Z4118⟩,⟨Z1023,Z2055,(R Z3123 u128 128),Z1023⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1328 82),(R u109 Z2309 109),Z3918⟩,⟨Z498,(R u63 Z1562 63),Z2673,(R Z4038 u91 91)⟩,⟨Z788,(R u34 Z1922 34),(R Z2959 u125 125),(R Z4151 u126 126)⟩,⟨(R u82 Z1109 82),Z2106,(R u63 Z3234 63),(R u82 Z1109 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1401,(R u109 Z2359 109),Z3943⟩,⟨Z594,(R u34 (R u1 Z1663 1) 34),(R Z2726 u181 181),Z4059⟩,⟨(R u82 (R u65 Z864 65) 82),Z1987,(R u63 Z3024 63),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1165,(R Z2193 u171 171),(R u63 Z3265 63),Z1165⟩⟩,⟨⟨(R u79 Z346 79),(R Z1469 u157 157),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3985⟩,⟨(R u109 (R u79 Z648 79) 109),Z1781,(R u63 Z2824 63),Z4091⟩,⟨Z962,Z2021,Z3085,Z962⟩,⟨Z1213,Z2223,Z3495,Z1213⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1218,Z2233,Z3639⟩,⟨Z382,Z1479,Z2499,Z3996⟩,⟨(R u109 Z654 109),(R Z1794 u97 97),(R u127 Z2849 127),(R Z4101 u126 126)⟩,⟨(R u18 Z985 18),Z2041,Z3105,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1267,Z2265,Z3902⟩,⟨(R u65 Z446 65),Z1527,Z2639,Z4025⟩,⟨(R Z719 u80 80),Z1852,Z2920,(R Z4123 u126 126)⟩,⟨Z1039,Z2064,(R u63 Z3137 63),Z1039⟩⟩,⟨⟨(R u65 Z231 65),Z1350,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3925⟩,⟨(R u79 Z539 79),(R Z1628 u160 160),Z2682,(R (R Z4045 u91 91) u117 117)⟩,⟨Z793,(R u98 Z1943 98),Z2965,(R Z4157 u126 126)⟩,⟨(R u82 Z1120 82),(R u98 Z2148 98),(R u63 Z3239 63),(R u82 Z1120 82)⟩⟩,⟨⟨(R u79 Z331 79),Z1436,(R Z2381 u126 126),Z3950⟩,⟨(R Z612 u80 80),(R u98 Z1735 98),Z2795,(R Z4064 u126 126)⟩,⟨(R u82 Z903 82),Z1997,(R u63 Z3035 63),(R u82 Z903 82)⟩,⟨(R Z1180 u95 95),Z2200,(R u63 Z3270 63),(R Z1180 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1225,Z2242,Z3703⟩,⟨(R Z400 u80 80),(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z4010⟩,⟨(R u109 (R u79 Z659 79) 109),(R u34 Z1811 34),Z2859,(R Z4109 u117 117)⟩,⟨(R u82 Z1000 82),Z2045,Z3113,(R u82 Z1000 82)⟩⟩,⟨⟨Z172,(R Z1283 u91 91),Z2269,Z3909⟩,⟨(R u65 Z452 65),Z1534,Z2643,Z4030⟩,⟨(R u79 Z761 79),(R u109 Z1880 109),(R Z2938 u185 185),Z4138⟩,⟨(R Z1071 u117 117),(R u109 Z2091 109),Z3194,(R Z1071 u117 117)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1364 u155 155),Z2341,Z3934⟩,⟨Z547,Z1643,(R Z2696 u114 114),(R (R Z4049 u91 91) u126 126)⟩,⟨Z797,Z1958,Z2995,(R (R Z4161 u117 117) u126 126)⟩,⟨(R Z1151 u151 151),(R u98 Z2157 98),(R u63 Z3243 63),(R Z1151 u151 151)⟩⟩,⟨⟨Z336,Z1440,Z2435,Z3957⟩,⟨(R Z617 u80 80),Z1746,(R u63 Z2811 63),Z4073⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R Z2008 u111 111),(R u127 Z3049 127),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1191,Z2211,(R u63 Z3274 63),Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1229,Z2254,Z3799⟩,⟨(R Z404 u80 80),Z1500,(R Z2615 u179 179),Z4014⟩,⟨(R Z694 u142 142),(R u98 Z1829 98),Z2898,(R Z4113 u126 126)⟩,⟨(R u82 Z1010 82),Z2052,(R Z3120 u128 128),(R u82 Z1010 82)⟩⟩,⟨⟨Z187,(R u82 Z1319 82),Z2273,Z3915⟩,⟨Z486,(R Z1552 u126 126),Z2647,(R Z4034 u91 91)⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1905,Z2948,Z4145⟩,⟨(R u82 Z1103 82),(R u109 Z2097 109),(R Z3201 u190 190),(R u82 Z1103 82)⟩⟩,⟨⟨Z275,Z1395,Z2349,Z3938⟩,⟨Z565,(R (R (R Z1656 u80 80) u95 95) u128 128),(R Z2721 u181 181),Z4054⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1983 u167 167),Z3018,Z4165⟩,⟨Z1156,Z2170,(R (R u63 Z3247 63) u191 191),Z1156⟩⟩,⟨⟨(R u79 Z343 79),(R Z1444 u91 91),(R Z2460 u176 176),Z3982⟩,⟨(R u79 Z645 79),Z1778,(R u63 Z2820 63),Z4077⟩,⟨Z935,Z2016,(R u127 Z3061 127),Z935⟩,⟨Z1210,(R Z2219 u111 111),Z3327,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1239,Z2258,Z3896⟩,⟨(R u65 Z434 65),Z1507,Z2623,Z4019⟩,⟨Z705,(R u98 Z1839 98),(R Z2909 u128 128),(R Z4119 u117 117)⟩,⟨Z1025,Z2056,(R u63 Z3125 63),Z1025⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1329 82),(R u109 Z2311 109),Z3921⟩,⟨(R Z509 u66 66),(R u63 Z1566 63),Z2678,(R Z4039 u91 91)⟩,⟨Z789,(R u98 Z1932 98),(R Z2960 u125 125),(R Z4153 u117 117)⟩,⟨(R u82 Z1113 82),(R u109 Z2109 109),(R u63 Z3235 63),(R u82 Z1113 82)⟩⟩,⟨⟨Z300,Z1404,(R u109 Z2362 109),(R Z3944 u91 91)⟩,⟨Z595,(R u34 (R u1 Z1666 1) 34),Z2753,(R Z4060 u117 117)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1988,(R u63 Z3025 63),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1167,(R Z2195 u171 171),(R u63 Z3266 63),Z1167⟩⟩,⟨⟨Z349,(R Z1470 u157 157),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3986⟩,⟨Z650,Z1789,(R u63 Z2826 63),(R Z4093 u117 117)⟩,⟨(R Z964 u91 91),Z2026,(R Z3092 u188 188),(R Z964 u91 91)⟩,⟨Z1214,Z2224,Z3496,Z1214⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1222,Z2236,Z3641⟩,⟨Z383,Z1481,Z2512,Z4000⟩,⟨(R u79 Z656 79),(R Z1795 u97 97),(R u127 Z2850 127),Z4103⟩,⟨(R u82 Z997 82),Z2042,Z3106,(R u82 Z997 82)⟩⟩,⟨⟨Z146,Z1268,Z2266,Z3903⟩,⟨(R u65 Z447 65),Z1528,Z2640,Z4026⟩,⟨(R Z720 u80 80),Z1855,(R Z2933 u185 185),Z4135⟩,⟨Z1051,Z2067,(R u63 Z3139 63),Z1051⟩⟩,⟨⟨(R u65 Z232 65),Z1355,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3928⟩,⟨Z542,(R Z1629 u160 160),Z2690,(R Z4046 u91 91)⟩,⟨Z794,(R u98 Z1944 98),Z2966,(R Z4158 u117 117)⟩,⟨(R u82 Z1121 82),(R u98 Z2151 98),(R u63 Z3240 63),(R u82 Z1121 82)⟩⟩,⟨⟨Z332,Z1437,(R u63 Z2388 63),Z3952⟩,⟨(R Z613 u80 80),(R u98 Z1736 98),(R (R (R Z2804 u114 114) u117 117) u126 126),Z4067⟩,⟨(R u82 Z906 82),Z2000,(R u63 Z3036 63),(R u82 Z906 82)⟩,⟨(R Z1181 u95 95),Z2204,(R u63 Z3271 63),(R Z1181 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1226,Z2250,Z3756⟩,⟨(R Z401 u80 80),(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z4011⟩,⟨(R u109 (R u79 Z660 79) 109),(R u98 Z1826 98),Z2891,Z4110⟩,⟨(R u82 Z1007 82),Z2046,Z3117,(R u82 Z1007 82)⟩⟩,⟨⟨Z175,(R Z1285 u91 91),Z2270,Z3912⟩,⟨Z460,Z1538,Z2644,Z4031⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u109 Z1887 109),Z2941,Z4139⟩,⟨(R Z1072 u117 117),Z2093,(R Z3198 u190 190),(R Z1072 u117 117)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1366 u155 155),Z2343,(R Z3935 u117 117)⟩,⟨(R u79 Z551 79),(R (R Z1653 u80 80) u95 95),(R Z2697 u114 114),Z4050⟩,⟨(R u18 (R u1 Z833 1) 18),Z1959,(R (R Z3013 u114 114) u126 126),Z4162⟩,⟨(R Z1153 u151 151),(R u98 Z2158 98),(R u63 Z3244 63),(R Z1153 u151 151)⟩⟩,⟨⟨(R u79 Z340 79),(R Z1441 u91 91),(R Z2456 u176 176),Z3958⟩,⟨Z618,Z1751,(R u63 Z2814 63),(R Z4074 u117 117)⟩,⟨Z917,(R Z2009 u111 111),(R u127 Z3050 127),Z917⟩,⟨Z1192,Z2212,Z3317,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1231,Z2255,Z3823⟩,⟨(R Z405 u80 80),Z1501,(R Z2616 u179 179),(R Z4016 u126 126)⟩,⟨(R Z695 u142 142),(R u98 Z1836 98),Z2904,Z4115⟩,⟨(R u82 Z1011 82),Z2053,Z3121,(R u82 Z1011 82)⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1323 82),Z2274,Z3916⟩,⟨Z491,(R u63 Z1557 63),Z2652,(R Z4035 u91 91)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u34 Z1910 34),Z2954,Z4147⟩,⟨(R u82 Z1107 82),(R u109 Z2102 109),(R u63 Z3232 63),(R u82 Z1107 82)⟩⟩,⟨⟨Z287,Z1399,(R u109 Z2356 109),(R Z3939 u126 126)⟩,⟨(R Z588 u140 140),(R (R (R Z1657 u80 80) u95 95) u128 128),(R Z2722 u181 181),Z4056⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1984 u167 167),(R u63 Z3019 63),(R Z4166 u126 126)⟩,⟨Z1158,Z2183,(R u127 Z3257 127),Z1158⟩⟩,⟨⟨(R u79 Z344 79),(R Z1445 u91 91),Z2472,(R Z3983 u91 91)⟩,⟨(R u79 Z646 79),Z1779,(R u63 Z2821 63),(R Z4078 u126 126)⟩,⟨Z949,Z2019,(R Z3068 u91 91),Z949⟩,⟨Z1211,(R Z2221 u111 111),Z3328,Z1211⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1247,Z2259,Z3899⟩,⟨(R u65 Z437 65),Z1509,Z2628,Z4020⟩,⟨Z716,(R u98 Z1840 98),(R Z2910 u128 128),Z4120⟩,⟨Z1027,Z2057,(R u63 Z3126 63),Z1027⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1331 82),(R u109 Z2320 109),Z3922⟩,⟨(R Z510 u66 66),(R u63 Z1568 63),Z2679,(R Z4041 u91 91)⟩,⟨Z790,(R u98 Z1936 98),(R Z2961 u125 125),Z4154⟩,⟨(R u82 Z1114 82),(R Z2114 u97 97),(R u63 Z3236 63),(R u82 Z1114 82)⟩⟩,⟨⟨Z307,Z1413,(R u109 Z2364 109),Z3945⟩,⟨Z600,(R u34 (R u1 Z1668 1) 34),Z2755,Z4061⟩,⟨(R u18 (R Z900 u2 2) 18),Z1991,(R u63 Z3029 63),(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1176 u95 95),(R Z2196 u171 171),(R u63 Z3267 63),(R Z1176 u95 95)⟩⟩,⟨⟨Z353,(R Z1471 u157 157),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3988⟩,⟨(R u109 Z651 109),Z1790,(R u127 Z2837 127),Z4095⟩,⟨(R Z967 u91 91),Z2031,(R Z3093 u188 188),(R Z967 u91 91)⟩,⟨Z1215,Z2228,Z3613,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1223,Z2240,Z3661⟩,⟨Z385,Z1490,(R (R (R Z2537 u97 97) u114 114) u117 117),Z4006⟩,⟨(R u109 (R u79 Z657 79) 109),(R Z1796 u97 97),(R u127 Z2852 127),Z4105⟩,⟨(R u82 Z998 82),Z2043,Z3107,(R u82 Z998 82)⟩⟩,⟨⟨Z158,Z1280,Z2267,Z3906⟩,⟨(R u65 Z449 65),Z1529,Z2641,Z4028⟩,⟨(R Z721 u80 80),Z1868,(R Z2934 u185 185),(R Z4136 u117 117)⟩,⟨Z1052,Z2080,Z3191,Z1052⟩⟩,⟨⟨(R u65 Z233 65),Z1356,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3929⟩,⟨(R u79 Z543 79),(R Z1630 u160 160),Z2691,(R Z4047 u91 91)⟩,⟨Z795,(R u98 Z1948 98),Z2977,(R Z4159 u117 117)⟩,⟨Z1129,(R u98 Z2152 98),(R u63 Z3241 63),Z1129⟩⟩,⟨⟨(R u79 Z334 79),Z1438,(R u63 Z2390 63),Z3955⟩,⟨(R Z614 u80 80),(R u98 Z1739 98),Z2806,Z4068⟩,⟨(R u82 Z907 82),(R Z2005 u111 111),(R u63 Z3037 63),(R u82 Z907 82)⟩,⟨Z1182,Z2205,(R u63 Z3272 63),Z1182⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1227,Z2252,Z3765⟩,⟨Z402,(R (R Z1497 u95 95) u125 125),Z2594,Z4012⟩,⟨(R u109 Z663 109),(R u98 Z1827 98),Z2892,Z4111⟩,⟨(R u82 Z1008 82),Z2047,(R Z3118 u128 128),(R u82 Z1008 82)⟩⟩,⟨⟨Z184,Z1288,Z2271,(R Z3913 u117 117)⟩,⟨Z471,Z1540,Z2645,Z4032⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u109 Z1893 109),Z2942,(R Z4140 u126 126)⟩,⟨(R Z1074 u117 117),Z2094,(R Z3199 u190 190),(R Z1074 u117 117)⟩⟩,⟨⟨Z249,(R Z1367 u155 155),Z2344,Z3936⟩,⟨(R u79 Z556 79),(R (R Z1654 u95 95) u128 128),(R Z2699 u114 114),Z4051⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1979 u167 167),(R (R Z3016 u114 114) u126 126),Z4163⟩,⟨(R Z1154 u151 151),(R u98 Z2160 98),(R u63 Z3245 63),(R Z1154 u151 151)⟩⟩,⟨⟨(R u79 Z341 79),(R Z1442 u91 91),(R Z2458 u176 176),Z3959⟩,⟨Z624,Z1763,(R u63 Z2815 63),Z4075⟩,⟨Z922,(R Z2010 u111 111),(R u127 Z3055 127),Z922⟩,⟨Z1196,(R Z2217 u111 111),Z3318,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1235,Z2256,Z3866⟩,⟨Z406,Z1503,(R Z2619 u179 179),(R Z4017 u91 91)⟩,⟨Z702,(R u98 Z1837 98),(R Z2906 u128 128),Z4116⟩,⟨(R u82 Z1012 82),Z2054,(R Z3122 u128 128),(R u82 Z1012 82)⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1325 82),(R u109 Z2307 109),(R Z3917 u126 126)⟩,⟨Z497,(R u63 Z1560 63),Z2670,(R Z4036 u91 91)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u34 Z1916 34),Z2958,Z4149⟩,⟨(R u82 Z1108 82),(R u109 Z2103 109),(R u63 Z3233 63),(R u82 Z1108 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1400,(R u109 Z2357 109),Z3942⟩,⟨(R Z590 u140 140),(R (R Z1658 u80 80) u128 128),(R Z2724 u181 181),Z4057⟩,⟨(R u82 (R u65 Z862 65) 82),Z1985,(R u63 Z3023 63),(R Z4167 u126 126)⟩,⟨Z1161,Z2188,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127) u128 128),Z1161⟩⟩,⟨⟨Z345,Z1447,(R (R Z2482 u111 111) u128 128),(R Z3984 u91 91)⟩,⟨(R u79 Z647 79),Z1780,(R u63 Z2823 63),Z4081⟩,⟨Z950,Z2020,Z3071,Z950⟩,⟨Z1212,(R Z2222 u111 111),Z3488,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1248,Z2261,Z3900⟩,⟨(R u65 Z440 65),Z1510,Z2629,Z4022⟩,⟨Z717,(R u98 Z1841 98),(R Z2911 u128 128),Z4121⟩,⟨Z1037,Z2059,(R u63 Z3128 63),Z1037⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1332 82),(R (R (R u109 Z2323 109) u111 111) u125 125),(R Z3923 u91 91)⟩,⟨Z512,(R u63 Z1571 63),Z2680,(R Z4042 u91 91)⟩,⟨Z791,(R u98 Z1937 98),(R Z2963 u125 125),Z4155⟩,⟨(R u82 Z1115 82),(R u34 Z2128 34),(R u63 Z3237 63),(R u82 Z1115 82)⟩⟩,⟨⟨Z310,Z1432,Z2368,Z3946⟩,⟨Z605,(R u34 (R u1 Z1669 1) 34),Z2761,Z4062⟩,⟨(R u82 Z901 82),Z1994,(R u63 Z3030 63),(R u82 Z901 82)⟩,⟨(R Z1177 u95 95),Z2198,(R u63 Z3268 63),(R Z1177 u95 95)⟩⟩,⟨⟨(R Z377 u136 136),(R Z1473 u157 157),(R (R Z2487 u80 80) u128 128),Z3994⟩,⟨Z652,Z1791,(R u127 Z2840 127),Z4097⟩,⟨(R Z969 u91 91),Z2039,(R Z3094 u188 188),(R Z969 u91 91)⟩,⟨Z1216,Z2229,Z3632,Z1216⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
