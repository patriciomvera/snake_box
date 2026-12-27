import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s1314897 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 131951059927056) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 90068884478223274941366282) (lf 132506252353743) (lf 132506789224625)) (node (node (lf 25840603750411) (lf 16643981347) (lf 25840603750411) (lf 25840603750411)) (lf 7852171315) (lf 118211661586583) (lf 2072811)) (node (node (lf 17044108140551) (lf 128657222615126) (lf 17044108140551) (lf 17044108140551)) (lf 1745091) (lf 123709890977997) (lf 3260709)) (node (lf 14832345237) (lf 120410416455883) (lf 1908841) (lf 3490145))) (node (node (node (lf 10134610055) (lf 15369175064) (lf 10134610055) (lf 10134610055)) (lf 7315365933) (lf 63227757764691) (lf 16443662563)) (node (node (lf 7600770206283894702214) (lf 16912859182) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 1405189058262892584) (lf 66526963769417) (lf 139104127525053)) (node (node (lf 7895918115861830975622) (lf 128657893703776) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 56630687883271) (lf 9298154428528259072156) (lf 3359035)) (node (lf 15100797085) (lf 14832738507) (lf 136905372803241) (lf 3178861))) (node (node (node (lf 2885902347) (lf 126454307012636) (lf 2885902347) (lf 2885902347)) (lf 11879702699) (lf 1744981) (lf 139104933028053)) (node (node (lf 1204243) (lf 14362001475) (lf 1204243) (lf 1204243)) (lf 33539064438813) (lf 136903761928345) (lf 3227907)) (node (node (lf 50029859676187) (lf 2064613) (lf 50029859676187) (lf 50029859676187)) (lf 5436416071) (lf 12987084341976450695256) (lf 3211591)) (node (lf 10773348927599370633250) (lf 114912858300615) (lf 130307900137643) (lf 3277173))) (node (node (node (lf 9887797121271134789642) (lf 15369224222) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 11879653521) (lf 9003002018649834406036) (lf 66528306077785)) (node (node (lf 14161436819) (lf 2064579) (lf 14161436819) (lf 14161436819)) (lf 4228243487) (lf 14832853203) (lf 3522833)) (node (lf 102815008776339) (lf 14027399305) (lf 893029) (lf 3391829)) (node (lf 3825606697) (lf 53331750412305) (lf 9298240007368016167084) (lf 3539327)))) (node (node (node (node (lf 1204363) (lf 85772107743256) (lf 1204363) (lf 1204363)) (lf 129204227498123) (lf 132505178579089) (lf 132506722107568)) (node (node (lf 113809185431691) (lf 13087653934) (lf 113809185431691) (lf 113809185431691)) (lf 93091568025198314593337364) (lf 118761685827734) (lf 1990875)) (node (node (lf 47830836371463) (lf 16913186902) (lf 47830836371463) (lf 47830836371463)) (lf 1745101) (lf 121510733455517) (lf 3309867)) (node (lf 10551816850382935736334) (lf 120410416439435) (lf 66527500755017) (lf 3359079))) (node (node (node (lf 13355901063) (lf 133051108442136) (lf 13355901063) (lf 13355901063)) (lf 12685025453) (lf 63227757748243) (lf 16309313747)) (node (node (lf 26939175854093) (lf 117660227125306) (lf 26939175854093) (lf 26939175854093)) (lf 94902964506261946789871642) (lf 136903762043093) (lf 1056831)) (node (node (lf 10330428896601853558792) (lf 16913268832) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 98531217821735768159698950) (lf 6510338079) (lf 3506491)) (node (lf 1843359) (lf 15906513101) (lf 9150666052578913616040) (lf 3375473))) (node (node (node (lf 13624254603) (lf 136349911810076) (lf 13624254603) (lf 13624254603)) (lf 26941189365777) (lf 5973385237) (lf 9298276040563618513108)) (node (node (lf 5570224147) (lf 15033983072) (lf 5570224147) (lf 5570224147)) (lf 16980091067) (lf 9150593986187843141784) (lf 3416479)) (node (node (lf 50029725442059) (lf 136354877866086) (lf 50029725442059) (lf 50029725442059)) (lf 5973352521) (lf 15101305049) (lf 3293515)) (node (lf 1482925) (lf 114363102478534) (lf 1941613) (lf 3424633))) (node (node (node (lf 112711552966797) (lf 133051511095326) (lf 112711552966797) (lf 112711552966797)) (lf 1466419) (lf 65426915254343) (lf 113643749955258445950943320)) (node (node (lf 29139004497941) (lf 15369617486) (lf 29139004497941) (lf 29139004497941)) (lf 581699) (lf 120410684874907) (lf 3424537)) (node (lf 120409073901723) (lf 1663051) (lf 1941733) (lf 3473751)) (node (lf 10920940896786848227336) (lf 62128917192777) (lf 1974385) (lf 85771570872336)))) (node (node (node (node (lf 4764803079) (lf 102264782405656) (lf 4764803079) (lf 4764803079)) (lf 1053944579064430763) (lf 8855446076609906966728) (lf 64329148424243)) (node (node (lf 96217938911371) (lf 123156980039726) (lf 96217938911371) (lf 96217938911371)) (lf 16443220149) (lf 48934106603545) (lf 1794235)) (node (node (lf 14429659287) (lf 128657491050586) (lf 14429659287) (lf 14429659287)) (lf 1630279) (lf 139103322218701) (lf 3457327)) (node (lf 10551960982613777367054) (lf 1679437) (lf 108807456308923179341512744) (lf 3506535))) (node (node (node (lf 40133852274697) (lf 95667980976156) (lf 40133852274697) (lf 40133852274697)) (lf 15906349229) (lf 133605092925651) (lf 66528306159701)) (node (node (lf 10035389090457605750796) (lf 15369453626) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 11584825526706189451290) (lf 136903762043081) (lf 1720445434319323198)) (node (node (lf 10330573028832560971784) (lf 15705350250) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 127008023060679) (lf 6376054863) (lf 3547567)) (node (lf 1843357) (lf 15906480269) (lf 59930564976683) (lf 3506545))) (node (node (node (lf 11476885643) (lf 102265185058846) (lf 11476885643) (lf 11476885643)) (lf 11215841098488869093392) (lf 14832804051) (lf 8121147507)) (node (node (lf 10134659219) (lf 15704342595) (lf 10134659219) (lf 10134659219)) (lf 12684992669) (lf 51133398278171) (lf 3547567)) (node (node (lf 50029859659787) (lf 136355146301546) (lf 50029859659787) (lf 50029859659787)) (lf 7047028745) (lf 1859683) (lf 3440975)) (node (lf 1433769) (lf 113813011087502) (lf 13429734148748914294828) (lf 3219847))) (node (node (node (lf 17043571204107) (lf 12482723875) (lf 17043571204107) (lf 17043571204107)) (lf 12550840499) (lf 65426780905495) (lf 113643749955258445145505848)) (node (node (lf 117110136348821) (lf 133054732320846) (lf 117110136348821) (lf 117110136348821)) (lf 1630403) (lf 53332555817045) (lf 3359007)) (node (lf 8043618172539944263818) (lf 58829979623499) (lf 13208400238713586335814) (lf 3391835)) (node (lf 15637815465) (lf 101553901350691461298487368) (lf 70926084153393) (lf 13087408144)))) (node (node (node (node (lf 9666409158693288476679) (lf 117657945423896) (lf 9666409158693288476679) (lf 9666409158693288476679)) (lf 3288703019) (lf 8855446076609906933904) (lf 13651122103080490647634)) (node (node (lf 113810124955783) (lf 128654538260526) (lf 113810124955783) (lf 113810124955783)) (lf 1458326) (lf 66526426882073) (lf 16980549821)) (node (node (lf 10671546503) (lf 16913219674) (lf 10671546503) (lf 10671546503)) (lf 56630687899719) (lf 9298167940976811344076) (lf 3309875)) (node (lf 10671546511) (lf 6241787981) (lf 132506789404841) (lf 3342697))) (node (node (node (lf 1138699) (lf 117658213859356) (lf 1138699) (lf 1138699)) (lf 1360113478899417102) (lf 133605092909203) (lf 13724918087123332661300)) (node (node (lf 11879456911) (lf 133053390143546) (lf 11879456911) (lf 11879456911)) (lf 12550824091) (lf 123709622493337) (lf 1729453183464243296)) (node (node (lf 1269787) (lf 16242221170) (lf 1269787) (lf 1269787)) (lf 7896134315035445444742) (lf 53332555800657) (lf 3260741)) (node (lf 1008893188419813520) (lf 12322848423588720623686) (lf 1630361895557480490) (lf 3424627))) (node (node (node (lf 1155085) (lf 117658348077086) (lf 1155085) (lf 1155085)) (lf 11879702673) (lf 16443449557) (lf 7986896983)) (node (node (lf 12013723795) (lf 16241942642) (lf 12013723795) (lf 12013723795)) (lf 139100905906333) (lf 12765570287955625000986) (lf 3457291)) (node (node (lf 87421711769739) (lf 16913399920) (lf 87421711769739) (lf 87421711769739)) (lf 15638012103) (lf 1089997568963535042) (lf 3211601)) (node (lf 1892527) (lf 44535523155985) (lf 139104396091597) (lf 3408255))) (node (node (node (lf 43431850270727) (lf 15435874339) (lf 43431850270727) (lf 43431850270727)) (lf 16308986035) (lf 103367511432038389123694614) (lf 16712106200)) (node (node (lf 954862087519248530) (lf 123159664394326) (lf 954862087519248530) (lf 954862087519248530)) (lf 630857) (lf 51133398229021) (lf 3490079)) (node (lf 10478164980977407000588) (lf 58829979607051) (lf 15638257891) (lf 3375457)) (node (lf 32438747488267) (lf 114912858316945) (lf 13577380161131920359472) (lf 123154966773776))))) (node (node (node (node (node (lf 1138823) (lf 133050571571216) (lf 1138823) (lf 1138823)) (lf 96218878664843) (lf 123709085573265) (lf 132506990739664)) (node (node (lf 25840603750407) (lf 2064419) (lf 25840603750407) (lf 25840603750407)) (lf 4094107701) (lf 118761685926086) (lf 2072795)) (node (node (lf 47830836387863) (lf 131955757547606) (lf 47830836387863) (lf 47830836387863)) (lf 1679561) (lf 139103322218715) (lf 3309861)) (node (lf 8117414155484147122316) (lf 129206509478091) (lf 66528037642343) (lf 3514795))) (node (node (node (lf 1171591) (lf 126454038577176) (lf 1171591) (lf 1171591)) (lf 11879686315) (lf 63228026200147) (lf 16443662547)) (node (node (lf 7600842263877932630150) (lf 12482797626) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1531963) (lf 53332287234073) (lf 1139544861982818492)) (node (node (lf 1253401) (lf 131956428636256) (lf 1253401) (lf 1253401)) (lf 98530627489893313900199942) (lf 6510338139) (lf 3391803)) (node (lf 10671562897) (lf 15906480331) (lf 132506789159081) (lf 3244397))) (node (node (node (lf 5033385995) (lf 128653330300956) (lf 5033385995) (lf 5033385995)) (lf 11879702671) (lf 5973385299) (lf 139104933028021)) (node (node (lf 5570207763) (lf 14362894422) (lf 5570207763) (lf 5570207763)) (lf 12685107381) (lf 8265118743802991411352) (lf 3293443)) (node (node (lf 32437539397651) (lf 128658296356966) (lf 32437539397651) (lf 32437539397651)) (lf 5973286983) (lf 12987084341976450695248) (lf 3342663)) (node (lf 1417385) (lf 114912858300559) (lf 15772442827) (lf 3309941))) (node (node (node (lf 112709673787531) (lf 126454441230366) (lf 112709673787531) (lf 112709673787531)) (lf 16174686377) (lf 1761367) (lf 66528306077753)) (node (node (lf 7748434236364146507923) (lf 117661569302606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1432179320012783646) (lf 14832853195) (lf 3391763)) (node (lf 120407194820755) (lf 15638143177) (lf 958565) (lf 3359063)) (node (lf 7046832169) (lf 62127843434513) (lf 8855504637150434525356) (lf 3277185)))) (node (node (node (node (lf 1597579) (lf 86871619387416) (lf 1597579) (lf 1597579)) (lf 102816082649227) (lf 132506252353737) (lf 1085497268139327664)) (node (node (lf 96217938927759) (lf 113261375242286) (lf 96217938927759) (lf 96217938927759)) (lf 12685058227) (lf 118211594469526) (lf 1990843)) (node (node (lf 10268893331) (lf 123159932829786) (lf 10268893331) (lf 10268893331)) (lf 1876173) (lf 139103053766861) (lf 3359023)) (node (lf 10551960965571011592206) (lf 129206509461643) (lf 66527500754985) (lf 3408231))) (node (node (node (lf 1630343) (lf 136349643374616) (lf 1630343) (lf 1630343)) (lf 11879686285) (lf 63228026183699) (lf 16309182643)) (node (node (lf 26939175837705) (lf 119859250413626) (lf 26939175837705) (lf 26939175837705)) (lf 11584834534455804051498) (lf 119311441764505) (lf 974943)) (node (node (lf 10330573011789929414664) (lf 15435874405) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 118211393167559) (lf 6376087639) (lf 3522875)) (node (lf 10537345169) (lf 14027432077) (lf 1925227) (lf 3441009))) (node (node (node (lf 10403045515) (lf 16912711708) (lf 10403045515) (lf 10403045515)) (lf 62125695688749) (lf 7852499029) (lf 9298276040563618513076)) (node (node (lf 3422773267) (lf 1876163) (lf 3422773267) (lf 3422773267)) (lf 103916399665309) (lf 9150593986187708924056) (lf 3449251)) (node (node (lf 50031738724379) (lf 16913317990) (lf 50031738724379) (lf 50031738724379)) (lf 7047094345) (lf 15101305041) (lf 3342667)) (node (lf 1876141) (lf 936862535504150670) (lf 62129722712141) (lf 3449251))) (node (node (node (lf 918828891648401546) (lf 136350046027806) (lf 918828891648401546) (lf 918828891648401546)) (lf 63225878454323) (lf 48934106488855) (lf 113643749955258445950943288)) (node (node (lf 46731190542357) (lf 126457662455886) (lf 46731190542357) (lf 46731190542357)) (lf 614467) (lf 14698569883) (lf 3522841)) (node (lf 6862900449933387776138) (lf 50033081294923) (lf 2007269) (lf 3490135)) (node (lf 1450153) (lf 53331750363153) (lf 70926084186217) (lf 86871082516496)))) (node (node (node (node (lf 1543626759) (lf 10201096216) (lf 1543626759) (lf 1543626759)) (lf 1053937981860438154) (lf 8265082710607389065360) (lf 65428660183123)) (node (node (lf 113810124955787) (lf 11677769774) (lf 113810124955787) (lf 113810124955787)) (lf 16443154581) (lf 53332287348809) (lf 1135040162709586106)) (node (node (lf 10671546515) (lf 131956025983066) (lf 10671546515) (lf 10671546515)) (lf 47834058006599) (lf 139103322218653) (lf 3506479)) (node (lf 86441664369572064459407374) (lf 5436448843) (lf 108807751456828358694338600) (lf 3539303))) (node (node (node (lf 756688309946753158) (lf 102265050841116) (lf 756688309946753158) (lf 756688309946753158)) (lf 8707709976289488486540) (lf 118211795902611) (lf 66528306159669)) (node (node (lf 10035389090457605750792) (lf 126456320278586) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 11584834533905444192282) (lf 119311441666201) (lf 8658034801)) (node (node (lf 10268893321) (lf 16107044965) (lf 10268893321) (lf 10268893321)) (lf 127008023109831) (lf 6376054815) (lf 3178821)) (node (lf 1253521) (lf 8707854109071898132620) (lf 1630362445917470794) (lf 3539313))) (node (node (node (lf 13624369291) (lf 10603749406) (lf 13624369291) (lf 13624369291)) (lf 11879702701) (lf 16443416787) (lf 8121147495)) (node (node (lf 12013707411) (lf 15705071722) (lf 12013707411) (lf 12013707411)) (lf 16980091053) (lf 51133398212635) (lf 3383707)) (node (node (lf 50031738740763) (lf 16913350762) (lf 50031738740763) (lf 50031738740763)) (lf 99135754527527676485877768) (lf 63229100089443) (lf 3457359)) (node (lf 1384583) (lf 1712209) (lf 139104396091627) (lf 3416479))) (node (node (node (lf 25839664226315) (lf 13825064995) (lf 25839664226315) (lf 25839664226315)) (lf 12148170899) (lf 103367511432038939215151174) (lf 136905641238745)) (node (node (lf 810733705035423890) (lf 136353267253326) (lf 810733705035423890) (lf 810733705035423890)) (lf 1663171) (lf 53332555817037) (lf 3408159)) (node (lf 8043618171440365453450) (lf 58829979639883) (lf 1612353544764842082) (lf 3490139)) (node (lf 1400875) (lf 101553901283135817486237712) (lf 13577380161132188991568) (lf 113259361976336)))) (node (node (node (node (lf 9597689991) (lf 119856968712216) (lf 9597689991) (lf 9597689991)) (lf 3020251149) (lf 8855446076609772716176) (lf 13651122103080490647602)) (node (node (lf 113811198697607) (lf 131953073193006) (lf 113811198697607) (lf 113811198697607)) (lf 66524279119897) (lf 66526963769429) (lf 16980484317)) (node (node (lf 118208171532423) (lf 15033213024) (lf 118208171532423) (lf 118208171532423)) (lf 56630687948871) (lf 8265136760400524181660) (lf 3391797)) (node (lf 87421510402190) (lf 7315529805) (lf 136904835915977) (lf 3359083))) (node (node (node (lf 5033271307) (lf 119857237147676) (lf 5033271307) (lf 5033271307)) (lf 11142112670088899674126) (lf 8043744303020015894674) (lf 139104933028083)) (node (node (lf 14026940559) (lf 136351925076026) (lf 14026940559) (lf 14026940559)) (lf 846779546229620890) (lf 136903762026649) (lf 3162371)) (node (node (lf 17044376608787) (lf 16643981413) (lf 17044376608787) (lf 17044376608787)) (lf 8486430125394151096454) (lf 70925010313297) (lf 3293509)) (node (lf 352291) (lf 12322848423588720623630) (lf 15906726115) (lf 3473779))) (node (node (node (lf 15944059559947) (lf 119857371365406) (lf 15944059559947) (lf 15944059559947)) (lf 16174686383) (lf 14564368533) (lf 7986798679)) (node (node (lf 14161207443) (lf 16643981379) (lf 14161207443) (lf 14161207443)) (lf 9298010295745849426076) (lf 12765570287955624935450) (lf 3244301)) (node (node (lf 102815008792731) (lf 136355683172466) (lf 102815008792731) (lf 102815008792731)) (lf 13490512009) (lf 1089999767986790594) (lf 3293521)) (node (lf 1892487) (lf 53331750412361) (lf 139104396091565) (lf 3441023))) (node (node (node (lf 25840603766799) (lf 15704342563) (lf 25840603766799) (lf 25840603766799)) (lf 16308920467) (lf 119311441748167) (lf 16712007896)) (node (node (lf 1237015) (lf 14362124374) (lf 1237015) (lf 1237015)) (lf 11953940565911115726914) (lf 53332555767837) (lf 3522847)) (node (lf 10478164998020038606868) (lf 99739700883462732043010058) (lf 15638257863) (lf 3408225)) (node (lf 58827831894059) (lf 123709085573321) (lf 132507057856721) (lf 15369109520))))) (node (node (node (node (node (lf 1204359) (lf 136349106503696) (lf 1204359) (lf 1204359)) (lf 129204361732267) (lf 132505178595473) (lf 132506990739632)) (node (node (lf 43433863667727) (lf 102266258800686) (lf 43433863667727) (lf 43433863667727)) (lf 3825639445) (lf 118761685926038) (lf 2072763)) (node (node (lf 47830433718279) (lf 133055269191766) (lf 47830433718279) (lf 47830433718279)) (lf 1745097) (lf 123709890977949) (lf 3326245)) (node (lf 1302559) (lf 113813212455051) (lf 62129454243913) (lf 3539297))) (node (node (node (lf 13355835527) (lf 128653061865496) (lf 13355835527) (lf 13355835527)) (lf 12684992683) (lf 63228026216531) (lf 16443662515)) (node (node (lf 7600842271574514024582) (lf 13087752250) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 34638576050203) (lf 66526963769369) (lf 1056887)) (node (node (lf 31337759301641) (lf 133055940280416) (lf 31337759301641) (lf 31337759301641)) (lf 98531217785703672605851654) (lf 6510338135) (lf 3440955)) (node (lf 1302681) (lf 13758980237) (lf 8855486620552901755048) (lf 3342701))) (node (node (node (lf 80396297311661228071944203) (lf 131951865233436) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 96768768688270) (lf 6241820755) (lf 136905641074869)) (node (node (lf 1812127763) (lf 14631329882) (lf 1812127763) (lf 1812127763)) (lf 12685107373) (lf 9150593986187843240088) (lf 3326211)) (node (node (lf 50029725442067) (lf 131956831289446) (lf 50029725442067) (lf 50029725442067)) (lf 7047028807) (lf 12987084341976450662480) (lf 3424585)) (node (lf 1482921) (lf 114912858267791) (lf 15772246187) (lf 3252619))) (node (node (node (lf 95118293049483) (lf 128653464518686) (lf 95118293049483) (lf 95118293049483)) (lf 16174686353) (lf 65426915254355) (lf 70926621024345)) (node (node (lf 1220629) (lf 119860592590926) (lf 1220629) (lf 1220629)) (lf 1548465) (lf 14832853147) (lf 3490067)) (node (lf 102815008776331) (lf 15638012041) (lf 1876195) (lf 3408215)) (node (lf 7046897705) (lf 62128917192781) (lf 9298226494919463764140) (lf 3309953)))) (node (node (node (node (lf 1597587) (lf 10200834072) (lf 1597587) (lf 1597587)) (lf 129204361715851) (lf 132505178546321) (lf 1990771)) (node (node (lf 113810124972175) (lf 117659421818926) (lf 113810124972175) (lf 113810124972175)) (lf 12148170901) (lf 1777753) (lf 1925339)) (node (node (lf 10671562903) (lf 15369715802) (lf 10671562903) (lf 10671562903)) (lf 1876181) (lf 121510733389981) (lf 3408175)) (node (lf 10551960982613777399830) (lf 8043708269824413548682) (lf 66528037642313) (lf 3424615))) (node (node (node (lf 13745036271623) (lf 16912678936) (lf 13745036271623) (lf 13745036271623)) (lf 15906250925) (lf 102158438002440724053245970) (lf 1099011914909499570)) (node (node (lf 44531361882121) (lf 123157785346106) (lf 44531361882121) (lf 44531361882121)) (lf 11584834534455804051482) (lf 123709622509769) (lf 974911)) (node (node (lf 10330573028832560988180) (lf 15436914790) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 127007486189767) (lf 6376087631) (lf 3309887)) (node (lf 1286297) (lf 15906611405) (lf 59930565173323) (lf 3457393))) (node (node (node (lf 11476787339) (lf 10603487262) (lf 11476787339) (lf 11476787339)) (lf 26941189333009) (lf 102762974726248130400632852) (lf 9150688575524852891828)) (node (node (lf 5570256915) (lf 15435874371) (lf 5570256915) (lf 5570256915)) (lf 12685058205) (lf 1794139) (lf 3482023)) (node (node (lf 32437673615379) (lf 131957099724906) (lf 32437673615379) (lf 32437673615379)) (lf 5436416009) (lf 15101272273) (lf 3359055)) (node (lf 1876149) (lf 114363102478478) (lf 62129722712109) (lf 3539321))) (node (node (node (lf 918828892453732493) (lf 16912728094) (lf 918828892453732493) (lf 918828892453732493)) (lf 63225878437907) (lf 65426915254295) (lf 113643749955258445950812216)) (node (node (lf 117108525670547) (lf 128656685744206) (lf 117108525670547) (lf 117108525670547)) (lf 680003) (lf 990912328639266970) (lf 3391773)) (node (lf 8043492070650799079562) (lf 58829174317131) (lf 1892455) (lf 3539287)) (node (lf 1384585) (lf 62127843385361) (lf 62129722695761) (lf 95667175669776)))) (node (node (node (node (lf 4764852231) (lf 13087473688) (lf 4764852231) (lf 4764852231)) (lf 1053944578930204810) (lf 8855378520966094717072) (lf 65428660052019)) (node (node (lf 113811198697611) (lf 15369355310) (lf 113811198697611) (lf 113811198697611)) (lf 1098981675319574676) (lf 66526963769431) (lf 16980549869)) (node (node (lf 118208171532435) (lf 133055537627226) (lf 118208171532435) (lf 118208171532435)) (lf 56630151028807) (lf 139103053717661) (lf 3522863)) (node (lf 10671579287) (lf 7315497035) (lf 136905372803303) (lf 3211625))) (node (node (node (lf 900812294115631238) (lf 13087506460) (lf 900812294115631238) (lf 900812294115631238)) (lf 1433647) (lf 133605361377491) (lf 64329148440629)) (node (node (lf 10035389090457605734408) (lf 128655343566906) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 12685107379) (lf 136903762043033) (lf 8658034785)) (node (node (lf 14563877015) (lf 16108003440) (lf 14563877015) (lf 14563877015)) (lf 118211393151111) (lf 6375989279) (lf 3195205)) (node (lf 1843353) (lf 1695823) (lf 1630362445917470762) (lf 3359091))) (node (node (node (lf 13624500363) (lf 13087522846) (lf 13624500363) (lf 13624500363)) (lf 132503030849709) (lf 14295916693) (lf 8121147479)) (node (node (lf 14161191059) (lf 16107044931) (lf 14161191059) (lf 14161191059)) (lf 16980091037) (lf 50033349713947) (lf 3424519)) (node (node (lf 50031738707987) (lf 133057014022256) (lf 50031738707987) (lf 50031738707987)) (lf 14027399367) (lf 106994141370980030466244642) (lf 3490127)) (node (lf 1892521) (lf 53331750412365) (lf 132507057873101) (lf 3359103))) (node (node (node (lf 43431850270731) (lf 14362001443) (lf 43431850270731) (lf 43431850270731)) (lf 16308936883) (lf 103367511432038939215151126) (lf 136905574121688)) (node (node (lf 954848893111279762) (lf 16913121358) (lf 954848893111279762) (lf 954848893111279762)) (lf 1728707) (lf 53332555816989) (lf 3440927)) (node (lf 1286173) (lf 50033081278475) (lf 1612353544764842054) (lf 3539291)) (node (lf 32438747504683) (lf 123709085573325) (lf 13577380161132188991536) (lf 117657408552976)))) (node (node (node (node (lf 1122439) (lf 123155503644696) (lf 1122439) (lf 1122439)) (lf 7315234859) (lf 1728595) (lf 13651122103080490516530)) (node (node (lf 113811198828687) (lf 133052584837166) (lf 113811198828687) (lf 113811198828687)) (lf 66524279021593) (lf 53332287332377) (lf 16980484285)) (node (node (lf 14429708439) (lf 15369764960) (lf 14429708439) (lf 14429708439)) (lf 47834057990151) (lf 9298167940976811344028) (lf 3506485)) (node (lf 10671595665) (lf 7315496973) (lf 136904835915945) (lf 3391851))) (node (node (node (lf 1812062219) (lf 123155772080156) (lf 1812062219) (lf 1812062219)) (lf 1360121175547961358) (lf 8929188018558074372242) (lf 136905641320661)) (node (node (lf 14027202705) (lf 16912957498) (lf 14027202705) (lf 14027202705)) (lf 1548349) (lf 136904298930377) (lf 3187075)) (node (node (lf 17044376608779) (lf 16644874360) (lf 17044376608779) (lf 17044376608779)) (lf 8486466154191170060422) (lf 106390194929471084095537232) (lf 3342661)) (node (lf 417827) (lf 12322848423588720590862) (lf 15906726091) (lf 3506547))) (node (node (node (lf 24740957921293) (lf 123155906297886) (lf 24740957921293) (lf 24740957921293)) (lf 11879686289) (lf 16443482325) (lf 2039929)) (node (node (lf 12013756563) (lf 16644595832) (lf 12013756563) (lf 12013756563)) (lf 4228341807) (lf 12765570287405265141786) (lf 3457297)) (node (node (lf 102814874558603) (lf 16913416306) (lf 102814874558603) (lf 102814874558603)) (lf 14564335817) (lf 827491) (lf 3162451)) (node (lf 126455515512966) (lf 44535523123217) (lf 132507057627309) (lf 3473791))) (node (node (node (lf 43432789811215) (lf 16107044899) (lf 43432789811215) (lf 43432789811215)) (lf 1089973376486105234) (lf 119311441748119) (lf 136905574121688)) (node (node (lf 17044108140563) (lf 15369683030) (lf 17044108140563) (lf 17044108140563)) (lf 1646787) (lf 53332555702301) (lf 3178789)) (node (lf 10478164998020038606860) (lf 99740291179273090748661770) (lf 15504007367) (lf 3440993)) (node (lf 58827831861259) (lf 132505178595529) (lf 132507057856689) (lf 126453501706256))))) (node (node (node (node (node (lf 1597575) (lf 16912613392) (lf 1597575) (lf 1597575)) (lf 102815948431499) (lf 132506252353741) (lf 132506990543024)) (node (node (lf 96216999387275) (lf 11677491246) (lf 96216999387275) (lf 96216999387275)) (lf 7852204085) (lf 972895731106496662) (lf 1990891)) (node (node (lf 47830836371475) (lf 136353804124246) (lf 47830836371475) (lf 47830836371475)) (lf 1876169) (lf 139103053766869) (lf 3522857)) (node (lf 17044242358287) (lf 129207314800843) (lf 62129454243881) (lf 3342691))) (node (node (node (lf 1237127) (lf 131951596797976) (lf 1237127) (lf 1237127)) (lf 15906218155) (lf 50033618214931) (lf 134706483585203)) (node (node (lf 1187857) (lf 113262180548666) (lf 1187857) (lf 1187857)) (lf 32439015923739) (lf 123709622509781) (lf 1056863)) (node (node (lf 48932092846089) (lf 136354475212896) (lf 48932092846089) (lf 48932092846089)) (lf 98531217821732469624815622) (lf 6510338127) (lf 3473723)) (node (lf 1302673) (lf 14832771277) (lf 9150634525732254580904) (lf 3285391))) (node (node (node (lf 11476770955) (lf 133051376877596) (lf 11476770955) (lf 11476770955)) (lf 1450033) (lf 7852433491) (lf 139104664330421)) (node (node (lf 3422740499) (lf 15033172035) (lf 3422740499) (lf 3422740499)) (lf 12685107357) (lf 9150562459341049888920) (lf 3350935)) (node (node (lf 32437539397643) (lf 133056342933606) (lf 32437539397643) (lf 32437539397643)) (lf 4899528713) (lf 123709890961617) (lf 3490121)) (node (lf 1876137) (lf 113813078204559) (lf 1062978719843958954) (lf 3375481))) (node (node (node (lf 112710479093899) (lf 131951999451166) (lf 112710479093899) (lf 112710479093899)) (lf 8855234388183685070992) (lf 48934106587159) (lf 70926621024313)) (node (node (lf 15944596496403) (lf 123159127523406) (lf 15944596496403) (lf 15944596496403)) (lf 1540272) (lf 14698569931) (lf 3375385)) (node (lf 120407194820747) (lf 8560262142083443769480) (lf 1908965) (lf 3424599)) (node (lf 7046766601) (lf 62127843418129) (lf 9298240007367613317292) (lf 83572547584016)))) (node (node (node (node (lf 106662426919046) (lf 95667712540696) (lf 106662426919046) (lf 106662426919046)) (lf 837765199746654346) (lf 132506252353681) (lf 64329148555347)) (node (node (lf 113811198713999) (lf 119858445107246) (lf 113811198713999) (lf 113811198713999)) (lf 16443154611) (lf 53332287348821) (lf 1925307)) (node (node (lf 118208171548823) (lf 126458467762266) (lf 118208171548823) (lf 118208171548823)) (lf 1026937276964864194) (lf 139103322218709) (lf 3440943)) (node (lf 10551960982613777399822) (lf 8634058123378647646346) (lf 66528037642281) (lf 3457383))) (node (node (node (lf 22541666230281) (lf 86871887822876) (lf 22541666230281) (lf 22541666230281)) (lf 12684992653) (lf 120410953392339) (lf 2007157)) (node (node (lf 10035244958226898321416) (lf 12483076154) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 11584834534455803985946) (lf 136904298930391) (lf 778303)) (node (node (lf 10330573028832560988168) (lf 15704342629) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 113812943986823) (lf 6376087583) (lf 3350935)) (node (lf 1286289) (lf 14832738445) (lf 59930565173291) (lf 3482023))) (node (node (node (lf 13624270987) (lf 95668115193886) (lf 13624270987) (lf 13624270987)) (lf 62125695688721) (lf 14564368595) (lf 9298262528114529304756)) (node (node (lf 82814444134824463330082835) (lf 15436636262) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16980091061) (lf 51133398278219) (lf 3514795)) (node (node (lf 32437673615371) (lf 133056611369066) (lf 32437673615371) (lf 32437673615371)) (lf 7047159881) (lf 123709823844560) (lf 3408207)) (node (lf 125356406571176) (lf 114363102445710) (lf 13429720636300764741676) (lf 3187075))) (node (node (node (lf 1171471) (lf 11677319203) (lf 1171471) (lf 1171471)) (lf 11289668610479358230546) (lf 65426781003799) (lf 113643491687329514818043960)) (node (node (lf 117108525703317) (lf 131955220676686) (lf 117108525703317) (lf 117108525703317)) (lf 811075) (lf 1810525) (lf 3522845)) (node (lf 8043618172539944263826) (lf 43435877294091) (lf 65427989127239) (lf 3359067)) (node (lf 1908905) (lf 62128917192721) (lf 70926084186193) (lf 102264245534736)))) (node (node (node (node (lf 4764917767) (lf 113259898847256) (lf 4764917767) (lf 4764917767)) (lf 1417261) (lf 8855446076609906966672) (lf 63228563054643)) (node (node (lf 96217938911367) (lf 126455514972206) (lf 96217938911367) (lf 96217938911367)) (lf 1466519) (lf 53332287348761) (lf 16980549853)) (node (node (lf 14429642899) (lf 136354072559706) (lf 14429642899) (lf 14429642899)) (lf 43435608825863) (lf 139103053652125) (lf 3211569)) (node (lf 10671579279) (lf 5167996941) (lf 132506789404873) (lf 3309929))) (node (node (node (lf 900812294652502150) (lf 113260167282716) (lf 900812294652502150) (lf 900812294652502150)) (lf 1360121175547961386) (lf 120410953375891) (lf 13724904574675183108148)) (node (node (lf 114908697059465) (lf 131953878499386) (lf 114908697059465) (lf 114908697059465)) (lf 12685107371) (lf 136904298930389) (lf 8657969249)) (node (node (lf 972861642219094152) (lf 16241279077) (lf 972861642219094152) (lf 972861642219094152)) (lf 127008023044231) (lf 1843297) (lf 3227973)) (node (lf 1843345) (lf 44535523139655) (lf 1630362445917274154) (lf 3391859))) (node (node (node (lf 7453250302387237781643) (lf 113260301500446) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11879702697) (lf 14832836821) (lf 7986896999)) (node (node (lf 10403111059) (lf 16107724912) (lf 10403111059) (lf 10403111059)) (lf 139100905971869) (lf 12765570287955625001034) (lf 3391755)) (node (node (lf 87421711769747) (lf 136355548954736) (lf 87421711769747) (lf 87421711769747)) (lf 14564270279) (lf 1053968771944571074) (lf 3539279)) (node (lf 1433735) (lf 62127843434573) (lf 132507057873069) (lf 3383707))) (node (node (node (lf 17043571204103) (lf 15033172003) (lf 17043571204103) (lf 17043571204103)) (lf 12550824083) (lf 103367511432038939215052822) (lf 16712106216)) (node (node (lf 954862087250813074) (lf 119861129461846) (lf 954862087250813074) (lf 954862087250813074)) (lf 1859779) (lf 51133398294557) (lf 3473695)) (node (lf 10478020865789331144716) (lf 58829174300683) (lf 1612353544697692230) (lf 3318163)) (node (lf 58827831877675) (lf 132505178595533) (lf 13577380161132188794928) (lf 119856431841296)))) (node (node (node (node (lf 13355786375) (lf 10201374744) (lf 13355786375) (lf 13355786375)) (lf 7315267629) (lf 50033618231379) (lf 13651122102529593851954)) (node (node (lf 6420178585566483398790) (lf 136351119769646) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1405154423310975000) (lf 66526426865689) (lf 139104664395965)) (node (node (lf 14429642887) (lf 126458870415456) (lf 14429642887) (lf 14429642887)) (lf 56630151012359) (lf 9298167940976811278492) (lf 3211577)) (node (lf 1302685) (lf 14027432139) (lf 136905372803273) (lf 3457387))) (node (node (node (lf 5033287691) (lf 15369207836) (lf 5033287691) (lf 5033287691)) (lf 1360121175480811534) (lf 8929206032956583854226) (lf 136905641320629)) (node (node (lf 7674638247921714299016) (lf 13826023502) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 33539064504349) (lf 136904298930329) (lf 3195139)) (node (node (lf 32437673631771) (lf 2064485) (lf 32437673631771) (lf 32437673631771)) (lf 1646665) (lf 12986944728738600517712) (lf 3162439)) (node (lf 811043) (lf 12322848423038629232654) (lf 15906726059) (lf 3178869))) (node (node (node (lf 42333143965709) (lf 10604027934) (lf 42333143965709) (lf 42333143965709)) (lf 16174686381) (lf 16443416725) (lf 70926621122665)) (node (node (lf 14161240211) (lf 2064451) (lf 14161240211) (lf 14161240211)) (lf 4228341791) (lf 121510733439179) (lf 3490065)) (node (node (lf 120407060603019) (lf 16913465464) (lf 120407060603019) (lf 120407060603019)) (lf 15638077641) (lf 860261) (lf 3277139)) (node (lf 1384489) (lf 62128917192783) (lf 139104127393965) (lf 3506559))) (node (node (node (lf 43433863553039) (lf 16241279011) (lf 43433863553039) (lf 43433863553039)) (lf 1482805) (lf 119311441649815) (lf 2072819)) (node (node (lf 47830433718291) (lf 126458199326806) (lf 47830433718291) (lf 47830433718291)) (lf 1679555) (lf 123709890978005) (lf 3195173)) (node (lf 12684861595) (lf 99740291233316286277107722) (lf 127558852821190) (lf 3473761)) (node (lf 90067113590792198824411146) (lf 114912858284177) (lf 132507057660081) (lf 128652524994576))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22424b0c4350905 0x173a4b1c7f9049e 0x149c1dc45cf8ac2 0xbbc2b8496587be) (w 0x6fc2b9496785d2 0x25ae1ae830e92d3 0xf324b6c3d30799 0x15c24b7c3d106aa)) (q (w 0x1ec11d49718ca6 0x25d63eb878892e7 0x249a378c7d70de1 0x208a4bbc91f0b06) (w 0x12944134979894a 0x27a4bdc9571246 0x25e448f497d809a 0x1f2c3e449799292))) (q (q (w 0x26061ae84ca92ff 0x1c2a259c4b3061d 0x1f2c3be470b8fae 0x15143e4c7c91307) (w 0x160c3298668930b 0x26263788778930f 0x1f54358498b8322 0x1f5c3bc46d38da6)) (q (w 0x263e3eb87d4931b 0x15144c8c6b10ef2 0x26564ba87c69327 0x194c2c189870ae2) (w 0x1de43eb8720932f 0x25141f787fc8e43 0x266e366878e9333 0x16a24c7c98f0f8d)))) (q (q (q (w 0x841e7499d83de 0x26861cf896a933f 0x1f5c3d449a3879e 0xfe41ff830e934b) (w 0x26a636886fa934f 0x211236fc7830dbd 0x1ac24d5c91309ea 0x1b443f049ad8fbe)) (q (w 0x1bda37dc6fb0d62 0xf3a4d7c7110f5e 0x3ec14c49b18622 0x26d61f785449367) (w 0x26de329865511fd 0x26e6291852511ed 0x26dc4a4865b120d 0x23e4295890a936f))) (q (q (w 0x54c0c749b99372 0x268e4d183d09377 0x216a4dec1d51289 0x21724dfc5230a52) (w 0x26fe4df890b0a5e 0x21444e0c1fb0475 0xccc3fe49c3909e 0xccc48749c58fea)) (q (w 0x4740cd49c791ee 0xd642bd85a69393 0x27361c283c89397 0x273e30483a90c09) (w 0x122200ec01d006d 0x7724e8c35506ba 0x1e224e9c02b0662 0x26bc0c74789934a))))) (q (q (q (q (w 0x275e2e9860293ab 0x3a4ecc5950c09 0x24400749db9186 0x1e024eec8e11142) (w 0x1ebc3a949df8f06 0x278e3c1875493c3 0x26242a149e58e26 0x27a6294818b13cf)) (q (w 0x1dba4f5c52b10b5 0x27b63bc876f8fae 0x1bcc4f7c7d30e45 0x27ce462800e93e3) (w 0x3a4fac8e1001d 0x229400749f79192 0xbec363873c93f3 0xccc1e449fb8e0a))) (q (q (w 0x1f6e3ed86b093fb 0x27fe288850f061d 0x12ca500c1fb10c9 0x24c47244ab8956) (w 0x1b3438844b393e6 0x27dc04988e69407 0x149c29888f8940b 0x239c04e8890940f)) (q (w 0x5c4004816e9413 0x5c61fa830e82df 0x282e43685331211 0x283642b853311c5) (w 0x283429a853110b1 0x2474291890c941b 0x24a42918918941f 0x284e3e587669423)))) (q (q (q (w 0x285e23b8a158dea 0x257a3b1c7d70ec5 0x1eca50cc9090caa 0x1f7250dc5f90da2) (w 0x1ac43888a1d8f5e 0x28863688714943f 0x80c1224a23847a 0x142e285830e944b)) (q (w 0x1be2513c7630ef1 0x12d433c4a298d9e 0x28b60f781ce9457 0x28be47c8655124d) (w 0x2284518c253039d 0x2741224a339282 0x8f43678712946b 0x95c4504a378df2))) (q (q (w 0x23f40e74a339466 0x28ee39982fa9473 0x1c1251ec941039d 0x19e2363c1c10d8e) (w 0x95c51847058c76 0x15ac31f8a2c947f 0x27ca520c6790cf6 0x1de2521c9f70a46)) (q (w 0x291e11e8a458e16 0x27ca524c4370909 0x292e0b4816502c2 0x66a526c5d90c05) (w 0x29460b28a4f8122 0x294e17882f50915 0x249252ac09d0335 0xb9a52bc8f90cb2)))))) (q (q (q (q (q (w 0x58c0074a5984b6 0x2976292854294b7 0x1de452fc7d70e99 0x1dc2531c3bd14c3) (w 0x299e3b28a658fa6 0x16544ac4a6989b2 0xccc1e74a6b9296 0x29be3c6857494db)) (q (w 0x2562538c42509b1 0x215a539c8a104b6 0x278437b4a75877a 0x29ba53cc3bd14ef) (w 0x165447f46cb8d96 0x1ad44354a6f9206 0x1adc4934a7b90ba 0x109442d4a7d8d66))) (q (q (w 0x266c3b44a7f90d2 0x11dc541c5751503 0x2a1e53c8190950b 0x1bdc3aa819114e9) (w 0x1c4438986cd0d9e 0xf24027809e8d9f 0xbc419e4711879e 0x218429988fc8eab)) (q (w 0x2a2650b819094eb 0x2a2e42782df1109 0x2a2c17082dd10a1 0x2a363e587509517) (w 0x2a3e4458535109d 0x23da4f5c9eb10b1 0x27ae4f585330a5e 0x2a4642a85331185)))) (q (q (q (w 0x2541e781d90679 0x251c212890e9527 0x21ac2978916952b 0x2a662c18574952f) (w 0x17e254dc86310ce 0x219c2c18a9b0f12 0x22240074a9b90c6 0x2a7e529800e953b)) (q (w 0x2192550c8bf001d 0x2482551c8690aa6 0xa3407c4aa58aa6 0x21ac3298a9a81f3) (w 0x20f40a0890a9537 0x8f44d78190954f 0xb640c14aa985c2 0x10cc2424aab8a2e))) (q (q (w 0x18141af85a6955b 0x189413e4aaf8c0e 0x195c4824ab1851e 0x4fc4204ab38cb6) (w 0x1f7a55ac8b310c6 0x1be637c87df8f06 0x255a55bc6fb0321 0x2ae653e89230d6a)) (q (w 0x2aee2b3856b0ced 0x2af61ae83630c11 0xd7455fc39f0835 0x1eb2560c3cf07a2) (w 0x125444f46cd8d9a 0x165c1b347ad911a 0xc2420d436787fa 0x1f5c3cd4ac3860a))))) (q (q (q (q (w 0x1ee63e587b8958b 0x1ed23cdc9a50f35 0x1f1c33847b58fae 0x2b262b485e4958f) (w 0x2b2e473852d1215 0x1bf4566c7cf0d75 0x1eda567c1c10002 0x7ec11f47b78fa6)) (q (w 0x1af435d800095a3 0x1af61aa87548d77 0x8da569c029079d 0x58c4fb4ad59406) (w 0x1af635e83cc95af 0x2b6e1c48ad987a2 0x1c8c56ec7d30e19 0x2b8616d82e695bf))) (q (q (w 0x70c0e28ae384c6 0x22ec0fd889e95cb 0x23d4293892895cf 0x148c29388e495d3) (w 0xff41874acb9596 0x1b46368872a95d7 0x1562395c0fb0335 0x149447145598aca)) (q (w 0x93c2fc4aed91ce 0x26943a64aef87de 0x160c1f785f88e9b 0x141e283850a934b) (w 0x1932285ca0715d9 0x96c4334a0788b2 0x1e7e3d7879e95db 0x2bc611282290489)))) (q (q (q (w 0x16da579c1eb0489 0x1f4c3ce4af583f6 0x27dc2938aa095ef 0x2bee229843c95f3) (w 0xaba57ec5ff0bc5 0x1b2636482bd0e46 0x180a391c6d10555 0x2b743ce4aff8b2e)) (q (w 0x22ac29188ac8f3b 0x243a56ec16302c2 0x2442580c91f0a46 0x1d72581c9210a46) (w 0x296a3aec7330f9e 0x153a52dc91711ba 0x27454e4b058802 0x9a414c4b078132))) (q (q (w 0xcac253830e9613 0x1222585c48b090a 0x1222586c4ad0656 0x113c228854f0782) (w 0x2c3e5868b0b061e 0xf42588c7cb0f19 0x14041874b138666 0x9c015848a962b)) (q (w 0x2c6622b830e962f 0x2c6e1d389d1090a 0xf2258ec09d0799 0x7c42d34b1f8656) (w 0xc3a590c6030c0e 0x122a591c4a7095a 0x12f41874b25866a 0x2ca6275819a964f))))))) (q (q (q (q (q (q (w 0x19ea595c4ff1629 0x1e242ba4b2d8b02 0x2cbe35586a70bf2 0xf420b8c3fb02e1) (w 0x10041e44b31813a 0x2cd608e8a529667 0x230a38aca1b0e29 0x37414c4a1b966a)) (q (w 0x205640a800e966b 0xbec0008acd0e65 0x39c018802d0e67 0x2b36096812f01d6) (w 0x70259bc40b061d 0x161c2b949fb93f6 0x23dc0a588389673 0x155e2b285569677))) (q (q (w 0x147a59ec3570671 0xf4228ec51d0612 0x1e0c3d8451f80a6 0x2d061c383c8967f) (w 0x15025a1c2590489 0x6325a2c18d1312 0x15625a3c5330206 0x9cc14c457d8afa)) (q (w 0x1bca5a5ca3f1693 0x263c3364b4d8fa6 0x26442a0498f8d62 0x135c53287d8969f) (w 0xa740974b518d62 0xdd43994b53805e 0x27c41574b5586d6 0x17925abc13f168e)))) (q (q (q (w 0xa9c30f45e5875a 0x11fc23042a78b72 0x98c3024b598902 0xeec530853c96b7) (w 0xd6c01b4b5d87be 0x1654304401f803e 0x11dc5138544806f 0x54c16f818c96bf)) (q (w 0x1dc65a6877096c3 0x2d360a984db16c2 0x2d8e213841f0e65 0x2cda593c4b7164d) (w 0x50426d4b37880e 0x8b42f24b6586e6 0x10fa5b3c6090c06 0x15125b4c68d0d0e))) (q (q (w 0x2db60c78b6b9312 0x2dbe16f813f0319 0x160c25289850ce1 0x40c24b8a16930b) (w 0xccc2454b71968e 0xf3c011871096e7 0x14c02583cc96eb 0x13644f6854096ef)) (q (w 0x1ac437c818e96f3 0x1b14397874a8df3 0x1e021bec00106fa 0x29841dc4781967e) (w 0x260c2a04b3f8a8a 0x28540c847678ece 0x2dac0c6498388ea 0x285e50b818c96f7))))) (q (q (q (q (w 0x7725bec4a50a81 0x1f7c3b54b7f83d6 0x1f6435847df8d62 0x1cf639e82fa8fb3) (w 0x25c43588a1d0f1d 0x14f23c7c89b0b06 0x15c24c6c7d5131a 0x1daa50ec5f30f12)) (q (w 0x1b443f0476b8f06 0x2e0e35882b31703 0x12125c2c9890319 0x941e44b87823e) (w 0x1e244b84b89879a 0x2e2e1e9854e8f13 0x2e362f987810a79 0xf7c4b2874d0be5))) (q (q (w 0x2e4613182e6971f 0x2e4e5c3833b0905 0xcf61e48b890679 0x19e24c4c989031d) (w 0x12bc2a74b95895e 0x2e660d48a8a972f 0x2e6e14c802703b9 0x19e25cec9ed0a85)) (q (w 0x6a44274b9f88a6 0x2e8e2c189709743 0x1df45d2ca1308e9 0x1cde39b82fa974f) (w 0xce62bf802b0671 0x19d24cec99d0afd 0x1de42a14ba98b2a 0x2eb60a982b29757)))) (q (q (q (w 0x1ac43ea87d71755 0x1f5e33f88a08fab 0x19ec5d7c1ef0b49 0x2ece0a984da9763) (w 0x2ed623b8a270a79 0x120c24581110995 0x1cee39d82fa976f 0x2e4a3e4c7c90cd1)) (q (w 0x26343584bb9895e 0x2eee5308542931b 0x9943f64bbd8776 0x1d763ae82fa977f) (w 0x1dca531ca630a89 0x2e0435847738f06 0x1c8639082b29703 0x1e3e44b86530f1d))) (q (q (w 0x226a5c0cb810559 0x1e325e0c8971746 0xc6c1dc478d951a 0x2f0e1998482951b) (w 0x63a5e2c5950c05 0xc441de4bc780fa 0x1ebc24487531793 0x1ac455b87dd01f6)) (q (w 0x29e40c7475380fa 0x1f43f64a7980fa 0x156617b85589797 0x3e200ec1ed0039) (w 0xbc42be40f981a6 0x15f62b5864883db 0x193221dc2f50875 0x15ac32746498ad6)))))) (q (q (q (q (q (w 0x10fe17a843e8c9b 0x10f21c6c2f30719 0x159c4e5443d85ea 0xcee178833a8c9f) (w 0xe3a325c56b0c95 0x15a42f1438f85e6 0x268617989a08bc7 0x16a22d2c5670b49)) (q (w 0x15a42f345a98ace 0x17862b485e08bcf 0x2c1a2d3c5670b4d 0xbd457d49cb8126) (w 0x281e2b58a0695f7 0x2da2583c2f11679 0x6ec1004b3d85ea 0x261e35989868403))) (q (q (w 0x18da2c8c55f0b21 0xba419346378ac6 0xca61748328864f 0xdea1bfc2eb06fd) (w 0x157c2c9437b85d6 0x18e62b186388b27 0x17420dec1bd04dd 0xbb4216426f8ac2)) (q (w 0x7fe0dd81fe885b 0xc8a192c2e90649 0x6fc2aa432385d2 0x1a60348aaa8aab) (w 0x2bf21b3c32d06cd 0x14bc5b045d18ad2 0x26d635b89b49557 0x2c6a4cbc6b3132d)))) (q (q (q (w 0x1adc5ae4afd94a6 0x2d7635b8b8e9637 0x270a1bec2eb06f9 0x2c54949c39516) (w 0x2c2e5298b0a9527 0x2d525afc52516bd 0xb7c5ab42eb85d6 0x2cfe2938b3e96ab)) (q (w 0x2d8a5abc52916e1 0x14945da4b6185da 0x2da62948b7a96c7 0x2de25b8c6b71719) (w 0x14d453c4b798a46 0x2a6e54d886294f3 0x2612587ca53161d 0x1b0c00049858d6a))) (q (q (w 0x1b1636280008d87 0x235fc6bf0001 0x1b5400c40018d82 0x1b0636c80448033) (w 0x33a022c6d70089 0x1b8c06746d58dca 0x1b5e37e81c0819f 0x70236cc6ff0381)) (q (w 0x1c0c0e046e38e02 0x7a638381e88383 0xa22372c71b0511 0x1cb417142898e3a) (w 0x1bf639a82fa85c7 0xd4a17dc73905f5 0x1d141a946ff8e8e 0x11363b0844c86a7))))) (q (q (q (q (w 0x1ac2380c7e10d61 0x1f8c35c46b18fba 0x1ae63f286b88e07 0x112376c7d30dd9) (w 0x1f4c06740458fa6 0x1b963e986e4819f 0x1ba2226c7d30899 0x1f2c00c46e98f96)) (q (w 0xd4e3e583528033 0x1b0236ec7af0db9 0x1e0c36a46c18f5e 0x1bfe3c186fe8dab) (w 0x1baa370c7310dc1 0x1cc437746eb8e62 0x7a639881e88ddf 0x1afa383c7cf0e7d))) (q (q (w 0x1f4436c46bf8fa2 0x1bf63e886fc8db3 0x1cda000c7c50001 0x1e9c371471b8f8a) (w 0xbee3d382fa8dc7 0x1d6a38ec7770e91 0x1ddc361472d8eee 0x1cc63bb873a8d87)) (q (w 0x1552362c72f0d89 0x155a2aac55d05de 0x15942ad455785ee 0x193e0f7864e8ab7) (w 0x73a397c2f7001d 0xea42e847359196 0x1cde42a800e8ba3 0x3a39cc8cf001d)))) (q (q (q (w 0x235c007473b91b2 0x1d1641a800e8e7f 0x3a3a3c8dd001d 0x1fc4007474991a6) (w 0x1d862938b1a8eb7 0x2a4a3bbc52f1699 0x194c4c247838006 0x1ebe54085708f4f)) (q (w 0xf223e2c295039d 0xdcc54647cb8622 0x1f46532874e8f9f 0x8b40e185a70c11) (w 0x1f7659087d39592 0xa623f0c52f1741 0x1f9606d87e381c2 0x27ea3f8c3ad0c0d))) (q (q (w 0xa622c4c5890b16 0x1b0c38c458b88fa 0x20d61c0833c8e33 0x63a465c5d91641) (w 0x26161df88cf94ee 0x1fb4418807d0282 0x1372540c1b70362 0x63c4274a8d94ce)) (q (w 0x2c6e027838e9527 0x2b225a6c3cf0792 0x2dee3018609045a 0x64408481070d89) (w 0x103c5e583ba971b 0x10745b94b8f87a6 0x10ee06d843a976b 0x5ca467c8cf0775)))))))) (q (q (q (q (q (q (q (w 0xf8c4674bcb800a 0x1bc0c748cf80fa 0x2f3e09c84dc979b 0x20c45e8c141168d) (w 0x2f4e0da81b1101e 0x2f5613d81130531 0x2e925ebc59516cd 0x2a725d2c6f50932)) (q (w 0x12125ecc117023e 0x10e42454bdb8222 0x2f7e19b848a97bb 0x2f864d68a290319) (w 0x1e603c831f0779 0x136c5f1c42b05d5 0xee25f2c52d09b2 0x299c23a4be78622))) (q (q (w 0x1dcc3c84be989b2 0xdcc18d857109ae 0x2fb63b884d897d7 0x213c4078141168e) (w 0x22825f7c1a9036a 0x222444a830f0a1e 0x2fce0818be097e3 0x2a725faca150315)) (q (w 0x213a5fbc1190226 0x2f9c2414bf9831a 0x213a5fdc41d099e 0x2e925fec1a917a6) (w 0x19442128bd30206 0x6d440781a9109e 0x2f4e011800e974b 0x1e5a4d9c2691365)))) (q (q (q (w 0x40c4c147978e62 0x40c23a4bff8932 0x300e0278a9c9803 0x26c2602c42f1725) (w 0x225a4d8c47700de 0x29dc5e34c078aa6 0x2e3e20787ed171e 0x22823f0c7e1111d)) (q (w 0x302e44c8c098d02 0x2e64606c6851141 0x1d4a608cba5181f 0x6a43f6884f181e) (w 0x153c1e98651036e 0x2fc444f8c11111a 0x1d4e44587d7113a 0xc441998c071781))) (q (q (w 0x2f8458880fb0912 0x1a1444c8b990fb6 0x213c0a088a10d02 0x19440d881a91062) (w 0x30444468753160a 0x2fc43eb889d113e 0x213c09f8bc68ea7 0x6c40d487ed1062)) (q (w 0x1a0c4504bc1836e 0x1d4c603c88f17e3 0x213c09f8bf28ea7 0x22140d881a91062) (w 0x303c608888f0d22 0x129c25c888d101e 0x222444a830f0ea6 0x1f5c44e889f0ca2))))) (q (q (q (q (w 0x223225ccbf10fc2 0x190433c4753884a 0x19ea607c8a117e7 0x12dc6074c118b2a) (w 0x12e44448895061e 0x303e5d2888c8973 0x122a609cb3502e5 0x8741374c158622)) (q (w 0x73a60bc5b90b66 0x306e1678c19912a 0x2d423aec75d0859 0x541934b5186e6) (w 0xf7c1dd8965183b 0x26361ef898c983f 0x19a42c8c1e50b21 0x25fc2a9860f131e))) (q (q (w 0x1e8c60b86510fb6 0x108c37e871b0f2a 0x1f6457b837316a2 0x2efc303471b8ca2) (w 0x1e8e29e83d307c2 0x1d0a4c7c5530b65 0x10ac01e80150d8a 0x136c4b283bb183e)) (q (w 0xc3a5dfc3df09ae 0x26b228ac5150a2e 0x1b1c3d24c178ca2 0x305c4ef87a2983f) (w 0xa9e15384dc8f47 0xeec1dc87411839 0x308625085390dfa 0x30845fd8553054d)))) (q (q (q (w 0x13cc1b986510a72 0x1c6a29cc46309e2 0xf5629e83db07aa 0xf6e22c82d50d45) (w 0x129441881ad101d 0x1c6e2a1854509ea 0xc445fdc41d0905 0x2262611c4d71843)) (q (w 0x277c38d4c258d02 0x1c6e44f83df182e 0x122424180db087d 0x63c0098be4984f) (w 0x20c4427814117c2 0xf843f681ab0346 0x68e43788930a86 0x6ae19885970afd))) (q (q (w 0x126c25281a3101d 0x1dcc51486510942 0x68e44f8c1713be 0x126e45085d30f45) (w 0x68c24d83d51131 0x221c4498c1713be 0x68e38d889b113e 0x1a1444c85391109)) (q (w 0x1dcc3dc8af70d02 0x305c3ed87d913c6 0x227c32888871126 0x1eb424681a31142) (w 0xf840d787ec87ab 0x227c60b89df0a8a 0xf540d184f51062 0x68c3eb889c8347)))))) (q (q (q (q (q (w 0xd641aa86028347 0x181c1af860487ab 0xeec60e83b88937 0x11dc00983be8a73) (w 0x277c2a0471b863a 0x19c414386368f47 0x4442444be58cd2 0x203c081884e983b)) (q (w 0x1b12614c1ad033e 0xef41dc803f0026 0x30ae341888e807f 0x19b2616c3110afd) (w 0x1bf43ca86690b22 0x30be16681ce8b23 0x2f7a0d1c1a3180d 0x6b44184bdf823e))) (q (q (w 0x3ec0878bf89863 0x1e6636387989867 0x1294407848d17b5 0x15c41888c1c97b7) (w 0x30de07c8136986b 0x12225d3cba70a81 0xd8c4eb4337866e 0x123460e49d786ba)) (q (w 0x2dea60ec4a5101e 0x16046164c3986c6 0x30ee18d8472985b 0x309a61ec103156d) (w 0x2dea61fc3050662 0x2212620c3030b2e 0x26b45148bc10d22 0x224444f889d0ca2)))) (q (q (q (w 0x5044474bc18346 0x213c3f68bc71782 0x6c40d481b71062 0x26b451481a31122) (w 0x68e44e889f0ca2 0xeea5e0c1b10a41 0x2fb40c64c4394ee 0x228433f81a297db)) (q (w 0x1434284830e8347 0x14361ac867a8a13 0x20c23cbc7970b25 0x6744184c45833e) (w 0x311e0d387ec833b 0xc3a624c44f1341 0x12a41874c4b8b3e 0x166c2bf4c4d8962))) (q (q (w 0xcde08f8336989f 0xce62bf83570671 0x130626084bb061d 0x25ae22b83a712d5) (w 0x180a628c59f0cf5 0x193433c4c538baa 0xd3c0f1879698ab 0x12220f1c5f30bee)) (q (w 0xd3e088867b0af6 0x19ea62bc6430ced 0xd7c33d4c598b3a 0x1f6c3dc861898b7) (w 0x120c188896498bb 0x121a26ac41d09aa 0x19ec33c84530af6 0x191433c44878222))))) (q (q (q (q (w 0x3186148864c98bf 0x318e18283090971 0x31962d281c50c99 0x68a633c6430cf1) (w 0x5543624c698cf6 0xc4c26e873d007a 0x3062635c015084a 0x309a16bc2d705b2)) (q (w 0x223416b86a30c82 0x20c4342888518d6 0x224c27784f109ea 0x133444e886f110e) (w 0xd0c5df42d98622 0xb645a8898d084a 0x17cc1dd85c90b96 0x167444d83df12ca))) (q (q (w 0x21bc443856d0b2a 0x228444883730346 0x278c36987a90b02 0x302444c89ad0ee6) (w 0x1b1216cc89d180e 0x221415381fd0856 0x13cc27886850e7a 0x16e443788871126)) (q (w 0x213c0a981fe854f 0xa9c5fd8b5083ff 0xc6c18f8315111a 0x225c2a985710622) (w 0x2c443dc8af705b2 0x26b43ed87d90ee6 0x302444c8373113a 0x16044508891180e)))) (q (q (q (w 0x60c03285e285b3 0x11542198309153a 0x4e42418c27066e 0x2b142d9861309ba) (w 0x17cc18887a90ede 0xdcc26685c916ba 0x225c32c888d1132 0x226c1ef889d0cae)) (q (w 0x31b62bd8c2698d7 0x31ac3518c6f8c82 0x13bc27a883105ae 0x19644468581099a) (w 0x195c44b859d0b2a 0x1dbc5df4c6b913a 0x2dc43d4834314be 0xf7c1b98b5d0be6))) (q (q (w 0x136c26a84d696bb 0x1bf42208c2689ab 0x14f41a185390e82 0xc4426a8a650ef6) (w 0x2d742e58bbb12ca 0x165444d83df18d6 0x196432b888d112e 0x221c449858105b2)) (q (w 0xdcc44e84cd10de 0x22446038c091132 0x2f9a16cc1a31142 0x180c2bf844187a6) (w 0xb6616c8c6889ab 0x223226ac4d51135 0x14e6188831b184e 0x301a5aecc671831))))))) (q (q (q (q (q (q (w 0x309a5ddc2d917fa 0x2eec4468b970882 0x68c4d68a2913c6 0x302444c8373099a) (w 0x22844ff8c63180e 0x110616c8889112a 0xc440d48a81109d 0x110432c888d184e)) (q (w 0xdcc266889d0b36 0x318c6038c091132 0x68c33d81a305b2 0x1f6c58885768883) (w 0x195c2a985391777 0xb646318441112e 0x301c2668c091132 0x108c5f142d9913a))) (q (q (w 0x3ec08e8bf88883 0x2efe2bd848a8a73 0x7fa5f1c153109d 0x122c2dc8709023a) (w 0x107421586130d86 0x135c1888015007a 0x1dbc56283b909b6 0x14f42e6877914be)) (q (w 0x21bc443876116e2 0x561ef8659111a 0xf63d889df0a89 0x1a8c2e481ff8be6) (w 0x13bc27a883105ae 0xf7c3408899002a 0x19cc2ca859d1136 0x22842468c070b02)))) (q (q (q (w 0xb640d1889d1122 0x15fc1888b3e802b 0x293444d4613891a 0x156c30983d307be) (w 0x224445080151812 0x227432c888d189a 0x222444a81a305b2 0x184e4f684da802b)) (q (w 0xdcc61247618a82 0x22846038015149b 0x2cfe16b86a2802b 0x13bc27a85c91062) (w 0x1ea41ef898d0be6 0x16542ce86d31136 0x123460385810ce6 0x26360d188a105b2))) (q (q (w 0x30644b285df09a9 0x315c2bf81d50622 0x68c44a8889189a 0x278c4c688a105b2) (w 0xed419c44d5935a 0x22242ad898d05b2 0x30242ad84d51812 0x22846038a4d1112)) (q (w 0x30ea00ac891002a 0x224226ac657084a 0x195c36987790a82 0x22742468015112e) (w 0xc54153496585b2 0x154c1b98657063e 0x154c45089650aee 0x1ee457b8c091132))))) (q (q (q (q (w 0x1f6c3ec87731622 0x5444b8657135a 0x5644e8c071122 0x1cca4b2cb3718a5) (w 0x684418814909ee 0x3fc0818313109e 0x1c6c23a847309ba 0x26b44f1876b0ee6)) (q (w 0x302444c837316a2 0x22344078659084a 0x2c9c25784bf0722 0x301c16c848d002a) (w 0x224c44a8889113a 0x560d1886f110e 0x19e20a4c3d30c0d 0xd7462041a18c7e))) (q (q (w 0xb6631186788347 0xb9a00ac7d70029 0x9e45cd498d858a 0x1f2e1b487ca96a3) (w 0x54c0a5819d109d 0x11cc3e584d6833b 0x2a725b8c7630ede 0x76c5b9829901c2)) (q (w 0x225c19989cd17b2 0x7c42d24be78cae 0x30ee2ea830e97f3 0x2d3a629c3330afd) (w 0xcf2634c88d0cb2 0x2de219ec3c906ae 0x22140a582ad0c2a 0xb5c34286d11062)))) (q (q (q (w 0x14f43518785057a 0x2f9c1e9896b0752 0x222c32b88970b3a 0x22842468891002a) (w 0x222444a8c4d113a 0x12344488b4f0ce6 0x314c340855a98d7 0x222444e8657112e)) (q (w 0x222c6358b4f18e3 0x22842468891002a 0x123444e889118d2 0x1bc4e58a9298d3) (w 0x22846348c2a9527 0x1d0c17c832498d3 0x10c06286c506fa 0x11cc26b84d9002e))) (q (q (w 0x2e7c61342f988ea 0x225c1becbc30666 0x227432c8657111a 0x31ce2a9857098d7) (w 0x27f463ac311112e 0x31d42414c778792 0x2f8a63ac41d1786 0x107421984d91396)) (q (w 0xcd44cf848897c7 0xda463a84d6933f 0x1a0444c8b2d18ee 0x1dcc45080151116) (w 0x22743ed8b11135a 0x2cb41e987d4965b 0x5444584cd18d6 0x772596c89118d2)))))) (q (q (q (q (q (w 0x19ec63ac5a10b2a 0x2343f683ef1136 0x1bc2a18b8d109e 0x21bc44383cd1712) (w 0x15c25c6c0151116 0x19d435d85810642 0x186430f862f0196 0xa0431c40cb8aa6)) (q (w 0xc3a63bc6190c3e 0xfdc5d483fd0c82 0x31dc2d681e31136 0xf4c06588971142) (w 0x1cf417d87c1171a 0x302444c83711476 0x221c44988951112 0x197400a888b10de))) (q (q (w 0x1ea43bc848f0926 0x1ee45888a290da6 0x10c1b48b4f0fb6 0x26b43b984d709b2) (w 0x2cb4446889d084a 0x5444584cd18d6 0xb9a065cc691122 0x32c60341e3848e)) (q (w 0x123e61a888c8197 0xf3a596c3ef0a85 0xccc4fe899f1806 0x2ea63c085f6971b) (w 0x11d423980170649 0x2e3406d8488864b 0x2d3a5c6cbc30666 0x109417c4c038f5a)))) (q (q (q (w 0x30d61958c2685f3 0x1f8c5db4c69860a 0xe3c54e830917b2 0xf3c1b1804f0046) (w 0xccc0658b8d13fa 0x2224604855b18a6 0x6e25ecc0151116 0x12ac1ed8c79823a)) (q (w 0x22245e18b7312d6 0x22145f183db912a 0x2f8e00a888b0d0a 0xda426b841d07b5) (w 0x1dbc4508be307a2 0x223c448853d0ef2 0xc3c20285fb07a6 0x32c199899d07ee))) (q (q (w 0x156c6298bd906be 0x225400a888b1812 0xccc60e8bf11112 0x222c065889f1122) (w 0x19445a743db802a 0x22441ed87ad17b3 0xf6e44e80cb113e 0x123a3d6cbd9113d)) (q (w 0x203c20e86190cc2 0x1eb424684a517b6 0x1f6c3dc8b110aa6 0x227444f8651112e) (w 0x160c2b9448f88c6 0x2c442a9889b0cc3 0x1eb632888970fb6 0x227c328848f1805))))) (q (q (q (q (w 0x1d02247c89d1132 0xf6c2474bd98dfa 0x32e06588911812 0x2dc21edc2d31835) (w 0xda41e6448f884a 0x2f6e188857096e3 0x32a58cc3a11631 0x1dcc26d40cb8fae)) (q (w 0xd641e44be3935a 0x306e1c583cc9807 0x10e621c81170909 0x180a63dc2790531) (w 0x16544fe8c7d8746 0x26ec4274c7f87ee 0x320e1c183c89903 0x19e2575c3f715d5))) (q (q (w 0x167c5bd4c858c7a 0x2c7a643c30f07fa 0x2c6c1e74b1f87fa 0x1b4a58dc33313fa) (w 0xcac5a64c898ca6 0x1f4e1d187d29917 0x2c8263ecc7d16f5 0xd645bd47d38fa6)) (q (w 0xc0c3448687169a 0x1dbc17c4c8d87fa 0x19642a087790ec6 0x321e1fb8c8685f3) (w 0x1512647c7310f85 0x16546294c91892a 0x122c1e384ec9927 0x227c1998c1c992b)))) (q (q (q (w 0xd2c2c84c1d9926 0x1de43e385450cd2 0x1a8c1d48be68b23 0x3134339859d05ae) (w 0x227c44b8c6b18e2 0x225444486510cae 0x1bc6404be7913a 0x1fb41e78c6b811a)) (q (w 0x28a42a289b507a6 0x221436989ad0ef2 0x226c00a888b0d0a 0x3206227843e98e3) (w 0x13c54e802116e6 0xccc4fe8b8d079e 0x325e254843e971b 0x20c45f3833318e1))) (q (q (w 0x223406584ef09ea 0x228444780151116 0x3545db4c719122 0x2e341d283090306) (w 0x35619989fd1636 0x1a8c22984591785 0x3541fb85fb061e 0x324c0d581ef05ae)) (q (w 0x31c4340855b0afe 0x228427788951112 0x32c44784f51062 0x5444583331122) (w 0x35c5b940d5911a 0x1a041c740df81be 0x2a4c1e88053073e 0xf4c2a287851352))))))))) (q (q (q (q (q (q (q (q (w 0x35409c80df171a 0x223444888a10666 0x15ca06ac0151116 0x133c2d980df8bda) (w 0x225c2a987ad18ee 0x2c443ec87b715ee 0xfa439887c30fb6 0x13c444388931136)) (q (w 0x302c065889109e6 0x224436987790a8a 0x1eb62c085728bdb 0x154c5a685d90c06) (w 0x55c0714b8d9132 0x18bc134809f16b2 0x187c004843301da 0x29c1e68a930c32))) (q (q (w 0xfcc1b484d3099e 0x17643ac85b3061e 0xd2c30186fd0b92 0xcac19a85710b02) (w 0x15141e98b8d0622 0x28a457b87b71622 0x26b43ec87db0ef2 0x1a0444c85530da6)) (q (w 0x35444b85ed0bd2 0x221c44988951112 0x2f9c44e84f109e6 0x223c27a8831111a) (w 0x32c27788a11122 0x267206ac0151116 0x307461384530cf2 0x22541998bc3187e)))) (q (q (q (w 0x14e424240e3891a 0x18bc30c841d09a2 0x15c444f85810cea 0x154c24680cb0f1e) (w 0x1f643db89ad1452 0xd2e44b87db1622 0x15cc2c18bfb18ed 0xc441a187310f86)) (q (w 0x221c449889b0696 0x224406584f109e6 0x1edc2a9848d111a 0x225c3ed8b110fb2) (w 0x64403b82a68687 0x43c619884f09a6 0x1294407848901f6 0xc3c5f9889f0942))) (q (q (w 0x10141fb83fd0fda 0x223c44a8889171a 0x43e44c8553091a 0x43c1a5c3110aed) (w 0x2bdc3db8b110686 0x1f643ed8a290ee6 0x38c44b8553135a 0x35434088990ab6)) (q (w 0x222c444888d17ce 0x227445084ef002a 0x32c44784f51062 0xd8c4ce40d59122) (w 0x1f242a240e38afe 0x28ec3838324821f 0x1dac2a283e9064b 0x226c36989ad0ef2))))) (q (q (q (q (w 0xd0e00a88871126 0x7ac1168c571831 0x15141e986090c06 0xc442398a130efa) (w 0x2cfa1f9c5950afe 0x19a42cc85d90c5e 0xc441a2857f169a 0x1d8c4bf8473064a)) (q (w 0x221c44987790efa 0x60a192c88b0ada 0x1644149876f179e 0xb5c351862f0c92) (w 0xc242ec8369074a 0x15fc5a683c90b32 0x156c44788871126 0x227c2f4856d1112))) (q (q (w 0xda463583cc868b 0xb5a0cec19d09ba 0xb5e30186a30b32 0x55c03580ed0305) (w 0x26ec42789cb0126 0xb409540ed80de 0x394077880f020a 0xe40c181550d8a)) (q (w 0xe3c029804909ba 0xc3c07683cd06d2 0xb5c2ed85d90d3a 0x6743f683eb0e7a) (w 0x1bac53285910c5e 0x1db43b287631352 0xd14188832d08e6 0x1a1444283250a8a)))) (q (q (q (w 0x21bc4438893112a 0x17a427a883109de 0x15b41a183f3113e 0x156c06584f309e2) (w 0x223c21288891812 0x228406a889d0cb2 0x39600a888b1122 0x1de43b18c2908e9)) (q (w 0x20c407283d30a8a 0x196444880cb09ea 0x223c44e80d5084a 0xa9c1bc86c481cb) (w 0x5c18c80c70e7a 0x1edc23a84730c3e 0x1f643b5877315ee 0x39444b8553135a))) (q (q (w 0x221c4498c091132 0x13c427988a110de 0x109432c88910196 0x31e447889d01aa) (w 0x224406584f51861 0x3540638497101e 0x313a063c891111e 0x1a0c06340cb865a)) (q (w 0xc242f140c79142 0x3963c085f881ab 0x31a076c3ef136a 0x11d2063c8a10cfe) (w 0x1d4c26e40ef884a 0xf341e783690666 0x676212847282ab 0x196408184251305)))))) (q (q (q (q (q (w 0x135c5338478854f 0xcac4cf871085af 0xc443ef819c864b 0x10945f74343879e) (w 0xfce0818190868b 0xd0c03782a71741 0x5c44468659101e 0x222c444889518c6)) (q (w 0x12bc25f80c7002a 0x1e3a1a1c48d018e 0x55418888970aa6 0x31c6318171079e) (w 0x222444a80151116 0x12860d480c682ab 0x5040c7806f02a9 0x6c441884a1109e))) (q (q (w 0x1dcc38089a9018e 0xd0c44f8651135a 0x22744478c091132 0x19cc1ed86a282ab) (w 0xd0e303860303e2 0x12f459389ff0bb2 0x222444a8c6302e2 0x5444580c71142)) (q (w 0x133e0d48b748943 0x181c19983cf0172 0x222444a8c6302e2 0x12e42ec8b21181e) (w 0x222444a8c6302e2 0x5444580c71142 0x128644e84a1113e 0xc0c1ab89d71699)))) (q (q (q (w 0x5c40aa84a10973 0x5444580c718c6 0x223c4508889112a 0x22341a280c682ab) (w 0x27fc277888f18d2 0x153c2898831113a 0x2254631817102aa 0x31c00a888b1112)) (q (w 0x1a0c450867f1142 0x19cc35140159142 0x31e303860305ca 0x1a7433b85fd05cd) (w 0x1dbc26d41558d2a 0x14fc41887790296 0x13bc22b830f0a2e 0x222424680c706c6))) (q (q (w 0x180c3428885112a 0x1ad444f88a102aa 0xf8463386b71136 0x97c1328c190fda) (w 0x554303860303e2 0x227c340889906e6 0x228435b889b0d6a 0x3064321867c818f)) (q (w 0x180c30485db04c6 0x16841ed82e68943 0x190c35144d38c02 0x2d6c12f83db1832) (w 0x22244b584d30c0a 0x19ea279c155112a 0x222c06384f309a6 0x1adc44d86b5113e))))) (q (q (q (q (w 0x31e44788911142 0x20c43f68141119d 0x6a40d881b7109e 0x31c445888f149a) (w 0x134e44d80151142 0xc6c26a85530f5d 0x165434088971132 0x223444e86030b02)) (q (w 0x2c9c25787d70bb2 0x1a9444a8889091a 0x27fc2cf84a08a2f 0x225444485170a9e) (w 0x145e063888b111e 0xc9c02e8011015d 0x1cf414e87410d8e 0x13dc1ee866f0dfa))) (q (q (w 0x136c1dd827f0c5e 0x27845408c190d46 0x15b4532897f0dba 0x91c0f8825f05ca) (w 0x1bcc37a86f706e6 0x2f1c44c86071642 0x50434083910bb2 0x20c43f68b2300fa)) (q (w 0x6dc446880f109e 0x2e940da81a90362 0xd8c3eb89ff113a 0x224c44a88890b02) (w 0x227c352886f110e 0x2272057c48d002a 0x22345d285398cfe 0x2bc30185d91646)))) (q (q (q (w 0x2be44f88951112 0x1bcc5328b651849 0x20c43f68141178e 0x6c40db84ef109e) (w 0x145c057854f0352 0x54063888b111e 0x2e3a057c4d31142 0x213c4188141149a)) (q (w 0x134c05781a90362 0x31c445888f1142 0x1b4415740af802a 0xd0e0aa8342818f) (w 0xc3c1d08b8903b9 0x180c0f885950b3e 0xd0c22b81550c0e 0x1ad444f88951112))) (q (q (w 0x13cc35b889b1142 0x226c45086b5113e 0x97c5ae43438d6e 0x12840aa85a10c0e) (w 0xff45f9830e82ab 0x22841a1815507ee 0x1ad435b889f1136 0x2bc00a88951112)) (q (w 0xd0e22e867882ab 0xd160d883451061 0x1bd44278a131801 0x543528bfd0352) (w 0x2234407889d084a 0x223c25784bf0fae 0x128624681551122 0x1764590833316e9))))))) (q (q (q (q (q (q (w 0x22745d2888d1646 0x223c44a88890fae 0x10040db81a91142 0x227c05786b31136) (w 0x55444880150942 0x1acc44d84010972 0x2bc00a84a1113e 0x128645081551122)) (q (w 0x227463483451119 0x13bc05784a1111e 0x222444a88a113fe 0x153c38281551122) (w 0x22840aa88910942 0x136c3e58476868b 0x1bcc37a8a651426 0x223424c8bfd0206))) (q (q (w 0x203c4278141064a 0x227c0da81a9036e 0x27fc2898831068a 0x54352854f09de) (w 0x228444a84a1111e 0x55444880af1112 0x1acc5f9889e864b 0xc94200889b02e2)) (q (w 0x228444a84a1002a 0x55444880af1112 0x2be13e8298802b 0x15fa00acbf10029) (w 0xfd459341558b2a 0xd162818b04864b 0x1932250c68f1515 0x13ce33b84d388b2)))) (q (q (q (w 0x144e1f78ba91369 0x19da28bc2910ced 0xe9403545918c9a 0x163c14e867080d7) (w 0x13621d2c6ad0d52 0x16042fc45ed8296 0x9c06d800e8c93 0x1c1e5e484888cfb)) (q (w 0x2c9419a84e907a1 0x122422789a289d3 0x1b123a9cb25066a 0x9ba0a6c14d029e) (w 0x195c369414f8736 0x1db627a8b788ecb 0x184e0a986130a79 0xf423c0c2550489))) (q (q (w 0x1094534478f812a 0x115c58a47af833a 0x1f2e0818a888f93 0x1f7e25b8965164d) (w 0x19a244ac5bf0c0d 0x2741e7498392fe 0x10ee227843a933f 0x13524e5c39f071d)) (q (w 0x11ca4ebc425151a 0xeea526c4dd14ce 0xc142644a6794c2 0x323c5f244c5898a) (w 0x19c44ca85748993 0x29a632c848e932b 0x3ba540c24f0475 0x14bc0c740ef8cb2))))) (q (q (q (q (w 0xe542f94a898282 0x1e444f183d70772 0x21b21ebc9750f52 0x2a4e4df8a8d8d06) (w 0x1f4a58acb110ae5 0x12c2764b219872 0xe241e483d112d6 0x19ec6328678967f)) (q (w 0x120c33e848896b3 0x70c12a8aae96b7 0x2e36341892896bb 0x26fe5498529137e) (w 0x15ca549c6010489 0x2e863558b8f9336 0x25da38ac7150479 0xe7c2094ba58cf6))) (q (q (w 0x2b2c3418ae89753 0x2f264df809d15d3 0x45608a81630335 0x4540b38b1715f1) (w 0x2f244df850b1596 0x2f244e48acb09d6 0x26fa08ac9bf0a16 0x3204244450b823a)) (q (w 0x2f9619a8b25179f 0x2f92285c50b1371 0x2b740b289f70d16 0x26fc4dc850b0336) (w 0x142e45681151792 0x142a56ec0d9001d 0x1d52285c8ad0d22 0x2b0a1aac35503b2)))) (q (q (q (w 0x4741aa4be584b6 0x27dc1c48b31163a 0x9c0898115137e 0x75c4fb4be7937e) (w 0x66c5f7c16702c6 0x2f9e5e489bf17ce 0x272e59889cb079d 0xcd45f8cb35001d)) (q (w 0x26e408a88c91396 0x2f244df819b17ce 0xa64558867697f7 0x248c2d28b2f12ee) (w 0x2c0412d8bfd848e 0x91457983110666 0x1441e989d11662 0x2fec0048b7700a6))) (q (q (w 0x26e428582a3022a 0x2f244df819b17ce 0x7b42ff85c697f7 0xc441e9868717fa) (w 0x91457983331602 0x14c02889d11662 0xa8c08a800916ee 0x66c5f389b90a16)) (q (w 0x142e5fd8bc9137e 0x142c0cd88c917e1 0x1222285cbc9137e 0x2cc42ffc3cf1892) (w 0x142c5f8c335164a 0x4545e489bf123a 0x26e408e8be71372 0xcea285c9bf17ce)))))) (q (q (q (q (q (w 0x122c2428bc986ae 0x2be25fdc43717cf 0x2b2c4df816702c6 0x2cc41aa8b1c95f3) (w 0x44c08c89db0712 0x66c2858525023a 0xd564df8115013a 0x2ff617882f31661)) (q (w 0x58c600c1d7001d 0xd54604c16717fa 0x2fc21aac9bf022a 0x27ca5f8c09d0236) (w 0x2740cd8053166a 0x243429288f717e2 0x454285852306aa 0x2cd40cd4c0f937e))) (q (q (w 0x23dc5f889f3183b 0x148c1aa890d0a4a 0x26fc08a809d0a16 0x169433b84ca9853) (w 0x30c605e825b1586 0x245c4898583165d 0x30c425584b507ee 0x292c5fe82991562)) (q (w 0xf4c19589c70622 0x2cc41998af30012 0x243429288f717e2 0x91c285852306aa) (w 0x66c6148051048a 0x45404e8c0f163a 0x2f9421f44ab937e 0x91405e80090c56)))) (q (q (q (w 0x30a40288c0f163a 0x26fc08a809d0336 0xd5447b84ab090a 0xa6428585250a46) (w 0x148c1aa88f7023a 0x4564df850b0a4a 0x24821aacadf055d 0x113c24444ab83f6)) (q (w 0x2b5a285c335164a 0x12ac45649c782ce 0xaaa56bc6910d1a 0x1e742db4adf95be) (w 0x59c0b18a9e8f3b 0x7740e280ae97cb 0x14c1e8833317e3 0x6545f28a4302ca))) (q (q (w 0x303e30689bf022a 0x6545f2867f1421 0x148c6078915137e 0x28464df819517ca) (w 0x2fc4607c67f1251 0x290c0b28a110ada 0x26fc08a819517ca 0x290c0298b131602)) (q (w 0x2cd44df819517ca 0x1d4a508c9bf032a 0x6545088a53141e 0x65450884e9137e) (w 0x93c3f744e9937e 0x28461958b58941f 0xc8a521cabb1279 0x8da191c2e917b2))))) (q (q (q (q (w 0x148c3fb4bd99442 0x148c4474be58ff2 0x314c4964c299122 0x30a2618c5650ace) (w 0x13a44e44c29822a 0x17fc5b944e9937e 0x268a2ffc3331626 0x244a619c44f08f6)) (q (w 0x245261cc9230a46 0xf32624c9250a46 0x15745674c4f870a 0x97c4c64c6585de) (w 0x245c291892698d7 0xd8c1ac848898e3 0x32662758b16991f 0x15dc2dc8af70f15))) (q (q (w 0x327603f823c9937 0x26fc0cd8c9915f1 0x3182274c4e91596 0x474274469f8d3e) (w 0x945e444e9937e 0x2fc2565c48b090a 0x2b7c11f4af98046 0x2f26265848495bf)) (q (w 0x326621984570909 0x322e18189d11915 0x24c00787e316e5 0x2ba40cc8a530132) (w 0x31c264fc9bf09d2 0x179c2c183090b22 0x171c34086091872 0x15dc2ba85531606)))) (q (q (q (w 0x7bc1398b010d56 0x70c13b820f03d6 0x9ec624855903ba 0x122c1e383c50622) (w 0x45464f829901c2 0x294c04c8093001e 0x13a457489bf0332 0x93c3048c388b23)) (q (w 0x16443c98a21047a 0x7ac070848b078a 0x327c0ee829903de 0x4543578c2917ca) (w 0x24c007808d00de 0x6645298ae90132 0x2b822c8c9bf09d2 0x70c0e381eb0a12))) (q (q (w 0x774195829904e6 0x1a0c5b98c950916 0x3c2c884370d22 0x294c57480930132) (w 0x26fc27481970332 0x44c4ed4115822a 0x1a0c48444e98232 0x45429289b90a13)) (q (w 0x179e274819a8b23 0x4542c88b8d1371 0x2dec1ac83ce822b 0x91c11b459187fa) (w 0x70c0f58ae09373 0x774574c1c5137f 0x1d52580c2990232 0x1d641f843fd87fa)))))))) (q (q (q (q (q (q (q (w 0x6a408a46fd8dfa 0x2c0e55e8c3a8eb3 0x1d525f2c3590ea9 0x18b43494c2986ae) (w 0x30ee3ac89ea9873 0x2b3e02d805d159d 0x1faa624c5530c35 0x1fca638c07f010a)) (q (w 0x327e638885700f6 0x2832547ca8f0029 0xef2650c115095e 0xf8c2fc4ca38636) (w 0x1adc1ef81fe994b 0x329e0428ab683ff 0x229c42b813f106d 0x219c09f88449953))) (q (q (w 0xf7c1dd4cab916e 0x1b2e3658750995b 0x136a391c7230e01 0x1abc35484f5173a) (w 0x32c612c8802995f 0x73a659c939039d 0x12545bc4cb59162 0x9140258bd2996f)) (q (w 0x32e62128b7897a7 0xeea65dc861039d 0xea4564474d8e9a 0x32ba1d4c6050c12) (w 0x52c65ec37307c2 0xf841b98bbc997f 0x32da5dec6af0d52 0x2ef265bc6a9084a)))) (q (q (q (w 0x176c5ae4cc189ea 0xf841f788ee9987 0x331e27a884a998b 0x1fbc4198cbd1155) (w 0x59c664c8b5114e 0x3322665c13902ca 0x332609c816102c6 0x1d144fc8cbd1495)) (q (w 0x33243ad87491542 0x2aba525c1391996 0x1db2664c1cb0bae 0x1294404476d8d52) (w 0x129440d4ccb9092 0x2c745f34ccd922e 0x2262667c11d03b2 0x323c2d34cbd997a))) (q (q (w 0x334e59b860899a3 0x1abc35483e114c5 0x33560d488ac94c7 0x1a4a66bc14b0ed9) (w 0x104c3034cd989da 0x129466b4cdb8612 0x223c418880f1122 0x298a66bc2dd113e)) (q (w 0x10d466b4cdd894a 0x13d44194cd7883a 0xdcc3a64cdf915a 0x33861b983b88e9b) (w 0x25c04580910eb5 0x2c5c0158bce99c7 0x46c04b819a99cb 0x339e219830e8237))))) (q (q (q (q (w 0x222c4188cbd1121 0x66a65ec7ed111e 0x2f2256ecadd0146 0x2f261818309087e) (w 0x146a663ccc71231 0x1a2c640451b88ae 0x84a674c48b0912 0x1ab45f442138d1e)) (q (w 0x1d9c0774be98d5e 0x1ab43548ba68ecf 0xdac5b04ba78d5e 0xc6c531436b86ea) (w 0xc0c182852099d7 0x331e663892899db 0x33be2e386870ab1 0x19dc33c8363175d))) (q (q (w 0x11641828bb099e3 0x10625d8ccf10c9a 0x104a20bc4170606 0xf7c2a144198612) (w 0x33d62c185f499e7 0x310267bc2c905cd 0x310618282fd166e 0xdcc60b89e30775)) (q (w 0x17f462b4cf98a5a 0x33f62d0867a99f7 0x8f267fcb370a9d 0x319c65d46cf8d9e) (w 0xb3c3514d0199fa 0x2c9c4ff85d91a07 0xb9a682c86110aa 0x19cc68185fd0d3a)))) (q (q (q (w 0x2a2c1678a589a07 0x10945f588569a0f 0x6e425a8859067a 0x21a4551865704ca) (w 0x1a0433f860710ca 0xe8408a886310aa 0x115c42d830f0bb2 0x13bc283851512d6)) (q (w 0x19cc65d8d051a06 0x16042d0859f0b2a 0x141e680886110aa 0x19da681c2630c11) (w 0x18142ec830f0c82 0xd74430885504c6 0x141c6808cbb1a06 0x136a680c50718ae))) (q (q (w 0x10341874d0386e6 0x34162298170881b 0x21b2684cb3716b1 0x21540b88d0b8c82) (w 0x1e342b84d0d90c2 0x195c4328aa30f9e 0x1e3618d852d10d2 0x215468586811a11)) (q (w 0x3426339835f10c2 0x10fc61380050675 0x343e5dc84531a17 0x343c42c8d090f19) (w 0x160426683d310aa 0x215c431867306be 0x7ec2da478d9a1a 0x21740db87ea9a13)))))) (q (q (q (q (q (w 0x257a687c3e31a1b 0x2c12688c9290d6a 0x154c5dd4d1393fe 0xb5e21282d69777) (w 0x2f8e16e814b17c5 0x345645d84991021 0x2d6a68bc4250bd9 0xd7c2d44d198056)) (q (w 0x346e1188aae8b53 0x126440e4d1d8396 0x125c4934d1f892a 0x2062690cd1f1056) (w 0x9f2691c8f9094a 0xa3c3138d2581c2 0xd7c54985a48c4f 0xc1418484149527))) (q (q (w 0x58c0b3800e9a4f 0x348469189069a53 0x9140288c129a57 0x304e0cf8197032a) (w 0x304c0b7817f05cd 0x19e4321886c82ff 0x6c442e84a510d6 0x304e405816f1976)) (q (w 0x2e742f64d2d891a 0x212449384f507de 0xcea5cec6af0d52 0x10fc1828ac3163a) (w 0x348c24284890c56 0x19e4690897b173a 0x3740b98ab100a6 0x65414c81d903ae)))) (q (q (q (w 0x1234696819f0352 0x5fc129825b04ae 0x34b605382a305be 0x37455886791a55) (w 0x6a40ca8299090a 0x10746098d2f891a 0x94c12b848d1a5a 0x304e15182df02fe)) (q (w 0x189c25286791009 0x65469787f90532 0x9643f387eb0352 0xa8c246817f1826) (w 0x125c471417f85be 0x189c14c4c13902e 0x19e4697c4851a5b 0x125c48b88f71a63))) (q (q (w 0x6a40ca890b094a 0x12340bf885b1036 0x276a0bfc2df0546 0x59c0eb8d33953e) (w 0x6e269ac19502c6 0x57c028804b1686 0x34bc08f81170e6e 0x34d443588590cf2)) (q (w 0x57e24684a5092e 0x58c0b381d71029 0x2fbc42e4b439016 0x2a320afcb4302be) (w 0xa8c0bf815f0352 0x75c39b415f85be 0x2d0e16f8a8c82ff 0x2e4a5f7c1d70241))))) (q (q (q (q (w 0x1eea69bc48306b2 0x10dc00747bb971e 0x272408d84850122 0x336a69cc11d14a6) (w 0x19ec5d8864d0b3e 0x125c4124cdb8cf2 0x125c4164d3b9242 0x125c4924d3d9252)) (q (w 0x34f44844d3f9052 0x12340af8d390d06 0x2a7a69ccb430352 0x121414c809101c2) (w 0x46e08e89c90236 0x1a64312823119b5 0x76414782e7039e 0xa6404e824303a2))) (q (q (w 0x336e33c8abb0336 0x94c69ecaf105cd 0x73a6a1ca411a83 0x2aec5d88a5915e2) (w 0x208c18d82d69a8b 0x1ab424b8c131036 0x331c69f89290d5e 0x2cec6628cae85af)) (q (w 0x23dc47c88390fea 0xf3c02b836905ae 0xc0c62d800f00da 0xb9c5d7824105fa) (w 0x35140e4829114b2 0x19ec5f281d101f6 0x2aec0ec8d430232 0x336c0898199033e)))) (q (q (q (w 0x46c6958679034e 0x123469c81a902be 0x1a6451882e685af 0x74416b86431576) (w 0x57c08d8d2b0cf2 0xb9a08dc48d0352 0x32ea0afc25305a6 0x21b416982d783a2)) (q (w 0x95c1298cba9463 0x21b43218a3105ce 0x316e4358a318cf2 0x202c246885d094a) (w 0x141c1698a589a7f 0xb7c2468a308a0f 0x1a5c5c54a318236 0x91c18881d91536))) (q (q (w 0xa4432382e7184e 0x1aa415182d71a0e 0x2a6e33f815f05be 0x2e2e0af82df05ad) (w 0x143c6a1c5e30d45 0x17443514d458612 0x1e2465245d18a9e 0x218c42b85831546)) (q (w 0x17444ff83310656 0x21546a28c270622 0x1a04123886710c2 0x341c16782e70cfe) (w 0xa8c0af8a9b1716 0x21b416f886b0d52 0x202c435849910b2 0x12340db87eb1462))))))) (q (q (q (q (q (q (w 0xb7c08d8d391a7e 0x19e408e8d2e8237 0x129424b889f111a 0x2a2c40781a91122) (w 0xb74151848d0236 0x21623c4c1a50237 0x19ec43584950912 0x6d442e836506b6)) (q (w 0xb7c3c48133091a 0x75c01a41338236 0x2a2c0d9813303a2 0x4ce3c482a30236) (w 0x21ac24a848510b1 0x3e422a845f0cf2 0x3e62468299026e 0x21b21adc50710d9))) (q (q (w 0x11561488cbb02be 0x44442c849518b5 0x21740d6813301f2 0xb7c08d848d036a) (w 0x3e615187891516 0x46e16882cd1975 0x4ce131825f1975 0x103e200840f193d)) (q (w 0x141e328868710d1 0xea433b84591605 0x58469947898cf6 0x28c608e89c902ca) (w 0x2a6e5f28a93079d 0x25ba2c8c3030b21 0x2972581c303071e 0xda41e984db13da)))) (q (q (q (w 0x14ac04e8b31079e 0x2e2e2d083a894bb 0x66a286c50d0905 0x5940cd416182c2) (w 0x69c3478a4a98b7 0x27dc5fe819b02b6 0xa8c0b08c5b001e 0xc6c5af415b8352)) (q (w 0x123433d8d2a82c3 0x316e3568c9a9497 0x326e0078bfd1541 0x157c17483130f2d) (w 0x261c64487c68f2f 0x1cf404086c49913 0x34e618484c29a5f 0x19f22adc2f70ab5))) (q (q (w 0x11f421d467d85ea 0x1a7e22e869e8877 0x1792024c04900d5 0x159c5d7406b8ad2) (w 0x13a608e84e88bcb 0x2c625d7cd1f1a45 0x14bc5d94b1985e6 0x3be29580ee9767)) (q (w 0x2d92661c1cb1985 0x14b43e74b658a5a 0x2f1e29a8bc68f9f 0x13524ddc52f1375) (w 0x19640ce44d58a5a 0x12e61ae84b8833b 0x179a0ffc52703fd 0x6fc63245e79392))))) (q (q (q (q (w 0x33ce35b8cf298cb 0x1d72286c4b10a19 0xbd4619475d85da 0x33c655d8cf09867) (w 0x2e2a664c1c31991 0xc6c3cb4b8b8386 0x32263598c888f2f 0x20d238dc5310e35)) (q (w 0x14d446748358606 0x2ffe2998bfe919f 0x275a243c4a9090d 0x14ac52649d78a5a) (w 0x144e35b8512949b 0x2cfa153c52f054d 0x1c3a94b3f8016 0x16262af85888ea7))) (q (q (w 0x43a299c5330f95 0x14c45f5410f8d6a 0x2fae16e8bd88f97 0x26ea17cc52305f1) (w 0x14ac0ce49bb85be 0x347e2588c68833b 0x33a2656c5271959 0x149c6794ce98d22)) (q (w 0x2d760e58b5c8a4f 0x1eba5ffc65517fd 0x2744e547af8a56 0x2eee32b8bba9397) (w 0x123a54dcaf31535 0x1fc1de448f8a56 0x2bce292831b07c2 0xa040de80430e31)))) (q (q (q (w 0x136426b80c5020a 0x1094077861f0c32 0x10e35786ad0aa6 0x1db2062c65b1165) (w 0x1bc39541bd884a 0x1ab43548a6316be 0x1cae1b584da8e33 0x27ea531c291039d)) (q (w 0x5dc27d84fd0442 0x33ce0a180e702f2 0x1a741678a2d0c09 0x52c65c4a2d95e2) (w 0x348a69fc4f51a47 0x15ca691c0f90d52 0xc5e54d478aa6 0x8c40e74bcb8336))) (q (q (w 0x352630486070ace 0xb9c6a5c69d1141 0x35361e982dd0c0e 0x73c6a7c2cf05cd) (w 0x176c6a9c1d11aa3 0x23d41f088069aab 0x356611382149aaf 0x2c7412285c100aa)) (q (w 0x130c33c4d5b813a 0xc2402885a71392 0x89c56482150606 0x35764ba8574844f) (w 0x35546ad8d571251 0x182430385671a9a 0xf4c15181a70352 0x355616f886d1a9b)))))) (q (q (q (q (q (w 0x19e26adcbe50791 0x33b467f4d5f964e 0xa626b1cb411ac3 0xc0c5644d658242) (w 0x35a60e881ce9acf 0x181c6aa85db1a0e 0xa8c6a68a8b10c2 0x15d26a6c3d305be)) (q (w 0x44c5a44d558636 0x15dc3c385549ad7 0x1d8c4ba803f09aa 0x14f45b1877914be) (w 0x2d8e35786ad0d52 0x2cc26b6cd290335 0xea21fecb1d07fa 0x266c51685750b02))) (q (q (w 0x11dc5af8769123a 0x83435786ad0d52 0x3572598c2450406 0x15141d487790b02) (w 0x2cc447e88f9145a 0x83435786ad0d52 0x2412598c2450406 0x25d434485730aa6)) (q (w 0xea43bc88f70b02 0x1fd45168545197e 0x23f441c890111f2 0x1ab43548b310636) (w 0x8346a680f90d5e 0x104a47ec2450406 0x126c33c8b319a72 0xea41138aaf0c0e)))) (q (q (q (w 0x24b40e78a2d0522 0x69c0d4819f11fa 0xa8c07d810d05ce 0x80c10681d903a2) (w 0xa2c14c4227848a 0x73c516c2e711fb 0x159c20986089abb 0x69c6ae83070616)) (q (w 0x272410182270352 0x27da113c1d1048a 0x44c0d4873902c2 0x89c0cd85e701f6) (w 0x1ab435481d903ae 0x1caa113cd4d01f2 0x1cae357814b09ea 0x1d8c3b78475180e))) (q (q (w 0x1514189831d0ef2 0x1fb444888310e32 0x3ec0d381a9033e 0x21bc449888d0336) (w 0x1abc35686a9044e 0x27246a680f905ba 0xb9c16788f4844f 0x23a40e88d3d039e)) (q (w 0x89e16e82271116 0x2254183830b0825 0x8540d381951aba 0x2f9a603c2a300a2) (w 0x35be14c8a9f01c2 0x74469e81a9180d 0xb9a603c227048a 0x83e151820f044a))))) (q (q (q (w 0x22822edc5db1141 0xeac1198d7185a6 0x176c303849b0826 0x28b460c423385ba) (w 0x32f22edc60503de 0x176c45085d30d06 0x69c16e81390466 0x1441074233832a)) (q (w 0x174e06e827c841f 0x67c0d4820f0465 0xac2107c227180e 0xb746b842278b62) (w 0x176e1ed88a08467 0x18140f782dd05ce 0x28b616e82e71a96 0xa2c13e800503b9))) (q (w 0x3c02a83fc980f 0x9146ae8d6b023a 0x7645fe8d3d03a2 0x34f416d81cd03ae) (w 0x3fd833e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(10,95663820357678),(12,15532473774132925890567),(14,13423018121),(15,109412682498185),(27,1121528813870252208),(30,13614273640482575417424),(31,67963555842068352477073370509482319890),(33,2268352339660451890939053325606752926706107787283620184089),(34,126033247002113479417102347),(36,111611974123661),(52,9334975834338937225364),(53,1135037413930541228),(60,100949106390483070995275783),(87,1089973376485867666),(98,1035930176863264826),(99,15975159623998677270554),(101,1121523315976560841),(103,126033542186047456325828627),(106,1080994218402029740),(111,108203214796077394779979857),(113,74962256293719262833090758),(114,13023977838920633810992),(118,316946806048821131826755403793),(119,12618090910408166268950),(124,5973205051),(135,299617157098853710880727302224),(138,1835103),(141,851272699154243614),(153,1085466478122352670),(164,132506990280785),(166,123615100291544634567647238),(167,1639371844329545772),(170,1121528813870399686),(173,56523739143564525915127871),(175,16979976365),(176,2596440614250104083801726593392662),(183,981886983952629915),(184,8412728724089973891266),(191,788216806007455774),(206,12618090910408166268998),(208,136905506881717),(209,9298244509318174679241),(213,1085494518957662409),(222,284755528844466903999616098330),(224,14905419600110310195234),(241,1540145),(244,15975348772983265370120),(246,16242204871),(255,4169450606599229603919),(256,10994736874783114616842),(263,72845381483060731232903227),(265,842268799374024842),(275,777459291847744346016866254874),(281,851275998694989883),(311,1639371844329504812),(324,129359342613637189834522644),(339,284753715345052500267926495246),(363,810744151738138654),(364,136905506881747),(369,1819488887966646302),(373,2028466290842674116885172300431366),(380,1427404240209083502869363181046295735891935266),(381,14794739153262386675778),(401,247614002861602096447494873094),(402,75264044999737504878420162),(403,12027736550504451858438),(404,12027736550504854511622),(411,127008090284167),(412,70126220951343373106135234),(413,1035941177416278150),(414,69521241478653850850771138),(417,136904030486741),(418,9335137992516986142927),(421,1612398075925291106),(423,1121523315305537689),(425,127243279833567804797796360),(426,11179006164834193850394),(429,9187564044322402975774),(435,8892371093803075444872),(437,2028466291749516073564784185065478),(445,12175256455500821782538),(446,75264561535593716735729871),(447,12175328519691929477130),(454,981897982156300426),(455,1053962173263995018),(466,113643491664796120766554137),(468,9298244509318241452204),(490,132506990485703),(491,888879638002563292213115723846),(493,1139514621251878958),(505,86441664482179097909469198),(510,5111763969788041372210430163017870),(518,72846193301957052991029393),(519,8892344068353730928655),(523,1080987069898670224),(524,8265100726655300206736),(534,12470512451469814947858),(540,133605160050835),(541,119861331779735),(542,1089988771796639890),(543,1089990970819895442),(544,2332724719933924086383570313297926),(550,126034796753829742013726740),(554,9039755872665796329502),(579,1121523315238412441),(583,8377150211930747717907568852140119),(589,132506990485680),(592,129204294500415),(597,8634085085593119088683),(601,65892323891216899329704014),(604,9335137988668561154249),(608,9187505488733100589209),(610,1117015867454570648),(612,4192714342002587713963856475958865320091385922),(615,8301971695704533745808),(617,1135041812513890484),(618,103367400792108542938767439),(628,87421308977238),(633,9298280542513307263156),(643,1058432781971808286),(644,14698594390),(645,968391031765778567),(646,136903627784393),(649,34156139337734042256015377),(650,9335079443521531822237),(651,136904768463029),(653,8265136760400859725980),(654,1135030266232520860),(655,932353984919879819),(659,1585329197751697487),(665,292180448849430021604355809294),(668,139099898789934),(682,194621209395299),(683,15705358563),(684,16242229475),(685,16242262243),(702,1135043461982863572),(708,2454431560583041301546289728946210),(709,119311441748146),(712,9298244509316563935374),(713,13282196222757367775272),(722,1080992019110232232),(723,1117020816129196200),(724,1117024664621293736),(743,1639370194860736556),(744,5132053815193506356032459261747372),(745,1089973376486105243),(749,103915527143470),(752,1135039063399415980),(753,1080994218401956012),(754,131957033582792),(755,716157012677836886),(758,104575551798932480008347677),(767,8523422700980246069390),(777,21269615559050744215698446167692501023),(787,134704335896755),(795,1675403390463148084),(796,1675405039931916340),(804,13577853047339735449648),(805,1135043461982863540),(806,1135041812513849524),(807,16644907207),(816,13208413757209720971362),(830,14161207434),(847,134706416558269),(856,1909596618668884030),(860,1819525176011653216),(861,14351864145614343323654),(862,69521130766660912129622150),(863,14499438098204019736582),(864,128451098641342737766514699),(865,14942159955973048975366),(866,15089733908562725388294),(867,15089887040847405711394),(868,15385435771892159299610),(869,1508770753335320646),(870,3481969),(871,34230825744935869176067219620119101454),(872,3547451),(873,1860057022767808574),(874,129660319644891343849947155),(875,14315123789751604543522),(876,14499591230488700059682),(878,3481873),(879,3514641),(880,3547409),(881,14794739135668052885538),(882,126034796609696959604080660),(884,3449113),(885,3547417),(886,3416349),(887,3547421),(888,3383583),(892,38689980082641980958654478),(893,1292603469719126078),(894,2271877492634163252127011237855298),(895,129661131472797063147208712),(896,1945625415687847998),(897,1801510777502171232),(898,139104933011672),(899,827009236169668756929677746190),(901,3383599),(904,62871780463815627174445190),(906,316946806048744553038219698190),(908,26421530147491132530697548603102584849),(909,846851936530965895563809734663),(910,3318091),(912,13023680571654789218330),(913,316948316837003123958430973994),(917,31606088076585382235863095978405133510770486910982),(918,3318097),(919,124804368777350),(920,14942313105852063088706),(921,2028448957264014187361744988487686),(922,107214464712872),(923,711649014735487006),(924,1035908187906162790),(925,1089951383434608754),(926,15052993570294320398402),(927,1080944184179867760),(930,702641815480746012),(931,1116972981198831736),(932,1053922586415644778),(934,111527354886069713331937294),(937,8412683685340961161351),(938,1035945575462789254),(940,1302623),(941,657604719695413264),(942,282280555275775397087943393298),(944,316941969976585272188461465626),(945,3383639),(946,15237587128865224638526),(947,2596433184796368979650289248952342),(949,3514711),(950,29319808829438024038457370),(951,3383643),(952,2842911),(953,3514715),(955,3394610777814538117142),(960,1085463729074946190),(961,7896143326083057836171),(964,5111783787106310499644424087535788),(966,41377191158391808633017165760514711582),(967,932356186829086859),(971,297137346941367964621597106216),(972,13318999609771288756258),(973,3023211),(974,1364650067902414890),(975,3481963),(977,15827882929327721644120),(979,299615645461932319830211756057),(982,1612416767622963298),(983,292188609283274450977964998682),(986,3383667),(987,3416435),(988,3449203),(989,1670900339920658530),(994,73752887558564589237239956),(996,68917073748282960992862402),(997,19608283413177761481256910021697617999),(999,100949254004974105169363023),(1000,2842959),(1001,5111781311226121239412233716981960),(1002,38689980096170376120893502),(1003,16308879406),(1004,1873567821649920062),(1005,1891582220159402046),(1006,5111781311226121239412233716990152),(1007,616566986015765833424005963970),(1008,1013429774603509806),(1009,14161199251),(1010,1728659),(1016,1085489020191482032),(1034,684627416971264024),(1050,69521315265630145689002178),(1098,1085496716772638891),(1125,626472622171585122908373622984),(1127,34155069322977379661070353),(1150,12685058198),(1200,1094495120471548102),(1201,8264925050529462878257),(1202,596758131887771846590951170242),(1203,1612353544764842051),(1204,1612353544764842019),(1205,1026942225639678146),(1206,113813010628689),(1207,113813011112078),(1208,13208413749512468447302),(1209,91276186993368266130579473),(1210,3383655),(1211,9150621011627119288416),(1212,9150621011629736509529),(1213,9150666047626010296409),(1214,6420237140058287759494),(1215,3449209),(1216,9150593986187708997784),(1217,127244165425923024166387800),(1218,232756606401022289577106423822),(1219,13872496542763753201752),(1220,13023824688490857316366),(1221,13023824688490857283598),(1222,12550799533),(1223,13355960682703672369226),(1224,1589841045125578814),(1225,38689980096170375852458046),(1226,316949224417000725294166360120),(1227,36574286196931022469922886),(1228,8855473062466563088465),(1229,3481959),(1230,74962256293719262832951494),(1231,936862535235526815),(1232,1026940026280878283),(1233,68916778559838786648817806),(1234,911162559004888579686309167121),(1235,8412670175645416308881),(1236,3547423),(1237,8855419025868775497821),(1238,1927611017178366014),(1239,2482463),(1240,6937099130071479023229522543820815),(1241,417815),(1242,12987016787982040104977),(1243,136354878636151),(1244,1360184398406082602),(1245,1288079525166702606),(1246,131952737648742),(1247,1135009372759728284),(1248,91277847263391892245962766),(1249,747772005199160331514836926478),(1250,7637848342013284106256),(1251,8265127720761850642528),(1252,118208171557006),(1253,70730204160225930347012234),(1254,936862535705477259),(1255,132506722082992),(1256,118211527385238),(1257,968384434159337640),(1258,11179150281119902154766),(1259,284757342233196325944452268058),(1260,1121528814205984944),(1261,963850593868234838),(1262,9297875165764312416302),(1263,3514721),(1264,3481935),(1265,3514703),(1266,2744623),(1267,10589007612394208985168),(1268,316941969902744219708584804366),(1269,119861130018911),(1270,2892123),(1271,3416379),(1272,2580767),(1273,981864992377716826),(1274,138548264124550),(1275,1008886590141939808),(1276,837749804301860922),(1277,2028448957264014187371642338213922),(1278,1040449725382910154),(1279,9335079445721964413122),(1280,8633787827675942182942),(1281,3481903),(1282,67705712620638843091812430),(1283,1117027414004408500),(1284,8264857495984155508782),(1285,138552827691103),(1286,117661569892447),(1287,6862837375892594237487),(1288,41875732786451682312181585703694098631),(1289,3449175),(1290,2810143),(1291,2393557092557860841794184849604630),(1292,138555109851255),(1293,13087531094),(1294,2596440617272824533274312479211590),(1295,1364661063757054014),(1296,3547439),(1297,1950092726733496334),(1298,792729753295634571),(1299,2892119),(1300,3514655),(1301,136905573982361),(1302,1085464278896992315),(1303,1117015867252465760),(1304,7932942212246130442326),(1305,138550546145326),(1306,932341891634380959),(1307,1292567181137403918),(1308,963869287847886934),(1309,14315123807345938333762),(1310,138550546104488),(1311,125356406612143),(1312,136905506881708),(1313,1876088),(1314,2892079),(1315,1589804756543856654),(1316,986407080079573139),(1317,1044958273214808153),(1318,292181355580764792915323568154),(1319,788217356300238987),(1320,842269348257251467),(1321,14430003350),(1322,932341340804694166),(1323,1089994269488242784),(1324,16174776495),(1325,74959267578856266007511130),(1326,34397790741363294516146109582039244826),(1327,3383631),(1328,2892111),(1329,1103507265716322472),(1330,3416411),(1331,13023824698389683585038),(1332,8377150211930636942867534420050007),(1333,1135044010932306022),(1334,1040449725382910094),(1335,9187528005075795230806),(1336,104576326571191325424279578),(1337,138550344286254),(1338,125908443971679),(1339,2744607),(1340,24181431293142290460262417),(1341,1117015863494451230),(1342,136354475286641),(1343,8929206003261447495710),(1344,91278068624314179287916558),(1345,1544799550354284614),(1346,292185285143112391168226803734),(1347,232756908816944633971495583758),(1348,10551947471814895312910),(1349,102266259619903),(1350,14698135582),(1351,927837191353647150),(1352,117660831694943),(1353,70428415436174596618125454),(1354,8929260079443331440723),(1355,1117012564959494239),(1356,13208413757209720971334),(1357,576949579437753854169768378502),(1358,783706608773414958),(1359,968356393055764614),(1360,927821796849270862),(1361,8929278060856559296542),(1362,8634085096041432768608),(1363,8265123215508995563547),(1364,3468204084480113295374),(1365,1288079525166702614),(1366,972895731307430035),(1367,74962293209726508034556072),(1368,134702658117778),(1369,133055269232743),(1370,8486340030308973068315),(1371,38689980082641980958621710),(1372,136355549806721),(1373,2040037),(1374,132505715417264),(1375,8855446076609705607312),(1376,72543814295617704243101838),(1377,1080987070167130256),(1378,3383659),(1379,124524082331790107717861432),(1380,1135037413930401964),(1381,8486470663288824971407),(1382,3122240455364105195389349438561857214248787978),(1383,16616688715103144019930474951534026758),(1384,11142315339769518088206),(1385,936862532081139847),(1386,1914063929714532394),(1387,1008926719497068587),(1388,8486466158039661658246),(1389,69521315265629591570571398),(1390,4178656753193337445729113929236614),(1391,18740564079055466314153998),(1392,9297996781648163995804),(1393,76171218804133664291889308),(1394,1135039609732145308),(1395,9150422825756194070571),(1396,138550948733084),(1397,8892357580805304344770),(1398,797233351916126238),(1399,111225898279992692725637137),(1400,103915594293390),(1401,100949106403997718168330257),(1402,13355929156954310008879),(1403,3416427),(1404,73148498426724169733521551),(1405,1103514963975757970),(1406,8412710711340798976150),(1407,1085497268072218825),(1408,76170812975762943304261788),(1409,8634058125027780444298),(1410,1085491220020134095),(1411,977398780709625990),(1412,1228851),(1413,68917073721256414755258518),(1414,1013428127551529110),(1415,68917073721254765286482070),(1416,3449191),(1417,1040449725315760270),(1418,1896080321289183330),(1419,14430126215),(1420,1026942225639629000),(1421,70730683825120790760251596),(1422,936862535503962271),(1423,1085485721589465289),(1424,41875712501564385193265023557654118603),(1425,8412728726839155589314),(1426,968389382498336903),(1427,9187505493132019597506),(1428,986404327542407310),(1429,8412728729038447247554),(1430,106390195001530327535157265),(1431,34155991790803599562948656),(1432,554662729721712285920464666768),(1433,1085491219147604166),(1434,10403102867),(1435,8892357587952331268290),(1436,13208400243661388660777),(1437,8043744272225300602907),(1438,129206845071506),(1439,68916852369334729495330955),(1440,1058466322915647686),(1441,120407126958139),(1442,2596388618048186536242780907454486),(1443,10551929457416385806361),(1444,12147933331),(1445,1026918033564811411),(1446,8634058125577939419334),(1447,38689980096170376120959038),(1448,1094501165839007912),(1449,84629271881429188815798289),(1450,26296350451642499535708185),(1451,292183168932524154519998906393),(1452,623997044361407791259610415304),(1453,972895730301157514),(1454,9150670557827942441133),(1455,316948316947800696835816341526),(1456,2028466291749516060052333485178886),(1457,79328026359724462025801966705613249421111222660775954),(1458,104576031414278396255133725),(1459,76171219020335037466517712),(1460,316941969755170284161674199062),(1461,10589007612394208952400),(1462,2596388618048038926261394212077582),(1463,10551960980964509982742),(1464,114363101986891),(1465,1040449725517127830),(1466,7674777888649368551568),(1467,114363102093451),(1468,38689205310399632647012378),(1469,9298244509318241714380),(1470,106390195037559124554121241),(1471,126455716888710),(1472,316948316837003123958430973978),(1473,316948316837003123408071114778),(1474,13023824688490857316374),(1475,118761685926023),(1476,114363102478471),(1477,9298280541963685331113),(1478,15034179680),(1479,1914094719798665314),(1480,16174776489),(1481,69521204589670402503540930),(1482,136905574064343),(1483,1121520017039089872),(1484,123707541798975),(1485,126455783997608),(1486,41210611515357174235194101005401153553),(1487,136903694917843),(1488,1914087023150121055),(1489,13208413754460270772294),(1490,70126184048847469897654368),(1491,29319845722928921511976982),(1492,8265082710607321956496),(1493,15200693630821596889168),(1494,94904034426425421198606367),(1495,1008923974476701785),(1496,76171514204273412019093684),(1497,12765561280205473407007),(1498,1040449725315334227),(1499,74961665925842512922607814),(1500,616563661100750440629039333570),(1501,38689869460746878073749566),(1502,264948488252807814149484716046),(1503,1049465721200459926),(1504,9298172444576438714572),(1505,1040450275608510671),(1506,1121528814205984976),(1507,10551893428619366842385),(1508,5030636812392518036413970671386770),(1509,65893320073950822701056135),(1510,10552181676589785014298),(1511,73148055835491134084399250),(1512,86441553801714655652192281),(1513,7158129430352400441490),(1514,16308756627),(1515,623997044324487282064988283088),(1516,1950092726733496362),(1517,13208765037980051890274),(1518,1094492920239800467),(1519,127008023134343),(1520,38689980082641980958654486),(1521,2596440611529836535731724501770269),(1522,1049465171377447046),(1523,8486470663288824971398),(1524,227808473537925018619830550550),(1525,1950091077466054698),(1526,232760536037179378823577419798),(1527,7895994680354098307218),(1528,73148498426724169733521542),(1529,139104932790485),(1530,12654889789973900476430),(1531,783713756471443502),(1532,1080992019110232241),(1533,69521315270132641979064454),(1534,113812541137055),(1535,36573216146140614382264334),(1536,106664373141642),(1537,1049453076279804105),(1538,569518614729860658275137683650),(1539,73148498440241567631786152),(1540,986402129592967323),(1541,11677810734),(1542,12550783022),(1543,16309289056),(1544,136905372786904),(1545,7896134288640320413774),(1546,118211594076231),(1547,15790989454375851376702),(1548,810743601982406702),(1549,1058460275534053515),(1550,87421241942158),(1551,13466573562360965169186),(1552,118761684885575),(1553,856719797112265680849350508615),(1554,139099898724398),(1555,8929206035155875692742),(1556,1035947225669755014),(1557,139099898593326),(1558,127008760471623),(1559,1026924630433398941),(1560,125908511481958),(1561,8412692696942356586638),(1562,73148055839996933675016393),(1563,65289816484907333759189128),(1564,623995532908922310801533386930),(1565,14631485535),(1566,316948316837115715046747611150),(1567,8929264583050610270409),(1568,76171219020334487710736585),(1569,10588854480660022771726),(1570,95668182302748),(1571,95668182302736),(1572,111829992268435379989569586),(1573,75264524651118265860980930),(1574,9187505488733838868674),(1575,936862535705018507),(1576,136905372664009),(1577,1044962122311327951),(1578,9298280542512233480372),(1579,139104932921525),(1580,136904701575337),(1581,32342566145363964701696042),(1582,316948317648898574874971881534),(1583,136903694917813),(1584,1135041812513849533),(1585,1013427025824710702),(1586,29922832695026112912244742),(1587,139104932790453),(1588,8929206035155875651785),(1589,16174768301),(1590,73148609309874788908064980),(1591,5132066197919072461628988114796759),(1592,711647911263723535),(1593,108203214805083494590242886),(1594,1121528814004191366),(1595,921139219294387343398426804306),(1596,8265109704713872531600),(1597,16308986006),(1598,9298244509318241714379),(1599,9187564043225576104141),(1600,1089990971155439762),(1601,1058460275534569670),(1602,136905506881749),(1603,5111783787106199801156788234608834),(1604,36574286196931022201487422),(1605,8634058129426230091926),(1606,1135040712935071945),(1607,128107534688406),(1608,106390195037559124554080336),(1609,9187564043226314367183),(1610,544759813907237043329574289551),(1611,75264561477046371756957842),(1612,995413729444282515),(1613,6457076578412705923150),(1614,11142189238979213516817),(1615,927828394320977935),(1616,1121515618052587615),(1617,100949106390486919353589774),(1618,111225898279992691517685777),(1619,316948316837079686250802438166),(1620,7600896314770914394139),(1621,8855274911783164182555),(1622,12322934001327489499150),(1623,29319808793404828972982298),(1624,1089968428347703312),(1625,1089970077414260850),(1626,837768498281513018),(1627,299616249703458678613350015002),(1628,316947410253454002462005059610),(1629,810742502202261534),(1630,38884462676264130484916852317862871066),(1631,264948488215860274010175807505),(1632,264948488215860274008162443278),(1633,9335169526511208620205),(1634,1080977166776803345),(1635,1135030266030686301),(1636,9150670557278186635437),(1637,9150287705671201398812),(1638,9150566928848098377817),(1639,64987511373657061064958086),(1640,9150634525731381903510),(1641,72846340947976033335263408),(1642,102265252479034),(1643,41210997049528204563895398736402571323),(1644,623994928445985477490598428826),(1645,616561847379799453332373946512),(1646,299610808873088531539393912846),(1647,8264979100320718872634),(1648,100949253964441708053258310),(1649,788217355763310608),(1650,8929206034601757261959),(1651,68916704768357243050016915),(1652,968382784086392978),(1653,255044967790932804962105827342),(1654,1135028616763613340),(1655,1062978720112394410),(1656,136905574187238),(1657,212523987676085549755578895149867877585073753781592076),(1658,111225898316026438285582384),(1659,16980074672),(1660,2596448045517486203315688227454990),(1661,9335174030111305801905),(1662,136905372663977),(1663,72846193360509896266252482),(1664,9335174030106943537182),(1665,104576031423286146071388186),(1666,74055119180119577168830658),(1667,9335137971073958789183),(1668,13355929156955920621615),(1669,4908912642396202648349303235002568),(1670,86867861291024),(1671,5829680086832105775134),(1672,138555109933185),(1673,626470506071762926795595776194),(1674,9150422813659485626426),(1675,856689267271199337875698573341),(1676,972895730032263303),(1677,614091105752709596294837280936),(1678,74962293182682366792278184),(1679,9187568539678377894089),(1680,1117015863091470423),(1681,284755528881373902945917558813),(1682,1089987120784113843),(1683,1080981022584717456),(1684,986394981693612166),(1685,1117015867252736089),(1686,134704335896726),(1687,136126905203972540194209550650157849239558),(1688,1121515068900982934),(1689,675620217716523094),(1690,986384536333148246),(1691,70428415467721786926940354),(1692,8265118743802521649304),(1693,8634085116382599127127),(1694,96768768712846),(1695,316947410253449497213042909213),(1696,11745468558),(1697,626471413208890030131974209708),(1698,626471413208890032881357258924),(1699,13208400244761168773223),(1700,8892267496166426804392),(1702,1085464272655867963),(1703,16980025520),(1704,1139536061862871208),(1705,1139536061862895788),(1706,13208400238713586245711),(1707,1135020365459497041),(1708,1067481767030907018),(1709,70428415458710739180142726),(1710,1026917483607818390),(1711,9187577552375861838018),(1712,41875570492507998084282132150068199580),(1713,23021338347661456369435631926623548306756984127644),(1714,7896008191152980377734),(1715,1135037413930377388),(1716,125356406595756),(1717,12148007059),(1718,8080547690033735385222),(1719,8486470661086043521158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1314897,get4 s1314897 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1314897 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x352e2b385690c09 0x73c17382cf07f9 0x28b40e88d3d1a96 0x23f2107c2a3041e) (w 0xff610782e70332 0x104c6b78d3919b5 0x6940d481970332 0x181424d81d90b4e)) (q (w 0x25c04e8d490462 0x73c107808b0122 0x252a045cd4b07fa 0xb9a1fec8f50636) (w 0x1812045c1d10116 0x30640f78a2d8d3a 0xb9c16e82a305b6 0x66447e82e70466))) (q (q (w 0x83c045819f05ce 0x8c40ec8b5c8117 0x7640e88aae841f 0x73c683886c8467) (w 0xb9c10781d110c2 0xb7c04582a31516 0x2d766b385a6841f 0x16543c68b4310b5)) (q (w 0xb7c2a6867b0cf2 0x171a3c6c20f0116 0x15cc25d8aa31342 0x156422a85810cf2) (w 0x2ec0dc860510c6 0xb44118822503b2 0x1ab416b81c31a7a 0xb9c1518a8b10c2)))) (q (q (q (w 0x21742a2877912ea 0x3e416f808b0f1a 0x83c3578d4d0d52 0x1cdc08b885885af) (w 0x215c551820d0636 0x10142ba8573048a 0x16540dc88630176 0x19dc01381350b02)) (q (w 0xa441668d5d0cf2 0x25d416b81c50392 0x1e3442e85450ef2 0x3e435786ad0d52) (w 0x2a2c16f88611a9a 0x83c17382a30116 0xb7c1ad860885af 0x83c151808b1516))) (q (q (w 0xa8c1ad8a8a88ab 0xd6e10782df0116 0x19dc25dc63b10d9 0x83c22a82d706b6) (w 0x33c2045c2df0116 0xa8c54581d90976 0x2772107c08b05be 0x2f544508af1012e)) (q (w 0xb74151817505b6 0xb5e148863b041e 0x2bc404b80910e89 0x2f540cf88a105b6) (w 0xa8c31d829105ae 0x33c2107c20f05ba 0x83c3eb82d783b2 0x83e173808b05ba))))) (q (q (q (q (w 0x174a1adc31b0e31 0x11560cd8299051e 0x298a25dc05515b1 0xb9c16b81d115e2) (w 0x19da2e9c65d1486 0x22841ed869903de 0xb9c04582dd0ba6 0x1a640ea8cf08ba7)) (q (w 0xb7445083db0f1b 0xa4434c84d28faf 0x65c0cc82d719b6 0x268617381a70352) (w 0xa445d882d31975 0x268416b81d903a2 0xb9c52185d30fae 0x197404582df041e))) (q (q (w 0x174e27a8d22841f 0x224444e888d111e 0x2a7a3ebc2dd1062 0x3740eb8bd300a2) (w 0x13524d0ca530532 0x2776356831b1506 0x2a12531c05117a5 0x15c2541c6af0d5a)) (q (w 0x2c444c384730c1e 0xef43a8897f1426 0x249447c83e30636 0x25dc3fc8a09124e) (w 0x3e416e86af0d5a 0xd6c4814a8580de 0xf8407c8195023a 0x1ab4354816086b7)))) (q (q (q (w 0x343a5a1c3df02c3 0x35ac0e74cdb87be 0x252c2c1895e9a0f 0x23bc65189029a1f) (w 0x1aa44ca4d238d5e 0x67448549958d5a 0x29544d0816311f2 0x2f54089876b124a)) (q (w 0x1542ba800f0f22 0x267c58e82450622 0xf8c4738a0917fa 0x1ab44bb891f0ff2) (w 0x75c10780f905ba 0xf4c0d381a903b2 0x34e627a87f69413 0x277c52a854102c6))) (q (q (w 0x15d400787910226 0x2c74122831100aa 0x160c04e8bfd133e 0xfbc40287f30fd2) (w 0x1aa4504899907be 0x22c07c86af0d5a 0x67c0ec81d7041e 0x2552504c3d3034e)) (q (w 0x240c48985d317aa 0x44c52a89a102c6 0x2c7412280550e7e 0x248c4008cc5013a) (w 0x22c1e98a09108a 0x69c0cf81a903ae 0x29741b486bc9413 0x240c48984f5195e)))))) (q (q (q (q (q (w 0x295409c89a102c6 0x1af608986a9013a 0x333c481831b16c5 0x13d4657841d06d2) (w 0x3e465f814b0eda 0x251446a887d03ae 0x1bc6914b6383b2 0x244c0b1819b1ade)) (q (w 0x1af420b88ef16c6 0x75c00480c10226 0x67c42281d9128a 0x1de452f81a71002) (w 0x22c0d489230a8a 0x282435786a901f2 0x34a41ad819a8d7b 0x109c6678902997f))) (q (q (w 0x32bc5b1841d06d2 0x32fc489814b0eda 0x75c07c841711de 0x200449181d9128a) (w 0x25bc4e48754884f 0x2d8e02a805107a2 0x2c0488427048a 0x22c42286bd0e7e)) (q (w 0x67c0d481d903ae 0x2c0a35eca09034e 0x2b640b187550b8a 0x3c089819b1342) (w 0x2745fe824516c6 0x272a581c1d703b2 0x58c56c8b030b8a 0x3c089819b1342)))) (q (q (q (w 0x2745fe824516c6 0x35ba2e2c1d903ae 0x1cf24e5c1130012 0x249401f84730842) (w 0x2f544f1876b0dfe 0x2a0c3c883d7024a 0x23e418d89950aea 0x246c48f881d11ce)) (q (w 0x249c4bb8877118e 0x3e435786ad0d52 0x1ab454c403f8182 0x58c38c88ea9607) (w 0x11cc58187fd152a 0x1de44ba87630d5a 0x2d8e35786a90a8a 0x243c65fc6831295))) (q (q (w 0x2392691c9470ba6 0x154c2e988ed0d1a 0x160c18d857311e2 0x25d43568b631a46) (w 0x1aa407c85450ef2 0x296c38c4b638d5e 0x20144ad831b09aa 0x245b1894911e6)) (q (w 0x15143bc8763034e 0x17140eb89cb007e 0x7640d481a50d7a 0x1abc35480f9041e) (w 0x1a2448b44d59412 0x11cc2ba85850e56 0x23cc402831b00f2 0x1ab4440893b1292))))) (q (q (q (q (w 0x13522c2c0f90d5e 0xdbc2e744d597aa 0x1d43d285530776 0x2f5463286c7120a) (w 0x17e42f9829b043e 0x160c3d380790ae6 0x238c48387f5074a 0x21d447d881911fe)) (q (w 0x25d4366897f09aa 0x1de43bf877d14be 0x3044e5803f0a8a 0x3e435786ad0d52) (w 0x6a40ec81d7041e 0x1af450481a7034a 0xe74679403f8b8a 0xe431886c30e7a))) (q (q (w 0x1d62b189db120a 0x24421f8d291391 0x2f9c2448d6f089e 0x7640eb811d14a6) (w 0xc5403c807486df 0x94414f836f11c6 0x1b1c36c87170e3e 0x87c0f082870382)) (q (w 0x17e42f986710622 0x25fc581896712d2 0x1bbc52f89750d9a 0x1de43bf877d0ac6) (w 0x1aa42a2810f0f0a 0x3e416e86af0d5a 0x10fa03ac58303ae 0x272419d8d29060a)))) (q (q (q (w 0x24408e8be706de 0x75c4fb88f90016 0x26844e4425183b2 0x23fc14fc091023a) (w 0x13560ec81d70e72 0x173e20e8b9d122d 0x4745f389c91a6a 0x1d1c48388050122)) (q (w 0x83c12884d500ea 0x67c0d481d903ae 0x171435e8a09034e 0x35b448b4075807e) (w 0x2440b085d301f6 0x23cc493895b0016 0x75c07c89490e8e 0x3fc23a425183b2))) (q (q (w 0x70430780390d86 0xa1c40b88f11542 0xc842b1821f03c2 0x19c44b389690636) (w 0x261c2b985f90be6 0x1ab435485831606 0x1de44ba87630d5e 0x1df44bf877f0d9a)) (q (w 0x1abc35485451a46 0x7860ec81d701f2 0x242c07d89c70335 0x2a1418d89dd1506) (w 0x25dc48f88e7124a 0x1d4231825103c2 0x75c10781d901f2 0x171435e8a09034a))))))) (q (q (q (q (q (q (w 0x1d601f81a9034e 0x11cc33484471475 0x1dac3e386bb0dfe 0xf5c07f8105024a) (w 0x2a0c4ca879112ea 0x27dc18d80391606 0x246c48f881d11ce 0x1aa44bb8877118e)) (q (w 0x23d2128c6af0d5a 0xf5e581831b0cfe 0x33cc07f80ab0255 0x87c0e086c301ce) (w 0x17e42f98671050e 0x1bbc37586ad021e 0xe943bf86cd0f0a 0x3e42a2877d12fe))) (q (q (w 0x252a055c6af0d52 0x1de44ba83d70cfe 0x1abc35482510a8a 0xfc35e8a0901f2) (w 0x69410781a900ea 0x43e0eb85c503b2 0x1d8c3b789750b09 0x249c2a2877914be)) (q (w 0x3e435786a9021e 0x69c0d481d9041e 0x1d42e286bd1412 0x2f9c21a85ce821f) (w 0x9464838805023a 0xeea1d2c15f039d 0x33cc2aa80a90b5a 0x87c3638c650f0e)))) (q (q (q (w 0x2c0c2b985f9062a 0x297c4ba86cd00f2 0x1dfc14e829b0dde 0x7fc3d387850ef2) (w 0x206447187f50a8a 0x23e443a88c111f6 0x1ab43548039053e 0x28240d280f90d5e)) (q (w 0x1d412885830c1a 0x6a40cf81a70b8a 0x135410781d703b2 0x1d635e803f021e) (w 0x1d44ed84e91add 0x7640eb803f021e 0x9d41d2403f8b8a 0xa644e5836f1096))) (q (q (w 0xc4418d8839023a 0x15143bc89751606 0x21244208837107a 0x1af42e2803f107e) (w 0x1aa40d4819f1412 0x74410780f90d5e 0x32ea01fc1d903ae 0x21b40af82e7059e)) (q (w 0xfe16f803f03a2 0x1d6551868110d9 0xc2422884150a9d 0x23c1e740a9860a) (w 0x7fe318873c821f 0x2aa10fcacf0169 0x2d7c01c83210632 0x1ab435480fb17ee))))) (q (q (q (q (w 0x221c449886f01f2 0x694407819f1062 0x2a2c0d387ed07de 0x160c1518b991122) (w 0xfc44d820f113e 0xac2128c2dd0116 0xc642d780ab028e 0x9a458185730642)) (q (w 0x21bc35682510532 0x67c41888871126 0x1e1436882e7057a 0x160c2f9877912ea) (w 0x1aa41f7820f113e 0x1fb44da877f0d9a 0x69440780f9034e 0x22c44d86af1516))) (q (q (w 0xb741518b991122 0x335c44e40ab807e 0x15cc18885530916 0x2ac446811d1606) (w 0x1de44ba819f0d5a 0x3e40d387ed136a 0x22443578a8b034a 0x227c2c182a31732)) (q (w 0x22c01f889b041e 0x75444c889705ba 0xfc17383db0d02 0xb7401f88a105ba) (w 0x223c2118538807f 0x1cf4075844d0d06 0x20c44078c0b0b96 0xa0c363819f034a)))) (q (q (q (w 0xa8c54580f90442 0x2284443889310de 0x3ac4fd408b85ba 0x20c4407817b0536) (w 0x224c437819f034a 0x52c61540ab910e 0xa8c545819f1062 0x172c2e680ab05ba)) (q (w 0x1e1437782a31516 0x198c04582dd1142 0x1b342fb858f0b1a 0x1dec01f82470efe) (w 0x3e435486af0a7a 0x2ae16e88a1184a 0xafc14082271131 0xb7444e86370d0e))) (q (q (w 0xb0410e82b0841f 0x83c31986110d8e 0xe5439e87310f86 0x1abc2f684db088e) (w 0xb74443889310de 0x1b444188c2b0296 0x22843bc876f0f0a 0x1df44bf86ad0cda)) (q (w 0x14f43bf86cd0bee 0xfc12380f90d5e 0x2ac0cf82dd0d52 0xa8c545858f0b1a) (w 0xafc07482888157 0x1e642c9420f84d6 0x16c0098732844f 0x2cc07580e7073a)))))) (q (q (q (q (q (w 0x79c098812f016a 0x4aa05ac20f044e 0x1afc01680b30026 0x18740bd80cd028e) (w 0x89c3ca826b050a 0x2d40f2808b0b26 0x21bc12380f90d5a 0x18bc2b688871126)) (q (w 0x85c0cf8831113a 0xfc60c825d0fda 0x18ec0ea81a5101e 0x22842c08c570cee) (w 0xb741518a8b113e 0x47403784548027 0xcfc1a884c30166 0x9740d287ed0026))) (q (q (w 0x315c31d81d51832 0x19ec33b88a108b2 0x1b342fb80ab113e 0x1b8437586ef0f6a) (w 0x1de43bf877b13be 0x1abc354853d0f0a 0x2a2c01f824701f2 0x14dc2c082dd0546)) (q (w 0x22e1f78c468027 0x1a0c44784f51889 0x2a2c04580131142 0x15fa009c2dd0546) (w 0x6a444840ab8ab6 0xb741518a8b0026 0x2d61518b988027 0x1f5c0a58c531979)))) (q (q (q (w 0x1a0c33f855b111e 0xfc13285810d02 0x20c4009889b016a 0xb741518a8b033e) (w 0xb7401f801314e6 0x13d46158a728027 0x1aa404585f8819b 0xa8c545803f048e)) (q (w 0x22c01e801305ba 0x3e435786a91136 0x4e16e82a31516 0x32f201ec5e90199) (w 0x52c5bc811d176a 0x1a0c33f888f0fae 0x99407c86a90d02 0x20c44488013007a))) (q (q (w 0xb7401f82a31516 0x22e2ca8676807b 0x4c2f4803d14e5 0x6a416e803f1122) (w 0x2a2a009c2a31516 0x4e00982a3033e 0x47401ecb2503b9 0x32f420e867f0fae)) (q (w 0x223c27a814b16f2 0x3e435486810d06 0x20c405a88910026 0xfc1328263033e) (w 0x228416e82a31516 0xc645b040b585ba 0x46405740cd8642 0x18ec0f581dd000a))))) (q (q (q (q (w 0x160c44f8c570cee 0x1dfc36685f90b02 0x69c3f683ef136a 0x1abc35488911142) (w 0x2a2c01f824701f2 0x226c00988970546 0x2a2c0d482dd016a 0x13d43b040138546)) (q (w 0x3a05ac14b015f 0x1fda098c1130232 0x67c1c487e9016a 0x1abc3548d071802) (w 0x1fec12b825301f2 0x9643f587f317fa 0xda416f8013007e 0x9643f587f3163a))) (q (q (w 0xfc16f83ef07be 0x1fe205ac3d30026 0x341c60041478352 0x6a448e88e717fa) (w 0x51c1f1825304ae 0x96405a8013007e 0x2a0a0bdc013007e 0x2a6c48f8357174a)) (q (w 0x76407d88f90f06 0xc4402a8a551392 0x239c4cf8b1d16ee 0x9640d487f907c6) (w 0x3e40bd80030122 0x2d41e98013007e 0x1fe41f188e682f7 0x1ab42128a4c83cf)))) (q (q (q (w 0xf341c4817e841f 0x26c04a873682ff 0xb7c0bd8a8c844f 0xa0604d8ad284a3) (w 0x9cc06886970529 0x48417281b119da 0x1d541ab81b50a9e 0x4c12b82531976)) (q (w 0xf3a141c2df007e 0x76414082830486 0x316a141c03f0026 0x83c4328aa3054a) (w 0x21a41c5831106d2 0x9d439b83cf079a 0xa645a5824303ae 0x216c0ec88630506))) (q (q (w 0xf4c07c846304a2 0x95c1298cbb10c2 0x9643f583e310ae 0x5ec42e8013007e) (w 0x2c3a107c2df016a 0x1cdc1e68251870a 0x21845a5824303ae 0x117414b8c388507)) (q (w 0x155c187854f0a1e 0x1204195833308fe 0x5fc005838b070a 0x89c39b83cf079a) (w 0x216414181170502 0x1fac1f18857041e 0x5ec430885d04b2 0xb7c15183d3016a)))))))) (q (q (q (q (q (q (q (w 0xa6205ac013007e 0x218a0bdc677051e 0x315c436417f83b2 0x83e431858310d6) (w 0x83c113c1d90025 0x4c12b82531976 0x83e2c082df007e 0xa0616f867f10d9)) (q (w 0x1ab414080750ae5 0x83c2fc87a912ea 0xb7c01f86a9048e 0xb7c009817f016a) (w 0x152c34085d080eb 0xb5a0bfc2cf0a9a 0x260c3d5420f8c7e 0x251c2c1895a8503))) (q (q (w 0x1aa414085f88507 0xfc12380f90d5a 0x24f40e74281816a 0xa260898b34850b) (w 0xa7e001838b15b1 0x3004098828914a9 0x16b42bb42a597fa 0x27844cd85f70772)) (q (w 0x3ec23b87690d9a 0x1aa404881670336 0x91c07c86af0d5a 0x1d405a8013007e) (w 0xebc03642b18636 0x2482190c05709da 0x2d407c82b102c2 0x2440b3819b01f6)))) (q (q (q (w 0xc82158c0750026 0xac457d88f50712 0x9640ec894b05ae 0x290c0e7820f0012) (w 0x1a0c2f4825704a6 0x6a40cf85090d1a 0x4c04881671392 0xfc120803f00ea)) (q (w 0x2b6c47942b18026 0x249c0ec894902c2 0x3ec0d482b1120e 0x2440b389c90336) (w 0x2d400980f90006 0x1c3a3416180ea 0xac649e8d071802 0x3004003868313e9))) (q (q (w 0x5841588abb1a0e 0x4c129807504ae 0x13a45294161807e 0x5ea190c00713b6) (w 0x27da1a8c1d90b4a 0x3ec5f484f50352 0x52c190842506a2 0x83c0cf873b0e8a)) (q (w 0x1c17e873513e6 0xac455d8d071802 0x94c03a85e901f2 0x58401f801304ae) (w 0x11640d484c28563 0x474086867b0cee 0x242c07788f886a3 0x6a42a2836f924a))))) (q (q (q (q (w 0x1ea43d8876313be 0x1aa41a885810bf2 0x2d412380f90d5e 0x1d408e80fb02c2) (w 0x94c55d81cf041e 0x4c2f4803f04ae 0x1ab41fe847686a3 0x32bc47b439d8d5e)) (q (w 0xda41ce88391676 0x76412080571582 0x160433d8c5706ae 0x1dfc3b186cd0bf2) (w 0x1abc35485450ef2 0x58405a824701f2 0x17a408e80fb0122 0x9641a8830300da))) (q (q (w 0xac455d81cf033e 0xfc009825304ae 0x1b603a81950352 0x17e4663858118ad) (w 0x52c21286cd17d2 0x242c41e88f90ed2 0x6a4036892506de 0x2d412380f90d52)) (q (w 0x83c08e80fb02c2 0x2aec0e7819f0bd2 0xfc009825704a6 0x7943cb406d80ea) (w 0x297456685f911e6 0xc441ca86eb0d9a 0x13d465787850efe 0x26d45af85130296)))) (q (q (q (w 0x2e744938849083e 0x20ac48381a9033e 0x236c49d8805122e 0x43408e806d1102) (w 0x1abc35686a901f6 0x1d405a824701f2 0x584009803f04b2 0x2602036c2b10072)) (q (w 0xda466784851586 0x10940a58caf120e 0x6945ce8849083a 0xc05a85e9033e) (w 0x58448b8259100a 0x256c03a81a9124e 0x94c49e81cf04ea 0xfc00982570562))) (q (q (w 0x73a0b0c06d0532 0x58455d82d7051e 0x94c12b806d0532 0x1b62f48013007e) (w 0x24a42b986811549 0x247c2fc87a912ea 0x1ab4354892512ee 0x197405a803f048e)) (q (w 0x2bf4667416180da 0x1a4c47f841d0d46 0x243c67785d30eda 0x160c14185c91082) (w 0x1dfc36685f90bee 0x59c02981610a8a 0x9d4145819b0272 0x76414c8241051e)))))) (q (q (q (q (q (w 0x1abc35481cd033e 0xfc12380f90546 0xc036865d016a 0x1d400980910352) (w 0x9f433f8a3282c3 0x2416e82a30532 0x30720b0c03f02c2 0x1d439a8c010486)) (q (w 0xfc009825704a6 0x27dc0d281e083cb 0x2ff419081a90e8a 0xa6460081d704ea) (w 0x5840f28d6b033e 0x4c0368075016a 0x26d40d4892482c3 0x1544307862d1006))) (q (q (w 0xfc12c80750ae6 0x277c4ba82970026 0x1d8c23a841d0f62 0x58407d86ad0f52) (w 0xa0431780f90d5e 0x6a448f41e180da 0x1d40f087fd136a 0x4c01f81d904b2)) (q (w 0x3e435787b113be 0x26d40d4897683c3 0x7842c187fd03cb 0x3e435787b113be) (w 0x96403a806d0cba 0x786009803f03b2 0x343c341867f1529 0x792107c5830cba)))) (q (q (q (w 0x83c23a87630ef2 0x7842fc85830ffa 0x3e435786ad0d52 0x1b432e80b5048e) (w 0x76412c807501f6 0x7860b08013007e 0x277c4da81a911f1 0x23fc2c185f90f62)) (q (w 0x1aa40ec81e10fea 0x2d412380f90d5e 0x1d40b0811d00da 0x1b601f801304b2) (w 0x16e203ac68306dd 0xec45bd40b586e6 0x1aa405741618c06 0xa9400940af8d5e))) (q (q (w 0x69416b8bc883c3 0x6a414782750836 0x25bc56c811d0532 0xc004805316ee) (w 0x9641138c0903c2 0x96c49a809d147e 0x78601f801300da 0xe24489814b015d)) (q (w 0x2b64491884506d2 0x46409881a9033e 0x2ff40f089c90336 0x89c03680f9013a) (w 0x2be01f801304b6 0x66c1ad81a91245 0x89c4a282591002 0x4c12d80af11de))))) (q (q (q (q (w 0x4c121806d007e 0x13d43d741e1807e 0x21144aa89230636 0x2f540d489031226) (w 0x1cfc4e5816302ae 0x89c4a280f90d5a 0x78409c80af11de 0xfc009806d04b6)) (q (w 0x140038c0081f3 0x109a07cc01301f2 0x20040d4892307c2 0x2c05788ef04b2) (w 0x3e40ac88450122 0xfc009825b03c2 0x4c0368aed00da 0x35a2009c2df007e))) (q (q (w 0x1b6162803f8586 0x2be12d8d4b05ce 0x310a07cc2cf1179 0x22f20abc18b06e6) (w 0x4c162815982be 0x12a433c41e194b2 0x74407c8cb483cb 0xfc0f08a590026)) (q (w 0x96c6a58a5903c2 0x101420081b8807f 0xb1416181ce81f3 0x744107ca5903c3) (w 0xf242718b04844f 0x19dc22c8c608503 0x33dc2d082e70cf6 0x9c413c81cf04c6)))) (q (q (q (w 0x2a2c141cc6b1576 0x1a2c32642b1807e 0x19ec33b82dd88b2 0xb9c1618cf705bf) (w 0x4cc1708c188643 0xc841318c6b06a3 0xac414c802718ea 0xaea1adc03f1516)) (q (w 0x84e00480d70426 0x11fc2bf868f0ab5 0x18fc09a82130242 0x98c0ee835b0586) (w 0x31d433d86770642 0x31ac1588299004e 0x1cda158c03f1516 0x60c0dc432185c2))) (q (q (w 0xa4c2be8c6308ba 0x318c07881b88527 0x22441888cdc86b7 0x3d421f81b1176e) (w 0x1f4149829506b6 0x203c3f6889f1116 0x2c4c43686a905c2 0x25f402a8051008e)) (q (w 0x84c090855b0356 0x9c0ee8a8b0392 0xa52149c1c50532 0xb8463180f50afa) (w 0xaec0ae81b910da 0x72410986a90526 0x2a72149c2991516 0x1a4414943218642))))))) (q (q (q (q (q (q (w 0xac425086850d16 0x9c19082e704ca 0x9c416182990426 0xa4e01f8a8b0392) (w 0x2234190c141196d 0x227c44788311122 0x2e9a1adc2e1113a 0x217442c8425092a)) (q (w 0xd6c434886b10b6 0x1a2c3428691198e 0xa4c0da8111035a 0x9c4158829901f6) (w 0xa62149c03f1516 0x98c1a842b18222 0xd46149803f04be 0x32ea1adc03f0941))) (q (q (w 0x2a2c4c68c1905c2 0xa4e1a88293007e 0x70c1cec1ef0751 0x2a2c1ad829319ee) (w 0x228201fc351007e 0x2d42149c86d05c2 0x15940e7435183d6 0xebe13881ce86b7)) (q (w 0x19321dcc2531319 0xf8c47843d788a6 0x90417343db9006 0x107e12b82e6882b) (w 0x300a213c45d16b1 0xf22226c5a506be 0x153419ec33d05e2 0x128601583ce88ab)))) (q (q (q (w 0x4f609e813b0d89 0xb2e16582710575 0x135612e8261075d 0x9dc15d80d70531) (w 0x74c1d782988a13 0x1a144364539804e 0x159623f81208aab 0x15f635786a916f9)) (q (w 0x19e22c2c49901dd 0x19ea2c7c64108ae 0x21421aec35f06ba 0x4822c9c0130d0a) (w 0x19322d6c4af097e 0x21b22d7c27904e2 0x177430345938b26 0xb2e0ae82ca8b8b))) (q (q (w 0x1f2a2e5c24f0fd5 0x2d741d445cf884a 0x174e08b82988ba3 0x19c43198125043d) (w 0x1eac370897f0cd2 0xf32092c5f90f66 0xeba026c04d00aa 0x198210fc29903aa)) (q (w 0x100430445f79546 0x1846279867a8c1f 0x13cc62c46378b42 0x278c1df44f38b3a) (w 0xd5411d43bf982e 0x44c08c88148b3b 0x19b641081ce8cc7 0x11c635684710321))))) (q (q (q (q (w 0x329235ec931039d 0x29e436689ad0ade 0x26ec0a986f71452 0x73a2b7c07d07c6) (w 0x299c29f46eb91d2 0xf8429fc07f06e6 0xf2408a89f71542 0x27cc300848d0a92)) (q (w 0x13bc33b867911a6 0x33ec35186810d06 0xbcc39a88890eb6 0x1c178800b001a) (w 0x5400988848ddf 0x1c5e0028c748dff 0x26ec38cc13f1075 0x1d1e51b872b831e))) (q (q (w 0x22a432b85530b9d 0x22e445988ab114e 0x340464f8747116a 0x9c58b819b007e) (w 0x9941238b890046 0x5cc63a811504be 0x1a0433f8717087e 0x18042c084ef0d06)) (q (w 0x167c28a8b190b2a 0x163c32e8a430cee 0x2e44132825f0dde 0x19e42a481150dfe) (w 0x296434282e70d46 0x4d463c84c28b9f 0x173c001800917e2 0x167c2ca85490a2a)))) (q (q (q (w 0x163c52186770cf2 0x1974342867f0d46 0xb9c132825f0dde 0x27022c7ca591722) (w 0x173e00981fb0f3a 0xb9c2c785fd0ced 0x15ac32181ce8b1f 0xb9c12f8b910b1e)) (q (w 0x1bbe51089c08b1f 0x197438bca43039d 0x163c16782d30ec3 0x1dee09f88428edb) (w 0x27bc15582ad03f6 0x19da3bec72b0de6 0x1db42c785a10d32 0x1db631d86768b1f))) (q (q (w 0x1fbc45384f50a7d 0x22d441988ad1156 0xdcc485453f822a 0x54c38c478391ce) (w 0x1e1e1b987768e33 0x2d3a3c8c07f11e1 0x204435a8795894a 0x264a3cbc115115a)) (q (w 0x1c68c47998d6a 0x854122479d8006 0x20ba3d2c0030046 0x215a3d3c14b02a6) (w 0x20ca3d7c52d0a5e 0x40c45447b18282 0x26ea3e5c81110a2 0x1f5e009823b135e)))))) (q (q (q (q (q (w 0x8ea407c91d039d 0x24b40e74815948a 0x21be51682e69063 0x16723f0c7e10dfd) (w 0x16760fd87a7081e 0x221e11d89e50775 0x3f4136842b019d 0x1ec3a3488d81ce)) (q (w 0x6a40d888650a5e 0xda42db47478ffe 0x327c30183cd0b92 0x1e7c4e0806f081e) (w 0x1e9c15987271406 0x91c340874703f6 0x21bc12d87e104ca 0x2a222dbc6850d06))) (q (q (w 0x2144419807b146e 0x6c42db87ef0e8f 0x91c5cd82690352 0x98c12d87e104ca) (w 0x16de342868310de 0x1fbc0d481b10e8d 0xacc4dd8a008e8f 0x1c3438989ef1452)) (q (w 0x6744804893847a 0x284c15981fb129e 0x225e386870f13de 0x7ec3ff807b10c9) (w 0x123444b82371133 0xccc19685691a26 0x224c2078c9f0c06 0xbc418881b10f4e)))) (q (q (q (w 0x1a042ad87470afe 0x1a0c12d87e10cfe 0x1a14437824704ca 0x1af42ce86029127) (w 0xaf416a82cf0d3a 0x1f8412f82470d02 0x1a0c437826304b6 0x1ebc367459d8d0a)) (q (w 0x1b3e1e98401081e 0x11fc263845b0f89 0x1a6c34a854f06ae 0x6d436786030ad2) (w 0x9a414c80fb0b3a 0xc443a381a91126 0x156c2c785b70afe 0x994123867f0d02))) (q (q (w 0x98c12d87e104be 0x1676342868310de 0x2e6a2dbc1a9007d 0x9a45cd4695980e) (w 0x4fc47282b318a6 0x1cac41d89eb0a6a 0x1c4c4f78a290362 0x216c03d89c10e1a)) (q (w 0x22ac3fb81fb0352 0x1f842db859d1222 0x1a042ad86830d0a 0x99413182470cfe) (w 0x1f5a2cec86f04b6 0x161447c45b780f6 0x9a414c80fb023a 0x1c3c4f78a130566))))) (q (q (q (q (w 0x8dc367c0130e1a 0x69441e881d0296 0x7ec2db885d033e 0x249c3fc88910026) (w 0x249448588ad1242 0x1a0c342858f0b3a 0x994123867f0d02 0x1c9a2cec86f04b6)) (q (w 0x1d1e0fd801315aa 0x1a9435a8477120d 0x1c4c50989df0a82 0x292c11b83110e1e) (w 0x3ec086811d0afe 0xacc13482991736 0x4c29b81150e8e 0x2f64380474783f6))) (q (q (w 0x211c35a86510f8b 0x4543a384f51092 0x1d1e0fd80130a6e 0x20e407d85851011) (w 0x1bc4e4819b034a 0x1c045098a211382 0x211c35a86510fb6 0x1d1c09c814b1092)) (q (w 0x1d1e0098537022a 0x13d40d287951049 0x254442186510d6a 0x163c0098747129e) (w 0x91c33f86810ab6 0x14dc08a86ff04c6 0x21bc12d86850b3a 0xf8429f4747833e)))) (q (q (q (w 0x14fe3f78537114e 0x314c188819d1151 0x1d4c5f847958afe 0x10c454811d15f2) (w 0x1ed429f87951166 0x1de46b587630ede 0x20443cb84a50afa 0x337c65a8651034a)) (q (w 0x22e443888a31176 0x163c3a388b1116a 0x19fc340855b0d06 0x1bfc12f826504c6) (w 0x1a142ce8537022a 0x1d1e0cf886f04b6 0x194400986b50f89 0x2454455891703f6))) (q (q (w 0x1a0c2c787471222 0x1bfc123867f0d02 0x1a142ce8537022a 0x1c023a3c86f04b6) (w 0x194435a807b0dde 0x22ac3fb891710b6 0x14dc08a8911122a 0x1e5e0fd82368ddf)) (q (w 0xfc3808a21048e 0x224e03d89ba8fc3 0x26b451487e110ca 0x1f8629b8115007e) (w 0x28843f087970ffd 0x45413282470e02 0x1ad4328803f0a6e 0x1f860fd85b68f2f))))))))) (q (q (q (q (q (q (q (q (w 0x225e4a7880310d2 0x254440287e110d5 0x99412388970f2e 0x227e51187008f2f) (w 0x1ad4328893180f6 0x22e445d87ef10a2 0x1d1c01f86ef0f2e 0x167429b81150dfe)) (q (w 0x21bc123826504b6 0x1a0434286830cfe 0x1014304459d8b1e 0xd641b189608e8f) (w 0x149c042898a8f2f 0x25f629a898492df 0x2aa24c1c0131701 0xb842c94985810a))) (q (q (w 0x267e09f8982932b 0x2de1b080b70069 0x19d62b585670ce9 0xeec18d83731285) (w 0x1bc437349a1877a 0x271e03d818e8dcf 0x1ec42c49cb82a6 0x27960378b7093bb)) (q (w 0x19f2500c743064d 0x12fc33c467d8712 0x282609f8838897f 0x15ca063c0c70e01) (w 0xe1c4f545898b12 0xb4451c4387941a 0x26964d287f4945b 0xda522c3f51069)))) (q (q (q (w 0xb345164a5b8802 0xabc4f88192945b 0xa2c52c4a5d8026 0xd941b0860894cf) (w 0x2a0e3b88b6486c3 0x18e2542c4f50bd9 0x167c6694447888e 0x1ca427a87a28c73)) (q (w 0x1bee37d8bc68f47 0x1f52546c9a9178d 0x28e254ec01309ea 0xeb41874ad385a6) (w 0x1d1a1d6c607157a 0x1a1c480474784ca 0x4c0fd872295b7 0x2bb612787f48e47))) (q (q (w 0x111e30d84470c3d 0x8f2569c2cf15a5 0x115c1d64afb848e 0x2bf63d48ca4875b) (w 0x532581c07f11c5 0x17746254b0f8202 0x10322eec6070c12 0xaaa206c5dd0812)) (q (w 0xa3c5d845dd83f6 0x19444824b1d99e2 0x276e08589da96a3 0x1c143b6836317f1) (w 0x16941b1867896bb 0x9ba5afcc570c86 0x2bdc2dc426f983e 0x2d8e55985530fb2))))) (q (q (q (q (w 0xc3a5b8c0851375 0xdcc57a45a38b46 0x7ec1aa89c095eb 0x1e263c4860486ab) (w 0x2e6a000c0010db5 0x256a36dc59504b6 0x15125c0c6550cb2 0x26bc11f4b899316)) (q (w 0x11e25ccc191135f 0x2e12174c2e905da 0x11be5bc854108de 0x11bc232846d17d9) (w 0x297c23883bc88cb 0x11be3c287791352 0x15142368469150d 0xfbc4ac446988de))) (q (q (w 0x8c411489d888db 0x257c6ab8c908453 0x1fcc1ef880088df 0xf843fe4471998a) (w 0x50465c49d991d6 0x1fa43fb8803092a 0x5045a24a87900a 0xfbc24a8956968b)) (q (w 0x16ba5c2c5430a82 0x1a7c33c4b9d88ba 0x2ed603e8ab6974b 0x19dc22b83630985) (w 0x11642d74bb78cf2 0x2fa62ca808b0cf6 0x119e3b9846709b1 0x110c1c980831a5d)))) (q (q (q (w 0x136426d8a890856 0x2d3c53283491352 0x13d43ec87d50e02 0x13d417c44438282) (w 0x253c42188d110f6 0x234443d844285f3 0x21ee4a78843125e 0x2d3c4d6846717c1)) (q (w 0x13d45a2446588ca 0x1dac268847488cf 0x13464d68b4f17c2 0x110a468c6510e01) (w 0x2f643c2492f8ca2 0x2fb61b9897c968b 0x3961ef80e50a4d 0x2fde42281411225))) (q (q (w 0x13d4541ca831511 0x13f427d873c97f3 0x300e0a9846489f7 0x211a604c15317c1) (w 0x157c3344c0b8cb2 0xbc42bf455f8ac6 0x504232456385ee 0x2e6a60cc915108e)) (q (w 0x140b64c1f875e 0x24bc4824c258006 0x21d447b89071072 0xbe2460c8c111f6) (w 0xbe64a88911092a 0x23c2573cae712a1 0x16bc33c4c2b8ca2 0x2e045a889069873)))))) (q (q (q (q (q (w 0x2c006873896a3 0x19263d486489703 0x2acc47f8659128d 0x302e60588389567) (w 0x21f449988d513f5 0x311631f86769887 0x2eb2210c4210e65 0x8c4302473383f6)) (q (w 0x311e11181ce975b 0x2542625c13f031d 0x316e4a9894d0b1e 0x31e61b98141119d) (w 0x22d443289cb0ffd 0x216c042872a9923 0x2a22657c8ab11ca 0xa124f3c4f513ce))) (q (q (w 0x219a65cc2d3059e 0x2a2465745cb8b96 0x331635b8958997b 0x333e45389c111d9) (w 0x335e45b81fb1299 0x337645e89bb10d9 0x30de0888c370561 0x33ce0e281c904cd)) (q (w 0x225e32888971171 0x33ee453808510a1 0x22da56fc1fb15bd 0x195c4a14a0f941e) (w 0x23bc12787f29a03 0x279e1ef89e68fe7 0x1cac65eccbd1065 0x3466510823a9a27)))) (q (q (q (w 0x93c3f7813f0fd1 0x33746574d239956 0x8f464f87131452 0x28244544d2f993e) (w 0x324664889109413 0x210469ac5531a11 0x35263f088049a7b 0x1192360c3790d81)) (q (w 0x1fa2232cc030f62 0x28a466f84f51396 0x2122601c9ad08ca 0x300c232865509ea) (w 0x300e12f82e68cab 0x134624b810309a1 0x200c4da807b1315 0x353624b865912aa))) (q (q (w 0x21226aec3ef1325 0x6e26b3c91708ce 0x73a6b6c2e704ca 0x4fc5b64d6f926a) (w 0x205c408808507be 0x23ca5b6c809104e 0x344a6b8c817094a 0x2144f34d13932a)) (q (w 0x1fbc5b887f693cf 0x22dc5b889129ae7 0x35de48681ce9aeb 0xa126bcc4a51175) (w 0x12943f34d7b894a 0x150c6b883e1100a 0x2cec1564d7d8a82 0x1fec0e74b3b9152))))) (q (q (q (q (w 0x3606252895e9aff 0x33ec65e4d83905a 0x35e44084cbd90a2 0x36166ab85449af3) (w 0x1e144d48b7111e9 0x133465e886d1b0f 0x24226c4c7851352 0x36126c5c82d092e)) (q (w 0x1ec3f34d859b06 0x363e0c78d8d968e 0x271e3fa89c710b1 0x2a226c8c0f90c0d) (w 0x364e42588f5010a 0x150c6b883df12f5 0x243a6cac5370a82 0x252a6cbc8f70cb6))) (q (q (w 0x366e4848d998cb6 0x3676472807f0fed 0x20dc47281bd11e1 0x284c4d841bd91c6) (w 0x40c4d8c7db156e 0x264c6d0c3d31b3f 0x1964344895c9b47 0x40c65388f49b4b)) (q (w 0x264c1e989b09b4f 0x40c6d28da71363 0xb9a6d2c99510da 0x7ec15782bd1372) (w 0x1bdc4a989ef1406 0x2aac0a986870de6 0x196445e891912ba 0x26e60818da5132a)))) (q (q (q (w 0x265464f84711711 0x369e33f8b509713 0x353423381af1815 0x118c2c7867f122a) (w 0x369c32c8103092e 0x118c4ca89b90d06 0x1a2c4ae49b9892e 0x26e434289b90cb2)) (q (w 0x329c6548be09373 0x134448c4d4d932a 0x265433f84d19b4a 0x13426d2c9b9092e) (w 0x13464dc8497132a 0x13226d4c31b0a65 0x1a0c26844c98896 0x3bc50a8aaa9b57))) (q (q (w 0x329c45388e511e2 0x40c24b89951b56 0x26c26d2cda51372 0x26544dc8103092e) (w 0x1a1426849b99b4a 0xac5f344d19372 0x21465449b98916 0x264a6d2c191031a)) (q (w 0x240c6958dab87be 0x6e26d6c53711c6 0x71416d82e704c2 0x12c42d24daf8386) (w 0x60a6d8c6790cee 0x36ce16882e70456 0x97405f822f05cd 0x36de6d981b89b6b))))))) (q (q (q (q (q (q (w 0x35ce6b9824f1ae9 0x63c37887791b09 0x60c09c81af193e 0xda43bb4d75932a) (w 0x1de45be895e9b73 0x36ee29b8cc70de2 0x1fca6deccdd1231 0x262c6c24dbf877a)) (q (w 0x6bc6e0c995193e 0x8f26e1c29901f6 0x265464f84711b7e 0x18ac2c586789b7f) (w 0x15e4316458b8c46 0xb440f14dc58cee 0x371e64f81b91552 0x372624186730afd))) (q (q (w 0x372423f857b0cf5 0x162c14c8dc50c42 0x19dc14b8bbe9b8b 0x37162c58dc50c4a) (w 0x36ec47a80851a25 0x6426e1c1231b86 0x23d40d780851b76 0x265407d8dcb9b82)) (q (w 0x2eb41734dcd8246 0x1946ba4bad84be 0x361c657406585a2 0x331c6dd8d95197a) (w 0x115c0e78bad00ca 0x15ec265830d08b6 0x122c2428a9f0662 0x9ec3158bdf1b9a)))) (q (q (q (w 0x14dc6e28dc304ea 0x1a244848123132a 0x26546e5406589a2 0x361c4524bdf8246) (w 0x6e42a0840d118a 0x12a417382d1198e 0x19e46d8825f091a 0x2e6c13a86250e2e)) (q (w 0x14dc11a865d1576 0x134434489090246 0x3ec4dc440d80ca 0x8d45cd862b17be) (w 0x19426886891212 0x189c33b4065881a 0x103614c89b903de 0x2e246bac2631715))) (q (q (w 0x143419d8483091a 0x3ec08f86870b16 0x14dc6d781af081a 0x6bc6d7440d83aa) (w 0x8f46b987f28b17 0x36143c28a211352 0x26e26b9c995193e 0x370407d82990c56)) (q (w 0x1940ea840d0b16 0x134409185371212 0x1036236880680cb 0x1ccc3ff446d8a8a) (w 0x64403d87f70fde 0x11b43c289a90da2 0x22f40a989189b0f 0xb441188d909b5f))))) (q (q (q (q (w 0x18946d8825f05ce 0x37145cd8275039e 0x361a6e1c2351576 0x332a6c3c1231b06) (w 0xa526e5cd7916de 0xbdc3108aeb01e2 0xb34173860118a6 0x18041ad8c5281e3)) (q (w 0xb4451e435b84be 0x3c6078835b05ce 0xf443fb8db90fdd 0x36ec0c8806f00f6) (w 0x2f0a1adc537198e 0x2b0c62989810c52 0x30c41ad80f10b52 0x2e6c2b6833316ea))) (q (q (w 0x24240918537046a 0x1944ca84d10d12 0x13444848dc3052e 0x3c607d812300ca) (w 0x2c6c4fe83a30c0d 0x2c6e202826506b7 0x16e46dcc1fb1179 0x2b144ce855112a6)) (q (w 0xf3c3bc836907fe 0x372c037854107a2 0x6bc6638dbb0322 0x15b41998c311636) (w 0x48c29b82351736 0x370c078829701f6 0x19448481230d0e 0x3c64ca84d10d12)))) (q (q (q (w 0x255a1ffc5a90e21 0x15144da89990ca6 0x36ee3158b728aa3 0x36ec0ee862b1649) (w 0x38c2444dc38532 0x24240788dc29b97 0x3c603284d1046a 0x14626e1c1390305)) (q (w 0x18a44ce4dcd874e 0x2dcc1998c311916 0x1fda314c6870ada 0x54c11d8913049e) (w 0x288436882b3030e 0x373e6c0846c9917 0x322a648c9951921 0x194c45d4c8b83f6))) (q (q (w 0x1b4c6488c8b1166 0x373c3c287791352 0x265414c82691b0e 0x1bc4c54c8b8d12) (w 0x11fc5c58ac108da 0x14dc0f58a41091a 0x262e07d86870386 0x290624686250cf1)) (q (w 0xe726c3c07b100d 0x70c343839d84c6 0x1fdc0a987ee9ba3 0x374e0c8818d00f6) (w 0x37446e787851352 0x265407d89091316 0x162c032868909a2 0x19629b812301e2)))))) (q (q (q (q (q (w 0x35d44c5c62519e1 0xea46454d758d0e 0x7540f781eb1aea 0x1a1c2c580650532) (w 0x3c40e181230a6e 0x45c08f872e80cb 0x196345806481e3 0xb9c123898511e9)) (q (w 0x165404586110522 0x35d616682e69917 0x373e0e482670372 0x331c47a896f12b1) (w 0x28f26e8c9950a6e 0x37440d78dc71b9e 0x48c29b82351916 0xbdc6264c8b80ca))) (q (q (w 0x16546498c7f0cf6 0x3dc1d38db298ff 0x106c56181b9039e 0x2c4c044804b1b9e) (w 0x31fc4fa838b13fa 0x24242e98c8b1a3e 0x134409185370d1a 0x8d45cd8abb00ca)) (q (w 0x55423f867a98ff 0x36e411f4c8b8b2a 0x2140c886f71406 0x3ec4ca895311ea) (w 0x19e423e8b3e9927 0x2b0c17f864d001e 0x9c3888dcf0836 0xe240448b1288fb)))) (q (q (q (w 0x322c199847d13ea 0x324c06589090ba6 0x9c63f855b0d26 0x48c29b82351736) (w 0x2aec07d806509a2 0x36244d48cae88fb 0xa5c23e4b3f8f0a 0x6446c18b6a88fb)) (q (w 0x2c4c4fe806f07a6 0x1a345ef89f50716 0x47c08b82351736 0x134407d847d1212) (w 0x32ca1c5c9950246 0x194c4a34b6b8ca2 0xb446174bdf8ca2 0x352c17381b9185f))) (q (q (w 0x31fe64f8aa9048e 0x2572649c9951b49 0x36264af8caf8ca2 0x14dc63f81af1a9a) (w 0x31fe03280fb0246 0x17ec1738c2f1b21 0x314c61887110c02 0x48c11a89090666)) (q (w 0x9c032855b09a2 0xe041e44c2f8ada 0xb9c2bd82311592 0x101413287470c0e) (w 0x1943498c7f185e 0x371c6bd440588fa 0x14dc11a8dcf1712 0xf7c4aa47478246))))) (q (q (q (q (w 0x257c2a2865111ea 0x353464986f10ef2 0x3ec3a381af1b02 0x2ada3a3c06508fa) (w 0x2d443fa8c7f80f6 0xccc1ff8c529a9b 0xffe4ca82351a9a 0x2d440d78a0917c1)) (q (w 0x16a427389fc9af7 0x314c61880e30906 0x1a4c1ff8d7b0666 0x9c2b684050e8e) (w 0x13444ca82351736 0xe2c2ad847d01f6 0x194c402438b80ca 0x26b42a285511332))) (q (q (w 0xffe3788a290ef2 0x2562202c65712b5 0x11f647a854507be 0x154640186511009) (w 0x26a4369819100f6 0xe2a3a3c7850ef2 0x1654308438b852e 0x26e2603c28b180e)) (q (w 0xac4848b75192e 0x19e40458bf10c02 0x73c147827302f6 0x301c173825f04ca) (w 0xa6455d82350d1a 0x2edc22e864c980f 0x34c0708db30916 0x1c5c13e857b01ba)))) (q (q (q (w 0x19746e781b90c22 0x325e14c8abb163a 0x24242548b3d0915 0x9cc0bd86790af6) (w 0x24226d2c299051e 0x9f42bd80e10916 0x301c58e8da50c22 0x1842603c2991576)) (q (w 0xf844014da582f6 0x195c4ec4db391e2 0x277c35885451b66 0x327c11e87131406) (w 0x994300848d16ea 0xa3c1738679048e 0x14015827d0516 0x265411a859518ea))) (q (q (w 0xb9c05e83b293b3 0x18c0e4828b0bc2 0x1384626827d1a66 0x122c24480e109ce) (w 0x2424349829914a6 0x2c7464b81db0af6 0xa646038da513b2 0x18e29b82351576)) (q (w 0x36143c289a91b79 0x2f3a273c123193e 0x9cc4848b730666 0x3845b945e18532) (w 0xa642f0827d1212 0x142c57545e18d1a 0x9f45ba8909039a 0x77400280070056)))))))) (q (q (q (q (q (w 0x18c11a84e70bc2 0xa6409184d100ca 0x122a285c68d0716 0x24245d680e10c9e) (w 0x352c14581cf04fa 0x18c285826505ce 0xa6409184d100ca 0x19c187450b8716)) (q (w 0x7340ed81ab001e 0x1e744c0816080cf 0x10bc03381dd19a2 0x294c0c1804909da) (w 0x35f45a8813909de 0x28a44ef86b1031e 0x91c11e87131406 0x9cc14682e71ada))) (q (q (w 0x14dc11a81c90516 0x327c2ad8299132a 0x2eb418681ce8093 0x12140d5857b0996) (w 0x1421b81dd0916 0x139c024827d1212 0x13440318537046a 0x156c1c582990246)) (q (w 0x1f12024c0650a16 0x24045a8806783f6 0x180462941619152 0x76c699838913fa) (w 0x77457c875289cf 0xb9c123816109ce 0x8d40e6828b04e6 0x2dcc0ee44e78ab6)))) (q (q (q (w 0x9f44848005086e 0xa6411a869309ce 0x122c2bd86048bc3 0x14070823103ba) (w 0xa2c13e890905b6 0x12413281af05ce 0x8d414c850b0bc2 0x1941c58063132a)) (q (w 0x2baa024c12309a2 0x30c45ba8489089e 0x294c2b68b730666 0x22dc4dd89128a17) (w 0x151440383ef00f6 0x1de45ef86d28bc3 0xffc4af85e1179f 0x331c59f8d948bc3))) (q (q (w 0x2cfe4ca8537035e 0xc240e784111b69 0x7c4e984cb061a 0x384052848b090a) (w 0x7e14c827d0012 0x18c0248b3f1ae5 0x48c26880650716 0x170c4c089fc814b)) (q (w 0x30c424480e3089e 0x24240528b730666 0x18c29b856d0d1a 0x48c26880650716) (w 0x21447a40a58092 0x11f2208c995047a 0x91c208871313be 0x104614c828b05ce))))) (q (q (q (q (w 0x2c5c244844f1679 0x774002802b1212 0x13441c58235014a 0x11f65a88dac814b) (w 0x9f46df80e11829 0x14dc11a82991b9e 0x1e143bc8a2114be 0x11f46c084710a8a)) (q (w 0x1941c580630092 0x26064ca812309a2 0x76c00f8d810821 0x12411a847d0a6e) (w 0x1344032838b00c6 0x1b4a208c9950246 0x10444c0447d995e 0xccc6188dca8823))) (q (q (w 0x156c2b684111303 0x18c02480a51212 0x48c26880650716 0x22f40fd89528093) (w 0x257c5ef87c50823 0x9f414582e7048e 0x8d414c81dd000a 0xe2c03180a50092)) (q (w 0x1942688123132a 0x30fc33e89fc8093 0x38c4ce85a91786 0x15b41998c3118a6) (w 0x8fc020818e80c7 0x2962b689808083 0x1c045148a210081 0x2fc2020c081135a)))) (q (q (w 0x2fc2040caf90942 0x257a1c5c7e50056 0x18241e98545179e 0x7144ca81ef0c22) (w 0x124131806503aa 0x26d466b823e8943 0x277c510880700f6 0x257c5ef89ad0e02)) (w 0x162c5d885e10d1a 0x71c09189950a6e 0x1940e281d50942 0x4a18092))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9924645567924050935814),(9,516155),(10,95663820357678),(12,15532473774132925890567),(14,13423018121),(15,1520416684362856131789503509018181529726680642924485681286),(27,1121528813870252208),(30,69521167673662605532397718),(31,16174530623),(32,38689980082641982032437259),(33,2268352339660451890939053325606752926706107787283620184089),(34,126033247002113479417102347),(36,41874454811406739699734710519777714201),(38,114363102224523),(49,5030636817228700979763500968902807),(50,5111768906736606319809874400370713),(51,316948317316762586162466783279),(52,9334975834338937225364),(53,1135037413930541228),(54,125357010673839),(58,846827460358523788972442451990),(60,100949106390483070995275783),(64,599232499923529776281020448914),(69,136905574195431),(82,74962256293718162583183510),(84,72543851184605551442641040),(85,1089999768255258822),(87,16174768303),(90,13355924648408021327914),(91,941344690694856838),(98,1035930176863264826),(99,316948316837003123958430908442),(101,1121523315976560841),(102,2089335804690251633263741172465674),(103,126033542186047456325828627),(106,1080994218402029740),(111,108203214796077394779979857),(113,74962256293719262833090758),(114,38689795660256485684404272),(118,316946806048821131826755403793),(119,12618090910408166268950),(120,124808999395466),(124,8892272009660182266008),(135,936862535235526801),(138,1835103),(141,851272699154243614),(146,3534101947298269379931438975896282920044569099064474354099666186651443206),(152,106663299440778),(153,1085466478122352670),(158,123615100178952994481725446),(163,87420838871056),(164,132506990280785),(166,123615100291544634567647238),(167,1639371844329545772),(170,1121528813870399686),(171,2170450587824128617940058913292302),(172,102266326851642),(173,56523739143564525915127871),(175,16979976365),(176,337600321879057191271901374645975575298095),(183,981886983952629915),(184,8412728724089973891266),(189,136904768397462),(191,76473561115158092832972972),(206,12618090910408166268998),(208,136905506881717),(209,9298244509318174679241),(213,1085494518957662409),(222,40213568967687903469166543678564982810),(224,14905419600110310195234),(240,125357010673832),(241,1540145),(242,136905573982421),(243,8265069165717538734161),(244,15975348772983265370120),(246,16242204871),(255,1010195646379969729036085166146),(256,10994736874783114616842),(263,1085492867072647336),(265,56826413405907541311021203),(271,1040456870798917782),(275,132506453500079),(276,1121528813870096557),(281,9150670557827808231599),(296,68917073721254765218939019),(311,277331515718200797126260490274),(320,72846082653021656684552390),(321,136905372426419),(322,1116991675178483832),(324,10671579283),(329,138550143336511),(335,8671005660219421343883),(338,113811198828682),(339,284753715345052500267926495246),(344,14429864089),(357,842272647530389643),(363,136905574187183),(364,136905506881747),(366,1135041810835923124),(367,1135044010865811636),(369,1819488887966646302),(372,12618104422856248549398),(373,2028466290842674116885172300431366),(380,337600321879067085725272064630449928593486),(381,14794739153262386675778),(400,2454456317570733495200563322937373),(401,247614002861602096447494873094),(402,75264044999737504878420162),(403,12027736550504451858438),(404,12027736550504854511622),(411,127008090284167),(412,70126220951343373106135234),(413,1035941177416278150),(414,8486479672687237652682),(417,136904030486741),(418,9335137992516986142927),(421,1612398075925291106),(423,1121523315305537689),(424,1094501165839032494),(425,127243279833567804797796360),(426,264937908971150433195214979086),(429,596757829619378413292138127536),(430,16711819465),(432,132504641470601),(435,8892371093803075444872),(437,2028466291749516073564784185065478),(439,846824135148410040490903928854),(445,12175256455500821782538),(446,75264561535593716735729871),(447,12175328519691929477130),(451,1058463573800632415),(453,73148498539327906729279638),(454,981897982156300426),(455,1053962173263995018),(462,1135039612953395369),(466,1139536062131331240),(468,9298244509318241452204),(470,72846193342493847952310448),(471,1026923531391565992),(476,12550791341),(479,2596448045517006533923277111803918),(490,132506990485703),(491,1135041812513841332),(493,8929151952371149840465),(505,86441664482179097909469198),(510,1135033563759697991),(511,47691084980646299959538397648278716478),(514,1117025756548882535),(518,1135039057157169233),(519,8892344068353730928655),(520,1135035761440448555),(522,12617900203),(523,1080987069898670224),(524,8265100726655300206736),(527,12617900201),(528,156546505898354161178027518096747805097990),(531,5111783788315420822729688700616904),(534,12470512451469814947858),(540,133605160050835),(541,119861331779735),(542,1089988771796639890),(543,1089990970819895442),(544,2332724719933924086383570313297926),(545,11693328999160442753600325697767295731568692420637),(547,921139219294387343398426542130),(550,8855486620551492485288),(554,8486515703133926711498),(562,30907715274839433682184922111112888351),(563,2596388618048149642754633488375830),(564,21270061779490269103459880033946165262),(566,871585958838629179269170577496),(567,7140032177226189344142080374194263),(568,1080977169931051089),(574,124830889124165098591207486),(579,1121523315238412441),(583,8377150211930747717907568852140119),(589,132506990485680),(592,41874454786638870826668348635575738393),(597,8634085085593119088683),(601,65892323891216899329704014),(604,9335137988668561154249),(605,69521130766643865874161798),(607,136905574064281),(608,9187505488733100589209),(610,1117015867454570648),(612,34346715889685198613663901072164325590920558346306),(615,8301971695704533745808),(616,391227741619499571498249871385),(617,1135041812513890484),(618,1026923531391606929),(627,12455253479049719753059218380870331854821191721719294752964655),(628,87421308977238),(633,9298280542513239851177),(637,123314123386407213708361757),(643,1058432781971808286),(644,103366643761299),(645,596756922334668329822306091152),(646,136903627784393),(649,34156139337734042256015377),(650,9335079443521531822237),(651,136904768463029),(653,8265136760400859725980),(654,1135030266232520860),(655,932353984919879819),(659,1585329197751697487),(665,292180448849430021604355809294),(668,125356876333191),(671,38884340952089902338810253204984905775),(680,1117025758159495184),(682,12550651934),(683,15705358563),(684,16242229475),(685,16242262243),(687,13872528070710259392600),(689,15571148995),(690,65591568229887283272237190),(695,174243349298281904639437531490115247136785),(702,12987052816778924646425),(706,103367622207080622914215958),(708,487304456397799505032901982159140729225250),(709,76170591614829109913518225),(711,16980582641),(712,9298244509316563935374),(713,10603716638),(718,16980517096),(721,72846377841457033391915177),(722,1080992019110232232),(723,1117020816129196200),(724,1117024664621293736),(726,75263934283211826116313222),(727,1135041810500378803),(731,27505239328232134907518993),(738,1085481873164337325),(741,8855148803289835233310),(743,32644945066125572801159182),(744,5111781311226231937892171847663784),(745,14429864083),(749,103915527143470),(750,94904624722236330264117295),(753,1080994218401956012),(754,131957033582792),(755,716157012677836886),(758,104575551798932480008347677),(763,7261701871814302299409699757154334),(767,8523422700980246069390),(775,1085495068646301872),(776,1135044011537268916),(777,21269615559050744215698446167692501023),(787,134704335896755),(788,614091710584567811828033904790),(795,9298280542513910939817),(796,616566985757479882396976824496),(804,15201166525826175991856),(805,1135043461982863540),(806,1135041812513849524),(807,16644907207),(810,22655773315287234518028914479638377402858891239455),(816,13208413757209720971362),(817,716155913770188824),(822,810742502202212376),(826,16711983320),(842,8929260063506050695336),(847,134706416558269),(856,1909596618668884030),(860,1819525176011653216),(861,14351864145614343323654),(862,1053941280395296874),(863,14499438098204019736582),(864,1052281375515744511888757719051),(865,14942159955973048975366),(866,15089733908562725388294),(867,15089887040847405711394),(868,15385435771892159299610),(869,1508770753335320646),(870,3481969),(871,412459450317262138592333488881874973704217),(872,3547451),(873,1860057022767808574),(874,129660319644891343849947155),(875,14315123789751604543522),(876,14499591230488700059682),(877,9187564044322604458152),(878,3481873),(879,3514641),(880,3547409),(881,14794739135668052885538),(882,126034796609696959604080660),(883,2351385),(884,3449113),(885,927840490828922958),(886,3416349),(887,2765621836833317640546899456152599781615992879),(888,3383583),(892,38689980082641980958654478),(893,316948316837079686249728655377),(894,2271877492634163252127011237855298),(895,102266259095598),(896,1945625415687847998),(897,1801510777502171232),(898,139104933011672),(899,827009236169668756929677746190),(901,3383599),(904,62871780463815627174445190),(906,316946806048744553038219698190),(907,98967590600824),(908,981870484633411611),(909,846851936530965895563809734663),(910,3318091),(912,13023680571654789218330),(913,316948317316762585062955171887),(917,708167594684214037983493611534),(918,3318097),(919,124804368777350),(920,14942313105852063088706),(921,777458686794480180998057615391),(922,107214464712872),(923,711649014735487006),(924,1035908187906162790),(925,1089951383434608754),(926,15052993570294320398402),(927,1080944184179867760),(930,702641815480746012),(931,58657215950797623572565660477287555094),(932,1053922586415644778),(934,111527354886069713331937294),(937,8412683685340961161351),(938,1035945575462789254),(940,1302623),(941,657604719695413264),(942,282280555275775397087943393298),(944,136901278662824),(945,3383639),(946,15237587128865224638526),(947,2596433184796368979650289248952342),(949,3514711),(950,139104933011688),(951,3383643),(952,2842911),(953,3514715),(955,3394610777814538117142),(957,8633778846316015902747),(958,318540520065172190396865577981446235349006),(960,1085463729074946190),(961,8265123242997524987979),(963,32342160285471893740576790),(964,623997044324478273214184030380),(966,1139547611030069417),(967,932356186829086859),(968,8929151935873978343439),(970,56829202910829810850619800415520882746),(971,1094502817254269129),(972,36574359911844774796722238),(973,3023211),(974,14497276039),(975,3481963),(977,95207631098035764162396189),(978,8633913992795529773191),(979,711654509138894875),(982,1612416767622963298),(983,113260301639771),(984,6862891406993494630427),(986,3383667),(987,3416435),(988,3449203),(989,1670900339920658530),(994,38689980082641982099677226),(996,68917073748282960992862402),(997,7896044219949998620695),(999,100949254004974105169363023),(1000,2842959),(1001,5111781311226121239412233716981960),(1002,38689980096170376120893502),(1003,27505239328232134907518990),(1004,1873567821649920062),(1005,1891582220159402046),(1006,5111781311226121239412233716990152),(1007,616566986015765833424005963970),(1008,32342123247851515010080785),(1009,14161199251),(1010,1728659),(1016,1085489020191482032),(1017,8855364976073895190575),(1031,1008905284121591904),(1034,13023680565607273938958),(1048,1035926881885814886),(1050,69521315265630145689002178),(1079,139104396050608),(1085,2698708699240185756948639949722782046789951519),(1091,1906744597028558015456429025345550),(1094,8458049558437021455910275148619795),(1097,10551947470166701629457),(1098,1085496716772638891),(1099,40213893416902412143462901555468304431),(1100,70727990267133884027461647),(1103,38689980082641982099677198),(1120,2765621834174780445053182068885907732689182751),(1125,626472622171585122908373622984),(1127,34155069322977379661070353),(1128,15938563406965527789630),(1150,12685058198),(1175,11693362450278240549535038001344704704110951391261),(1176,316948316837003117360555745297),(1200,1094495120471548102),(1201,8264925050529462878257),(1202,596758131887771846590951170242),(1203,1612353544764842051),(1204,1612353544764842019),(1205,1026942225639678146),(1206,113813010628689),(1207,2292152473993411439351176565612566),(1208,13208413749512468447302),(1209,91276186993368266130579473),(1210,3383655),(1211,9150621011627119288416),(1212,9150621011629736509529),(1213,9150666047626010296409),(1214,23879015370797896071069710),(1215,3449209),(1217,38689980082640883326271514),(1218,3468343696619391410198),(1219,13872496542763753201752),(1220,13023824688490857316366),(1221,1121529913986039987),(1222,12550799533),(1223,13355960682703672369226),(1224,1589841045125578814),(1225,38689980096170375852458046),(1226,10603716655),(1227,36574286196931022469922886),(1228,8855473062466563088465),(1229,3481959),(1230,74962256293719262832951494),(1231,316948316836994116208816283677),(1232,6774904233074746505169469876854798),(1233,68916778559838786648817806),(1234,61148828598326733016084066016172884016),(1235,8412670175645416308881),(1236,3547423),(1237,8855419025868775497821),(1238,1927611017178366014),(1239,1292567181070254094),(1240,34396370831547134816059923024119586838),(1241,417815),(1242,12987016787982040104977),(1243,136354878636151),(1244,1035946125889749142),(1245,1288079525166702606),(1246,131952737648742),(1247,1135009372759728284),(1248,91277847263391892245962766),(1249,747772005199160331514836926478),(1250,7637848342013284106256),(1251,5801299032739074844463299578683418),(1252,118208171557006),(1253,708130115585585138058687406097),(1254,936862535705477259),(1255,132506722082992),(1256,118211527385238),(1258,11179150281119902154766),(1259,284757342233196325944452268058),(1260,338961451488764854074691266642766193213487),(1261,7895895597313065795670),(1262,7895918079570966880271),(1263,3514721),(1264,3481935),(1265,3514703),(1266,114363101437967),(1267,21269940085032647341006775993632022557),(1268,316941969902744219708584804366),(1269,119861130018911),(1270,2892123),(1271,3416379),(1272,2580767),(1273,981864992377716826),(1274,138548264124550),(1275,1008886590141939808),(1276,837749804301860922),(1277,2028448957264014187371642338213922),(1278,1040449725382910154),(1279,9335079445721964413122),(1280,15053002578592818323462),(1281,3481903),(1282,67705712620638843091812430),(1283,1117027414004408500),(1284,7896044218846057586715),(1285,138552827691103),(1286,117661569892447),(1287,8855274904080005603375),(1288,41875732786451682312181585703694098631),(1289,3449175),(1290,2810143),(1291,2393557092557860841794184849604630),(1292,138555109851255),(1293,13087531094),(1294,2596440617272824533274312479211590),(1295,1364661063757054014),(1296,3547439),(1297,1950092726733496334),(1298,792729753295634571),(1299,2892119),(1300,3514655),(1301,136905573982361),(1302,963874235381686358),(1303,1117015867252465760),(1304,7932942212246130442326),(1305,138550546145326),(1306,932341891634380959),(1307,1292567181137403918),(1308,963869287847886934),(1309,14315123807345938333762),(1310,138550546104488),(1311,125356406612143),(1312,136905506578521),(1313,1876088),(1314,69521536649080326875357378),(1315,1589804756543856654),(1316,986407080079573139),(1317,1044958273214808153),(1318,292181355580764792915323568154),(1319,788217356300238987),(1320,842269348257251467),(1321,14430003350),(1322,932341340804694166),(1323,1089994269488242784),(1324,16174776495),(1325,9187564043226247192752),(1326,232750863449850680044907839502),(1327,3383631),(1328,2892111),(1329,7158129430351393734795),(1330,3416411),(1331,132503299317935),(1332,8377150211930636942867534420050007),(1333,1135044010932306022),(1334,1040449725382910094),(1335,9187528005075795230806),(1336,104576326571191325424279578),(1337,138550344286254),(1338,125908443971679),(1339,2744607),(1340,24181431293142290460262417),(1341,1117015863494451230),(1342,136354475286641),(1343,8929206003261447495710),(1344,91278068624314179287916558),(1345,264946977058585755172072562702),(1346,104575662488404121520398365),(1347,337600321554395023875196451311424016474128),(1348,10551947471814895312910),(1349,102266259619903),(1350,15975236186289975017489),(1351,927837191353647150),(1352,117660831694943),(1353,70428415436174596618125454),(1354,8929260079443331440723),(1355,1117012564959494239),(1356,13208413757209720971334),(1357,576949579437753854169768378502),(1358,316948316947827720632603729949),(1359,968356393055764614),(1360,927821796849270862),(1361,8929278060856559296542),(1362,8634085096041432768608),(1363,8265123215508995563547),(1364,3468204084480113295374),(1365,1288079525166702614),(1366,972895731307430035),(1367,74962293209726508034556072),(1368,134702658117778),(1369,133056343752823),(1370,8486340030308973068315),(1371,38689980082641980958621710),(1372,136355549806721),(1373,2040037),(1374,132505715417264),(1375,8855446076609705607312),(1376,72543814295617704243101838),(1377,1080987070167130256),(1378,3383659),(1379,124524082331790107717861432),(1380,1135037413930401964),(1381,8486470663288824971407),(1382,3122240455364105195389349438561857214248787978),(1383,16616688715103144019930474951534026758),(1384,11142315339769518088206),(1385,1139528366153859158),(1386,1914063929714532394),(1387,1008926719497068587),(1388,8486466158039661658246),(1389,133605024940118),(1390,4178656753193337445729113929236614),(1391,32341053341204886998867982),(1392,9297996781648163995804),(1393,76171218804133664291889308),(1394,1135039609732145308),(1395,9150639005139001606187),(1396,138550948733084),(1397,8892357580805304344770),(1398,7895855044022208176175),(1399,111225898279992692725637137),(1400,103915594293390),(1401,100949106403997718168330257),(1402,109411771653779054783848495),(1403,3416427),(1404,73148498426724169733521551),(1405,1360184398406082574),(1406,124524082295753612439453713),(1407,1085497268072218825),(1408,76170812975762943304261788),(1409,7896134252353080664079),(1410,1085491220020134095),(1411,977398780709625990),(1412,1228851),(1413,68917073721256414755258518),(1414,1013428127551529110),(1415,1012654901588333646378166329367),(1416,3449191),(1417,1040449725315760270),(1418,1896080321289183330),(1419,14430126215),(1420,1026942225639629000),(1421,72846414748459278966317201),(1422,76171514204273412019093683),(1423,1085485721589465289),(1424,41875712501564385193265023557654118603),(1425,8412728726839155589314),(1426,968389382498336903),(1427,9187505493132019597506),(1428,986404327542407310),(1429,8412728729038447247554),(1430,106390195001530327535157265),(1431,34155991790803599562948656),(1432,554662729721712285920464666768),(1433,1085491219147604166),(1434,10403102867),(1435,8892357587952331268290),(1436,13208400243661388660777),(1437,6369216422088147179706198752985138),(1438,129206845071506),(1440,1058466322915647686),(1441,279805582297415733729370300438),(1442,1589804756543856682),(1443,10551929457416385806361),(1444,12147933331),(1445,1026918033564811411),(1446,8634058125577939419334),(1447,38689980096170376120959038),(1448,136355683942519),(1449,84629271881429188815798289),(1450,26296350451642499535708185),(1451,292183168932524154519998906393),(1452,623997044361407791259610415304),(1453,972895730301157514),(1454,9335174031211019157681),(1455,9335174029561080225960),(1456,2028466291749516060052333485178886),(1457,40213487625096297235249313465680511018),(1458,104576031414278396255133725),(1459,76171219020335037466517712),(1460,316941969755170284161674199062),(1461,8929034874177624940663),(1462,21924821789914996445578075071029131924811597209624),(1463,10551960980964509982742),(1464,10551947481162623344671),(1465,1040449725517127830),(1466,7674777888649368551568),(1467,114363102093451),(1468,38689205310399632647012378),(1469,9298244509318241714380),(1470,106390195037559124554121241),(1471,126455716888710),(1472,126456924520550),(1473,316948316837003123408071114778),(1474,7140022271285145518107249622048785),(1475,118761685926023),(1476,326705303069969669306050332074316235268118),(1477,9298280541963685331113),(1478,15034179680),(1479,1914094719798665314),(1480,16174776489),(1481,69521204589670402503540930),(1482,136905574064343),(1483,1121520017039089872),(1484,28412044368901199901147150),(1485,126455783997608),(1486,1135041811104358579),(1487,136903694917843),(1488,1914087023150121055),(1489,13208413754460270772294),(1490,1121529362955043005),(1491,29319845722928921511976982),(1492,8265082710607321956496),(1493,15200693630821596889168),(1494,16175136941),(1495,1008923974476701785),(1496,76171514204273412019093684),(1497,12765561280205473407007),(1498,316948316837079686249728622609),(1499,9187577550176570228888),(1500,616563661100750440629039333570),(1501,38689869460746878073749566),(1502,264948488252807814149484716046),(1503,1049465721200459926),(1504,9298172444576438714572),(1505,1040450275608510671),(1506,1121528814205984976),(1507,10551893428619366842385),(1508,5030636812392518036413970671386770),(1509,65893320073950822701056135),(1510,10552181676589785014298),(1512,86441553801714655652192281),(1513,7158129430352400441490),(1514,16308756627),(1515,623997044324487282064988283088),(1516,1950092726733496362),(1517,13208765037980051890274),(1518,1094492920239800467),(1519,133056342990967),(1520,38689980082641980958654486),(1521,2596440611529836535731724501770269),(1522,1049465171377447046),(1523,8486470663288824971398),(1524,9298280541963484094643),(1525,1950091077466054698),(1526,264946674384368461349103288334),(1527,7895994680354098307218),(1528,73148498426724169733521542),(1529,139104932790485),(1530,12654889789973900476430),(1531,8855419025868774957083),(1532,264948488215860273458540945422),(1533,69521315270132641979064454),(1534,113812541137055),(1535,36573216146140614382264334),(1536,106664373141642),(1537,16174776493),(1538,569518614729860658275137683650),(1540,316948316837133729447136190486),(1541,1089988768037789724),(1542,12550783022),(1543,16309289056),(1544,136905372786904),(1545,7896134288640320413774),(1546,118211594076231),(1547,15790989454375851376702),(1548,329429555806726416867765842978669123321887),(1549,1058460275534053515),(1550,87421241942158),(1551,8486529197437449765032),(1552,118761684885575),(1553,856719797112265680849350508615),(1554,981871590655615111),(1555,8929206035155875692742),(1556,1035947225669755014),(1557,1089984367642468430),(1558,127008760471623),(1559,1544935864179886967814699061591278014503756707030563545113),(1560,125908511481958),(1561,8412692696942356586638),(1562,73148055839996933675016393),(1563,7969961830321113735304),(1564,9298280528218313679027),(1565,14631485535),(1566,316948316837115715046747611150),(1568,76171219020334487710736585),(1569,594245071879327059109264850984),(1570,136905507012789),(1571,1026919682966642856),(1572,111829992268435379989569586),(1573,86441664369587457957797902),(1574,9187505488733838868674),(1575,936862535705018507),(1576,136905372664009),(1577,1044962122311327951),(1578,9298280542512233480372),(1579,139104932921525),(1580,136904701575337),(1581,128650914431082),(1582,316948317648898574874971881534),(1583,136903694917813),(1584,1135041812513849533),(1585,1013427025824710702),(1586,29922832695026112912244742),(1587,139104932790453),(1588,8929206035155875651785),(1589,16174768301),(1590,73148609309874788908064980),(1591,5132066197919072461628988114796759),(1592,711647911263723535),(1593,108203214805083494590242886),(1594,1121528814004191366),(1595,921139219294387343398426804306),(1596,279806791001833873330267201553),(1597,16308986006),(1598,9298244509318241714379),(1599,316948316837003116809726115857),(1600,1089990971155439762),(1601,1058460275534569670),(1602,136905506881749),(1603,5111783787106199801156788234608834),(1604,36574286196931022201487422),(1605,9187564043226314367127),(1606,1135040712935071945),(1607,128107534688406),(1608,5801348568476083368658189708673071),(1609,5801279234161443803742943219802134),(1610,544759813907237043329574289551),(1612,995413729444282515),(1613,6457076578412705923150),(1614,11142189238979213516817),(1615,927828394320977935),(1616,1121515618052587615),(1617,100949106390486919353589774),(1618,111225898279992691517685777),(1619,316948316837079686250802438166),(1620,7600896314770914394139),(1621,8855274911783164182555),(1622,12322934001327489499150),(1623,138554706436215),(1624,1089968428347703312),(1625,1089970077414260850),(1626,837768498281513018),(1627,299616249703458678613350015002),(1628,1139547057851531384),(1629,810742502202261534),(1630,47524322924691855586526016936161525807),(1631,15436832870),(1632,264948488215860274008162443278),(1633,9335169526511208620205),(1634,138554572284001),(1635,1135030266030686301),(1636,9150670557278186635437),(1637,9150287705671201398812),(1638,9150566928848098377817),(1639,6125867118507732276264404146053134),(1640,9150634525731381903510),(1641,72846340947976033335263408),(1642,102265252479034),(1643,8855491099955487432747),(1644,623994928445985477490598428826),(1645,711630868967972894),(1646,10552672619533146218510),(1647,8264979100320718872634),(1648,100949253964441708053258310),(1649,788217355763310608),(1650,8929206034601757261959),(1651,68916704768357243050016915),(1652,968382784086392978),(1653,255044967790932804962105827342),(1654,1135028616763613340),(1655,1062978720112394410),(1656,136905574187238),(1657,1080963428250927248),(1658,111225898316026438285582384),(1659,16980074672),(1660,2596448045517486203315688227454990),(1661,7600896314764337471503),(1662,136905372663977),(1663,72846193360509896266252482),(1664,1053968764628787306),(1665,104576031423286146071388186),(1666,74055119180119577168830658),(1667,1026915284316053651),(1668,13355929156955920621615),(1669,4908912642396202648349303235002568),(1670,86867861291024),(1671,1135043460975173737),(1672,138555109933185),(1673,47524322924691855586526016935154671630),(1674,9150422813659485626426),(1675,856689267271199337875698573341),(1676,15975159617400802197518),(1677,614091105752709596294837280936),(1678,74962293182682366792278184),(1679,9187568539678377894089),(1680,1117015863091470423),(1681,4868238866329340970683740094455835),(1682,1089987120784113843),(1683,1080981022584717456),(1684,986394981693612166),(1685,1117015867252736089),(1686,134704335896726),(1687,343040851497828049933802409327888565665839),(1688,1121515068900982934),(1689,675620217716523094),(1690,109412029912708484048576559),(1691,70428415467721786926940354),(1692,8043428987816261165072),(1693,8634085116382599127127),(1694,7342801776092326170950437161000988),(1695,316947410253449497213042909213),(1696,11745468558),(1697,626471413208890030131974209708),(1698,626471413208890032881357258924),(1699,13208400244761168773223),(1700,5030394144708651056188743257284639),(1701,16175112368),(1702,337600321473235670062689213877417224167446),(1703,16980025520),(1704,1139536061862871208),(1705,1139536061862895788),(1706,13208400238713586245711),(1707,1135020365459497041),(1708,1067481767030907018),(1709,70428415458710739180142726),(1710,316948317538137043439995830289),(1711,9187577552375861838018),(1712,41875570492507998084282132150068199580),(1713,23021338347661456369435631926623548306756984127644),(1714,7896008191152980377734),(1715,337596332612828941804275562976774621224982),(1716,125356406595756),(1717,12148007059),(1718,8892339553209232359576),(1719,1080962878159519856),(1720,9150512885652569923662),(1722,12148146333),(1723,981883686357368922),(1724,9150422813660022513722),(1725,337600321473339662165178333821687157743638),(1726,7140022261010161706786314215211100),(1727,810742502202146832),(1729,1135043455740551257),(1730,7140032177226189380179675566579806),(1731,1134986274088935439),(1732,138555110080631),(1733,1135024764042879065),(1734,5801145523940860015696976453779471),(1735,5801145523941118382712246482755610),(1736,72846488427326089177825432),(1737,708177872398634408822450806815),(1738,7140022271288023457899419850752092),(1739,1035947775424913498),(1740,138553901113431),(1741,138553901891703),(1742,8043708236831480209423),(1743,34564126666144085428396973040655917081),(1744,34396370831546227900329776269561683993),(1745,34396370831547134816059923024119586841),(1746,1135044011537268886),(1747,139104865665143),(1748,2393579375478568019171529680166926),(1749,316948317538137043439995969598),(1751,1135026965347295259),(1752,9187577558973267239080),(1755,554663634903214270676642988176),(1757,8966158069548157657238),(1758,10552672637127211859982),(1760,2810231489353669975345514856229395265065574422),(1761,8117414155483744403483),(1762,136905507004631),(1764,75264672216062556972400838),(1766,9298167940976811344081),(1767,594278925381386024572964503696),(1769,5801308944721869864794707848323094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1314897 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fc42f0c7e50909 0x195c03d8ab701f6 0x19ec4bc895b100a 0x8d40e981ef1496) (w 0x26542c5848d03aa 0x14dc02484a1094a 0x130a024c0650246 0x19ec22c83571916)) (q (w 0x165404581550532 0x2dac5a744a197d2 0x6bc1738cc70586 0x9943488537131a) (w 0x257c07d8dc10b17 0x48c032855b0942 0x2654024868f0a6e 0x1e141238a228cfb))) (q (q (w 0xad464f8d8505ce 0x12844ca82990b16 0x260629b868f0ab6 0x26024e9c08517f1) (w 0x156c250895f0cfa 0x48c02480650d1e 0x1a3c617467d8a6e 0x300c51c49818092)) (q (w 0xa6413882b50a16 0x19f44af858b1302 0x12842688995046a 0x124032868f0ab6) (w 0x307a2c5c5370246 0x2d6a33ecabb18d6 0xc34001802b0996 0x1cd451c81dd060e)))) (q (q (q (w 0x2e6c6358271075e 0x9c451e47358cfa 0x2dae5cd8c6b167f 0x10165ef84051291) (w 0x12411a858b16d5 0xebc26a898c8b17 0x20dc0a088e489ab 0x26a40c8818d010a)) (q (w 0x1a4466385410f0a 0x14dc07d8b89035e 0x3b44814b6b932a 0x263467482470fea) (w 0x16042bd827709aa 0x2aec6d28299043e 0xe9c1d58dc2979f 0x106c1638b6901ee))) (q (q (w 0x2dd40dc83d31586 0x2f0a07bc5371b9e 0xbcc626830f173e 0x1bc1e783d107f2) (w 0x15043c289a90322 0x45c07b81af198e 0x32c34889090666 0x156c5e780fb16d6)) (q (w 0x14dc11a8abb0d1e 0x25bc4aa40f7932a 0x331c5a7865111e2 0x14dc0d7869112be) (w 0x3dc4ca80fb1712 0x1242c5812309a2 0x2bec17343ab80ca 0x1e141638a2107f3))))) (q (q (q (q (w 0x327c23885450372 0x264a4b7c9950a6e 0x24e449a83df0ca2 0x25bc26a8a4311d2) (w 0x1241d589950532 0xeae2c5812300ca 0x24224b7c5670afd 0x2dae347855b00c6)) (q (w 0x1a3c2ad80a51211 0x48c07b83ab16d6 0x162c024806509a2 0xc141b18c5481ef) (w 0x2e6c13886110b4a 0x2cfc0e584d48757 0x26b44ef846d1736 0x3dc11a83ab080a))) (q (q (w 0x12403289950b16 0x162e0e2863681ef 0x2d3c5b5c691198d 0x98c17382c70a6e) (w 0x26540ea858b080a 0x25543288956979f 0x301e61588f297d3 0x307e4aa86571289)) (q (w 0x71c615c1c51761 0x2f3e5e781d5038f 0xa640f582b505cd 0xb9c1638b6a985f) (w 0x2adc03d880704c2 0x10145a7853701f6 0x26540ea8bcf185e 0x3de032804901ee)))) (q (q (q (w 0x6bc07d87471b09 0x2fe46658c6b043e 0x333449e8d71010a 0x1a3c4a881230d22) (w 0x26042444747894a 0x34ac3a383331636 0x1a3c348855b0942 0x12409189950a6e)) (q (w 0x128603280f7091a 0x8d4250867d1b05 0x128607b80490246 0x2aec0e7864518d9) (w 0x60a3a3c6790cf6 0x117422f81b902ba 0x2634326825d0456 0x27d43a381c9058a))) (q (q (w 0x1a444848337022e 0x60e24686790a6e 0x2e742d7845f1b6d 0xa6410f84d50572) (w 0x14dc55d86790306 0x1940918d83091a 0x60e26880f70092 0xccc5e18453184d)) (q (w 0x60c1d58d8289ab 0x19409182350942 0x360a024c0f70092 0x3dc03281230b16) (w 0x31646c141838092 0x34044a744a1891a 0x12840e38d828b5f 0x19407b80490306)))))) (q (q (q (q (q (w 0xb4c60140498246 0x3de2db880480cb 0x359c17381af048e 0x32e445d8ae7122e) (w 0x225c3344183846a 0x150427786a30c5e 0x1bd4378897f0ef2 0x91c2fe8dd30dde)) (q (w 0x14dc6b682e7035e 0x1604341858f132a 0xb3c0e741c78b3a 0x26540328183038e) (w 0x159c34181d50b1e 0x1b4c56341838b3a 0x12866bd8d4c838f 0x19fc34080fb0305))) (q (q (w 0x1a8c00585148307 0xa3c6998d6d0bfa 0x76c167827305ce 0x159c0328299039e) (w 0x142a28ac59d0b2e 0x60c28a45b79636 0x374a0c1c53703aa 0xb3c17382650d06)) (q (w 0x145607d80d904fa 0x2e6c13181ef0c11 0x26b45148515046a 0xf4c2c78405132a) (w 0x1a8c2fe859c8a2b 0x1bbe16782e7051e 0x1d1e13181ef10dd 0x1bbc13e800503ba)))) (q (q (q (w 0x264c27785150532 0x8d40c18405169e 0x12433f858f132a 0x124342812309a2) (w 0x6bc1238d488307 0x33342c78d6d05ce 0x14dc0ea86831972 0x1456340858f12a2)) (q (w 0x1f042bb8c2118ed 0x16e42da839505f6 0x1f6c57b87b71622 0x25e420285530fb2) (w 0x2b9c33f895b0a2a 0x12344ca82351af2 0x24ec46d85371a56 0x1a142c7868112a2))) (q (q (w 0x60c24e84a3094a 0x20da0c1c0490246 0x26ac1ef88e508ce 0x33ec0a988e48a2b) (w 0x26540c8818d010a 0x225e16981ce90df 0x15143c28a21047d 0x238c0fd808507be)) (q (w 0x260648188a91202 0x243a1ffc3ff1ba5 0x2122563c84108ce 0x23cc4ab891713ce) (w 0x122c1ab84ca93cf 0x18ec6784b6b890a 0x2f3e2c181c6973b 0x300e5cd81eb05cd))))) (q (q (q (q (w 0x301a610c67f0091 0x1a0c28a4c2f87be 0x1bc43bc85410a8a 0x2e244ca81af1926) (w 0x2fa46534c3f81f6 0x30bc2a24c5591de 0x1bc45148779135a 0x122617c86f18aa)) (q (w 0x1fd261fc183187e 0x91c41c87e1035e 0x2b4c47b82e708ce 0x2fca62ac8a91202) (w 0x3d2636c43f0876 0xb3c6e78295035e 0x2c4c17989a29917 0x225c1734c978666))) (q (q (w 0x325c0378aa9048e 0x2f0c6e484a91916 0xccc08b829718da 0x265429b8abb18aa) (w 0x156c11a868301f6 0x128244bc1d50d02 0x26540ea889700c6 0x30fc340855b01f6)) (q (w 0x60c02484d10246 0x14542a244a19842 0x6bc37887790a82 0x14564ca8b8910de) (w 0x38431381e5087d 0x1a412e81b883cb 0x1a6406e80d305ce 0x315c33b827d039e)))) (q (q (q (w 0x12142458c4d0af6 0xa640ea868303ca 0x2604034ca531576 0x48c4ca85370d02) (w 0x60c610804909a2 0x36ac47146f18942 0x1144351486f9206 0x10fc0e482cf0bc6)) (q (w 0x384313827d1792 0x7241678d42912f 0x7c06e8db69713 0x115c5c4827d039e) (w 0xc34184845908b6 0x754340848516d6 0x225a00fc1db0532 0xa64378801f0d06))) (q (q (w 0x30840918537046a 0x12434089810942 0x7e4ca84d10306 0x305a378c995185d) (w 0x91c56a49819452 0x1ccc17381fb0e4e 0x22a4569890111ee 0x1a0c340899500d2)) (q (w 0x1a614c826903aa 0x29456981e302c1 0x156c4ca81d500d2 0x128400f87338d02) (w 0x308426881230a6e 0x304a00fc1830092 0xb9c6138247130a 0x1a434c80fb0af6))))))) (q (q (q (q (q (q (w 0x19ec33c86410d06 0x63a034c48d0a6e 0x28a439e8191161e 0x2704443871306da) (w 0x2141ef82e7048e 0x220449d8ae712a2 0x35e46b88cb911b6 0x14dc0ea806912f6)) (q (w 0x8d43408123132a 0x1a625284a3093a 0x91c12e87e10fe9 0x240447b8a3905ce) (w 0x190c26a86991152 0x75434186810cf2 0xdb40318d2a86db 0x1a042ad81d50e66))) (q (q (w 0x14dc00f8069091a 0x60c02484d10246 0x2acc437401f9842 0xa640f289b880d3) (w 0xdb6341851501f6 0x3ec14c88971371 0xdb434086830de2 0x36ac6b7436d8a6e)) (q (w 0xdb403444a18dd6 0x1413e4069932a 0x7bc1b6c1dd1736 0x145633d86790c86) (w 0x26b407d89e30e0d 0x10140428ca707be 0x14dc4bd8d2b1ae2 0x1a42468515091a)))) (q (q (q (w 0x13440918995046a 0x7c61081830092 0x2c4406f8d0880d3 0x1f6c4c9855315ee) (w 0x240c45489010fb2 0x37e4828ab311fe 0x2e6c6d8864304f9 0x7ac34c82e68de3)) (q (w 0x1bc4399ccf10e0f 0x1e8c2ee46f1822e 0x22e448a88470f47 0x21043d1890e90df) (w 0x16bc43786571166 0x1e8e437894e8b5f 0x1b140808083156d 0xbbc2ae84450e7a))) (q (q (w 0x1e8c30d861d037e 0x1043db89ab07d2 0x16bc3ec8993169e 0x7ac17382bd05aa) (w 0x2c9406081dd0d06 0x190c313839104fa 0x9a46788c4d0c5e 0x37c378829914a6)) (q (w 0x8d455d85150d02 0x53409e88328083 0x25a44b3844b0e7a 0x157c1f485831912) (w 0x20c6b389ab158e 0xffc5f08ab7035e 0x1f6c58886d30f8e 0x4f64c98b4f0732))))) (q (q (q (q (w 0x1df40dfccdf1155 0xf3415e82d500de 0x240f5838f05ce 0x2dac5f881dd0612) (w 0xa641348897164a 0xf4c341813d01f6 0x1a0406f8993169e 0x10420282350a6e)) (q (w 0x20c0a640418246 0x121407d8be1156e 0x1cf43e18c77083a 0x34242dc83950e62) (w 0x1f642a98af70f6e 0x220449d8ae712a2 0x25e4202895b11b6 0x14543408d2b1af2))) (q (q (w 0x123424e84a3094a 0x8d409185370082 0x2654610801f00d2 0x1a140c1804909a2) (w 0x106436801f8092 0x70c13185990751 0x172c64f89c28093 0x2d144da4069846a)) (q (w 0x219c4ca85cb0fd6 0x2d3c30a87208107 0x1e9c27a8b790a82 0x216c04181af105e) (w 0x7ec2c789950d06 0x21a4428868110ca 0x37e020867f003e 0x19e442c868318dd)))) (q (q (q (w 0x37c24684970cf6 0x37e020801f0cfe 0x13d4091c68310b5 0x5360d7882f027b) (w 0x264c5a783ef0fd6 0x21a428a8657091a 0x219c06f88630cfe 0x7c4ca82350b1e)) (q (w 0x19fc02040df8082 0x17f431786a28307 0x160416782e70cd2 0xbbe032859d1976) (w 0x13bc177814d0105 0x21440fd84a5169e 0x21a432886d30f8e 0x21944ca80df10d6))) (q (q (w 0x75400f80410d02 0xfa426440838306 0x2d3c64487c707ca 0x160c32986d30f32) (w 0x32ec3778b9a829b 0x7bc30542ef80ca 0x1724177826307cb 0x1a044328aa31a12)) (q (w 0xbbe4318851046a 0x7040fa824b17d5 0x18c4319829d0e62 0x160c64483e9038e) (w 0x13bc1cc82ef10ce 0x214c3cc8b4f07a6 0x1294020885f109a 0x21a43ec8af70e02)))))) (q (q (q (q (q (w 0x194c4ca88510306 0x37c435808310c6 0x162c33e401f803e 0x37e0f783aa8107) (w 0x7e00f86850081 0x1245d6863f1479 0x10634385950116 0x26d20c1c01f1059)) (q (w 0x1ffc09f807b1312 0x26d20fac8b51086 0x201c0fd807b102a 0x6cc4ac81f5117a) (w 0x26540d682e7048e 0x1ec127835483eb 0x22f44258807027e 0x254c0d681b30497))) (q (q (w 0x60c0fa82bd12b2 0x1064ca80410d0e 0xa6014847f160d 0x3ec1588dbb1a5d) (w 0x1e144d48dd31432 0x1a246638541169e 0x6b402089950a6e 0xbbe17382470366)) (q (w 0x9a46dd85dd1979 0x1b4450c81110562 0x15045a787851352 0x265429b81ad198e) (w 0xbbc4a982bd0082 0x10634486870306 0x1ec4da824f148d 0x8b6116826685df)))) (q (q (q (w 0x19ec6d281351059 0x196460c43ff8b2a 0x265450489c68897 0x256417788068993) (w 0x13460c189950366 0xffe020801f07fe 0x22aa2aecc9f1a25 0x63c39588330282)) (q (w 0x142c2648a8700f6 0x26a46e980fb0aba 0x6b466385410f0a 0xffc4ca8537046a) (w 0x7c020868d105a 0x134400f882d0366 0x19ec09a8da487ff 0x194437c44d18b2a))) (q (q (w 0x201c4ae813f00f6 0x16664af88bd1096 0x20b426881ad0366 0x106020801f132a) (w 0x25640d989950495 0x6b40fa82bd12a6 0x7c1ff8041105a 0x42e0858b488083)) (q (w 0x1ea41de8c2d0bf1 0x8f4389870b13c6 0x294603808507be 0x7d65a88be90222) (w 0x91c37986c905cd 0x54c0fd87e11396 0x332c4e98d708497 0x92c3f381af1636))))) (q (q (q (q (w 0x2044412881b1a56 0x12121ffc9950a6e 0x44415885af8c56 0x125432a89168c2b) (w 0x92c45446558a6e 0x1b2648087f511ee 0x6cc0d686150caa 0x2654343868907fe)) (q (w 0x1042468c11003e 0x444285855c87ff 0x19544d688c11452 0x30440d68995046a) (w 0x20b46c481b3091a 0x1234608801f0d1a 0x30da285c3ff0082 0x6ac2428035085e))) (q (q (w 0x24220d5c111066e 0x6ac4af855d892a 0x1a4c0c181b3035a 0xffc0ea850b0ab6) (w 0x6ae020848d1822 0x288403d824f0479 0xa4417343ff8e02 0xa3409b450b99e6)) (q (w 0x2462146c27d006a 0x1a2429b8cc708ca 0x265441681ad08cb 0x18566e28909003e) (w 0x2adc55484690fe5 0x4dc64f847101f6 0x2b0c01a8b751212 0x76c2bd848708be)))) (q (q (q (w 0x8d429b850b0c9a 0x20b433d859b0cf2 0x6ac020848d18b2 0x6cc30a8995003e) (w 0x30da0d5c01f105a 0x75419881ad006a 0xcdc24284890862 0x125441689090222)) (q (w 0x60a234c48d12be 0x10400f84690366 0x38414644698356 0xcdc24484850662) (w 0x125448481110562 0x754246895f105a 0xa340d9882c851b 0x7c02081ab08d2))) (q (q (w 0x329451187b28083 0x7c457041ab849e 0x2aec5d8428d8386 0x11a62c18aee8663) (w 0xf6088803d1371 0x257a243c02b03b9 0x1ec6254615892a 0x1bc60d681828cab)) (q (w 0x12d401e86270cf1 0x1194484403d9736 0x8d40c18995007a 0xb9a01ec0410de2) (w 0x28f40e5825f1a36 0x8d45cd803d04ea 0x11a440344658082 0x1b4c3d4846512b2)))))))) (q (q (q (q (q (q (q (w 0x265401e895f0ca6 0x1bc457480411296 0x99a01ec1830366 0xa2c33b82e713b2) (w 0x2e6c1b6828f0392 0xf4020823515d2 0xf44ca85990de2 0xf60c181b30de2)) (q (w 0x21b2020c4b5069d 0x25cc3f3403d807a 0xb5417381af048e 0x20940fd87011442) (w 0x19fc41486810ca2 0x265440588111056 0xd3e01e858f003e 0x19ea232c67f0079))) (q (q (w 0x8f4246870b0c92 0xbbe1f7807b05de 0xbbc415865107fd 0x91c3f384651052) (w 0x202c4ca82e7035e 0xb540d6834f104e 0x206a177c01f007a 0x20a41a7c683125e)) (q (w 0x26542c7882b0cfe 0x204c406881f007a 0x7c17788091016 0x12a464b8b6c8b33) (w 0x19b43218679091a 0xb9c0dc80b904ba 0x208401e89950a6e 0x20642cc82ef1016)))) (q (q (q (w 0x195c41181d50cb2 0x1666232801f1052 0x166416982cf0cd9 0xf432b882303aa) (w 0x166600f84651052 0xacc0fd86811049 0x3ec368829904d2 0x26542cc8be10e02)) (q (w 0xbbc404813f007a 0x166600f88111016 0x20a42cc834f1055 0x207c01e899508ca) (w 0xbbc4048813101a 0x3b200fc01f1016 0x1a0c48b434f849e 0x22ec402824b0b33))) (q (q (w 0x163c0d9868118b6 0x13d448a424b8bd2 0x1b22225c44b0cb2 0x1926605844b0366) (w 0x44402080a513cd 0x1a042ad86830c92 0x2aac41d424b8496 0x21ec488464996de)) (q (w 0x9a45c181fb0d93 0x192407d81870532 0x28a417786830e56 0x119401e8681135a) (w 0x1a0c45546f1932a 0x20cc45c84430df3 0x1bc443888af1146 0xbbc00f84650496))))) (q (q (q (q (w 0x1452125c995007a 0x1bc62028ab3096a 0xaca390c6810079 0x7ec0c380fb1612) (w 0x22aa0c3c72b0c92 0x228c41988b90886 0x1b240c38871115e 0x1c0436889ad1452)) (q (w 0x265417786c98d06 0x7c232824b0de2 0x92e3908235007a 0x1bc04285ff180d) (w 0xacc3938a03047e 0xac40fd813f04d2 0x22e44a788470222 0x19743288b511272))) (q (q (w 0xf44ca86810d92 0x92c232801f05de 0xbbc364803c8efb 0x1df45ef89950e42) (w 0x29c2125c4650496 0x1a0c42d84f50f4e 0x21a432c89ad0ee6 0x265402088590cfe)) (q (w 0xbbc4178851003e 0x2162364c24b007a 0xda4212885713fa 0x2f8c26c86011a06) (w 0x216c17384f50f4e 0x32ec341859d059e 0xbbc417885100ca 0x265443289ad0ee6)))) (q (q (q (w 0x1c86125803d0d02 0x27923bec1b300d1 0x2a745f1823f07a6 0x1df4341885b09ea) (w 0x19443808a210e42 0x21ac33f886903aa 0x1a0443281fb0d92 0x214400f803d132a)) (q (w 0x1b26177824b105e 0x1454246813d169d 0x1eb42ce413d8de2 0x1f6c58886811546) (w 0x1b2443184650de2 0x8d44ca803d003e 0x11a443545158496 0x219c3b2813d0f52))) (q (q (w 0x119428a886310d2 0x20bc0d987eb0d92 0xf4177801f0496 0x242200fc995046a) (w 0x265460586910896 0xf6020801f035a 0x257442584431231 0x1a4444188df127e)) (q (w 0x7c4ca81ad007a 0x263412381f4807b 0x1a2c01e895e8083 0x7a01ec01f0306) (w 0x30ac1d5413d8d16 0x7c11a8abb0106 0x110c348891683eb 0x24ec202895b1092)))))) (q (q (q (q (q (w 0x4f40fa88db1102 0x60c00f8995035a 0x31ac020403d807a 0x2d4449c8111043e) (w 0x1a2c2ad89950ca2 0x1a3c01e865d0306 0x327c57d4041803e 0xad40d9833305ce)) (q (w 0x230408882b10912 0x2d3c510848d092a 0x197434589950e02 0x14dc3488cc7007a) (w 0x10400f8183035a 0xac5bf82e68083 0x4441588489056a 0x2d3c24684951182))) (q (q (w 0x14dc11a8691198e 0x7c0c181ad132a 0x1974020813d080a 0x11bc484403d807a) (w 0x8ea020c6d30ef2 0x20fc0e7413d93aa 0x7d620689928307 0x19742ae824b880a)) (q (w 0x7c342803c85df 0x7e00f868510da 0x18f4261403d833e 0x30440458dc50346) (w 0xc345b543ab8d0e 0xa6413a862b039e 0x28645a7440d823a 0x110e29b8cc71a56)))) (q (q (q (w 0xa645d6862b177d 0x110a225c11d081a 0x1242258689007a 0x14dc1d5801f0d0e) (w 0x112e00988bc8757 0x196c48043ab8756 0x1fc56f44659286 0x22cc3fe88eb08df)) (q (w 0x1fd423788e28a2b 0x11be28a865b1152 0x119459d85dd0189 0x12a45298c86818b) (w 0x1b44062811d1372 0xf4c3ea85430f0a 0x18ac3038cc70cf2 0xaf411886890c4a))) (q (q (w 0x2aec38b825f05ce 0x9d413485370cba 0x8d4343819f1602 0x179a062c01f0756) (w 0x5ce001802302e6 0x4744dc843503ba 0x10221acbd508c6 0x103221ac435136e)) (q (w 0x1a242d38443175a 0x8d40628435191a 0x7c1d5819f0a6e 0x10360e18ae2818b) (w 0x9d4206844b0189 0x8d41d5819f1602 0x16ec0aa40c5803e 0x130c1ae835715fe))))) (q (q (q (q (w 0x22c6d28459023a 0x1cea1abcc110b2a 0xf44259809301de 0x2d3a1d5c4770622) (w 0x331c206cb511a56 0x14dc00f83570d1a 0x12ce03f8806886b 0x9f4004828915b9)) (q (w 0x91c17388fd0513 0x1e1451084b3047a 0x76c11a8d7d180e 0xa6429b8cc7003e) (w 0x113c0708b3c8967 0x14561998b730912 0x14546be84b31321 0x10d408e829914a6))) (q (q (w 0xd5c346819f198e 0x112c29b801f018a 0x116423f84c286af 0x5540d18da5086b) (w 0x156c60885950116 0xbcc1c4800e8b77 0x24c178800e8bcf 0x18ae2f383cd0792)) (q (w 0x91c1c08d4b061d 0x38411e846109da 0xa64325806f01a6 0x58c0898d6b0336) (w 0xf4c277862b001a 0x264c5a78a2106ce 0x34ac26287010082 0x1a4c0ed803316a2)))) (q (q (q (w 0xd5c2dd801f03aa 0xfe2019c537018a 0x9f2020ca210516 0x7545b984e7086e) (w 0x10438040d388c6 0x28c0048d8904fa 0x34a40cd806f01a6 0xcc08e829914a6)) (q (w 0x7c34981db046a 0x14dc06283570b76 0x2044dc40338896 0x2d3a020c11d03ca) (w 0x34e5598537198e 0x22a45798a69114d 0x1fbc45988b91156 0x297c02080d30026))) (q (q (w 0x123430085410ef2 0x331c17386790cee 0x35ac0cf828b1562 0x8d42c5836d1736) (w 0xcc062801f0a6e 0x34ac06940418d1a 0x35ac0b940d38a6e 0x58e231836d03ba)) (q (w 0x2b940b1844b01a5 0x8d43468041033e 0x10601980c5003e 0x34e04081190c55) (w 0x2ca20b1cd571325 0x5ce08e89b915f2 0x22a4453807f19d5 0x58c00987ef1166))))))) (q (q (q (q (q (q (w 0x1a4c06981731566 0x19e433b848d0c02 0xa2c173828f1ad6 0x67c5808ae506da) (w 0x58a0b9c01f046a 0x360c4c943579b06 0xd5c34980d307a6 0x35ac0b9844b080a)) (q (w 0x8d40cf8ae506da 0xcc02080c5003e 0x256403f8a808067 0x2884403841111ea) (w 0x10623885450f0a 0x31641384971205 0x34e3f483ef1089 0x10444ac824f046d))) (q (q (w 0x11b43c28a21100e 0xd9e69d890082e7 0x1a1c6e28d8b02e5 0x47431441738066) (w 0xfe600f86890886 0x34ac08e85af0531 0x5cc1fc8041091a 0x1a1c019801f0a6e)) (q (w 0x240a0b9c44b007a 0x20e21fcc9450cb6 0x22a2221c8410cb6 0x102236c811092e) (w 0x7c11a8b011482 0x256432d8d5c8083 0x131640389091296 0x26fc0ee44e79b16)))) (q (q (q (w 0x4746788627164a 0x9d4019804109ce 0x5cc11a803d1602 0x1f12020c687003e) (w 0x252c4ac824f0ca6 0x104403841112be 0x112c34381730066 0x36940f28bbe8083)) (q (w 0x25720b9c11d0532 0x24245a781e58cb2 0x5cc6c58537198e 0x5ce01e8041003e) (w 0x294c28a84b306ad 0x10400f811d0532 0x10343468173007a 0x14dc3468cc702e6))) (q (q (w 0xb9a0b9c03d0082 0xcc45808cf30516 0x129423487e686af 0x257c4bc897b0d9a) (w 0xd5c202824b0d62 0x14dc11a817306af 0xf40208033003e 0x1844285867682e7)) (q (w 0x201c1a78958881b 0x114c6e48d8a88d3 0x19e4285864d0af6 0x10342c08469091a) (w 0x112c0b9855b046a 0x1e620b9c0410066 0x25744ac83ef0ca2 0x5cc6c1880712be))))) (q (q (q (q (w 0xd5c01980410896 0xcc020803d0896 0xce00f8537046a 0xf64ac8d0f08d1) (w 0x69400f81a70065 0x1a3c2dd4033803e 0x1d9c4f940418106 0x44c07d873b09d2)) (q (w 0x201403f88f282e7 0x12ce3c8880286af 0x12cc3b38b030fe9 0xeac48444e79b3a) (w 0x15411c84e7076a 0xb9c15d824703e6 0x28845a882710586 0x15043bc87630f0a))) (q (q (w 0x5cc0ca811301f6 0x6940208d2b0232 0x1a2c348819f198e 0x7c11a85370066) (w 0xa142c28d768757 0x14563368cb31472 0x1d8c0ea80fb0756 0x10469585410ef2)) (q (w 0x331c11a868b034a 0x7c0cf85370d22 0x87a1d5c03318d6 0xcc63583ab1282) (w 0xc3421f8b6a8757 0x31ac14c821f04ee 0xeac08e830d8d22 0x7c34581a50082)))) (q (q (q (w 0xeae11a85370066 0x205c439804311c9 0x2a5418d88ed11e2 0xba65d3847705d2) (w 0x240447b8cc111c5 0x139c17487f51072 0x1de43da876f0ec6 0x6c05b42e98a82)) (q (w 0x2de08e82988037 0xab2086c10d0cc5 0x4c15742ad8026 0xace00982b2855f) (w 0xaaa154c0130551 0x4c17142ab8026 0x139e1838c4085c7 0x28fa2d7c0131381))) (q (q (w 0x118c51845bb925a 0x14c62988ca28c53 0x2a12315c52d19c1 0x14a45b746638a46) (w 0x1b2617f88348a53 0x1d92378c30b12c9 0x36410947218026 0x84e0e284f281b3)) (q (w 0x1b6a279c5351309 0x1acc67a46db8b42 0x1d9e17f8a448ecb 0x162a1aac01306a9) (w 0x352c557458b8b1e 0x2a622780a88efb 0x18e2227c0130e55 0x348c2e54639860a)))))) (q (q (q (q (q (w 0x9be2b0826e8e57 0x5fa3c8c0131705 0x1adc076417f8392 0x14ae29589a081db) (w 0x31a233c52308cd 0x14945c240c78026 0x123e32c848e8a47 0x2c721dfc52d077d)) (q (w 0x14d437d45259576 0x1e266a587888df7 0x492021c0130085 0xbfc37841258ca2) (w 0x1e662968d028de3 0x2a2a2eec0130bb9 0xbf431c47a383ae 0x39635b80e48c73))) (q (q (w 0x15ba1d6cd4b0759 0x1acc092452d8a5a 0x1042688082824b 0x7c0d383aa8083) (w 0x98c13885148107 0xeae63582e70576 0xb941d481ef0ef9 0x1541c28ac90756)) (q (w 0xba43bc8ad90ec6 0x331c0b98b4f0a82 0xa8c635868f0d22 0x69c0cf8083080a) (w 0xcc34580411a56 0x3ec0d28537046a 0x7c08c81950332 0x5ce1f083ba8083)))) (q (q (q (w 0x772174c3050831 0x66c173802304c6 0xeae14c82b9056a 0x8d401980830082) (w 0x4741d54041803e 0x7c01980830082 0xfbc4034041846a 0x14dc695803c8107)) (q (w 0xf406f840c807b 0x10434581a5034e 0xf60198235003e 0xb0c06fc1d51479) (w 0xef447a43ab858a 0x17e42c0857f0622 0x25345de88ee8833 0x134623884191002))) (q (q (w 0x1bc268809313e9 0x142415d82970336 0x754133822303b6 0x1b341d582e7048e) (w 0x1de43bf891914be 0x34ac5a8854103ea 0x1a2c2ad81a5034e 0x67c3488cc70d1e)) (q (w 0x362c23443ab8a6e 0x7c02081a5034e 0xf41d5840d0b02 0x69c02080330d16) (w 0xa6201ec235003e 0x7c01e81950572 0x1064477403d8066 0x91c0f583bd03ba))))) (q (q (q (q (w 0xad467482e70622 0x1de43bf8a5f0d9a 0x24c238806f0ab6 0xa6413b8023001e) (w 0x27242318a1b023a 0x3c0498d85034e 0x118c50d89c90046 0xa6413b81a5034e)) (q (w 0x339431443ab823a 0x5a608e819702d2 0x9dc0b4868f0755 0x33a20b4c11d0532) (w 0x5a420683310af6 0x47414c827104ee 0xcc00f8235034e 0xcc345803d0082))) (q (q (w 0x1fdc65b8804807b 0x34e2020c8030fea 0x26ac069816987de 0xf2069cb4f1326) (w 0x34fc65a43ab8d0a 0x35dc51c8cb30306 0x22ac247853e881b 0x1de400988a91172)) (q (w 0x210a20cc541169e 0x2442234c8471a7a 0x13d448789151a6a 0x1e54455446988d2) (w 0x105c2d487631172 0x2d3c20c87790026 0x156c5a885370a82 0xf7c0fd82f8882f)))) (q (q (q (w 0x4c4c987c502c2 0x15b420b89ab037e 0x8d467981eb06da 0x5861238b510a6e) (w 0xf3c11e866906ad 0x15ec0cc8a2112fe 0xa6431787010fb6 0x1bbc35180131736)) (q (w 0x180420c84ef037e 0x167420685810bfa 0x1a0c0b0806504c6 0x67c5a883ab046a) (w 0x7c0d28d2b034e 0xf417382470a6e 0x22dc28987ee82c3 0xf4340816085f3))) (q (q (w 0x3b62c180ec82c3 0x22cc45d87ef049e 0x4c0ea8417916e 0x10665a880d3081a) (w 0x123e25080131969 0x10a20cc6830831 0x1de43b1876f0f6a 0x204445581bf0afa)) (q (w 0x22cc45c88711176 0x4c45a88a91146 0x11a2021c5371a56 0x2bdc1e983e50b92) (w 0x2d3c3ec8993037e 0x14dc6958b510086 0x1064172868303aa 0x34ac0b082cf05a6))))))))) (q (q (q (q (q (q (q (q (w 0x67c0d38537034a 0x6fe01e83ab003e 0xeac0df86830819 0x7c0d28d2b033e) (w 0x58416982cf0a6e 0x1a0401e4161807a 0x34e34180d2837f 0x1cca0b0c1bf02c1)) (q (w 0xf962c781bf83aa 0x1fc1dd85b10471 0x190426180cb114e 0x288452f86770cf6) (w 0xd3c3c287790b02 0x1fbc17c89b507de 0x8e629b88b5116e 0x7ec25986591201))) (q (q (w 0x1e145108237047a 0xbe600984710a8a 0xd3e1e78abf07a1 0x19dc33d86410985) (w 0x15140b489aa881b 0x8f438989df0a82 0x10342bd834f00de 0x302c17c80cb0d06)) (q (w 0x14dc11c801301a6 0x156c0d281a7033e 0xb4c17382470b1e 0xeac1f2836d039e) (w 0x58400f8abb046a 0x19643fa4169807a 0x1ea42fc83ef1006 0x7ec3e282370e16)))) (q (q (q (w 0x292c009858106ce 0x91c0b4846d018a 0x14dc0e782d305ce 0x163c0d281a71576) (w 0xf41d5816107ca 0x33cc17340c5803e 0x1a040624169859e 0x7c11a81a702d2)) (q (w 0x19fc01e81610b1e 0x4c06940c5807a 0x69c0cf8405082e 0x58600f803d0d0a) (w 0x3740708b7315b9 0x2dc06ec27d0012 0x286c08e816103b6 0x1a140d3816908c6))) (q (q (w 0x8d400f803d018a 0x198c4f68d9482c3 0xccc3418ccd09ea 0x1224242841d0716) (w 0x5842468ccb1af2 0x1a140d2819f023a 0x8d400f803d018a 0x2f9a0b0c03d0cfe)) (q (w 0x334211ccacb1796 0x34944dc42f983de 0xbe42ce434f8532 0x7c08e816106cf) (w 0x12221c5c03d018a 0x1bbc3278bc90a36 0xa640328d07039e 0x1a0c0d2819f023a))))) (q (q (q (q (w 0x16742b3867f03aa 0x14dc0b0838b0757 0x58600f80c5007a 0x374678870706d9) (w 0x286c342827d000a 0x5a408e829908c6 0x58433f81a70b1e 0x7c062803d046a)) (q (w 0xf6344890a803f 0x7c062c1a91251 0x24842e681c081bb 0xa7431886810e62) (w 0x19a41f383ed0536 0x231c2fa85f9038e 0x1f6c4bf891b10ee 0x182a0b0c6b10d9a))) (q (q (w 0x15c412383d30b02 0x1fc18d85af0a62 0x3ec58482b28717 0x1a0c485836f0296) (w 0x1c043ed86d11426 0x1a14456801303f6 0x67c41e86811242 0x23e40d28d21145e)) (q (w 0x19fc00f81a901ba 0x7c49440dd81ba 0x202403d8c3c86df 0x1a4448c43e58fd2) (w 0x4fc0a088bd081b 0x26a44368d8f07ca 0x24245a889950e02 0x10661538918882f)))) (q (q (q (w 0x6c40db81b5082d 0x2a9a20bc0dd06de 0x1fe2234cbe10d12 0x2adc234807b035e) (w 0x23e44ca881d0206 0x105c06e885d145e 0x4fc4564469803e 0x28a414c818f04f2)) (q (w 0x1ec55b89ad01f6 0x6cc0d687f9107a 0x7c517885d08d2 0x11a620b80dd132a) (w 0x64403d868b0fdd 0x1f2a250c9ad1452 0x363c09f84a10d16 0x26544d683e51452))) (q (q (w 0x6c40db81b510da 0x128606e841708d2 0x26b4514868b0991 0x37443684a1132a) (w 0x11a40db81b1082e 0x3bc09144179432 0x265443489ad0ed6 0x36441c588568247)) (q (w 0xe2e3f582470b96 0x67462e831903fd 0x1b143a5837b084a 0xe2c11d807f00e6) (w 0x2d8c68485c9072a 0x217c429884d1546 0x216440584990fd6 0x28844d6876b13c6)))))) (q (q (q (q (q (w 0x1ac43cf899b0e02 0x21940fd899510d2 0x93414e81e880e7 0x1cf40e08581068e) (w 0xafc2bf86c30d8a 0xde41b884f70582 0x17b4063831110c6 0x6740fd807309ba)) (q (w 0x216c42884250f4e 0x3fc08286830d0a 0x1c043b587730246 0x26542ad8865135a) (w 0x217c429884d082e 0x6dc3f581b1105e 0x21740da880b0932 0x21a442c886b003e))) (q (q (w 0x19fc20b868101ba 0x1a0c5534073882e 0x40c40e81ad020b 0x26b45148ab7031e) (w 0x207408180748247 0x1ec3fc81b31a56 0x23e44d6876b0246 0x1a1420b4075803e)) (q (w 0x67663f87ee8247 0xf940f4c13f0f96 0x26b451484c91b1e 0x6dc0da812303ff) (w 0x3744ca80750362 0x363a039c073082e 0x26b41f28a2903d2 0x1a044904075932a)))) (q (q (q (w 0x105c33f807281bb 0x19a039c4171b4e 0x248434288ad0026 0xdbc2c7892312c6) (w 0x48e00f823500e6 0xdbc09185ab01b9 0x4145f04123803e 0x265442e881d0206)) (q (w 0x48c0d381b3035e 0x41600f88f906de 0x2492091c10316dd 0x23e40828659181e) (w 0x1d44364105803e 0x363c0a0840c80eb 0x26b4514886d07ca 0x26540da81b70362))) (q (q (w 0x6c403a81050352 0x4140d481b5036e 0x2a2434888f680eb 0x1ec4d68a290992) (w 0x1d441c88590fea 0x6a44ca81b70362 0x1f7c6084075820a 0xc66342807483d3)) (q (w 0x21420ffc99503fd 0x19e2e5886500ce 0x6c4340831903fe 0x163c0d48995036a) (w 0x1d408281b700e6 0x7fe4f0853080eb 0x21a2033c99500cd 0x242218cc8590cb2))))) (q (q (q (q (w 0x2aa20f2c07503ca 0x40c03d8371849e 0x1964414880312aa 0x93c0fd813c8717) (w 0x240c4548a0900f6 0x1a141c587f51202 0xc640f2858f0d02 0x1cc0da81b70362)) (q (w 0x1d408281a9132a 0xe2e34588bc83cb 0x4fc51483f31011 0x7ec2d7813d0e26) (w 0xe2c403895300f6 0x93c3ff438b932a 0xabc1f2c1fb19ae 0x363c15e86f313de))) (q (q (w 0x91c3958a0f05ce 0xe2e34589950716 0xfce03d824f06a9 0x11ba1c5c38b1211) (w 0xb9c15e82311b22 0x9a413a871704be 0x197411a84651736 0x2eb40e7440d932a)) (q (w 0x103404585950c7e 0x1a2c55d838b15ca 0x6dc0d8886d0d0e 0x6d40d481e500ea) (w 0x79433f8073020a 0x1d668a88a880e7 0x13b2082c14b1095 0x1ec54441e5809e)))) (q (q (q (w 0x201c48c884b0717 0x211a206c99510da 0x21a440189150716 0x7c43084417932a) (w 0xc6c48741f1838a 0x26b4514844e88cb 0x11be1f1853088d3 0x71a250c13f0279)) (q (w 0x71e4db8baf12ee 0x12ce48084991049 0x132603981d11141 0x21b2268c14117e9) (w 0xa5c15d4513956e 0x326c0ad81650a2b 0x274120850903ae 0x65428a451b876a))) (q (q (w 0x2ef20adc1d702b6 0x2a843a489f700de 0x244671809713e6 0x146c120850902b6) (w 0x10e02188ac812f 0x6940cf8013012e 0x25c1258928812f 0x34ac0cf8cc7034e)) (q (w 0x4c0214097834a 0x228404b82e68087 0x94c51e409780e6 0x12540de415b84e2) (w 0x11c44f4807d11c6 0x2b6407d89290082 0x309402982990096 0x142415d813902da))))))) (q (q (q (q (q (q (w 0x331c12c815b0482 0xc8445c40418b26 0x22b441988ab1152 0x257c00985930082) (w 0xbbc4944041998e 0x9644af804102b7 0x14245f782988083 0x13120decb3f0482)) (q (w 0x24a40de88bd0026 0x96402081ad1a56 0x132404b82e704a6 0x22f2020c0731142) (w 0x24a417780130d22 0x2284173804104b2 0x22840ec895f00e6 0x3b4456404180e6))) (q (q (w 0x4c45b88b30fde 0x22a424a88ac812f 0x56c076c013012e 0x1a3c4af82e7048e) (w 0x1cc45082e704b2 0x1cc45081d90082 0xb9c1dc81bc8083 0x6d40d488a10992)) (q (w 0x2d1a0dec0730082 0x2424436882d027e 0x28a4425824b8026 0xbbe45e8013135a) (w 0x6c40de832196a2 0x10602081a9036a 0x6f616182c51479 0x257c0de844b02b5)))) (q (q (q (w 0x6cc0ad44c5834e 0x368a0adc44b0642 0x32d4336848f0026 0xb341688d2b101e) (w 0x56c0d68a2d0236 0x257c2628b51037a 0x132403988a103b2 0x48c436411b8082)) (q (w 0x154c2358ba282b7 0x2024405882916de 0x48c42243218932 0xbba262c82710ce) (w 0x6d40d48b51037a 0x1324020811b0362 0x10452c88a08083 0x352c036411b80e6))) (q (q (w 0xb9402080731142 0x17443be406d8236 0x58e0b18928837b 0x2d442df8245013a) (w 0xbbe0d380730dfe 0xf4c1888b4107f9 0x119c5b48b571232 0x20b445e8103027e)) (q (w 0x24a4484884b10da 0x8c40de844b05de 0x34ac1728b510efa 0x10408d806d15ca) (w 0xb341688d6885df 0x7641728d4b05de 0x46c039806d0dfe 0x170456c42ef8082))))) (q (q (q (q (w 0x42c4fa4467848a 0x75c0b18467012a 0x8c416d81bd16a2 0xd20b1c1d90efa) (w 0x1854494403586c2 0xfc57281631212 0xbbc0d981a5035a 0x46c172806d0dfe)) (q (w 0x3582036c04100e6 0x2d0417e8305157a 0x3e4304864f0b4e 0x1f429941639a96) (w 0x201c41688f507fa 0x1264177c90910da 0x2840048d6485fb 0x75c0b185bf048a))) (q (q (w 0x8c416d81bd14ce 0x46c0ec8ae50efa 0xfc00a825b015e 0x6c40da81a9036e) (w 0x106039804100da 0x218a036c095053d 0x22cc41188410246 0x131445b411b91fe)) (q (w 0x48c43541639206 0x241c41588bb1092 0x104345844a853f 0x5360a6892886c3) (w 0x1fba233c3ed0e61 0x1f9a262c8ad136a 0x13263fa87eb1b3e 0x2c442c189670299)))) (q (q (q (w 0x1b4c3e3855f0fb6 0x252c4af8d2b136e 0x22f228ac60d12b2 0x2424425882d02b6) (w 0x28a428a81b10352 0x26dc3458361135a 0x7d4494415b8082 0x7d42ae892883eb)) (q (w 0x112c4af81b50366 0x10434589b702b6 0x1cc34586ff03b2 0x34740de415b8082) (w 0x7d612d8a5915ca 0xd861d481ef0379 0xd840fa82d114b1 0x145634586ff04b6))) (q (q (w 0x1040ad868700e6 0x1a2c0ec86fe82b7 0x106020807302b6 0x21b20adc6870a29) (w 0x6dc4ca88071262 0x101400f89290352 0x6a44b189228a2b 0x93c403451b834e)) (q (w 0x7c49481b712b2 0x19a228ac8a10a2a 0x25fc059866b024e 0x32943d987ab0dc2) (w 0x1a2c28a412787c6 0x75c04886288a2b 0x286c05b82771802 0x2de28a804108c6)))))) (q (q (q (q (q (w 0x90415d815d13e9 0x6e459f81d70ba6 0xee412b825905ca 0x14fe0e88a3c82bb) (w 0x157617385418586 0xee405b804102ba 0x25b447a415d8a2a 0x25d43d48ca50bf2)) (q (w 0x343c40385530ae6 0x10144ae89531296 0xaec0b6805312b2 0x2cfc2e982430482) (w 0x95c1728691048e 0x14541dc80b70082 0x14e0ae81b1036e 0x2c403c813b159d))) (q (q (w 0x26a43708a5f0316 0x49c3d987a90c66 0x2de03e83e30bf2 0x1572093c14102ad) (w 0x14e28a83b900a6 0x4ee43385f710c5 0x14e347868b00a5 0x9c428a83b90a7d)) (q (w 0x14e02080530562 0x28ca0abc1eb06d9 0x343c6a3415d846a 0x2c444ae89531296) (w 0x112c20289590fb6 0x30542ba416d80a6 0xa2c13e829701c2 0x62e58a87da81c3)))) (q (q (q (w 0x1bfc545801f19a9 0x14c22545158026 0x15760db88068a7f 0x24a45ec856f849e) (w 0x1c0400f857d8822 0x474555886c8b53 0x1a2414c891901f6 0x57645e815d04ea)) (q (w 0x694134899f10d9 0x360c0a645b18562 0xab20a6c93f1252 0x2dbc09f80fb1612) (w 0x16c40a681a910da 0x259c38086d11352 0x16c62c187db1622 0x212c0d681b10299))) (q (q (w 0x57417382bd0b62 0x1c044d4860d117a 0x160c3ed8b1112ce 0x10429f85a9002a) (w 0x5364a5816d00a6 0x252a0aec1fb17d5 0x25640a6816d8ca6 0xf9e1f38466829b)) (q (w 0x6a443544678382 0x5344af453f80f6 0x2a2c5078930829b 0x16a63f788510dfe) (w 0xb6a2d8ccf302ad 0x3845cd81c50386 0x2002070c5b105ce 0x17064338cab178e))))) (q (q (q (q (w 0x7c2e8c1b71251 0x1f6c58886ff01c2 0x38645e80131296 0x17b64948cc71659) (w 0x260c15982c10401 0x1b0c14c870904d2 0x1c403b80fb01fa 0x21b46de882d16de)) (q (w 0x220c2f681a9036a 0x1c0436889a911be 0x212c48c814b0026 0x331c5be4201917a) (w 0x6cc0db882d1252 0x8d43468201100e 0x1de432985ab01c2 0x4c4ac894b08fa))) (q (q (w 0x25646878687117a 0x3860a680530082 0x1702100c2050489 0xb9a23ec1a9036e) (w 0x17e22d5c2d104a6 0xb3417382470106 0x1bfc0e885ab147a 0x6bc49485830066)) (q (w 0x256439087a90362 0x14c4ae894b117a 0x257c0a6868701c2 0x2940f780628067) (w 0x93c44f405398a6 0x6dc4ca8c71100e 0x194400f89290352 0x14c4ae88f51142)))) (q (q (q (w 0x104019868f0ab6 0x20e3488bf680c7 0x200438089a9178e 0x6a40db899510ce) (w 0x23bc44d801f1246 0x156c029806317d2 0x76402080330d1e 0x15f446840638066)) (q (w 0x8f2052c01f12ba 0x1c0455b8a210b96 0x15441b8850681c3 0x153424480fb01c2) (w 0x170c58983c900de 0x11a2070c33300a6 0x2574436814d8ca2 0x6dc0708c9f117a))) (q (q (w 0x29434689290352 0x7c01980410a2a 0x1bea031c0630dfe 0x18a052c13f0ca2) (w 0x18e4ac803303b2 0x201c127807b0279 0x24a4436813f036e 0x256445e884b0822)) (q (w 0x7c3438515018a 0x764031868b0dfe 0xdbc45040638066 0x18e03181b1018b) (w 0xca070c2470fc1 0xce4af806303b2 0x26b451486910819 0x3140d4803f002a)))))))) (q (q (q (q (q (w 0x1cd2031c033080a 0x6c416381ad1722 0xcc020846300c6 0x18c0db80c480c7) (w 0xb1e0d480c480c7 0x212c4368655100d 0x3140d881b7117a 0xfc37f89ad1452)) (q (w 0x18c2028033058e 0x6a40d2830c80c7 0xdbe01f830d823a 0x3ec5b285b711cd) (w 0x194460b8be10ee6 0x242c5538cc7107a 0xdc642e89251242 0x1bc2078a6d193d))) (q (q (w 0x91c6a5821e881b 0x21b455b889f01f6 0x6dc2068caf18d6 0x1a3c348830d06e2) (w 0xcc031836f003e 0x1004267430d8082 0xf7419343718666 0x1b1467c83bf0e86)) (q (w 0x16dc0a888e70f06 0x3ec07e8101031e 0x234403d8ab71352 0x242c3fc881d0ca2) (w 0x231c43b89251242 0x6bc0cf81ad10ba 0x5400f830d0362 0x118c347869106de)))) (q (q (q (w 0xcc031856d0082 0x212c625886c82a3 0x10344d68a29117a 0x2dd2186c03f036e) (w 0xc32193c3330802 0xb1c062895d0ca2 0x1bfc01980630082 0x2b5c11f406382a2)) (q (w 0x28a451088931216 0x194403d89ad0e02 0x217449287f9007e 0x6c40d7819f115a) (w 0x54437f801f00c6 0xc3a031c95f0066 0x1a3427f850109ce 0x20cc1c587ee82a3))) (q (q (w 0x32440c3830d9156 0x26b43808a290da2 0xcc0d4803f036e 0x1a240d4886d02da) (w 0x1a2c37f8687018a 0x224c01e416d80c6 0xfc32989ad1452 0x22b448f885d0ff2)) (q (w 0x5b40d881af033e 0x18c34586ff003e 0x254a01ec95f0066 0x113c37b8a0315a2) (w 0x6dc206886d117a 0xb1c01f86ff018a 0x280c56840c58d0e 0x5b603d88930dee))))) (q (q (w 0x2174490890b0ff2 0x3140d881af115a 0x7c34382c7007e 0xf434586890dfe) (w 0xf6019804100c6 0x3562031c033015e 0x27412280510b7e 0x273c4e8841314aa)) (q (w 0x6a40d382f90c12 0x144a057c25b023a 0x299c037829901f6 0x33242df81cf048a) (w 0x1df4057803f03ea 0xf412d8d4b15ca 0x18c20280410066 0x83))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9924645567924050935814),(9,516155),(10,95663820357678),(12,15532473774132925890567),(13,114910240563337),(14,13423018121),(15,70375254507567),(20,119310837670039),(25,1135043461646385246),(26,8892123369431062618246),(27,1121528813870252208),(30,1135043457217200222),(31,16174530623),(32,76171477310779762074976350),(33,337600321879096816841274747573954401206335),(34,126033247002113479417102347),(36,1135039612953878697),(38,114363102224523),(41,74962330121229603585056975),(50,16980517037),(51,39881586417956183175268474438235316254),(52,6125881973788204061160757061345310),(53,1135037413930541228),(54,8671005660219421614219),(57,117656334876719),(58,9150548933144977547322),(60,100949106390483070995275783),(64,599232499923529776281020448914),(65,8855279414280326471707),(69,136905574195431),(75,39881505382409674034981443553852907568),(82,2596448045516453055031623205232657),(84,8855450582408893153424),(85,1089999768255258822),(90,13355924648408021327914),(91,3534101947298269379931439250061663448752958169990756972342928219685699601),(99,38689980082640883326205978),(101,1121523315976560841),(102,2089335804690251633263741172465674),(103,126033542186047456325828627),(105,42041703531283659190927378998788554814),(106,1080994218402029740),(108,6936818040514165268627),(110,139103254167648),(111,138553968722092),(112,53498915531039119662899217),(113,74962256293719262833090758),(114,4169432588352093806640),(118,39881505382418138065348845784917336112),(119,12618090910408166268950),(120,124808999395466),(123,5030394144708060616257149094674463),(124,8892272009660182266008),(130,1134992874111721499),(133,12147957907),(134,87421308977176),(135,936862535235526801),(138,1835103),(141,5801338663746843266007961497813086),(145,86441664482177448642060313),(146,49782288485328854167423481603393675422240897410922861989472641030),(147,2170450587824128617940059114618894),(152,106663299440778),(153,1085466478122352670),(157,7261701873630495424845197523992606),(158,232751467506954641783671439374),(163,87420838871056),(164,132506990280785),(166,36224627257986351503490080477540507662),(167,1639371844329545772),(168,623994626103886146435678953666),(170,1121528813870399686),(171,8929260061856380625070),(172,102266326851642),(173,76171477315289413982076974),(174,1950117466483327023),(175,16979976365),(176,1551053115749424185616651715303917710458860599677284458513),(177,5801363422547628973613459480379486),(180,1139542659268198544),(182,32342123261368361206145041),(183,981886983952629915),(184,8412728724089973891266),(185,100948885029553636389298190),(189,136904768397462),(191,9335151503315196879025),(193,810742502202245148),(197,38689980127700521717579838),(206,30907471885930536722557685413817081878),(208,136905506881717),(209,9298244509318174679241),(213,316946806048740049438524973070),(222,623996742093032377854448730280),(223,139104932987049),(224,14905419600110310195234),(227,2765605501618089226942103302828853534516559928),(240,125357010673832),(241,1540145),(242,8117553796209653702795),(243,8265069165717538734161),(244,616566986015765835073474797762),(246,16242204871),(248,1135044011536818345),(255,15680196381248863199246),(256,1058442681200779406),(263,1085492867072647336),(265,1135044011537260713),(271,1040456870798917782),(275,132506453500079),(276,1121528813870096557),(278,8855504605810728960144),(281,9150670557827808231599),(284,4665494015684523987948788457373846),(293,86447494225316327482417181),(296,68917073721254765218939019),(311,33853944681719847509622818),(320,72846082653021656684552390),(321,136905372426419),(322,1116991675178483832),(324,40213325529249014334421230161650385030),(326,9298208454129453703324),(329,138550143336511),(335,5801383229588257539697857866432606),(338,113811198828682),(339,284753715345052500267926495246),(340,11584825526706189451290),(341,1414163272303001642),(342,1414163272303001626),(343,1414163272302936090),(344,14429864089),(345,1414162721943142426),(357,842272647530389643),(363,136905574187183),(364,136905506881747),(366,1135041810835923124),(367,1135044010865811636),(369,222105577046046),(372,1008923428546789520),(373,2028466290842674116885172300431366),(375,41875347351334292204376094934284566590),(381,14794739153262386675778),(382,2810206990353453234079735559809519209822011417),(390,5801308944722312811832458984415263),(396,1089988768172007454),(400,267913531156577724585854082879939564734150456843624507),(401,247614002861602096447494873094),(402,75264044999737504878420162),(403,596756922703639258236531753104),(404,12027736550504854511622),(408,9298280542513844240564),(411,127008090284167),(412,70126220951343373106135234),(413,1035941177416278150),(414,8486479672687237652682),(417,136904030486741),(418,9335137992516986142927),(421,1612398075925291106),(423,73148498557346153529507990),(424,1094501165839032494),(425,127243279833567804797796360),(426,32340979549718945017839630),(427,9150512881256066572303),(429,596757829619378413292138127536),(430,16711819465),(432,76171477306278366437310636),(435,9335169526511208947862),(437,2028466291749516073564784185065478),(438,8929260061856380600488),(440,72846304040971589140201616),(445,12175256455500821782538),(446,75264561535593716735729871),(447,12175328519691929477130),(451,1058463573800632415),(454,981897982156300426),(455,1053962173263995018),(462,1135039612953395369),(466,1139536062131331240),(468,9298244509318241452204),(469,76473708761180374061211807),(470,8892326058356624605360),(471,1026923531391565992),(476,12550791341),(490,132506990485703),(491,1135041812513841332),(493,8929151952371149840465),(498,594281947880267333963476230187),(499,122407908650548009959440401),(505,279806789858045660521390358545),(508,1080990368768385136),(510,1135033563759697991),(511,316948317538123515046175957009),(514,136355684073591),(518,596756922703639231296482697231),(520,1135035761440448555),(522,12617900203),(523,708174850526816272957429399599),(524,5111706996737213705359379518398478),(527,12617900201),(528,156546505898354161178027518096747805097990),(531,5111783788315420822729688700616904),(534,12470512451469814947858),(538,74054971570132142487961751),(540,133605160050835),(541,119861331779735),(542,1089988771796639890),(543,1089990970819895442),(544,2332724719933924086383570313297926),(545,1035945572509343772),(547,921139219294387343398426542130),(549,16912957503),(550,8855486620551492485288),(551,86446239585475346231975950),(554,8486515703133926711498),(562,8486484108109022879815),(563,18777373889420711654804180977653661713),(564,4421951569578301273708252144853006),(566,7896044216647773003834),(567,100949475365900790123339790),(568,1080977169931051089),(574,708174246322286983462194372670),(579,126457193283752),(583,326705303637966283191929257882903047290968),(589,132506990485680),(592,1906700025141555345444259867369486),(597,8634085085593119088683),(601,8634040080387332194393),(604,9335137988668561154249),(605,69521130766643865874161798),(607,136905574064281),(608,9187505488733100589209),(610,871577494365643508657777475642),(612,2386462885569034284975296553319438790999654416),(615,8301971695704533745808),(616,103668857429684919594041358),(617,1135041812513890484),(618,74055635715979087561023695),(628,87421308977238),(633,355810761995706390),(637,123314123386407213708361757),(644,103366643761299),(645,1103513862249234576),(646,136903627784393),(650,837765196793233471),(651,136904768463029),(653,1080959578751631409),(654,1135030266232520860),(655,932353984919879819),(657,871584749912737490003192111121),(658,9298280542513844240563),(659,1585329197751697487),(660,10551974491763392094230),(661,827014676888993628745944915982),(662,21269940099887020675268207708645613585),(664,12322888959833724805134),(665,292180448849430021604355809294),(668,125356876333191),(671,9150598436449947885583),(672,1135011022496981164),(680,1117025758159495184),(682,12550651934),(683,15705358563),(684,16242229475),(685,16242262243),(686,16913276944),(687,13872528070710259392600),(689,15571148995),(690,65591568229887283272237190),(695,1135030808739192879),(706,103367622207080622914215958),(708,487304456397799505032901982159140729225250),(709,136905439977641),(711,16980582641),(712,9298244509316563935374),(713,10603716638),(716,139104864895066),(718,16980517096),(721,72846377841457033391915177),(722,1080992019110232232),(723,1117020816129196200),(724,4868238871165118036161987106029626),(725,11745468573),(726,75263934283211826116313222),(727,11142315338119512449038),(728,73148867559770626410791056),(731,4888640140241947961688643570221206),(733,1035926882221416550),(738,1085481873164337325),(741,8855148803289835233310),(743,32644945066125572801159182),(744,16912621664),(745,14429864083),(749,103915527143470),(750,11585037196439035723823),(752,118761685434515),(753,1080994218401956012),(754,131957033582792),(755,986402131471908998),(767,8523422700980246069390),(775,1085495068646301872),(776,1135044011537268916),(777,21269615559050744215698446167692501023),(787,134704335896755),(789,12322906976431257542726),(795,9298280542513910939817),(796,9187564041576979701936),(804,86446239585475346231975958),(805,1135043461982863540),(806,1135041812513849524),(807,16644907207),(816,13208413757209720971362),(817,12765583798204147130397),(822,810742502202212376),(826,16711983320),(830,9187564042673940971688),(842,8929260063506050695336),(847,134706416558269),(856,1909596618668884030),(860,1819525176011653216),(861,14351864145614343323654),(862,1053941280395296874),(863,14499438098204019736582),(864,1052281375515744511888757719051),(865,14942159955973048975366),(866,15089733908562725388294),(867,15089887040847405711394),(868,8486488679886492393677),(869,1508770753335320646),(870,3481969),(871,412459450317262138592333488881874973704217),(872,3547451),(873,1860057022767808574),(874,129660319644891343849947155),(875,14315123789751604543522),(876,14499591230488700059682),(877,1121528814004224177),(878,3481873),(879,3514641),(881,14794739135668052885538),(882,126034796609696959604080660),(883,2351385),(884,3449113),(885,927840490828922958),(886,3416349),(888,8892389116998885998797),(892,139100703899706),(893,38689980015087986548097041),(894,2271877492634163252127011237855298),(895,102266259095598),(896,1945625415687847998),(897,1801510777502171232),(898,139104933011672),(901,3383599),(904,62871780463815627174445190),(906,316946806048744553038219698190),(907,98967590600824),(908,981870484633411611),(909,846851936530965895563809734663),(910,3318091),(913,316948317316762585062955171887),(917,594267439737468380210417491995),(918,3318097),(919,124804368777350),(920,14942313105852063088706),(923,711649014735487006),(924,1035908187906162790),(925,1089951383434608754),(926,15052993570294320398402),(927,1080944184179867760),(930,702641815480746012),(931,16980517033),(932,1053922586415644778),(934,111527354886069713331937294),(937,8412683685340961161351),(938,1035945575462789254),(940,1302623),(941,657604719695413264),(942,282280555275775397087943393298),(944,136901278662824),(946,13577348635934797389872),(947,8486515704233438339277),(949,3514711),(950,139104933011688),(951,3383643),(952,2842911),(953,3514715),(955,3394610777814538117142),(957,8633778846316015902747),(958,9150670557827942449320),(960,1085463729074946190),(961,8265123242997524987979),(963,32342160285471893740576790),(964,76171514199765411928866988),(966,1139547611030069417),(967,932356186829086859),(968,38689980082640332966412314),(971,1094502817254269129),(972,12765628834750780792858),(973,3023211),(974,14497276039),(977,102265185689663),(978,8633913992795529773191),(979,711654509138894875),(983,113260301639771),(984,6862891406993494630427),(987,3416435),(988,3449203),(989,1670900339920658530),(994,38689980082641982099677226),(996,68917073748282960992862402),(997,7896044219949998620695),(999,100949254004974105169363023),(1000,2842959),(1001,5111781311226121239412233716981960),(1002,38689980096170376120893502),(1003,27505239328232134907518990),(1004,1873567821649920062),(1005,1891582220159402046),(1006,5111781311226121239412233716990152),(1007,616566986015765833424005963970),(1008,32342123247851515010080785),(1009,14161199251),(1010,1728659),(1016,1085489020191482032),(1017,8855364976073895190575),(1031,1008905284121591904),(1048,1035926881885814886),(1091,1906744597028558015456429025345550),(1094,8458049558437021455910275148619795),(1097,10551947470166701629457),(1098,1085496716772638891),(1100,70727990267133884027461647),(1125,626472622171585122908373622984),(1127,34155069322977379661070353),(1128,15938563406965527789630),(1200,1094495120471548102),(1201,8264925050529462878257),(1203,1612353544764842051),(1204,1612353544764842019),(1205,1026942225639678146),(1207,127008962789574),(1208,13208413749512468447302),(1209,91276186993368266130579473),(1210,3383655),(1211,9150621011627119288416),(1212,9150621011629736509529),(1213,9150666047626010296409),(1214,23879015370797896071069710),(1215,3449209),(1216,10589007625589757820990),(1217,38689980082640883326271514),(1219,13872496542763753201752),(1221,1121529913986039987),(1222,12550799533),(1223,13355960682703672369226),(1225,38689980096170375852458046),(1226,10603716655),(1227,36574286196931022469922886),(1228,8855473062466563088465),(1229,3481959),(1230,74962256293719262832951494),(1233,68916778559838786648817806),(1234,61148828598326733016084066016172884016),(1235,8412670175645416308881),(1236,3547423),(1237,8855419025868775497821),(1238,1927611017178366014),(1239,1292567181070254094),(1240,34396370831547134816059923024119586838),(1241,417815),(1242,12987016787982040104977),(1243,136354878636151),(1245,1288079525166702606),(1246,131952737648742),(1249,747772005199160331514836926478),(1250,7637848342013284106256),(1252,118208171557006),(1254,936862535705477259),(1259,284757342233196325944452268058),(1261,7895895597313065795670),(1262,7895918079570966880271),(1263,3514721),(1264,3481935),(1265,3514703),(1269,119861130018911),(1270,2892123),(1271,3416379),(1272,2580767),(1273,981864992377716826),(1274,138548264124550),(1275,1008886590141939808),(1276,837749804301860922),(1277,2028448957264014187371642338213922),(1278,1040449725382910154),(1279,9335079445721964413122),(1280,15053002578592818323462),(1281,3481903),(1282,67705712620638843091812430),(1283,1117027414004408500),(1284,7896044218846057586715),(1285,138552827691103),(1286,117661569892447),(1287,8855274904080005603375),(1288,41875732786451682312181585703694098631),(1289,3449175),(1290,2810143),(1291,2393557092557860841794184849604630),(1294,2596440617272824533274312479211590),(1295,1364661063757054014),(1296,3547439),(1298,792729753295634571),(1299,2892119),(1300,3514655),(1301,136905573982361),(1305,138550546145326),(1306,932341891634380959),(1307,1292567181137403918),(1308,963869287847886934),(1309,14315123807345938333762),(1310,138550546104488),(1311,125356406612143),(1313,1876088),(1316,986407080079573139),(1317,1044958273214808153),(1318,292181355580764792915323568154),(1319,788217356300238987),(1320,842269348257251467),(1321,14430003350),(1323,1089994269488242784),(1324,16174776495),(1325,9187564043226247192752),(1326,232750863449850680044907839502),(1327,3383631),(1328,2892111),(1329,7158129430351393734795),(1330,3416411),(1331,132503299317935),(1333,1135044010932306022),(1334,1040449725382910094),(1335,9187528005075795230806),(1337,138550344286254),(1338,125908443971679),(1339,2744607),(1340,24181431293142290460262417),(1341,1117015863494451230),(1342,136354475286641),(1343,8929206003261447495710),(1345,264946977058585755172072562702),(1348,10551947471814895312910),(1349,102266259619903),(1350,15975236186289975017489),(1351,927837191353647150),(1352,117660831694943),(1353,70428415436174596618125454),(1355,1117012564959494239),(1356,13208413757209720971334),(1357,576949579437753854169768378502),(1358,316948316947827720632603729949),(1359,968356393055764614),(1360,927821796849270862),(1361,8929278060856559296542),(1362,8634085096041432768608),(1364,3468204084480113295374),(1365,1288079525166702614),(1366,972895731307430035),(1368,134702658117778),(1369,133056343752823),(1370,8486340030308973068315),(1371,38689980082641980958621710),(1372,136355549806721),(1373,2040037),(1374,132505715417264),(1376,72543814295617704243101838),(1378,3383659),(1380,1135037413930401964),(1382,3122240455364105195389349438561857214248787978),(1383,16616688715103144019930474951534026758),(1384,11142315339769518088206),(1385,1139528366153859158),(1388,8486466158039661658246),(1389,133605024940118),(1391,32341053341204886998867982),(1394,1135039609732145308),(1395,9150639005139001606187),(1397,8892357580805304344770),(1398,7895855044022208176175),(1400,103915594293390),(1402,109411771653779054783848495),(1403,3416427),(1404,73148498426724169733521551),(1406,124524082295753612439453713),(1410,1085491220020134095),(1413,68917073721256414755258518),(1414,1013428127551529110),(1416,3449191),(1417,1040449725315760270),(1419,14430126215),(1420,1026942225639629000),(1423,1085485721589465289),(1424,41875712501564385193265023557654118603),(1425,8412728726839155589314),(1426,968389382498336903),(1427,9187505493132019597506),(1429,8412728729038447247554),(1431,34155991790803599562948656),(1432,554662729721712285920464666768),(1433,1085491219147604166),(1434,10403102867),(1435,8892357587952331268290),(1436,13208400243661388660777),(1441,279805582297415733729370300438),(1443,10551929457416385806361),(1445,1026918033564811411),(1446,8634058125577939419334),(1447,38689980096170376120959038),(1449,84629271881429188815798289),(1450,26296350451642499535708185),(1452,623997044361407791259610415304),(1453,972895730301157514),(1454,9335174031211019157681),(1455,9335174029561080225960),(1456,2028466291749516060052333485178886),(1459,76171219020335037466517712),(1463,10551960980964509982742),(1464,10551947481162623344671),(1465,1040449725517127830),(1466,7674777888649368551568),(1467,114363102093451),(1469,9298244509318241714380),(1471,126455716888710),(1472,126456924520550),(1475,118761685926023),(1476,76473561182725833756344501),(1477,9298280541963685331113),(1478,15034179680),(1479,1914094719798665314),(1480,16174776489),(1481,69521204589670402503540930),(1482,136905574064343),(1483,1121520017039089872),(1484,28412044368901199901147150),(1485,126455783997608),(1486,1139547611231813862),(1487,136903694917843),(1488,1914087023150121055),(1489,13208413754460270772294),(1490,1121529362955043005),(1492,8265082710607321956496),(1493,15200693630821596889168),(1494,16175136941),(1497,12765561280205473407007),(1498,316948316837079686249728622609),(1499,9187577550176570228888),(1500,616563661100750440629039333570),(1501,38689869460746878073749566),(1504,9298172444576438714572),(1505,1040450275608510671),(1506,1121528814205984976),(1507,10551893428619366842385),(1509,65893320073950822701056135),(1510,10552181676589785014298),(1511,2596448046424401983006437336924216),(1512,86441553801714655652192281),(1513,7158129430352400441490),(1515,623997044324487282064988283088),(1517,13208765037980051890274),(1518,1094492920239800467),(1520,38689980082641980958654486),(1522,1049465171377447046),(1523,8486470663288824971398),(1524,1117025764601946224),(1526,264946674384368461349103288334),(1528,73148498426724169733521542),(1529,139104932790485),(1531,8855419025868774957083),(1532,264948488215860273458540945422),(1533,69521315270132641979064454),(1534,113812541137055),(1535,36573216146140614382264334),(1537,126456455119022),(1538,569518614729860658275137683650),(1540,316948316837133729447136190486),(1541,1089988768037789724),(1542,12550783022),(1544,136905372786904),(1549,1058460275534053515),(1550,87421241942158),(1551,1090003066655006832),(1553,856719797112265680849350508615),(1555,8929206035155875692742),(1556,1035947225669755014),(1560,125908511481958),(1561,8412692696942356586638),(1562,73148055839996933675016393),(1563,7969961830321113735304),(1564,9298280528218313679027),(1565,14631485535),(1569,594245071879327059109264850984),(1570,136905507012789),(1571,1026919682966642856),(1572,111829992268435379989569586),(1574,9187505488733838868674),(1575,936862535705018507),(1576,136905372664009),(1577,1044962122311327951),(1579,139104932921525),(1581,128650914431082),(1583,136903694917813),(1584,1135041812513849533),(1585,1013427025824710702),(1586,29922832695026112912244742),(1587,139104932790453),(1588,8929206035155875651785),(1589,16174768301),(1592,711647911263723535),(1593,108203214805083494590242886),(1594,1121528814004191366),(1595,921139219294387343398426804306),(1596,279806791001833873330267201553),(1597,16308986006),(1598,9298244509318241714379),(1600,1089990971155439762),(1601,1058460275534569670),(1602,136905506881749),(1604,36574286196931022201487422),(1607,128107534688406),(1608,5801348568476083368658189708673071),(1609,5801279234161443803742943219802134),(1610,544759813907237043329574289551),(1611,69823878775441777262977166),(1612,995413729444282515),(1614,11142189238979213516817),(1615,927828394320977935),(1616,1121515618052587615),(1618,111225898279992691517685777),(1620,7600896314770914394139),(1621,8855274911783164182555),(1622,12322934001327489499150),(1624,1089968428347703312),(1625,1089970077414260850),(1626,837768498281513018),(1628,1139547057851531384),(1629,810742502202261534),(1631,15436832870),(1633,9335169526511208620205),(1634,138554572284001),(1635,1135030266030686301),(1636,9150670557278186635437),(1638,9150566928848098377817),(1639,6125867118507732276264404146053134),(1641,72846340947976033335263408),(1642,102265252479034),(1643,8855491099955487432747),(1644,623994928445985477490598428826),(1645,711630868967972894),(1646,10552672619533146218510),(1651,68916704768357243050016915),(1654,1135028616763613340),(1655,1062978720112394410),(1656,136905574187238),(1657,1080963428250927248),(1659,16980074672),(1660,2596448045517486203315688227454990),(1662,136905372663977),(1663,72846193360509896266252482),(1666,74055119180119577168830658),(1667,1026915284316053651),(1668,13355929156955920621615),(1669,4908912642396202648349303235002568),(1670,86867861291024),(1672,138555109933185),(1675,856689267271199337875698573341),(1676,15975159617400802197518),(1679,9187568539678377894089),(1683,1080981022584717456),(1685,1117015867252736089),(1686,134704335896726),(1688,1121515068900982934),(1689,675620217716523094),(1691,70428415467721786926940354),(1696,11745468558),(1698,626471413208890032881357258924),(1699,13208400244761168773223),(1701,16175112368),(1703,16980025520),(1704,1139536061862871208),(1705,1139536061862895788),(1706,13208400238713586245711),(1707,1135020365459497041),(1709,70428415458710739180142726),(1711,9187577552375861838018),(1713,23021338347661456369435631926623548306756984127644),(1714,7896008191152980377734),(1716,125356406595756),(1717,12148007059),(1719,1080962878159519856),(1722,12148146333),(1723,981883686357368922),(1727,810742502202146832),(1731,1134986274088935439),(1733,1135024764042879065),(1734,5801145523940860015696976453779471),(1736,72846488427326089177825432),(1737,708177872398634408822450806815),(1739,1035947775424913498),(1740,138553901113431),(1741,138553901891703),(1744,34396370831546227900329776269561683993),(1746,1135044011537268886),(1748,2393579375478568019171529680166926),(1751,1135026965347295259),(1758,10552672637127211859982),(1766,9298167940976811344081)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1314897 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18e12d85ab06c1 0x18c2eb8d75039d 0x7443be8d4b0082 0x56c019803d04b6) (w 0x764019803d046a 0xf63428033807a 0x9a409f81fb0f21 0x20f4456892110ba)) (q (w 0x6bc0db81a71736 0x7c0ab85b1038a 0x27c1e840418dfe 0x18e178800b05e6) (w 0x102057c9c310c9 0x106173803d080a 0x247c49089771a8d 0x3162028923124a))) (q (q (w 0x5740fd872b018d 0x25341ff87fe82af 0x6dc2d4806702ae 0x1f6c58880c50352) (w 0xaf416a85150e02 0x1bfc00f80330082 0xcc340803d080a 0x19e0f58b9a8083)) (q (w 0x201409f853f0279 0x93c37f8ae71092 0x55e37f8957100a 0x106019867f0081) (w 0x3b600980ed1175 0x3b465a82471a9d 0x91c0b040ed8026 0x1fe416782e712ee)))) (q (q (q (w 0x248c4928927103a 0x34ac07680d3101e 0x26dc0d481a7034a 0x744019819f02be) (w 0xcc33f8041007a 0x3b416a841e82b7 0x10a0aec15f0372 0x10e0ae81af0d06)) (q (w 0x6cc0af81d101d9 0x2e3c3b440438086 0x154c34188ab0b0a 0x22dc2c188b51172) (w 0x6d440880ed8f96 0x22ec45488b30086 0x10401e80330026 0x22da021c15b136e))) (q (q (w 0x3684247415d898a 0x28e4407866d1326 0x132423841879976 0x277c4c989b507a6) (w 0x173423341f5935a 0x1d9414e85f90c62 0x71c3fc89771912 0x231c43b8921103a)) (q (w 0x249448f89271236 0x26dc35886cd03ea 0x26c423841c79a56 0x219c41389930206) (w 0x91c0e389031246 0x9fc0dc82d505ce 0x57c0e88d2b030e 0x26dc0ad80430066))))) (q (q (q (q (w 0xb9a0e3c03d0082 0x61c0e382cf04b2 0x10c0ad89b71a56 0x104019815f03a2) (w 0x154c3304187807a 0x7d61f689fa838f 0x1f6c58880d30189 0x203a163c033136e)) (q (w 0xbe651c8285092a 0xd8624a89a511fd 0x13ec1b7c0710d89 0x148c0c78109020e) (w 0x2014249813f0a52 0x24ec45d884910d6 0x41e483888111b6 0x41c24a83611205))) (q (q (w 0x2dbc2358570820f 0x20f442e89770aa6 0x248c492891f1242 0x91c08388ad11f2) (w 0xb1c17c82cf05ce 0x56c0c381b3035a 0x2c444d689df1452 0x10c35886cd0fb6)) (q (w 0xcc0af81d1136e 0x11d2083c03d0082 0x1dac514864914fe 0x424081813a8213) (w 0x3b6514811b01da 0x1fd431885cd03e9 0xa7407689051202 0x58c2c1896912ce)))) (q (q (q (w 0xe6c1438a290236 0x20a468b881a81db 0x3b440c88091022 0x1a0c2e486a309de) (w 0x91c17287650bf2 0x46c2c181b70ee6 0x6d451481b102c6 0x48c33640ed8c5e)) (q (w 0x2b4c65d8183196a 0x3b45e74109859e 0x1f6c588897f130e 0xb9c12387650ac2) (w 0x58c0af81d10212 0x6c408d86b10d9a 0x3b64d68a29036a 0x127c5d181010645))) (q (q (w 0x20642a98b6f194a 0x241442c88390fea 0x1d425983490642 0x17e42b0839b01da) (w 0x42417382470eca 0x58c14f811b0b06 0x41c0d881b5036e 0x104019815f03a2)) (q (w 0x2c444d68a2902b6 0x10c35886cd0fb6 0xcc34089b7007a 0x3b626885848087) (w 0x10e019867f0085 0x25e1238259012d 0x353c083c15f1969 0xcc00988bb012e)))))) (q (q (q (q (q (w 0x25e020803d03a2 0x4260d3819f01a5 0x20c465981c70d79 0x10143ed8b1102be) (w 0x1a0c27a89168237 0x26d440281af1092 0x26b44ef8927169e 0xcc08480c48247)) (q (w 0x5c1914109880a 0x154c2788aab0ae2 0x1ffc3fb87eb0b06 0xf7c1f489991962) (w 0x2d3c4c989b50732 0x2c444d689df1452 0x5e3ed897f0abe 0x1fe44bb81611249))) (q (q (w 0x2c440848017103a 0x9640ae82470fb6 0x353c34189ad13be 0x25c20281230236) (w 0x104231803d03a2 0x312084c0330086 0x1a0c08481a5002e 0x46c6a7825902ba)) (q (w 0x277c01e81d108c6 0x48c3ed8b11135a 0x1040218405012e 0x3f41b740178066) (w 0x2aac4dd873d0202 0x244c433882709e2 0x1a0c1f5819f035a 0x353c12c880101a6)))) (q (q (q (w 0xe64514815f1ade 0x4c5a78993135a 0x235449988b71246 0x10140e8801710fa) (w 0xcc0208681007a 0x187a00bc0330cfe 0x1214134841d0f76 0x154c2c181110562)) (q (w 0x22e445988b51022 0xc442a98970812f 0x12241888a98818b 0x2092084c11101a7) (w 0x160c08488291a8e 0x1f6c58884a5091a 0x1a0c48741098026 0x6b44cc8841153a))) (q (q (w 0x25c08489790366 0x101400b848d094a 0xf401980430d02 0x426341890a812f) (w 0x3ec08e885d1556 0x15c418884890237 0x26b43ed8a291622 0x25dc49280130aa6)) (q (w 0x25c456891f1242 0x1a042028017091a 0x25e01e80330086 0x1f543e084fd05f5) (w 0xfbc24e84a318ee 0x2014424882b083a 0x69c0cf81a5090a 0x24ec46d848d023a))))) (q (q (q (q (w 0x1222091c7d90f6e 0x1a0c666415b8696 0x56c07d81111556 0x28a4588812310d6) (w 0x154c00989ad0fb6 0x256c4a888bb124e 0xf420280971292 0x123401980430d02)) (q (w 0x27b43cc4097802e 0x48e0a584f50a4e 0x25e019867f012d 0xc445dd867f12a9) (w 0x25ec00981110912 0x12344a2894d116e 0x1a0401e8017012e 0x15ca00bc0330086))) (q (q (w 0x160c33887c712ea 0x5fc3238170812f 0x57663489ff0a9e 0x2dc07e81010249) (w 0x1a0c0ae88a707c6 0x57c65a8d4f048e 0x160c0e88097053a 0x228c45788a51162)) (q (w 0x22d445c855310e2 0x177c35140978d02 0x2de65a8a0705a6 0x45c23f89cd001d) (w 0x90c6274125823e 0x4943d18b4b153e 0x1f43a68ca4824b 0x4940c5416187c6)))) (q (q (q (w 0x1a0c4558161114e 0x2c8c05b8d4f048e 0x154c04b854d0a92 0x204442888330fde) (w 0x22c445c88a5116a 0x6dc0da81b10352 0x160c019868103a2 0x1af46a38cb2812f)) (q (w 0xc442a48c26816f 0x1d942e48a990d46 0x353c3418d45048e 0x18bc0af80b7059e) (w 0x1ac46448b110d9a 0x160c04b80130fb6 0x25e019868103a2 0x2e242dd8a251061))) (q (q (w 0x5c42198453001e 0x1a042a7848507ea 0x294c58689ff03a2 0xd4a05bc92d0ea6) (w 0x28ec2c683ed0062 0xe441b484dd0846 0x2dc2a68b23079a 0x1afc35d87410652)) (q (w 0x1a0c0378071121e 0x28a43b98a53031e 0x3ec07e810111d6 0x2f8437d89ad0fb6) (w 0x218c55a87fd0026 0x24b44a388b31046 0x25c43c88cd1256 0x6d40d881a908c6))))))) (q (q (q (q (q (q (w 0x10c2028017036e 0xc601e80330082 0x25e253834b1345 0x3ec0c7815b00de) (w 0x2f844798a291622 0x4fc37d89ad0fb6 0x212440285530026 0x256c4a888bb10d6)) (q (w 0xc449e88dd1292 0x10c340803d080a 0x6dc0d881a90066 0xc6019867f002e) (w 0x353a083c1d1020d 0x22c4341810702ba 0x353c0834125914a 0x1a0c4558161048e))) (q (q (w 0x6a44288681116a 0xc42468125114e 0x1fbc01980410086 0x41e01e8017036e) (w 0x34a092cc790df1 0x1a0c09d864901f6 0x1f6c58889ad1452 0x6a42c181070026)) (q (w 0xc424680170362 0xcc0218681080a 0x28a45e680b681a7 0x1bec4d680fb11d6) (w 0x2ad43fe801317c2 0x56a05bc8b310c6 0x1f6c5f08b1101f6 0x21242a98013027e)))) (q (q (q (w 0x256c4a888bb10d6 0xf420280b701a6 0xcc02080430d02 0x5c0db81b10352) (w 0xcc33f8031091a 0x294c04b815a8063 0x63c47780fb00de 0x2114655847d16de)) (q (w 0x24d40d481b110ce 0x25342a988b70026 0x11f2020c68112aa 0x25e45b80130362) (w 0x28a4588867f0081 0x194c00989ad0fb6 0xc44ab8945116e 0xf40198043002e))) (q (q (w 0x28a408d8366802f 0x1cc4568013135a 0x249c32980170066 0xf437f801f123e) (w 0x1060ce88508063 0x324420b85810189 0x1004341859d0e22 0x6c40d486810dfe)) (q (w 0x3a43724043836e 0x18cc13582bf0536 0x34242dc839504de 0x2a8c124824d03f6) (w 0x2134432880b0fd6 0x324c057882f10d2 0x1bfc2f48043193e 0x6dc0da81b10352))))) (q (q (q (q (w 0x2102021caf70d02 0x212205bc86316de 0x2dc021886b16de 0x28a45108b110082) (w 0x1f643ed80fb023e 0x10141b389ad0e02 0x6dc0d886ff00e6 0x2142020c1a9007e)) (q (w 0x19fc0204043861a 0xc401e80170066 0x330c6a58d528063 0xcc00b803104b6) (w 0x1fe403f85ae802f 0x8fa018c1a70a36 0x2884018885d010a 0x14c32888e70e02))) (q (q (w 0x7ec493855b124a 0x1bfc00f88ad0026 0x7c03980dd0cfe 0x5c340803d0dfe) (w 0x49445340318066 0x22d442888330fde 0x194450f4041916e 0x1a6435886900d2)) (q (w 0x28840c7872b0475 0x3164d687011452 0x1544423824f0941 0x55c0628be90ca2) (w 0x327c54581fb00d2 0x2943ff40698dfe 0x253c47688651086 0x14c020806912a2)))) (q (q (q (w 0x6c400b86810ab6 0x6a45458033036e 0xf437f80730062 0x5c0ec80330cfe) (w 0x1bfc1d580728063 0xcc00b80310d0a 0x16dc5b888e6807b 0x26a408d803d10ba)) (q (w 0x242c493801311a2 0x19fc3418925115a 0x1bfc039801f0d02 0xcc00b80310d0a) (w 0x22e44c08042807b 0x9bc57a40419176 0x934124826b15ee 0x34643c887d907b2))) (q (q (w 0x52c3288cf911a2 0x213442b87eb10b6 0x7ec435882f10d2 0x1a44d7844e80d3) (w 0xfc02085e903f6 0x253c0a6886480d3 0x104193806912a2 0x6c40db803f081a)) (q (w 0x19fc341803d0352 0x1a1437f80730d02 0x76401980170062 0x9dc2e94017802e) (w 0xce08b8a488063 0x239201ec11113b5 0xc3a020c8a71812 0xa2c35140699196)))))) (q (q (q (q (q (w 0x1082039c27d051e 0x1d6450640a58852 0x34e1c08b26818b 0x1ebc42d853511c9) (w 0x4463418a0a820f 0x2be41e5411b8eb2 0x250459141258702 0xfd4092413b822a)) (q (w 0x1a2400380050276 0x47c19a8489022a 0x23a2092c1d70236 0x23d209dc8610a6a) (w 0x4940a6c86d0a6a 0x2722092c6910d06 0x1457c8b1709d6 0x1a4408d81d7023e))) (q (q (w 0x53208dc689024a 0x76c08d41258d06 0x218a0abcc3b0237 0x21b20adc90f0a5e) (w 0x30ca0aec9190a5e 0xcd42448b250046 0x46c0838157023e 0x2184297890c82af)) (q (w 0x1d6408d815702c3 0x1cdc29a8aa08237 0x1cdc29789f282af 0x244c29788668307) (w 0x1fdc38c83f2830f 0x14bc488888f1156 0x223c297884e8317 0x71e0b883c8833b)))) (q (q (q (w 0x7d608a84a708fe 0x71a124c04f079d 0x92408a84310902 0x10c40b884810016) (w 0x73a0e3c00b022a 0x572124ca3f144a 0x1e9c1aa42878cfe 0x216c43288510b96)) (q (w 0xa7e0ce81870316 0xb1e08a89ff0a9d 0x6a4143c689050d 0x339c58542f9822a) (w 0x2192186cb0d001a 0x2d62190c9110a5e 0x12b46344323980a 0x24542978868864f))) (q (q (w 0x2fcc0b882c68653 0x2cd454f434b822a 0x11ec27683538096 0xe041e681f50792) (w 0x45447089411646 0xf221b0c6830236 0x5c21b3c2f105e6 0x1a0c1b0894111c2)) (q (w 0x1f221b0c115094e 0x151c1e482f11282 0x12b4341836109c6 0xd4c64a4361822a) (w 0x4420fac1f508f6 0x6c40b5435386c2 0x914631416b822a 0x17e403d824706c3))))) (q (q (q (q (w 0x25d44d487a90312 0x201c2a98ba30f26 0x1abc353886d12ba 0xd820c4c583022a) (w 0x4543538247049e 0x160c0c487ff165e 0x1444ac86830d1a 0xf14276813902d6)) (q (w 0x120c07d83110782 0x1a4417c842f090a 0xf4c08880330d06 0xd4c08a854f0806) (w 0x4542a7894102e2 0x120a09cc68306a6 0xc3a0b5c2f505e2 0x1384241832b1282))) (q (q (w 0x1a0c08a850109fe 0x4e44af418982d6 0xd4c0b586830312 0x1a0c0a68cbf0222) (w 0x62632283308273 0x2c9c2a781710cf2 0x4545488a750ece 0xbd609c868305f2)) (q (w 0x5ac0b881891729 0xbd42578b970cea 0x4e434182f9022a 0x2c9c6ad867a85eb) (w 0x4545488a7502e2 0x12bc508848286a7 0x13fc27084e306a6 0x46c08a82f50a02)))) (q (q (q (w 0xbd609c868305f2 0xc8e0b586830645 0x19ec2a784e11a6d 0x32840b5832306ba) (w 0x45409c82f5141a 0x1f8c21f413985f2 0xbd608a84a70876 0x273424581170305)) (q (w 0xc8e08389eb0236 0x9140ce81fb0085 0x16e435181f305ca 0x1abc1b483a3078e) (w 0x4540d88107036e 0x27c0e883a486a7 0xd8614c8a9f04e6 0xd8404a800917e1))) (q (q (w 0x2bdc0db8353079a 0x18bc3c9878b1352 0xc4423f89971746 0x46c59181710646) (w 0x129c2468161020e 0xc842a982f5022a 0x56c34283290d02 0x340c142f593d6)) (q (w 0xbd40ae43238016 0xaba17ac11b0646 0x214436887a703f6 0x15cc0c5879310b6) (w 0x154c3558c03057a 0x6740ad83290642 0x16cc3cd85f28317 0x9140c543538d4e)))))))) (q (q (q (q (q (q (q (w 0x2e240d8827d05ca 0x4e40c382f9022a 0x172435186810d0a 0xda4027805506a6) (w 0xfd420183d30b06 0xca434083210aa6 0x5c4241845302b6 0xc8c08a81070a9e)) (q (w 0x46c08b818302c2 0xbe40c382f50912 0x10a02ac13913d6 0x1ea437b8ac51a12) (w 0x1a8c2e485f31742 0x1abc353829f057a 0x6c40ce8321030e 0x1543c783d100de))) (q (q (w 0x120c08b84530306 0xf4c2c189eb0912 0x41c2a781710806 0xbd40b0811b0646) (w 0x154c3428115030e 0xbe419486810642 0xa62021c13902b6 0x27ac219848100e6)) (q (w 0x172c55587f680ab 0x35420c5c24f141e 0x318c12281d10406 0x3ec08b81830316) (w 0x17e41238055090a 0x25d42e489a90f52 0xf145d18a1d0f26 0xc842a980430622)))) (q (q (q (w 0x1aac35386850d02 0x56c2c1832913d6 0x153c0b8840307a6 0x58408d8323020e) (w 0xbe409c818705ea 0x10e09c815d022a 0x58402189ff02b9 0xbe44f58107064e)) (q (w 0x46c09c8323022a 0x12bc1a5815c8087 0xc9c1918043152e 0x4e44f5810702c2) (w 0x1d6417c811b022a 0x11541c38b208087 0x1b2453a8a91164e 0xa044f581150802))) (q (q (w 0x1a343418b7b17ca 0x100408d89eb0d92 0x1a202ac043022a 0x31f209cc4a7095a) (w 0x1f720adc7d30ace 0x4e20c3cb7b0ace 0x60a09cc401095e 0x31a408b8483038e)) (q (w 0x4e41638b0d0656 0x15402181150802 0x4e608d832302c2 0x140459981f50799) (w 0x61c0ad830b05fe 0x100408d84af095a 0x1a3402a8043022a 0x159c187415b8d06))))) (q (q (q (q (w 0x13fc2718b7b163e 0x56c582816b0a02 0x454200868d0d06 0x57202ac0550086) (w 0x4540d480550272 0x159c2b4860280ab 0x31602a80c48273 0x5320adc11717f5)) (q (w 0x129c256806900aa 0x4540218b970a9e 0x56c0ab800b0276 0x46c02a80c5020e) (w 0x138469b8b6680d3 0x140c2808b230d1a 0x56c0ab800b00d2 0x10c08d813b020e))) (q (q (w 0x1d640628055022a 0x2cdc5918c0480d3 0x41c0ad81570016 0x31402a811b0276) (w 0x10c03484070816 0x1534244413b822a 0x102c19d813b023a 0x10c02a80c500d2)) (q (w 0x13b2021c11b022a 0x27aa02ac38916ee 0x10f402a40698222 0x1560ec809f0012) (w 0x34a062c96f01c5 0x1d6403440d385e6 0x24e0498c1a80d3 0x2f72071c33316b5)))) (q (q (q (w 0x3c62ad872f01e2 0x7641ad80b906e1 0xe0464180f1133a 0x38c25784ad1646) (w 0xccc1e782f3009e 0x46c08a8c3113fa 0x1a603480430ada 0x4540d48683029a)) (q (w 0x3c43ac810681e3 0x494083406980d2 0x1a408a840101e3 0x4465588678820f) (w 0x2f0c0b5842f02e1 0x1a342ad8053095e 0x30c40838069022a 0x49607880430ada))) (q (q (w 0x57209dc67900a5 0x156a0a6ca0b024a 0x2c8c26a813b0d02 0x46c61881250646) (w 0xfd408380430ada 0x4540a6806901e2 0x10c34189ea8087 0x10e3ac8287029a)) (q (w 0x2c8a034c0d709d9 0x5aa078c2f30706 0x137c1e54107895e 0x46e2138678822b) (w 0x4b2092c003071d 0x165419c40e981d2 0x45608a84828277 0x25620a6c38f07a1)))))) (q (q (q (q (q (w 0x1e6448c41578d66 0x24620adc95311ea 0x842444105820a 0x1e1c4f94021804a) (w 0x47c39b87491542 0x1e74699402581f6 0x10e43438463004a 0x1bfc0ec833a804b)) (q (w 0x26a407d8d930912 0x56c1b987750eee 0x254c47a8919020a 0x4c012800310da) (w 0x6a4345868709de 0x22f4021867f19da 0x1fda012c67f0d16 0x10c6048ab700fa))) (q (q (w 0x201a020c0430082 0x6c4012415b80fa 0x5761748dcc804b 0x297c3b78c230c55) (w 0x34da0b0c04306e6 0x4e45b38bd705b2 0x5a0c1c6870cfe 0x5740c181879a22)) (q (w 0x576021867f004a 0x1af46bb81fb0fad 0x60e13182470266 0x9428e81af02b9) (w 0x5845d5415d8cfe 0x256466283df0086 0x24a44a988f51232 0x9434384ef02ba)))) (q (q (q (w 0x5762a480258cfe 0x5740b0c19f0a39 0x2a343ba418b8cfe 0x6bc5d981530ff2) (w 0x239c490878310ba 0x13bc0ae851d1216 0x62c00986870cfe 0x5e021801682bb)) (q (w 0x19fc0ae853702c1 0x60413a829482c3 0xb340d684cb0ce6 0x96c5478c9f0306) (w 0x6bc5b383ad04be 0xc0c28e80130d0e 0x14dc28c83a70616 0x9422b867f02ba))) (q (q (w 0xf7c309418182c2 0x24644ac886d06e6 0x60466288f512a6 0x19fc277815d02c2) (w 0x10c012848d0d0e 0x1a2c33f88bc804b 0x9633f88e1004a 0x1e620aec043030d)) (q (w 0xe9c3f841618ee2 0x55e0ab895e8303 0x60e47986b311dd 0x61e4a886b31299) (w 0x62e48b86b31225 0x67647386b511e5 0x71e43586b310cd 0x7ec57386b51241))))) (q (q (q (q (w 0x7d602182a30dfe 0xa064a486b31289 0xa1e33386651599 0x19f214fc7a70559) (w 0x63a151c67b0b42 0x2e4a0b0c04302c2 0x24a2163c45108ae 0x10ec14c42d9998a)) (q (w 0x2e4c1638d0a85eb 0x10c0c642c7804a 0x6460218190831b 0x151217cc04308e5) (w 0x10c0c7430b8086 0x64e0218192831f 0x136a190c0431369 0x10c26c43238086))) (q (q (w 0xca602184d6864f 0x14f219cc0430a85 0x10c23b434b8086 0xd6e021847886a7) (w 0x13721b0c04308e9 0x10c1dd436f8086 0xe1e02183bc86e3 0x2aa21c5c043156d)) (q (w 0x10c5b743958086 0xe6e02186d28733 0x1f6a1d2c0430e01 0x10c4d643a78086) (w 0xeb602186b08757 0x1e21ddc04317c1 0x10c00a40798086 0xef60218992802b)))) (q (q (q (w 0x221a1dfc0430fa9 0x10c22743c18086 0xf1e02186fe878b 0x1c8a1e5c0431305) (w 0x10c52e43e98086 0xfb602187c487d7 0x2ed2063c043018d 0x10c64843f38086)) (q (w 0x4f6021813c87ff 0x49a00fc043003d 0x10c5cc41278086 0x102e0218468880b) (w 0x19220b9c04302e5 0x10c0b1440f8086 0x3b602180ec82c7 0x2da210c043142d))) (q (q (w 0x163c4ae40438086 0x109e35b8955016f 0x1aa435281030841 0xb1e59582c68843) (w 0xd4a214c58b0cf9 0x4e406943538ed6 0x10c62578401067a 0x1534219c2310c0d)) (q (w 0x1c5a21cc25f05ce 0xbd4316443d84ea 0x168421c843d05eb 0x113e344865d0cee) (w 0x114604586870aae 0x4ee0aa82f10275 0x2eb41d48263039d 0x18fc2b5867f0d0e))))))) (q (q (q (q (q (q (w 0x2152228c4510ce6 0x1e9c18d875b14f2 0x6dc0d881a907a6 0x23144528b811186) (w 0x1a2c0aa816b0a9e 0x2c00688bf0d12 0x33fc17b800705e2 0x114458286750d52)) (q (w 0x1c25b8c84800f 0x28541ad4007816e 0x33f433a81ce85ef 0x2f02228c0b70342) (w 0x18f4228825f0302 0x2dc003867f0cf2 0x20ca228c0b70d12 0x22ac45388b51506))) (q (q (w 0x155c339844e88ab 0x1a1c09c8bd716ce 0x11442a380b70cfe 0x159c3084007800e) (w 0x1a52227c58f039a 0x183422744518cfa 0x6a4177444f800e 0x4ec22882e704ca)) (q (w 0x6d42c586a5091a 0x1834346855b0b1e 0xdb209dc6a9000e 0x304433c8b9b051e) (w 0x9940d4805485df 0xd9c0a881db079a 0x100421880d314b6 0xbbc25b84af0276)))) (q (q (q (w 0x18342c586910b1e 0x2c1202ac44f000e 0x296c1b384311656 0x792069c6390802) (w 0x114c0eb80a10096 0x73c173867915e2 0x33fc0d481b718be 0x1c306858b1656)) (q (w 0x15412d80d30c72 0x318433c404b889e 0x163c025830105ce 0x15412d80070c1a) (w 0xe8c3f280688097 0x181c14c8ac90242 0x15340d485490516 0xb9c21c81cf0f4a))) (q (q (w 0x6d42c5868d0d22 0x12c257825b0b1e 0x15422780070c1a 0xdcc29589008097) (w 0x1a65d2854e80ab 0x8d41b6860d0851 0x359209dc60d0b16 0x8c050800904fa)) (q (w 0x73c52c83b915e2 0x6a4354813b002a 0x162c55d81b7036a 0x1754349413b8c1a) (w 0x1534006830f0c0e 0x75c33c8121096e 0x299c31c82910532 0x6d40d4825b14b2))))) (q (q (q (q (w 0x546025858f1576 0x4ea0f2c58f10d9 0x544326845d160a 0x183460882ef0cf2) (w 0x6c42c78ae5000e 0x5463ef86928277 0x10a6025858f1231 0x163c09d8abb02a1)) (q (w 0x158c003860d0096 0x2aac3d841518b2a 0x118c0a84431831a 0x13bc1b4832882a3) (w 0xc441fe8b051666 0x284c077835b091a 0x10c437986f514ca 0x1aa4352842502a2))) (q (q (w 0x6c400381e50b1e 0x40c41641518352 0x6a40f2842902a2 0x24220a8c58f036a) (w 0x19e20f2c1510b1e 0x60429043299a5a 0x34c21adc16b19fe 0x7960f283fd895e)) (q (w 0x36c214cb9f087d 0x1c306804b0876 0x304419d40db83ca 0x4ec5c3848318a2) (w 0x10c6257890883cb 0x36c0a8858f03ca 0x96c1a1835a81b7 0x163c58284010272)))) (q (q (q (w 0x6c42c582ef0096 0x4ec003860d01b6 0x12e0a8858f0862 0x19d4608820f0545) (w 0x1c30684af0b16 0x296406c40db8096 0x14e409081cf0586 0x162c55d83af0532)) (q (w 0x27743fa413b98d6 0x12c06d813a82a3 0x6d40d480070c1a 0x12e03e8190800f) (w 0x24e41c08c4d16b5 0x36e1c4833311b2 0xf0209dc9a90095 0x2ee20f2c37303f6))) (q (q (w 0x2d62107cb37173e 0xc3464c8d1f0a22 0x1cec5cb8033022e 0x2dc49c80890806) (w 0x19ea177c4af0042 0x140c5cb43438bca 0xc141fd8d1f0c9a 0x12bc33c850b0686)) (q (w 0x2d6434b8b968687 0x347c18483f5172a 0x1cec0198117061a 0x24e41778343012a) (w 0xce2578021016e 0x13c4fe8b9f02e1 0x24e40198bc301c6 0xdf2019c4af11b2)))))) (q (q (q (q (q (w 0xcc2578b1301b6 0x2e545f9818881b7 0x2dc46c893902e2 0x46a071c0db095e) (w 0x62646c893913fe 0x62419581151a3d 0x36c07184af172e 0x52019c0b70066)) (q (w 0x38e12780db83b2 0x1ab40ec823d1139 0x253c3f080da822b 0x1a1434089151172) (w 0x200c071895d0d06 0x2dc4aa86ad036e 0xce43480331566 0x19dc385858115f9))) (q (q (w 0x29c071850b022a 0x4564aa86ad0d4a 0x21408a81b71005 0x23c405b81d9113a) (w 0x1c5208ac8690066 0x1a0c48a4189810a 0x211c340894f024e 0x40c30880850362)) (q (w 0x160433d84af120a 0x200c1ed80e30312 0x76444e8115036e 0x2dc4aa803311e2) (w 0x6d441486a50d5a 0x7442d2411590d2 0x1a633d806906ba 0x16941af84e1172d)))) (q (q (q (w 0x19ec05b8069083e 0x19e422987e5087e 0x200a034cab3095e 0x227404281b70356) (w 0x19ec2c08d3700d2 0x255435686a511b2 0xcc4788869016e 0xce08a8ab3095e)) (q (w 0x1a633d835d0bc9 0x1a9400b81a90065 0x7414782b08067 0x9cc2e9401d8cf2) (w 0x62608b8aac822b 0x19ea0d5c23105cd 0x2d6c08b833b191e 0x23c043873b03b2))) (q (q (w 0x1782010c8d90042 0x19ea158c73b022e 0x32cc05f801d06ca 0x1e741588203008e) (w 0x7601081d1048a 0xa3c010c15f1965 0x540ec82990a4a 0xcc49286a5003e)) (q (w 0x32c400e40478d5a 0x17e41e983ef1006 0x3ec0c886f70d9a 0x1a9400f8015008e) (w 0x17a43568033124a 0x7633d85810cf2 0x7405fc1d91565 0x2494352801f002a))))) (q (q (q (q (w 0x36a00ec6ad0066 0xcc49286a5003e 0x4ec3c240db8d5a 0x90c560832111e2) (w 0xa4417382591962 0x1ab4352801f002a 0x123401989250bd2 0x4ec01084d28277)) (q (w 0x3ec08e847f10d2 0x12c42d28677008e 0x7c00a80db1566 0x1ab401989250d4a) (w 0x74465940218bd2 0x1a9400f801502be 0xcc43568033124a 0x540e8804681b7))) (q (q (w 0xcc49286a5003e 0x76406d40478d5a 0x2494352801f002a 0x23c206dc6ad0066) (w 0x90c00e807d079e 0x1a41ac82471962 0xa440ec85e505ce 0x47443480db038a)) (q (w 0x1a9400f8015008e 0x17a43568033124a 0x5405f867b0cf2 0xcc49286a5003e) (w 0x744010401d8d5a 0x1a9400f8015003a 0x763568033124a 0x74010c6a5002d)))) (q (q (q (w 0x255405b8020803b 0x29dc1c3401d803a 0xce64785a48043 0x482023c13f031d) (w 0x2dca034c0030012 0x19ec00b40b7886e 0x36e0048a62817f 0x6144ca824f12e5)) (q (w 0x1ad4213895a8277 0xac653b846e8407 0x64a177c7d106e1 0xf8c53c419385ee) (w 0x1dc41b742f78d52 0xc8611e8014861b 0xcee3ab89a9031d 0x1aa403e80210095))) (q (q (w 0x24843f0885c8043 0x263c4a443438ff2 0x12ea1adc95112b6 0x84410a8003012a) (w 0xd9615e82ae8423 0x29321bec2690565 0xe0635284250296 0x313461481250679)) (q (w 0x158a092c367169a 0x874157433d8b2a 0xdac1b8421d8442 0xc4c50989e106c2) (w 0x8437a86f7063a 0x1f435486a50322 0x8608180208443 0xdae1b88a77178d))))))))) (q (q (q (q (q (q (q (q (w 0x8219dc33b06e1 0xc344dd43c18636 0xf4c1b8430d82a6 0x1bdc27789e10a9e) (w 0xf6e1b9818f02c2 0x2400280a31839 0x27c415740058226 0xac001814c8147)) (q (w 0x1541b8402b98ea 0x1a3c4dd88a880ab 0xf8c1b883731202 0x5440c7414d80fa) (w 0x48c3a243f590b2 0x232446988a5118a 0xfee00688d7117e 0x54412783ef0e29))) (q (q (w 0x6d40d988f90fea 0xf7c18543ef834a 0x107e27a83228807 0x27fc287859719a5) (w 0x10c64f183aa884f 0x21a4212837306dd 0x10de42b885b10ca 0x283a21cc3d513fd)) (q (w 0x10ee11e823f07ca 0xdaa1bdc39306f5 0x1b9c096436b80fa 0x10b406480c3031a) (w 0xc2c51380ee8193 0x52c20f430b892e 0xd4e1a983aa883f 0x29841a5442d8636)))) (q (q (q (w 0x2fdc210434b8f9e 0x255c0ab84990a06 0xd6419589030cf6 0xc440da88270362) (w 0x19e40ab432b8a92 0xcac18789ff08ba 0x24d446b85490742 0x20c655432b90ce)) (q (w 0x53a227c8670743 0x1b4457b85b3043a 0x1e842bb87930f16 0x255445b86bb0aa6) (w 0x1cfc33f86850182 0x25140ab8385129a 0x12bc59180f1066a 0x113c21089030666))) (q (q (w 0xc44195854f091a 0x23bc1e683cf06d2 0x209c038807d00ee 0x6dc0d881b51002) (w 0x21f446a81a910ce 0x1a941e9893511ae 0x2fdc19140c180de 0x3c627785031226)) (q (w 0x310c56681f70d81 0xe44075834d015a 0x2c8c5a9812d025e 0x24cc43e88d5091a) (w 0x23ba0a7c93511ae 0xf6c28789ff186a 0x244c49a88d70a9e 0x1234074814e843b))))) (q (q (q (q (w 0x3a4333857281d3 0x3b42a98903043a 0x22dc6558913129a 0x2c4434286830d02) (w 0x64437a86f70dd2 0x255c0ab895507a6 0x1aa40608867108a 0x197c2b940e98d4a)) (q (w 0x2c4414c82690c36 0x154c37986f50f6e 0x1a0445b894d078a 0x3a407d86850d06) (w 0x25544ab882710ce 0x6dc40081570cfe 0x3040d481b1036a 0xc445f640e98d4a))) (q (q (w 0x87402980c511de 0x32ac4a6855b1226 0x219c34286810d06 0x3b4341891280a7) (w 0x251402989030206 0xf4c33f895501d2 0x6a443380c10d52 0x6d441381b1108a)) (q (w 0x15d2029c15712ae 0x1a9414c80fb050e 0x3a6591854e818b 0x5e2029c0531245) (w 0x14ca0a7c0eb088a 0x153a10ec3490682 0x24d446b8391164e 0x2b40a7432b87a6)))) (q (q (q (w 0x3ac248812b06c2 0x40c10e832b0e62 0x1ae40788b971206 0xf4c49988d512b2) (w 0x21140db88010d4a 0x19740da88270362 0x1bcc53286ed00a6 0x63c37a8a130dd2)) (q (w 0x6a443380c10d52 0x6a443383a11246 0x113a078c9230362 0xcae49181b10352) (w 0x357a0c9c1030325 0x24d446b8ced0c76 0x256219ac3030362 0xf4c2a783350a06))) (q (q (w 0x31cc4a24335897a 0x19ec1db85810b36 0xe4c266837b06fe 0x1c0a1a0c955097a) (w 0xc9c211834985f6 0xcd44aa83411226 0x1974352893311aa 0x1bcc53280f10726)) (q (w 0xcac0c786f51622 0x6a443380c10d52 0xf4c2a784ef067e 0xcd64918053097a) (w 0xd0621084910691 0xd26433893311aa 0xb1e5cb84af058d 0x24d446b83491206)))))) (q (q (q (q (q (w 0xf741db865d1246 0x6dc40083d3076a 0xe4c02981b5104e 0x248c0d4832b01e2) (w 0x1cb435c4349866a 0x1aa4352821d07e2 0x2e5c4ff8958869b 0xd241a6890306f7)) (q (w 0x209c1e9893511ae 0xe4c029865d036a 0x6a443380c101e2 0x240a1a4c3351246) (w 0xf7410e88ef13fa 0xd34481437f87a6 0x209c1e988ef13fa 0xda4029865d036a))) (q (q (w 0x219c06080f10726 0xd361a489230352 0x24cc46a83411205 0xd341db837b10ce) (w 0x235c19a834906fe 0x200435283d3126a 0x19740da8827036e 0x3c41c9836900a6)) (q (w 0x219c06086a90656 0x1ae219ac9230352 0xd06029865d0e3a 0x1a1c48983791299) (w 0xcfc4ff811b1656 0x13bc0bc80eb0dfa 0x24cc46a8b97095e 0x6d4413893511ae)))) (q (q (q (w 0x1bcc376839300a6 0x304354832b031e 0x211402d81a910ce 0xd0419a88010362) (w 0x3c449181b707a6 0x53c248836081d7 0x240c081821d0dfa 0x1a9449988d501d6)) (q (w 0x3c41c981b5104e 0x1bd450986f30dda 0x304354832b031e 0xcd402d81a910ce) (w 0x20040d888450682 0x2532075c923036e 0xdd41bb89130d1a 0xcd407880eb0237))) (q (q (w 0xc440c940eb8682 0x27f40a783c91206 0xdfc08d88ef0dfa 0xd0419a805b01d6) (w 0xcac0c786f30dda 0x209c07883690726 0x6d44338801108a 0x3040d481b70362)) (q (w 0x24cc46a86a50d52 0xdaa060c92307a6 0x2534477847106e6 0x105428440eb9002) (w 0x5c342815681e3 0x45c08f873e8237 0x5e63428958829f 0x25620c9c4af0cf5))))) (q (q (q (q (w 0xe44143421d8d06 0x53c24180391646 0x209c4228903083a 0x6d40d880ef0c32) (w 0x255c55c86650cbe 0x15dc2c0831118ae 0x1ba45098b110ae6 0x200437986f50f6e)) (q (w 0x35bc6a78259031a 0x21f446a80fb02be 0x4c49a88d71266 0x5e445b815303a2) (w 0x240c1e088ee81df 0x58a0a7c48b079e 0x23bc4d483cd04a2 0xc442bb8a790f26))) (q (q (w 0x5fc400843f029e 0x6dc12188271a8a 0x6d40d8828f0e7e 0x35bc13982cf1a9e) (w 0x4c49a829902be 0x54c0c281d703a2 0x5e434980ef116e 0x25342a9821d1226)) (q (w 0x2ae44a28955183e 0x53e4ab86b50182 0xa640af828f1add 0x307c077814f05ae) (w 0x7444a289550aa6 0x253410e86931226 0x190c6b740ef82f2 0x3bc00b82d702be)))) (q (q (q (w 0x7440bc821d0d26 0x8f451083a481df 0x244c0a988b6829f 0x8c4350806a82ff) (w 0x2ddc0288a9280d7 0x82c1084051813a 0x1444e4806d1536 0x71404e82a50006)) (q (w 0x1b62ca80518392 0x4f2108c6570039 0x1ec1ca421d80f6 0xa1e34482f484a3) (w 0x15cc344855312b9 0x31c1d381051622 0x31e009894b12a6 0x45c4368b551211))) (q (q (w 0xcae470800f0262 0x155c06382870421 0x7cc4a5832b041a 0x181a063c84b0532) (w 0x27240d3806d1662 0xe642da886d0b92 0x1e4c3c589a915ee 0xa1c4ae85530ae6)) (q (w 0x1a9400389530aae 0xcac06380db041a 0x22f44258135105a 0x167c07d81e1059a) (w 0xa6416b86790b02 0x73c14582910a2e 0x23844a082bd03a2 0x1b611281f31296))))))) (q (q (q (q (q (q (w 0x31e25784bf0241 0x30e206dc2110715 0x18442d2830506c6 0x4820f0c27104f2) (w 0x2072083c1b5020e 0x247c42e88f91b52 0x7432c890283e7 0xcae552891e841b)) (q (w 0x23d200ec6590039 0xcd64ac8807119e 0xcfe1e7854d1581 0x10a21a0c01f1251) (w 0x12dc5f943499902 0x31e0638678869b 0x2a221bac47f0ea9 0xc6460588f702a2))) (q (q (w 0x87c2924377803a 0x9c413c81cf0c6e 0x3ec1c5421f852e 0xde6081890884f3) (w 0x22f4425804710d9 0xdfe081819086f7 0x22a219dc3730675 0x4c45b88a71686)) (q (w 0xfa44904393877a 0x1fe44b182508743 0x217453d801e874b 0x7c1d088ac874f) (w 0x245c57380f68743 0xf1c00f86b51176 0xfa61a1890a81ef 0x9941d380f7115a)))) (q (q (q (w 0xf1c6a7858f048e 0x7d435a88ac87e3 0x163c47a41f595ce 0xd9c45f419d833a) (w 0x105631f808a86cf 0x9d431f82f50341 0x10a633982f48843 0x130a21fc33d11ad)) (q (w 0xdc22c8abd166e 0xde6a5808b1822 0x4c1c4802713f1 0x4c34288848713) (w 0xae445644459142 0x65400982990352 0x203c0f782de8573 0x6a416482c50586))) (q (q (w 0x22a164c6a9002e 0x99c6088aeb08b2 0xb9c10381d5009a 0x27dc16482bb1806) (w 0x6a40d388c911ce 0x4640898cd5052e 0x5c32e8a430026 0x2812103c2b90d52)) (q (w 0xa6401188ad04ee 0xae4103819b0352 0x1114354801f0026 0x11644d1419b8b26) (w 0x142103c6771852 0x2fa13bc17b03b2 0x2745fe8051040e 0x5c15280031576))))) (q (q (q (q (w 0x9dc08e81d9040f 0x5c55d82a50492 0x164c04e86a903a2 0x30a405f409d8336) (w 0x9de34288f48337 0x276009809d114e 0xa9609a8565067d 0x2fc5ac8d1f1535)) (q (w 0x7641218259054a 0x191415cc017004e 0xb9c00b88a105ae 0x1aa4161868b0d22) (w 0x2282164c685007e 0x1a2c00b833103b2 0x1aa406b82c90d0a 0x2740c2803f05c2))) (q (q (w 0x7642ed427784ee 0x5c308833103de 0x9dc34582bb0586 0xfc17086a90d0a) (w 0x9de14b809d030a 0x2f402642b7856e 0x222406c8267001e 0x7ac12082231116)) (q (w 0x9c13b82b705ce 0x2740c2803f05c2 0x190c1c482b8809b 0xb9c12086450c7e) (w 0x5c01f82d70522 0x66a13bca8b0d52 0xf3c13b81171536 0x9040ec8027079a)))) (q (q (q (w 0xb5c14882e70486 0x2a2c3548017007e 0x2b0423f8c288337 0x66c1ae817116b2) (w 0xa44173824304b2 0x2294321863f0c8a 0x76401380131162 0x2a2c354801705ae)) (q (w 0x56465a419b807e 0x4c45381d10336 0x2740c2804d1516 0xa641478330809b) (w 0x1a2c00b82d703b2 0x7441d741598d0a 0x5620cdc2990772 0x2740c2804d007e))) (q (q (w 0x2741708c0d0d52 0x32d40af833082b3 0xa6414781d10c4a 0x2a2c00b82d703b2) (w 0x61401f804d02b2 0x13600986a9013a 0x1c5c0af86250a49 0xb5c0ec81d1051e)) (q (w 0x27600b865d0532 0x23d20acc15f11e9 0x74416b86eb0c86 0x21b20acc159002e) (w 0x41c00742778716 0xf40dc89090ba6 0x9dc6cc8297002e 0x1bc047809501f6)))))) (q (q (q (q (q (w 0x16ac1128af1146a 0x1a242ab84211ad2 0x76455d86870cfe 0xf600b82e7004e) (w 0xb5c34c82910661 0x5c0ec82e7007a 0x41e08e8206807b 0xbcc05f8c291345)) (q (w 0x5c55d8ad91536 0xae42f3844c840f 0x81c2e982a5017e 0x90c1988645020e) (w 0xa5c0ec82d70482 0x95c12c8017004e 0xb5c3218a3e820f 0x41e00b8abb020e))) (q (q (w 0x41c16b863f147d 0x13404e8159007a 0x2fa01ec0171576 0xf440ca857b054a) (w 0x3c187838500ae 0x27601380171576 0x41e17882f307a1 0x5661e8839f079d)) (q (w 0x44c4368d870729 0x18f431080cb013a 0x19fc08380fb002e 0x19dc2bc82f4813b) (w 0x5c344809d0cf2 0xcfa04ec297002a 0x5c33c86770af6 0x95e00e8352840f)))) (q (q (q (w 0x95c0a8839510b1 0xc4419684c30352 0x4d422c833f192e 0x95e07d8015091a) (w 0x1ea451485f902c5 0xe5213bc39b0756 0x9dc00e831902a2 0x6c40da8bc3054b)) (q (w 0xc3c20d84530352 0x15ec1e7815907a6 0x95c05f85810b36 0x8ac12e809d040e) (w 0x19c0f58c47039e 0x5400b8abb048e 0xade083829701f6 0x22dc1cc81a910cd))) (q (q (w 0x258a164c8451246 0x1caa16fc1a70352 0xb7c686818d0ba2 0x28a416485f9049e) (w 0x541cd83ab0f52 0x63617382d105a6 0x6a40db8aed0549 0x7453788f907de)) (q (w 0x114c31e8bc3031a 0xf3c0ac83d3061e 0x19e42c0859b0af6 0x5400f8abb017e) (w 0xb9c168856d020e 0xf945aa418d802e 0x283c4e287e70fd2 0x1a1c04e886d049e))))) (q (q (q (q (w 0x12dc103833f0c9a 0x15b415e8015036e 0xb4411782d3044a 0x73c0c6813505ce) (w 0xadc07d8abb03aa 0xb4c00f8929002e 0xadc55d81cf05ce 0xa9600a81d5002e)) (q (w 0xb7c103809d04ad 0x5400f82a5034e 0x634173822f044a 0x5c55d81d5039e) (w 0xb4c4ac80fb056e 0xb9c55d81d5039e 0xfa204ec017056e 0x1a24456892312c6))) (q (q (w 0x6bc0cf81b10d0e 0x7bc34c82db0c22 0x2745cd8cf10386 0x7c00b82b705ce) (w 0x81a04ec297002a 0x12a447c418d8a16 0x15ec14389a3003a 0x2aec33c86770af2)) (q (w 0x29b447c4207820e 0x18fc322801d134e 0x20f409f83bb040e 0x6dc0d78d0d115a) (w 0x29c08380171576 0x7740c6801f034e 0x3ec00a809d038a 0x23e204ec297004e)))) (q (q (q (w 0x7ec08e83ed0cb6 0x258c1d2892110ba 0x5448f88ad1246 0xb6c34381b101f6) (w 0x33c434c81c30662 0x5400f8c031736 0xe5442e4107852e 0x2f0a0c6c92312c6)) (q (w 0x31c03489fd1a0a 0x13c0c681b50b5a 0x66404f800b0012 0x1bc01380fb1576) (w 0x33c4148810680d3 0x5400f80691806 0x2e41734107852e 0x45c52b83ba83bb))) (q (q (w 0x22b44fb883d027e 0x3ec00f81b71a1a 0x12ac1f54207814e 0x22b441e813f0d0e) (w 0x6dc0d78d0d040e 0x23404481dd057a 0x2740378107014e 0x5400f8017004e)) (q (w 0x15bc11b408981f6 0x256415587271406 0x10ea046c411117a 0x219204ec2371132) (w 0x27bc2ee82ad0ef6 0x232083c09d0e1a 0x5a046c269057a 0x1f2c128420787fa)))))))) (q (q (q (q (q (w 0xdfa117c7ef10a2 0x1fa4404883900f6 0x28a41258251905e 0x6a4117809d0e26) (w 0xb9c12381b70362 0xa6400a808d036a 0x41a046c089040e 0x92e48187f5049e)) (q (w 0x280c5148d8d047d 0x1cac15487270e52 0x92c08385cb07ca 0xeb43418376820f) (w 0x2743898a031452 0xaf417382470cfe 0xa641348015020e 0x6c40448207036a))) (q (q (w 0x283c117408d811a 0x6dc0d4808d020f 0x22410381b5002a 0x9dc00e8150811b) (w 0x15ec38883d30e2a 0x9da0a8c0150b02 0xf4c2c08151041a 0xdda0a8c57b0e22)) (q (w 0xab41e587291452 0x91c39582e7057a 0x540d8810702a2 0x1a3410381b504d2) (w 0x1a1c2928da503b6 0x22404686810532 0x2360db81a9002e 0x242a0a8c6811251)))) (q (q (q (w 0x27bc159814b171a 0x24840fd82370e1a 0x54600f883d02a2 0xa641348963033e) (w 0x23449188ad0112 0x8360d38015003e 0x8fe0f5825d0e2d 0x92e38b82d31251)) (q (w 0x1db434082110741 0x7540f782db123e 0xb9c15e824b0386 0x6bc134865d047e) (w 0x23400b80890532 0x54211fc015003e 0x8fc14582e7048e 0x22414c8269035e))) (q (q (w 0x5400f808d115a 0x33cc05b827c82a3 0x1a2410882e7123e 0x2b7c47c83ad057a) (w 0x1a3440e89210206 0x224c41e890b035a 0x1c4c5018a29008e 0x258c03d8395047a)) (q (w 0x83442e81510ff2 0x9a404688ad1246 0x5400f80890532 0x327c51b80468113) (w 0x6c40d4883710ae 0x1fcc00f88e7114e 0x13401e80150112 0x7c04488e7036e))))) (q (q (q (w 0xf6026803d002a 0xa5422d80d101e9 0x22632182cf18ce 0x236130825d039d) (w 0x73a05bc69919e1 0x23417382d30f1a 0xb640d781b30112 0xf455d8299036e)) (q (w 0x2360db8ab88113 0x239c068c57b079d 0x34447740f5836e 0x2f42d280f50d6e) (w 0x353c63381dd06c6 0x6dc16c828b18ae 0x34601e808d0112 0x3d6169825d05cd))) (q (q (w 0x3d455d80d1039d 0xf404681b705b2 0x18bc624895481a3 0x17fc4de8cf1173a) (w 0x63c1cc806f01f6 0x1c9451487b902c6 0x1a04156894d0e52 0x22dc4228cab10ce)) (q (w 0x2aec352804d11de 0x69c0d781b304d2 0xaf404481b705b2 0x234068826105ce) (w 0x151807a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9924645567924050935814),(2,927837191421452432),(3,136905372737665),(9,516155),(10,11677450286),(11,2031744),(12,15532473774132925890567),(13,114910240563337),(14,16241320023),(15,8590729263),(16,319414827224039603757601988625),(18,1094496220117393614),(20,119310837670039),(21,5050916749138959100948054231335054),(24,14429937811),(25,8855486620552029077654),(26,8892123369431062618246),(27,75264524642103368816656536),(30,131953878630478),(31,16174530623),(32,36225641522074530447301606153663012886),(33,86446682316374402262327318),(34,126033247002113479417102347),(35,10551816865776434126862),(36,1135039612953878697),(37,10551893428619366809617),(38,639039),(40,8597218680074547880095),(41,9150665995396523491409),(42,827014676889547573699134742542),(49,7637830344111207612550),(50,16980517037),(51,126455784022190),(52,41377089719101249426190546523812266031),(53,130307833176253),(54,5111783783779993356042400005472390),(57,76473487377727441545355410),(58,9150548933144977547322),(60,12322888955985366491143),(64,599232499923529776281020448914),(65,8855279414280326471707),(68,9187559514884453572686),(69,136905574195431),(70,136355549159553),(73,1058460275534192779),(75,10552618597779973734479),(78,50183225198597609869010192502685564975),(81,1292566082363932698),(82,19109680895795185690677187267669344262),(84,8855450582408893153424),(85,1089999768255258822),(87,747786512751789650465547075598),(90,13355924648408021327914),(91,1139547611030405309),(95,15571026048),(96,1080934836585889873),(98,2194743151655324881496888241954579292985300031904529129482),(99,75264635295515424098238598),(100,460080703361113733852280081890414136868889),(101,1121523315976560841),(102,2089335804690251633263741172465674),(103,126033542186047456325828627),(104,1080966176425779278),(105,75264524628598618926473392),(106,1080994218402029740),(108,6936818040514165268627),(109,73144734917072783275114510),(110,139103254167648),(111,138553968722092),(112,53498915531039119662899217),(113,1040393640490704913),(114,4169432588352093806640),(116,68917073743777161738289346),(117,39881586467469552325583787080674435098),(118,2454456315757160028090016435716110),(119,73148867577809214041358367),(120,103366643802259),(122,16979959953),(123,5030617003537319964605787593375775),(124,8892272009660182266008),(130,1135026963334258715),(131,594275903251232362346052010031),(132,139103254085722),(133,12147957907),(134,87421308977176),(135,936862535235526801),(136,1121515066954768530),(138,14429888659),(141,16644964539),(145,34156102444244244965580829),(146,5050899416769298818574337200218316),(147,264946674421302464850604245006),(152,106663299440778),(153,1085466478122352670),(156,16175112400),(157,11142342353119804121105),(158,18740121303150102636085262),(163,87420838871056),(164,132506990280785),(166,6775032974003829882533793826594833),(167,4722897941713757003790),(168,1080966174882005070),(170,1121528813870399686),(171,138555110064257),(172,113813212414094),(173,1134986276236419087),(174,16913465568),(175,16979976365),(176,264946977058585755172072538126),(180,1139542659268198544),(181,14497276099),(182,32342123261368361206145041),(183,981886983952629915),(184,8412728724089973891266),(185,12322861933837510909966),(188,16107659376),(189,136904768397462),(191,8855419042361449373723),(192,132505983885488),(193,1117024662808698958),(195,1117024664687747178),(196,118761685950611),(197,1117024663614005338),(198,4868332954608103725045282488107022),(199,1288063580369010702),(200,1288063580368977934),(201,136904768757975),(205,125356876357782),(206,1085490669324083278),(208,136905506881717),(209,9298244509318174679241),(213,15906242733),(222,623996742093032377854448730280),(223,139104932987049),(224,14905419600110310195234),(227,1117024659587473438),(240,76171514195260712320131240),(241,1540145),(242,2170443156859309931684232843091982),(243,8265069165717538734161),(244,616566986015765835073474797762),(246,16242204871),(248,1135044011536818345),(249,313097000291972254208152605677746636963854),(250,74962034901242087692312619),(255,15680196381248863199246),(256,1058442681200779406),(257,133049564938337),(259,1013428126141825152),(263,338961285112146507708037982254520159764674),(264,16241320039),(265,1135044011537260713),(270,18740121303150102636085265),(271,9298280534813705658540),(272,175602318527068736271817242003670432923665),(275,132506453500079),(276,1121528813870096557),(278,8855504605810728960144),(279,529894557694610591517757538351),(281,9150670557827808231599),(284,4665494015684523987948788457373846),(292,8412526041763025109131),(296,5801299032739517827561732832616476),(311,33853944681719847509622818),(316,5571493235887935053838),(320,1117024664419311718),(321,136905372426419),(322,1116991675178483832),(324,40213325529249014334421230161650385030),(326,9298208454129453703324),(329,138550143336511),(335,94906506713487256108621874),(337,9187564042675887235246),(339,284753715345052500267926495246),(342,1414163272303001626),(343,1414163272302936090),(344,86744596985428897320542222),(345,1414162721943142426),(348,23021349504838041174477622471411621270786323660928),(355,5050889512644410931744634343850178),(357,842272647530389643),(363,136905574187183),(364,138554573062273),(366,1135041810835923124),(369,222105577046046),(372,1008923428546789520),(373,2028466290842674116885172300431366),(375,1562793056464879630),(379,38992027002555304792768529),(380,12618104419557713788998),(381,14794739153262386675778),(382,2810206990353453234079735559809519209822011417),(389,316947410253449496662817054742),(390,3357676757270472679438),(400,1360182749138649102),(401,1558296054712582170),(402,75264044999737504878420162),(403,1558296054712647706),(404,1121515068632547478),(405,8634112177563386011744),(408,9298280542513844240564),(410,623994322949715653700408827930),(411,127008090284167),(412,1585337444088905808),(413,264946674421302481893168726030),(414,136905372786883),(416,138553498533935),(417,4746638492149973699033488326787119),(418,9335137992516986142927),(420,1121529362753675410),(421,21269818405431212633721052220078293071),(422,139104932864213),(423,73148498557346153529507990),(424,1094501165839032494),(426,32340979549718945017839630),(427,9150512881256066572303),(429,896343550772709526475916542026),(430,16711819465),(432,12618104419557713788950),(434,1414234190802927642),(435,13960241230),(437,24181431311156688969744401),(438,8929260061856380600488),(439,1558295504352788506),(440,1504246261309063182),(442,8486479664990051819654),(444,1135024755922116631),(445,86447494099215538184503310),(446,1414228693244788762),(448,2616715592586410537196063029682205),(451,1504246261309030414),(453,4722897941712615948302),(454,981897982156300426),(455,1053962173263995018),(457,326706633271625102161278191962379105468438),(458,216198622717591566),(460,1288061931101593622),(462,1135039612953395369),(467,1117015863493779486),(468,9298244509318241452204),(469,235304079245374),(470,233105055989822),(476,12550791341),(478,4722897960957895114814),(479,4722897960958163550270),(480,319419663185576987853664231441),(482,10552519480646496935950),(483,12483674158),(490,132506990485703),(491,1135041812513841332),(493,4564076983260720467598091026120718),(499,122407908650548009959440401),(501,18136064199188363872485390),(504,5132046387553233741238970048954526),(505,38689980015087986548064273),(506,708166385832406592824866627610),(508,1080990368768385136),(509,39881586512057762335949638470764413062),(511,708172432675303145588157923375),(513,12987084350772745011279),(514,2287607957414295552014),(517,539789009958288712108326772750),(518,596756922703639231296482697231),(519,10552519480646496935958),(520,1135035761440448555),(522,1121529914053157045),(523,708174850526816272957429399599),(524,5111706996737213705359379518398478),(527,12765583798203610259485),(531,626470506182456906985476997296),(532,75264598438093461590319282),(534,316948317169161625720263786518),(536,184176788553790),(537,1085481872090595501),(538,74054971570132142487961751),(539,7018312956572696246439134701535258),(540,626470506366924347722572554434),(542,1094473127285817464),(543,136904701403248),(544,2332724719933924086383570313297926),(545,1035945572509343772),(547,921139219294387343398426542130),(549,16912957503),(550,8855486620551492485288),(552,75264561580636308266926248),(554,38884340952089902338576046780894666766),(562,8486484108109022879815),(566,7896044216647773003834),(567,100949475365900790123339790),(568,1080977169931051089),(579,126457193283752),(589,132506990485680),(604,9335137988668561154249),(608,9187505488733100589209),(615,8301971695704533745808),(628,87421308977238),(633,355810761995706390),(644,103366643761299),(645,1103513862249234576),(646,136903627784393),(651,136904768463029),(655,932353984919879819),(658,9298280542513844240563),(659,1585329197751697487),(662,21269940099887020675268207708645613585),(664,12322888959833724805134),(665,292180448849430021604355809294),(668,125356876333191),(672,1135011022496981164),(682,12550651934),(683,15705358563),(684,16242229475),(685,16242262243),(686,16913276944),(689,15571148995),(708,487304456397799505032901982159140729225250),(709,136905439977641),(711,16980582641),(712,9298244509316563935374),(713,10603716638),(716,139104864895066),(718,16980517096),(721,72846377841457033391915177),(722,1080992019110232232),(723,1117020816129196200),(725,11745468573),(726,75263934283211826116313222),(727,11142315338119512449038),(738,1085481873164337325),(743,32644945066125572801159182),(745,14429864083),(753,1080994218401956012),(754,131957033582792),(767,8523422700980246069390),(775,1085495068646301872),(776,1135044011537268916),(787,134704335896755),(796,9187564041576979701936),(805,1135043461982863540),(806,1135041812513849524),(807,16644907207),(817,12765583798204147130397),(822,810742502202212376),(847,134706416558269),(860,1819525176011653216),(861,14351864145614343323654),(865,14942159955973048975366),(866,15089733908562725388294),(867,15089887040847405711394),(869,1508770753335320646),(871,412459450317262138592333488881874973704217),(872,3547451),(874,129660319644891343849947155),(875,14315123789751604543522),(876,14499591230488700059682),(877,1121528814004224177),(878,3481873),(879,3514641),(881,14794739135668052885538),(884,3449113),(886,3416349),(888,8892389116998885998797),(893,38689980015087986548097041),(897,1801510777502171232),(898,139104933011672),(901,3383599),(904,62871780463815627174445190),(907,98967590600824),(908,981870484633411611),(909,846851936530965895563809734663),(920,14942313105852063088706),(923,711649014735487006),(924,1035908187906162790),(926,15052993570294320398402),(931,16980517033),(937,8412683685340961161351),(942,282280555275775397087943393298),(944,136901278662824),(951,3383643),(958,9150670557827942449320),(960,1085463729074946190),(961,8265123242997524987979),(964,76171514199765411928866988),(971,1094502817254269129),(979,711654509138894875),(987,3416435),(988,3449203),(997,7896044219949998620695),(1003,27505239328232134907518990),(1008,32342123247851515010080785),(1010,1728659),(1017,8855364976073895190575),(1031,1008905284121591904),(1094,8458049558437021455910275148619795),(1097,10551947470166701629457),(1098,1085496716772638891),(1200,1094495120471548102),(1201,8264925050529462878257),(1205,1026942225639678146),(1214,23879015370797896071069710),(1221,1121529913986039987),(1222,12550799533),(1226,10603716655),(1229,3481959),(1236,3547423),(1237,8855419025868775497821),(1241,417815),(1245,1288079525166702606),(1259,284757342233196325944452268058),(1264,3481935),(1265,3514703),(1271,3416379),(1274,138548264124550),(1276,837749804301860922),(1279,9335079445721964413122),(1280,15053002578592818323462),(1281,3481903),(1282,67705712620638843091812430),(1283,1117027414004408500),(1284,7896044218846057586715),(1289,3449175),(1296,3547439),(1300,3514655),(1301,136905573982361),(1305,138550546145326),(1306,932341891634380959),(1307,1292567181137403918),(1308,963869287847886934),(1309,14315123807345938333762),(1310,138550546104488),(1313,1876088),(1317,1044958273214808153),(1319,788217356300238987),(1320,842269348257251467),(1324,16174776495),(1327,3383631),(1330,3416411),(1331,132503299317935),(1333,1135044010932306022),(1334,1040449725382910094),(1337,138550344286254),(1340,24181431293142290460262417),(1341,1117015863494451230),(1342,136354475286641),(1348,10551947471814895312910),(1349,102266259619903),(1353,70428415436174596618125454),(1369,133056343752823),(1372,136355549806721),(1373,2040037),(1374,132505715417264),(1380,1135037413930401964),(1383,16616688715103144019930474951534026758),(1384,11142315339769518088206),(1389,133605024940118),(1391,32341053341204886998867982),(1394,1135039609732145308),(1395,9150639005139001606187),(1397,8892357580805304344770),(1400,103915594293390),(1403,3416427),(1410,1085491220020134095),(1414,1013428127551529110),(1416,3449191),(1420,1026942225639629000),(1425,8412728726839155589314),(1427,9187505493132019597506),(1429,8412728729038447247554),(1435,8892357587952331268290),(1436,13208400243661388660777),(1443,10551929457416385806361),(1445,1026918033564811411),(1446,8634058125577939419334),(1449,84629271881429188815798289),(1452,623997044361407791259610415304),(1454,9335174031211019157681),(1455,9335174029561080225960),(1456,2028466291749516060052333485178886),(1464,10551947481162623344671),(1466,7674777888649368551568),(1471,126455716888710),(1477,9298280541963685331113),(1480,16174776489),(1481,69521204589670402503540930),(1483,1121520017039089872),(1485,126455783997608),(1486,1139547611231813862),(1492,8265082710607321956496),(1494,16175136941),(1499,9187577550176570228888),(1505,1040450275608510671),(1506,1121528814205984976),(1509,65893320073950822701056135),(1512,86441553801714655652192281),(1513,7158129430352400441490),(1517,13208765037980051890274),(1523,8486470663288824971398),(1528,73148498426724169733521542),(1531,8855419025868774957083),(1532,264948488215860273458540945422),(1535,36573216146140614382264334),(1537,126456455119022),(1544,136905372786904),(1555,8929206035155875692742),(1563,7969961830321113735304),(1570,136905507012789),(1577,1044962122311327951),(1579,139104932921525),(1581,128650914431082),(1584,1135041812513849533),(1586,29922832695026112912244742),(1587,139104932790453),(1589,16174768301),(1592,711647911263723535),(1594,1121528814004191366),(1596,279806791001833873330267201553),(1597,16308986006),(1598,9298244509318241714379),(1602,136905506881749),(1614,11142189238979213516817),(1615,927828394320977935),(1618,111225898279992691517685777),(1620,7600896314770914394139),(1621,8855274911783164182555),(1622,12322934001327489499150),(1628,1139547057851531384),(1629,810742502202261534),(1633,9335169526511208620205),(1635,1135030266030686301),(1636,9150670557278186635437),(1639,6125867118507732276264404146053134),(1641,72846340947976033335263408),(1643,8855491099955487432747),(1644,623994928445985477490598428826),(1645,711630868967972894),(1646,10552672619533146218510),(1654,1135028616763613340),(1655,1062978720112394410),(1656,136905574187238),(1659,16980074672),(1663,72846193360509896266252482),(1667,1026915284316053651),(1670,86867861291024),(1672,138555109933185),(1676,15975159617400802197518),(1679,9187568539678377894089),(1683,1080981022584717456),(1685,1117015867252736089),(1691,70428415467721786926940354),(1696,11745468558),(1699,13208400244761168773223),(1701,16175112368),(1703,16980025520),(1704,1139536061862871208),(1705,1139536061862895788),(1706,13208400238713586245711),(1707,1135020365459497041),(1711,9187577552375861838018),(1713,23021338347661456369435631926623548306756984127644),(1716,125356406595756),(1717,12148007059),(1719,1080962878159519856),(1727,810742502202146832),(1731,1134986274088935439),(1733,1135024764042879065),(1736,72846488427326089177825432),(1739,1035947775424913498),(1741,138553901891703),(1751,1135026965347295259),(1758,10552672637127211859982)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1314897 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18bc492832b0c35 0x3ec2ff8cf1173a 0x2d1c1cc806f11f2 0x1c9451487b9031e) (w 0x1a0409f82ad0e52 0x22b441e8d0d103a 0xaf40a886b711ce 0xb64068826105ce)) (q (w 0x6cc0db81af034e 0x23455d808904d2 0xf4352804d014e 0x23605b82e68113) (w 0xb6a05bc1a90b59 0x7140f582e70362 0x6fc01e82d90386 0x54573813a81a3))) (q (q (w 0x2b9c127821c8277 0x4fc34081d1002a 0x6c40d4884910d6 0x2ae435988bb100a) (w 0xd94173415182ae 0x1bcc12389ef02c7 0x21146558047027a 0x6a40e3807b0362)) (q (w 0x7440c3801503f6 0x54445b88010d02 0x1340688ab902ae 0x4f2068c089007a) (w 0x6140d88cab03c6 0x2ae403d868119ae 0x1a0c0c5415182ae 0x20041698150837f)))) (q (q (q (w 0x55c0b480151ade 0x28a444981be82a3 0x22ec402813b0e26 0x1a0400a81510d66) (w 0x17ac2b9413b82ae 0x5462a986a50b6a 0x4bc094844907cd 0x40401682a10166)) (q (w 0x70436c86bb0e3e 0xda41ad41298dae 0xf4c2f783110792 0xbc2c380b30ae2) (w 0x4a2097c6b30d4a 0x353c123812f111a 0x57c0fb828504fe 0x2c4436e815103fa))) (q (q (w 0x1bd437b8af70dd2 0x220449d89bb0de6 0x256c2a9815311b6 0x1ef2094c67f0d66) (w 0x3f4073861f0daa 0x54c352826d0856 0x111c15f829e825f 0x5463db89ef0d4a)) (q (w 0xda42f58bdb07a1 0x2bdc35285b90b6a 0x6fe37a8b110de6 0x6fc0fb8b390dad) (w 0x1bd4588815104d6 0x154c35986a50de6 0xe8c02b41518f7e 0x1cc00785e30762))))) (q (q (q (q (w 0x57c14c82411696 0x2c343a989ff05ce 0x103c5e880fb120e 0x1dc09786bb02a2) (w 0x2124094806f00e2 0x256c0da85531056 0x220446d880511ba 0x22ec49e8cb91276)) (q (w 0xa040c581870d66 0x6c40b7868103b2 0x4ec3418ab90cfe 0x764077818502ae) (w 0x55c340813b0cfe 0x1c40d481c680e3 0xf402681831572 0x52038c0d10112))) (q (q (w 0xb4c0af82e701c2 0x38632182d680ef 0x1dc6b780ef82d2 0x253440081a910ce) (w 0x47448141298d02 0x198c13484250532 0x27bc532814b0566 0x8dc0cf870d108a)) (q (w 0x91c03b8cd710ce 0xb4c0af82e7002a 0x4a449180ef1ade 0x19fc4a6891312aa) (w 0x200445b86810d06 0x344044804d12b2 0x23244b5407780e2 0x1a8c58c85490792)))) (q (q (q (w 0x27bc1be41298ce6 0x1a4386814b0532 0x67c0ac8237107a 0x242c1a1830f03f6) (w 0x2aec45688c91242 0x18c0b8412f802a 0x190409781a90a9e 0x15ec09486790d2e)) (q (w 0x32c0ed86831576 0x91c340867f0ab6 0x185c17c406385ce 0x216a094c2b307ea) (w 0x16e409487a7027e 0xffc20b825103f6 0x27bc57b8a131452 0x1c34387871306d2))) (q (q (w 0xc94083809d0766 0x2aec0da81b10352 0x6941a1409d891a 0x274456890b0986) (w 0x1a5c3208311061e 0x19ec629857f0ac6 0x8b411580630cee 0x73c16982e7048e)) (q (w 0x19fc1b6855b0196 0x5455d86810d06 0x1a04476406382d2 0x32a464f813d03f6) (w 0x1fcc0d881a910ae 0x5403188a711ce 0x34404486a5009a 0xf403b86b700e2)))))) (q (q (q (q (q (w 0x7645af81ce80c7 0x2aec068806302be 0xc0c1c7406380e2 0x33204ec5e5089a) (w 0x49429983610722 0x7f404e867b091a 0x3ec509890907d6 0x5c414c86f5022e)) (q (w 0x18f43128cdd001e 0x75c436806f012a 0x246415e8af119e2 0xb9c0d48953020a) (w 0x28cc2d586870d12 0x2aec3528a3d0662 0x238445e893f1106 0xb6411a81b5105a))) (q (q (w 0xd8c2f240959296 0x2c9a04ec1a1188a 0x16044a9867b0706 0x2c442bb85750aa6) (w 0x21b418883990dea 0x90c0d483cf079a 0xa64173817101f6 0x33c429282910c8a)) (q (w 0x212c4a588e11576 0x25404e895d0362 0x76416c88bd0d4a 0x1ec51b837a812b) (w 0x93c0d881a910da 0x23d44038095002a 0x1c403b806305b2 0x13401e808901a2)))) (q (q (q (w 0x254c0b68918807b 0x1a1c34488bd100e 0x1804040406390da 0x9d4147817b0116) (w 0x1c42038c29704e6 0x130a03bc12108fe 0x66408e80930b22 0x4d405b800f00ee)) (q (w 0x31f203dcabb15d6 0x27c040c3cd0b7a 0x2f1403d80090226 0x3044045864515d6) (w 0x19c36d8027087e 0x17a413280710532 0x22c5cd40719576 0x1c4173828b0522))) (q (q (w 0x1a241fb802a80e3 0x114430380230d0e 0x2eb4114823118ea 0xae32e82e70e2e) (w 0x2aec015825f039d 0x11c128402b80e2 0x8f43898a2900e3 0x1ec037808080f7)) (q (w 0x121c6298603045e 0x18c5ba81ed0c9e 0x6d40d881a910da 0x100400a824704ca) (w 0x18e01580171a22 0x183c32781b7099d 0x5c688840100c6 0xae01e804d0056))))) (q (q (q (q (w 0x18e0c880710f95 0x5742c586871715 0xac57282630362 0xb54173402b807a) (w 0x97c07b880e80e3 0x1a0c1f88071048e 0x6bc16a8b910d02 0x542c7819f074e)) (q (w 0x163c3408ae680e3 0x22609f821c8103 0x24e3278601079d 0x163c14c859d0332) (w 0x52c2cc409585ce 0x27bc04a82690566 0x22453d823b0e1a 0xb9c1238265100a))) (q (q (w 0x2562c780171972 0x25403780930b39 0x5c35a8cb905ce 0x212404087470b1e) (w 0x1c400a86b51176 0xf2040c58f002e 0x1a0c5e540938e8e 0xe0204ac0990232)) (q (w 0xccc1b488f91a56 0x18041e783cd0622 0x35ac2ce890b140a 0x69404a8b7f0d06) (w 0x9943fc808914f6 0x24c4078d4f048e 0x2044568925107a 0x134038867f002a)))) (q (q (q (w 0x163c00b868103ea 0xac032803d0056 0x47c03b4071807a 0xa3c2638299022a) (w 0x17f43518459140e 0x163c33f82e50b3a 0xb9c34e860680ef 0x6d44ff8b0500ee)) (q (w 0x6a40db84010272 0x20634184b880ef 0x21643fa87e11201 0x26a41e280ae8127) (w 0x1dd419340959442 0x24c21280950f4e 0x22a403a82a68127 0x54049881110a2))) (q (q (w 0xcbc5bf860880eb 0xd145a68359065a 0xd9c03b83030102 0xac34080710802) (w 0x17c398402b807a 0x7ec123816280e3 0x27bc65488ed199e 0x11c37b8a030de6)) (q (w 0x229c0d8883710ae 0x540db81a9193e 0x23d4340802b009a 0x67400f40778056) (w 0x54015807711ce 0x354a015c03d009a 0x96c6a588f502be 0x354203bc03d0056))))))) (q (q (q (q (q (q (w 0x43c0dc408182be 0x19e409a837501f2 0x75c14c859f00a2 0x299c28b8291059a) (w 0x1460ae81d914b2 0x4da049c8e10981 0xc0422f8bd301ae 0xf5c326869f09da)) (q (w 0x238457540958d12 0x19e404a86930c7a 0xfdc1e18cef0126 0x26c3038d91006a) (w 0x2bc41188a35011e 0x1440e785ab044a 0x29646a5808102ba 0xd60e8825b03b2))) (q (q (w 0x96c6a581c51ad1 0x2af41ac8d6280a3 0x17546af85a7060a 0x1004303860f1a96) (w 0x19e42148692811f 0x23c2ab81bd01a6 0x2040e78a670522 0xd9c303823100a2)) (q (w 0xd4200860f0362 0x352c03b8a5903b2 0xae01e802b04b6 0x7c40f040358d0a) (w 0xf61738c0306a2 0x2e405e8a6d0241 0x99c06c81b3034e 0x15ec28f800e80a3)))) (q (q (q (w 0x184403485090576 0x1440e4825d0446 0x7c401e829903b6 0xd0400a405185ce) (w 0x1a601a82d9009a 0xaec0ca82b911e9 0x191412086910a12 0x73c16182e7013a)) (q (w 0x87c0e882d703b2 0x2aec03483b90336 0xac01a815d05b2 0x4842868b58806b) (w 0x1a4428480b70692 0x27432186450482 0x7640e782c305ce 0x6a40e882d703ae))) (q (q (w 0x2aec0da83b90336 0xd4015811b00d3 0x23e08d802a80ef 0xb0c0e782130661) (w 0x4840068051058a 0x1a1455d8299004e 0xe541bc882c801b 0xb9c123886d1b0e)) (q (w 0x5429b800d056a 0x1a140d481b7036a 0x19ec5e185e4801b 0xc42578d1f0692) (w 0x1dc02688f5001a 0xac04786910d0a 0x15ec2f2400d806a 0xac345800c8063))))) (q (q (q (q (w 0xd6345802a801b 0x68c05b81350869 0x364608808b02aa 0x1a3c52c80670ab6) (w 0x162c0e782c305ce 0x87c29c8299006a 0xac55d858f18d6 0x1a140ae4035801a)) (q (w 0x28f201ac0350056 0x103409040518586 0x14e407d80d9072a 0x9c412382991806) (w 0x14451e82e7039a 0xe74028c86d18d6 0x13400a86850d1e 0xd40d481b5036e))) (q (q (w 0xd6006802b18d6 0x96c52c8cf70a81 0x340158c6b006a 0xae2d18cd2801b) (w 0x18e201ac3090de1 0x4c023404d860e 0x1de35b8402808f 0x2e4a047c01315bd)) (q (w 0x5ac69b409382d6 0x2661708404812b 0xa8a04dc4b5186d 0x4c0f2409f9822) (w 0x2e632d842c815f 0x3b205ec9951a31 0xbb405240cb8206 0x336009852c814b)))) (q (q (q (w 0x171a068c58b08a1 0x33bc30280d38af2 0x8142eb8781009e 0x4c205404f84aa) (w 0x1ee170807a81af 0x217206cc5950f11 0x3b60428c71036e 0x1fc0a586cf0475)) (q (w 0x6943fc883d103a 0xfc41238265033e 0x242c456800d1a9e 0x1d1c40740f7878e) (w 0x1aa40fa80f700ca 0x2ae4342867f124a 0x1a0c00b86b50d02 0x76466140f782ba))) (q (q (w 0x74412d808081f3 0x2ae435a891d01ee 0x206493801702ba 0x107c435819f1091) (w 0x1d3c4d48a6516e2 0x1e9c0b040f78eae 0x14ec0d381af10d6 0x1aa40b98371100a)) (q (w 0x21aa082c3730d6a 0x4140428357034e 0xdcc35a83b501ee 0x353c07c81ce81ef) (w 0x5407cc1d104b6 0x245c62d88bb01ee 0x16742b380810d6a 0x1aa453e8ab90d02)))))) (q (q (q (q (q (w 0x5c0ae86850d06 0x4fc0514081801a 0x6a443680ed008e 0x5400682bd0a6e) (w 0x28e00b80810d52 0x222076c2fd1211 0x6dc436880703c6 0x22f420880a30352)) (q (w 0x141442586a9002a 0x22604080170a06 0x20b435486a501d9 0x22634880888147) (w 0x2cac24d806b14b1 0x22412d8d4b11c2 0x20400b850302ae 0x6a40db80a280d7))) (q (q (w 0x1a340354089836a 0x24e217809280d7 0x28e12385af14e5 0xaf400a8411055d) (w 0x280c05182e703b2 0x4fc37986f713de 0x212c403807d008e 0x6a40d881b710da)) (q (w 0x22f42f486a9001a 0x55c34689530d22 0x222076c081002e 0xed467f83050126) (w 0x24e4708941001a 0x334a07bc1b106f5 0x23844a085e90146 0x22425685a7094e)))) (q (q (q (w 0x1bdc5018ae5076a 0x6c4425813f031e 0x6dc403807d117a 0x1ac0ab80ed0126) (w 0x5c354800d12be 0xd44a940a38102 0x2c8c25685a70146 0xed40d8808915ca)) (q (w 0x24c4708941001a 0x1ac0ab895f01da 0x20201ac081002e 0x1a4401a886d0352) (w 0x20143598800806b 0xd6341803480d7 0x1f34137829d0cdd 0xd5405e85cf0582))) (q (q (w 0x9fc317807f03f6 0x96c09986a3002a 0x1764303824705ca 0x2154430830f0722) (w 0x164c29b8d0d109a 0x1a942f481b51016 0x21941b9858110d6 0x21440a5800d0d02)) (q (w 0x20bc01a885b0d0a 0xd8c2a6848d0362 0x2040d4886d0b3a 0x5403f8ad08113) (w 0x1dd44318a2103b2 0x129c42c843713ae 0x34341da848d0112 0x19fc43485930a6e))))) (q (q (q (q (w 0x34340886506e6 0x21b434288510296 0x6c4417803510b6 0x2d2044c0810352) (w 0x2bdc159836f0c2e 0x1d5c3a786d114ca 0xdcc03f81fb06e2 0x24c11983c68127)) (q (w 0x153c1e985fb0c02 0x2194428814b0112 0x1a04342859d10d2 0x216c430800d0cfe) (w 0x20bc29b8d0d006a 0x6a400b886d0362 0x309c03a40898102 0x1a0434283d510d2))) (q (q (w 0x5403f869b0cfe 0x6d4006824704b6 0xd442d81b70362 0x13bc2c985371a1a) (w 0x218442a89ff0a92 0x2240d4886d0a1e 0xac3be40938102 0x109c288850f0d36)) (q (w 0x2154044886d0126 0xae04081a910c2 0x6a401581c7002d 0x97c0d5402b8102) (w 0x49a044c01702ae 0x254c03e81030292 0x20b442588071212 0x6dc0d881b51232)))) (q (q (q (w 0x5c0ab825f0112 0x3401a80810056 0x72c2e28b228113 0x1f41ed854d0112) (w 0x212c40389530282 0xd400688e11232 0xac04081b70362 0x5c0ab825f0d52)) (q (w 0x212c06589088113 0x52049c95f105a 0x28e03780850402 0x22f4186836901a5) (w 0x3c2308209083a 0x5ac59b818901e6 0x152c0518093066e 0x192c303868f0a9a))) (q (q (w 0x175c664860512ba 0x72c12f80890d0e 0x6c40da800d0392 0x55c354802b0102) (w 0x22601a80171232 0x28e27c84f70e61 0xc9c0be842300e1 0xb400c83170146)) (q (w 0xa7c0e0826d0d86 0x36bc45e824d03f2 0x24fc416884b100e 0x26410c81bb11be) (w 0x1bb437a8919072a 0x6443798a6513de 0x86c2c440198d52 0x5f4211861700be)))))))) (q (q (q (q (q (q (q (w 0xbac1b8402d864e 0x3141e98315063e 0x13bc27c84f70a9e 0xfac14f826d005a) (w 0x201c6d788bd1296 0x24fc4af882d1096 0xe459188df1106 0x16fc12280a10016)) (q (w 0x5411981d90baa 0x1ba458889e10032 0x1bdc37689ef14ca 0x47c0c886f30dea) (w 0xaf4145829901f6 0x6d400683b505ce 0x1a9401581b70352 0x73401a89190d52))) (q (q (w 0x6c45728a3d04fe 0x5c0ab80890102 0x91c51b80f68033 0x55c12d86a9002a) (w 0xb604081a9002e 0xd401680190d25 0x14400a40198c1a 0xc7c4a5804903b2)) (q (w 0x45c4fa80390d76 0x1074215848b023e 0xf74188836f1476 0x25f427c84f714ca) (w 0xdcc0b086f306d6 0x201c4a981411512 0x237c441893f1096 0x6d400680190d1e)))) (q (q (q (w 0x2040db81b10352 0x24640ab86a90056 0x22f200cc035002e 0x7040bb868b0582) (w 0x2d4c095829b015a 0x1d7c07e80c30192 0xdbc17d80a30eba 0x1bb453286e907ba)) (q (w 0xdac27c84f7091a 0x5841ed86f30dea 0x254c0a08a8906e6 0x24fc416884b100e) (w 0x1a1c4af88df1106 0x6d4006801912ba 0xac04081b70362 0xd400b89190d52))) (q (q (w 0x7f4022401988c6 0x22f45b0802d80b6 0xf741db831d12a6 0x14cc343868b07b2) (w 0x2ffc4ae86f30442 0x50454484990206 0x20b442589090126 0x64441893f12be)) (q (w 0x1aa448c880700fa 0xd400680170d4a 0x2040db81b1036a 0xb445c40198056) (w 0x13e41ee868516c2 0x58424c836b0e36 0x20a443f893706e6 0x19fc401894f120a))))) (q (q (q (q (w 0x1bcc0a086a5001a 0x1bdc4f086f51426 0x2092016c6a91512 0xdbc1b9890117fe) (w 0x2a243798a65005a 0xb6354800d0282 0x2452022c67f108d 0x11401680498cfe)) (q (w 0x6dc0d881b5006a 0xb600c802b0102 0xb2022c6810031 0x122016c0190d02) (w 0x52024c019006a 0x22e4123825b0fc2 0x1a143038803129e 0x6401581b70cfe))) (q (q (w 0x14602480810d52 0x19fc46c869b01d1 0x50459183da80e3 0x2264a7884711b2) (w 0x6402885d900e1 0x24e2028c02d0102 0x19fc04440718cfe 0xac0d88051080e)) (q (w 0x1c402480810d52 0xb60068019005a 0x2fdc029833b1299 0x14dc006802d00a3) (w 0xac04081b1006a 0x1a0435980490d52 0x3ec1ca402d8032 0xe1c23288f68093)))) (q (q (q (w 0x16bc488405380aa 0x1bdc501845500ea 0x156354801500c6 0x1a8c1b18647098d) (w 0x15602a84ef0a9e 0x309a024c0490531 0x1524287816b0872 0x15408a804900e6)) (q (w 0x6d401a800d076a 0x2040db81b10352 0x114016860d0056 0x1aa400a85670d0a) (w 0xb9c2fe8601048e 0x1940e780190b3a 0x2e4400c859d0ace 0x1d1c0e7402d94b2))) (q (q (w 0x159c01682cf05a6 0x62a016c0190b3a 0x1acc022802d00a2 0x6c401a8537001a) (w 0xb6354802b0102 0x3ec00a824f0729 0x31e43408186808b 0x245c00686a912ae)) (q (w 0xac0db8805006a 0x2040d8802d1092 0xf7405140498032 0x5041b9816106d6) (w 0x144340895080a3 0x245c02485e90d72 0x236c49d8849100a 0x14dc00686a9005a)))))) (q (q (q (q (q (w 0x2040db81b1006a 0xb600b80190056 0x1fec00b80f900d5 0xb4042807d0fda) (w 0x340db802b0032 0x1f465d40178102 0xbbc19140199afe 0x240c0a688588057)) (q (w 0xf02016c8f70fea 0x20b4436880707c6 0x24a40da81a9036e 0xdb201ac6b7001a) (w 0x57c1738b5d0d0a 0x7240e1803505a6 0x35fa024c56d002e 0x1234633867b03de))) (q (q (w 0xf8c66d87e70a66 0x6d435486a5001a 0x1460db81a9002e 0x32ec33683c11afd) (w 0x15b400b800d16be 0x542f8823c80ab 0x2c4402a81d10aea 0x14c43ab87511442)) (q (w 0x6d40d481b700a2 0x3418d86a90d4a 0x1565af880e80a3 0x74400a89630479) (w 0x79c29887571442 0x15400686a9076a 0x19600b86b70ada 0x6cc0f981ef1495)))) (q (q (q (w 0x14402a8065034e 0x1aa43528017001a 0x1462b684630d6e 0x4b201ac049006a) (w 0x1c7c39882a10922 0x2b3c36c81c101ce 0x37a024c05d00be 0x2c4017804904fe)) (q (w 0x1b7418e83130166 0x1bd437b80210dd2 0x40c0c883e301c6 0x6a40db886d100e) (w 0x24fc4a581b5105a 0x3449488df1106 0x1adc35480170cba 0x74400a4021806a))) (q (q (w 0x1aa40e7823d0093 0x64437b8a0300cb 0x1aa400b865d1486 0x79c0d48cda80d7) (w 0x7544314071876a 0x75448f40739976 0x2060d4880f00eb 0x40c035824f0091)) (q (w 0x1aa40ea87fd1046 0x1ae35b808100e6 0x1d2039c761002d 0x1cc35b806b036a) (w 0x1ac0db807480d7 0x1a8a035c6b700e6 0x2edc261868101aa 0x1d600b81b70366))))) (q (q (q (q (w 0x166c03a82d702d1 0x315c63382cf16be 0x5c03581c50c86 0x8601a802108c6) (w 0xdc449086830f05 0x341da81e70d02 0x18d430e406b8d6e 0x1b14567873d04d6)) (q (w 0x1d602d805f0d4a 0x50c073826d019d 0x16c052807501fe 0xc74189802f00be) (w 0x21a41c380b30162 0x214c686884d10be 0x41c031880b00e2 0x278c03581b50352))) (q (q (w 0x1c4c3db86df1452 0x19fc342823d0e1a 0x57c1738015048e 0x1aa400680f505a6) (w 0x8423186b702ea 0x280c0ec83208043 0x40c07181910dee 0x6dc416886d100e)) (q (w 0x24a44a581b50352 0x1adc35480350042 0x1a402284888043 0xd600b86a9095e) (w 0xc2022c6851211 0xd42aa403186b2 0x114257867b0062 0xd600b80a70372)))) (q (q (q (w 0x1160db8685100d 0x11402dc68505b1 0x6d402d4035806a 0xd40d4805a808b) (w 0x76c1444035808a 0x7240af867f069e 0x47414c800d076a 0x16e0ec8054808b)) (q (w 0x23240f5804504ce 0x2fc2022c017034e 0x74c0e88b9d000a 0x353c169871703aa) (w 0x69c08e804505ce 0x5c32e800d076a 0x15cc18f8c64800b 0x9ac13680390aea))) (q (q (w 0x249400785f10432 0x247c5ce802700ca 0x77c0ea85d30532 0xab4157880f04d2) (w 0xb9c6a782bd05a6 0x5c32e8a43001a 0x22b446482d90d4a 0x7ac02a40458d6e)) (q (w 0x9640dc4055802e 0x190c2d78a2b1122 0x75434080731242 0x14456801700aa) (w 0x16bc4904055848e 0x1540af80150d02 0x2c445018045048e 0x1bcc37a86f713de))))))) (q (q (q (q (q (q (w 0x1442e8047027e 0x1aa416c88ad11f2 0x5d401080350d6e 0xc43418c26800b) (w 0xd34257867b0e0a 0x57c1904031802e 0x2802022c2470d52 0x9fc5af86c70ada)) (q (w 0x17402281eb1472 0x2c40088347005e 0x1bdc36e8a030166 0x282402383e305ee) (w 0x21d442c88190fea 0x91c01888a911f6 0x5d40108035001a 0x6dc0d48017036a))) (q (q (w 0x93c03d4055800a 0x1fd4454885900bf 0x7bc00a867b095e 0x353c169807303a2) (w 0xd4354805505ce 0x5c0da81750042 0x15600281b70352 0x309a031c62318c1)) (q (w 0x68402b8b9709ca 0x76412082431526 0x2c400a8a3300b2 0x18c1738247047a) (w 0x47c054800f03de 0xc442448483022e 0x29e436e8a0306d2 0x1bdc33c867b066a)))) (q (q (q (w 0x3dc257813f07c6 0x24244368807117a 0x6a40db805511c2 0x341da8035000a) (w 0x840ba86a9002e 0x1fc0a38c70800b 0x340af80f5002a 0x6dc64f80488043)) (q (w 0xd600683b50352 0x6a40db815b10d9 0x38400a40499252 0x6dc01a8c9f0032) (w 0x5c00683b50352 0xd60e880728033 0x1fe402ac2591a9e 0x34042807d1122))) (q (q (w 0x22440e8805a80af 0x21740d387f900fe 0x124010801900ae 0x1adc3548017001a) (w 0x3846b74005800a 0x1fc00a815f03a2 0x5200cc017001a 0x3d4433808500aa)) (q (w 0x3400c8801034e 0x57c01a40198d52 0xac0d384708093 0x2fe40a5837310ce) (w 0x1a0c62d89131356 0x341da89230d02 0x5d435480170cba 0xae00288b70032))))) (q (q (q (q (w 0x9fc017805d0dc5 0x91c03980b30162 0x1ca017c2e7008a 0xbe01782d3059e) (w 0x14c40f781931205 0x278401781d5128a 0x200437b86dd1406 0x25c38180c1104e)) (q (w 0xac29b81b5036e 0x24cc00b865d001a 0x1a14002801910fa 0x25c041818e8033) (w 0x340db880100fa 0xc82015c1a910ce 0xbe354824704a6 0x16002801912b1))) (q (q (w 0x20e200cc0ef002d 0x210433d8051095e 0x5c03981d503de 0x20bc00687e900fa) (w 0x6c442580190352 0x20e2022c1b7000a 0x91c27981030062 0xb4c0af82e7002a)) (q (w 0x2024417884b008a 0x340da81a90362 0x182022c0050d52 0xdc41cb803b0002) (w 0x3f436f89e30162 0x63438980018202 0x85c2d5802f002a 0x1f412381eb00e6)))) (q (q (q (w 0x79c40e885d05ce 0x6b40cf82d50ff2 0x21dc41e81af0032 0x1adc02282d9118e) (w 0x14354800d076a 0x1c4c00084f28077 0x85c2d5802f002a 0xb9c12381eb00e6)) (q (w 0xf8403e801905aa 0x219c400892305b2 0x67c0d781b1104e 0x211446a887d035a) (w 0x14354800d0076 0x252c05c89088003 0x12bc246800d0002 0x262c2924005802e))) (q (q (w 0x5c00280fb0532 0x169404e828c800b 0xed4693835f16b2 0x6600b867b001a) (w 0xa342d2868919d9 0x153c00b867b013a 0x140db81b10032 0x3ec6aa8042805f)) (q (w 0xeb414c8a291336 0xcc4559828f0756 0x160433c800d0002 0xbc23180170cf6) (w 0xbe00281b10352 0x1a24103821104f1 0xee0d88a090e32 0x24244b08025172d)))))) (q (q (q (q (q (w 0x1bec53c82110622 0xed41f1807d0076 0x252c4038017001a 0x6c40028019005e) (w 0x33b2012c001036e 0x2e5c163809509c2 0x290c012885910aa 0xbc33d83b50cba)) (q (w 0x6dc0d880050032 0x1600680170352 0xb1c676879701b5 0x81c00c80fb172e) (w 0x197452184af017e 0x6c40db8001002e 0x12a00cc00d076a 0x643e588a90562))) (q (q (w 0x1fbc459885100fa 0x6d40068005114a 0x256422581b70352 0x26a4025886c800b) (w 0x3ec2c08ca50f66 0x12bc103867b01c6 0x6a40008017001a 0x21b200cc959000a)) (q (w 0x17c1e340258352 0x64012807d03b2 0x6c40db81a9036a 0x22f40068959000a) (w 0x960ec8a8a8033 0x140128019100d 0xb72002c1b70352 0x76433b867b0a16)))) (q (q (q (w 0x32940154019802e 0x1c4c3858a290f52 0x15740d88001047a 0x5464f80190b02) (w 0x6a40db800503b2 0x1ca00cc00d076a 0xae4c682e70586 0xac12382930031)) (q (w 0x140d481d503b2 0x5c034803c8033 0xcc2017c019000a 0xbc161803b8d16) (w 0x1600b80050032 0xdb200cc017011a 0x7ac5af807302be 0x1a14017c01716ba))) (q (q (w 0x1200cc0050032 0x741d6403d8d0a 0x8f442c867f1406 0x41c0128c9f00f6) (w 0x41da81a9036e 0x91c00c81b1036a 0xf41e380050062 0x7600c81d9001a)) (q (w 0x353c16981d500e5 0x1400c801d05ce 0x1fe44b18c9c800b 0x343404280468033) (w 0x28a400c80a7034e 0x8441d683ab1406 0x20f4456891f0026 0xf1c00f8b9d1246))))) (q (q (q (q (w 0x75400282d50002 0x353c17382d300e6 0x124006801719ee 0x76401740199a9e) (w 0x7ec06e401d8032 0x343448580850fae 0x5a405381a70d06 0x22b40068019048e)) (q (w 0x400e83c7003e 0x2bc0844025800a 0x3d449081e70042 0x4c01280730d02) (w 0xf1c00f8923115a 0x341da81eb003a 0x6412380050002 0xd0445040198d0a))) (q (q (w 0x40028019003b 0x1de452f80528043 0x45c494852707be 0xa641fd800f12b2) (w 0x16ac3128689198e 0xac1488d690662 0x290c037824305ce 0x341da80190cba)) (q (w 0x76467881d703a2 0x9600b8021000a 0x5c04e8d4100e5 0x9401081d903a2) (w 0x21b400983f2804b 0x35ac55988bd100e 0x9644fa80f10ba6 0xa4414c82e701f6)))) (q (q (q (w 0x401283310a4a 0x764678800d0032 0x9601081d7002e 0x247c09880cd10b9) (w 0x23243fc88ad1216 0x104436402f9246 0xc2c45540318026 0xc440888b91152)) (q (w 0x3ec2e9810b1566 0xa64123802f08e2 0x964000868d0a4a 0x1a3c198829105ce) (w 0x33c401286870032 0x8400b800503b2 0x102018c00d076a 0x27e439b82110026))) (q (q (w 0xed400080310e72 0x3ec34681d7001a 0xb9c12c85250532 0x6434783310522) (w 0x76467880250d0e 0xe4a018c021002e 0x43439c8ab3092e 0xc4683811d09d2)) (q (w 0x91c12c802f08e2 0xa4414c82e701f6 0x1a3419885250392 0x75c012868f0d0e) (w 0x840ec81d119e2 0x1974521800d076a 0x640028001002e 0x10ac0a283268043))))))))) (q (q (q (q (q (q (w 0x297c3b780790d86 0x228c3f788b91156 0xb8c3bc883310e2 0x11c41df83390026) (w 0x400683b5003e 0x1466380210072 0x6400289290032 0x8e2012c0191296)) (q (w 0x67c0128ab3023a 0x5c00683b50692 0x960c280210012 0xa645f3862719e1) (w 0x5c00683b5023a 0x2b6a017c0210006 0x3447c88a90246 0x1a1c4a14031800a))) (q (q (w 0x196c48f88b30246 0xfe4002800d0062 0xc40cf84428063 0x22ca018c02f1b2e) (w 0x22a423688b50696 0xefc00986871156 0x331c0d2892908e2 0x940178031033e)) (q (w 0xed400c80050002 0x196c1c94025801a 0xc645988a908da 0x4c6cd8d8b0779) (w 0x293c0d280fb0062 0x400f84711142 0x59c00683b50032 0x24a4012802f0042)))) (q (q (q (w 0x11ba012c019000a 0x5ea017c65b0862 0x7141c580fb0066 0x400b83310422) (w 0x54c1b540318032 0x4c1da890b0f06 0xc434389210d12 0x1f4009802f11f2)) (q (w 0x22b448f81e710ba 0x1400089230ff2 0xce012800d076a 0x1a2401cc0311295) (w 0x3403e80130032 0xe2c0818822807b 0x23fc0008ab3035a 0x10e00c894a8083))) (q (q (w 0xf4021802f1211 0x1f400980190002 0x1a24018402f801a 0x4c00c80388063) (w 0x104298802c8073 0xeac06b89e11452 0x401c8ab3075a 0xed40198471004a)) (q (w 0x365a016c013001a 0x27844d483ad1376 0xe600980530eae 0x3ec246832917cd) (w 0x26a43bc804b00ee 0x341da875714be 0xdcc48c403d802e 0xe401e8cad12a6))))) (q (q (q (q (w 0xc017802d0d0e 0xcc1da84710042 0x1f400980190002 0x1a1c0754003801a) (w 0xed4016891302fe 0x3403e80130066 0x7fc1d6402d8006 0xc44a283f91206)) (q (w 0x1f40018945005a 0xcc00683b508e2 0x6440380130002 0xe012801910da) (w 0xe00180191179 0xcc40c680fb18f5 0x2284285801f193e 0x14000800d076a))) (q (q (w 0x5c0018cf10032 0x160407289288027 0x6e466381350cf6 0xac16582470d22) (w 0x66c1dc81d100e6 0x290c009820b02f2 0x3401080190cba 0x4e00b8003000a)) (q (w 0x74415d82e50055 0x594528820b052e 0x142c01d40258042 0xc6788013004a) (w 0x922001c019002e 0x290c67881d10522 0xb9c01080870cba 0x74001801704b2)))) (q (q (q (w 0xe00c80050002 0x6400181d90039 0x182a000c001000a 0xd740d18ac900ce) (w 0x5c000858f0606 0x13cc12383a88007 0x19745218226800b 0x21b2009c0170002)) (q (w 0x130c08e88a1000a 0x4d433b800308b2 0x3ec009809f18ea 0x14e4347821f0532) (w 0x1974521800d18d6 0xe00080170b1e 0x1fc43681a7100d 0x47401b4005810a))) (q (q (w 0x69400082991736 0x1a1c0684019802e 0x23c16d8c5b0452 0x2b9400c82690516) (w 0x8d42f4865d033e 0x22f447082e7057a 0x42c780050006 0x36200cc00d002e)) (q (w 0x1a1c068801d8452 0x5c17380010b1e 0x23c4d980988043 0x21b401089530822) (w 0x238445e80050032 0x8d400180010b1e 0x5c17382bd001a 0x42c789288033)))))) (q (q (q (q (q (w 0xa40554021802e 0x19c36d8c11082a 0x5c00683b50532 0x412f826300e6) (w 0x16046a38a6a804b 0xa5c21e817b0406 0x17a432e8953004a 0x1c3c58886a5046a)) (q (w 0x98c0398005047a 0x5c000858f04be 0x3400f86a9048e 0x67c331884a8053) (w 0x80c48c8dbd0882 0xd1c01486870d1a 0x2cc0b983870022 0x299436f8a2913c6))) (q (q (w 0x355c11e870d0e26 0x24fc45e8005100e 0x8400f86a91106 0xed400c824704ca) (w 0xc00080170b1e 0x98c21e4005801a 0x400b865d04be 0xe342048ba88023)) (q (w 0x81402786070b8e 0x1844039859f0bae 0x1a342c7800d076a 0x76434385590b16) (w 0x141e3800104b6 0x336200cc0170006 0x3e00787e504f6 0xc6c32d86cb0a61)))) (q (q (q (w 0x6e404d894b1212 0xf4c05d801b05d2 0x2eb403786070b02 0x70c2d58af10462) (w 0x29642c7800d076a 0x141e3825b03b2 0x6e00080170006 0x163c4fa85d31211)) (q (w 0x7e00b80230002 0x21b4416841912b9 0xc2456486870d1a 0x181c00f84630986) (w 0x4d40dc80870176 0xa642cf8679091a 0xb6c53385170522 0xf1c12d8a590b1e))) (q (q (w 0xfc00b8003000a 0x7e037801b0002 0x296400f82cd0069 0x40018005078e) (w 0x75c036401b8036 0x29642c7801b048a 0x141e3825b03b2 0x6e00b80010006)) (q (w 0xba444a8ac90c0d 0x19e408e84c30612 0x145c14882990b3e 0x91457881cf14ce) (w 0x1974521800d076a 0x2b940d281a714b2 0xf1c12d801b033e 0x5c2c78003000a))))) (q (q (q (q (w 0x604007401f8002 0x126c5d4841305fe 0x1cc00c82310c0e 0x65c048829914ce) (w 0x2b9400f80230332 0x296400d81a7033e 0xc00283c704b6 0x42c7800d076a)) (q (w 0x321459b4003802e 0x1cc11886070a9a 0x19745218a6704fa 0x96c0098a590006) (w 0xb1a002c0170002 0xa6405b8121041e 0x2840058009000a 0x1340ec81a903a2))) (q (q (w 0x341da825b036e 0x6d4000865d1486 0x1600b80230006 0x1b6c012833d03d1) (w 0x5c32e8a4300ce 0x2e000825b0006 0x2acc0a7400f852e 0x3c10f808b040e)) (q (w 0x327c0058011051e 0x98c12d8073002a 0x341da824704be 0x6dc2c7865d1486) (w 0x6a401f8017000e 0x1e02003c0010006 0xb9c1128001000a 0xa0c000400b800e)))) (q (q (q (w 0x10cc16d400d802e 0x163c14581b1001a 0x4001800705ce 0x1534088400f802e) (w 0x2b941b6827b001e 0x6c400682db0016 0x5c173858f0516 0x8a40008003000e)) (q (w 0x163c145800d05b6 0xb9c00181b10002 0x72006c017000e 0x1534304400f867a) (w 0x1c00180010cf6 0x225410a4011802e 0x19e4063854d0012 0x1cc0028291048a))) (q (q (w 0x442d08c750056 0xb9c00181a90002 0x3414c8027000e 0x2c5cd4003802e) (w 0x3400780030386 0x42c7800705ce 0x2e 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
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
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  intro h55 h62 h80 h83 h91 h92 h96 h123 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u19 := (R u83 Z917 83)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u81 := (R u83 (R u82 (R u65 Z859 65) 82) 83)
  have good : Claims4 f s1314897 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3914,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1046,Z2045,Z2904⟩,⟨⟨Z314,Z4013,Z314,Z314⟩,(R u18 Z1297 18),Z2211,(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨Z517,Z4119,Z517,Z517⟩,(R u98 Z1732 98),Z2357,Z3493⟩,⟨(R u80 Z710 80),Z1880,Z2647,Z3762⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3933,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1094 18),Z2067,(R u125 Z2943 125)⟩,⟨⟨Z348,(R Z4033 u62 62),Z348,Z348⟩,(R (R Z1416 u27 27) u32 32),Z2240,Z3223⟩,⟨⟨Z560,Z4136,Z560,Z560⟩,Z1766,Z2380,Z3589⟩,⟨(R u80 Z807 80),(R u98 Z1936 98),Z2691,Z3810⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3955,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u83 Z1156 83),Z2117,Z3003⟩,⟨⟨Z406,Z4081,Z406,Z406⟩,Z1508,Z2269,Z3321⟩,⟨⟨Z622,(R Z4152 u62 62),Z622,Z622⟩,(R u34 Z1800 34),(R Z2458 u16 16),Z3644⟩,⟨(R u18 (R Z900 u2 2) 18),Z1985,Z2736,Z3847⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3974,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u96 Z1225 96),Z2166,Z3085⟩,⟨⟨(R u65 Z452 65),(R Z4102 u62 62),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u63 Z1573 63),(R u125 Z2308 125),Z3399⟩,⟨Z656,(R u98 Z1838 98),(R u34 (R u18 Z2560 18) 34),Z3708⟩,⟨(R u18 Z981 18),Z2020,Z2801,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3918,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1059,Z2053,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z330,Z4021,Z330,Z330⟩,Z1311,(R (R Z2221 u111 111) u123 123),(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z530,(R Z4123 u62 62),Z530,Z530⟩,(R u98 Z1739 98),Z2362,Z3524⟩,⟨(R Z745 u16 16),Z1893,Z2655,Z3784⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3937,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1113 82),Z2080,(R u125 Z2955 125)⟩,⟨⟨Z356,Z4054,Z356,Z356⟩,Z1468,Z2252,(R u63 Z3236 63)⟩,⟨⟨(R Z586 u16 16),(R Z4140 u62 62),(R Z586 u16 16),(R Z586 u16 16)⟩,Z1772,(R u63 Z2392 63),Z3595⟩,⟨(R u96 (R u80 Z813 80) 96),(R u98 Z1943 98),Z2699,Z3826⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3959,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1185,(R u34 Z2132 34),Z3012⟩,⟨⟨(R u1 Z421 1),Z4086,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u96 Z1530 96),Z2274,Z3331⟩,⟨⟨Z627,Z4156,Z627,Z627⟩,(R u34 Z1810 34),(R u80 Z2474 80),Z3668⟩,⟨(R u82 Z910 82),(R (R Z2005 u111 111) u119 119),Z2753,Z3860⟩⟩,⟨⟨⟨Z293,Z3978,Z293,Z293⟩,Z1235,Z2178,Z3092⟩,⟨⟨Z471,Z4107,Z471,Z471⟩,(R u34 (R u1 Z1663 1) 34),Z2320,Z3434⟩,⟨Z660,Z1852,(R u98 (R u82 Z2586 82) 98),Z3721⟩,⟨(R Z995 u19 19),Z2028,Z2859,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3924,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1071 u81 81),Z2058,Z2922⟩,⟨⟨Z340,Z4025,Z340,Z340⟩,(R u82 Z1332 82),Z2227,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨(R u91 Z548 91),Z4128,(R u91 Z548 91),(R u91 Z548 91)⟩,Z1746,Z2369,Z3540⟩,⟨(R Z749 u16 16),Z1905,Z2670,Z3791⟩⟩,⟨⟨⟨Z159,Z3943,Z159,Z159⟩,(R u82 Z1120 82),Z2093,Z2968⟩,⟨⟨(R Z377 u16 16),Z4058,(R Z377 u16 16),(R Z377 u16 16)⟩,(R Z1472 u61 61),Z2257,(R u63 (R (R Z3247 u55 55) u61 61) 63)⟩,⟨⟨(R Z591 u16 16),Z4144,(R Z591 u16 16),(R Z591 u16 16)⟩,Z1780,(R u63 Z2399 63),Z3620⟩,⟨(R u96 (R u80 Z819 80) 96),(R u98 Z1950 98),Z2710,Z3831⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3965,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1203 u32 32),(R u98 Z2148 98),(R u63 Z3019 63)⟩,⟨⟨(R u65 Z434 65),Z4093,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u96 Z1540 96),Z2283,Z3339⟩,⟨⟨Z633,Z4160,Z633,Z633⟩,(R u34 Z1815 34),Z2488,Z3683⟩,⟨(R u91 (R u83 Z948 83) 91),(R (R Z2010 u111 111) u119 119),(R Z2779 u62 62),Z3868⟩⟩,⟨⟨⟨Z302,Z3985,Z302,Z302⟩,(R u91 Z1262 91),Z2190,Z3096⟩,⟨⟨Z504,Z4111,Z504,Z504⟩,(R u98 (R u65 Z1689 65) 98),Z2330,Z3460⟩,⟨Z668,Z1860,(R Z2615 u55 55),Z3735⟩,⟨(R u82 Z1009 82),Z2032,Z2877,Z3905⟩⟩⟩,⟨⟨⟨⟨(R Z113 u19 19),Z3929,(R Z113 u19 19),(R Z113 u19 19)⟩,(R u18 Z1077 18),Z2062,(R Z2933 u61 61)⟩,⟨⟨Z344,Z4029,Z344,Z344⟩,(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),Z2233,(R u125 Z3210 125)⟩,⟨⟨(R u91 Z555 91),(R Z4132 u62 62),(R u91 Z555 91),(R u91 Z555 91)⟩,Z1754,Z2376,Z3560⟩,⟨(R u80 Z755 80),(R u34 Z1916 34),Z2680,Z3800⟩⟩,⟨⟨⟨Z194,Z3950,Z194,Z194⟩,(R (R Z1152 u19 19) u55 55),Z2106,(R Z2991 u62 62)⟩,⟨⟨(R u80 Z387 80),Z4062,(R u80 Z387 80),(R u80 Z387 80)⟩,(R u125 Z1492 125),Z2262,(R (R Z3290 u32 32) u62 62)⟩,⟨⟨Z618,Z4148,Z618,Z618⟩,Z1794,Z2446,Z3637⟩,⟨(R u80 Z825 80),(R Z1979 u55 55),(R (R Z2726 u55 55) u61 61),Z3837⟩⟩,⟨⟨⟨Z247,Z3970,Z247,Z247⟩,(R u96 Z1216 96),(R u98 Z2157 98),(R u63 Z3030 63)⟩,⟨⟨(R u65 Z446 65),Z4098,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1546,(R Z2299 u61 61),Z3366⟩,⟨⟨Z646,(R Z4164 u62 62),Z646,Z646⟩,(R u98 Z1828 98),(R Z2538 u81 81),Z3690⟩,⟨(R u91 (R u83 Z961 83) 91),Z2015,Z2793,Z3882⟩⟩,⟨⟨⟨Z307,Z4005,Z307,Z307⟩,(R u91 Z1274 91),Z2196,(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨⟨(R Z510 u66 66),Z4115,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u34 Z1719 34),Z2338,Z3465⟩,⟨(R Z693 u16 16),Z1872,(R u83 Z2624 83),Z3758⟩,⟨Z1037,Z2041,(R Z2884 u55 55),Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3915,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1052,Z2046,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z317,(R Z4015 u62 62),Z317,Z317⟩,(R u18 Z1299 18),(R (R Z2217 u111 111) u123 123),(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨Z519,Z4120,Z519,Z519⟩,(R u98 Z1735 98),Z2358,Z3495⟩,⟨Z722,Z1881,Z2652,Z3763⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z3934,(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,(R u82 Z1103 82),Z2070,(R u125 Z2944 125)⟩,⟨⟨Z349,Z4051,Z349,Z349⟩,Z1447,Z2241,(R Z3229 u128 128)⟩,⟨⟨Z565,Z4137,Z565,Z565⟩,Z1768,(R u63 Z2385 63),Z3591⟩,⟨(R u80 Z808 80),(R u98 Z1937 98),Z2692,Z3813⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3956,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u83 Z1161 83),(R u34 Z2119 34),Z3004⟩,⟨⟨(R u1 Z415 1),Z4082,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u96 Z1527 96),Z2271,Z3325⟩,⟨⟨Z624,Z4153,Z624,Z624⟩,(R u34 Z1801 34),(R Z2459 u16 16),Z3651⟩,⟨(R u82 Z906 82),Z1988,(R u125 Z2743 125),Z3848⟩⟩,⟨⟨⟨Z277,Z3975,Z277,Z277⟩,(R u96 Z1226 96),Z2170,Z3086⟩,⟨⟨Z455,Z4103,Z455,Z455⟩,(R (R Z1574 u27 27) u32 32),(R u125 Z2310 125),Z3403⟩,⟨Z657,(R u98 Z1839 98),(R u34 (R u18 Z2561 18) 34),Z3716⟩,⟨(R u18 Z983 18),Z2021,Z2802,Z3890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3919,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1063,Z2054,(R Z2911 u128 128)⟩,⟨⟨Z334,Z4022,Z334,Z334⟩,(R u82 Z1319 82),(R (R Z2222 u111 111) u123 123),(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨(R u91 Z541 91),Z4124,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u98 Z1740 98),Z2363,Z3536⟩,⟨(R Z746 u16 16),Z1894,Z2656,Z3786⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z3938,(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,(R u82 Z1114 82),Z2083,(R u125 Z2957 125)⟩,⟨⟨Z365,Z4055,Z365,Z365⟩,(R Z1469 u61 61),Z2253,(R u63 Z3242 63)⟩,⟨⟨(R Z587 u16 16),Z4141,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1777,(R u63 Z2394 63),Z3596⟩,⟨(R u80 Z814 80),(R u98 Z1944 98),Z2700,Z3828⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z3960 u62 62),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1186,(R u34 Z2134 34),Z3013⟩,⟨⟨(R u1 Z423 1),Z4090,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1532,Z2275,Z3333⟩,⟨⟨Z628,(R Z4157 u62 62),Z628,Z628⟩,(R u34 Z1811 34),(R u80 Z2476 80),Z3670⟩,⟨(R u82 Z912 82),(R Z2006 u111 111),Z2756,Z3861⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3979,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1242,Z2179,Z3093⟩,⟨⟨Z472,Z4108,Z472,Z472⟩,(R u34 (R u1 Z1666 1) 34),(R u125 Z2321 125),Z3439⟩,⟨Z665,Z1854,(R u98 (R u82 Z2587 82) 98),Z3722⟩,⟨(R u83 (R u82 Z997 82) 83),Z2029,Z2870,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3926,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1072 u81 81),Z2059,Z2926⟩,⟨⟨Z341,Z4026,Z341,Z341⟩,(R u82 Z1334 82),Z2228,(R u125 Z3175 125)⟩,⟨⟨(R u91 Z550 91),Z4129,(R u91 Z550 91),(R u91 Z550 91)⟩,Z1751,Z2371,Z3542⟩,⟨Z750,(R u34 Z1906 34),Z2671,Z3792⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3945,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1126,Z2094,Z2969⟩,⟨⟨(R Z378 u16 16),Z4059,(R Z378 u16 16),(R Z378 u16 16)⟩,(R Z1473 u61 61),Z2258,(R u63 Z3269 63)⟩,⟨⟨(R u80 Z596 80),Z4145,(R u80 Z596 80),(R u80 Z596 80)⟩,Z1789,(R u63 Z2401 63),Z3632⟩,⟨(R u96 (R u80 Z820 80) 96),Z1955,(R (R Z2721 u55 55) u61 61),Z3832⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3967,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u96 Z1210 96),(R u98 Z2151 98),(R u63 Z3023 63)⟩,⟨⟨(R u65 Z440 65),Z4094,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u96 Z1541 96),Z2285,Z3341⟩,⟨⟨Z634,(R Z4161 u62 62),Z634,Z634⟩,Z1824,Z2499,Z3684⟩,⟨(R u91 (R u83 Z951 83) 91),Z2011,Z2781,Z3875⟩⟩,⟨⟨⟨Z303,Z3993,Z303,Z303⟩,(R u91 Z1264 91),Z2191,Z3111⟩,⟨⟨(R Z506 u66 66),Z4112,(R Z506 u66 66),(R Z506 u66 66)⟩,(R u98 (R u65 Z1692 65) 98),Z2331,Z3462⟩,⟨Z669,Z1866,(R (R Z2616 u19 19) u55 55),Z3739⟩,⟨Z1023,Z2034,(R Z2880 u55 55),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3930,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1082 18),Z2063,(R Z2934 u61 61)⟩,⟨⟨Z345,Z4030,Z345,Z345⟩,Z1410,Z2235,(R u125 Z3211 125)⟩,⟨⟨Z556,Z4133,Z556,Z556⟩,Z1763,Z2377,Z3564⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1917 34),Z2681,Z3801⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3951,(R u1 Z201 1),(R u1 Z201 1)⟩,(R Z1153 u55 55),Z2112,Z2992⟩,⟨⟨(R u80 Z388 80),Z4063,(R u80 Z388 80),(R u80 Z388 80)⟩,(R Z1494 u95 95),Z2265,Z3317⟩,⟨⟨Z619,Z4149,Z619,Z619⟩,Z1795,Z2449,Z3639⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1982 u55 55),(R u125 Z2731 125),Z3839⟩⟩,⟨⟨⟨Z249,Z3971,Z249,Z249⟩,(R u96 Z1217 96),(R u98 Z2158 98),(R u63 Z3035 63)⟩,⟨⟨(R u65 Z447 65),Z4099,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1551,(R Z2300 u61 61),Z3375⟩,⟨⟨Z647,Z4165,Z647,Z647⟩,(R u98 Z1829 98),(R Z2539 u81 81),Z3694⟩,⟨(R u91 (R u83 Z963 83) 91),Z2016,Z2794,Z3883⟩⟩,⟨⟨⟨Z308,Z4007,Z308,Z308⟩,(R u91 Z1277 91),Z2198,(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨⟨Z512,Z4116,Z512,Z512⟩,(R u34 (R Z1729 u2 2) 34),Z2342,Z3467⟩,⟨(R Z694 u16 16),Z1874,(R u83 Z2630 83),Z3759⟩,⟨Z1038,Z2042,Z2897,Z3911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3916,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1053,Z2047,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z320,Z4018,Z320,Z320⟩,(R u18 Z1302 18),(R (R Z2219 u111 111) u123 123),(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨Z521,Z4121,Z521,Z521⟩,(R u98 Z1736 98),Z2359,Z3496⟩,⟨Z724,Z1882,Z2653,Z3764⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3935,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1107 82),Z2076,(R u125 Z2945 125)⟩,⟨⟨Z352,Z4052,Z352,Z352⟩,Z1461,Z2242,(R u63 Z3233 63)⟩,⟨⟨Z573,Z4138,Z573,Z573⟩,Z1769,(R u63 Z2388 63),Z3593⟩,⟨(R u96 (R u80 Z809 80) 96),(R u98 Z1938 98),Z2696,Z3817⟩⟩,⟨⟨⟨Z218,Z3957,Z218,Z218⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2122 34),Z3007⟩,⟨⟨(R u1 Z417 1),Z4084,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u96 Z1528 96),Z2272,Z3327⟩,⟨⟨Z625,Z4154,Z625,Z625⟩,(R u34 Z1802 34),(R Z2460 u16 16),Z3654⟩,⟨(R u82 Z907 82),Z1991,(R u125 Z2746 125),Z3854⟩⟩,⟨⟨⟨Z281,Z3976,Z281,Z281⟩,(R u96 Z1228 96),Z2173,Z3088⟩,⟨⟨Z459,Z4104,Z459,Z459⟩,(R u96 (R u80 Z1646 80) 96),(R u125 Z2312 125),Z3408⟩,⟨Z658,(R u98 Z1841 98),(R u98 (R u82 Z2577 82) 98),Z3718⟩,⟨(R u18 Z985 18),Z2025,Z2804,Z3891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3920,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1065,Z2056,Z2912⟩,⟨⟨Z335,Z4023,Z335,Z335⟩,(R u82 Z1322 82),Z2223,(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨(R u91 Z544 91),Z4126,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u98 Z1742 98),Z2364,Z3538⟩,⟨(R Z747 u16 16),Z1900,Z2664,Z3787⟩⟩,⟨⟨⟨Z146,(R Z3939 u62 62),Z146,Z146⟩,(R u82 Z1115 82),Z2088,(R Z2962 u123 123)⟩,⟨⟨Z366,Z4056,Z366,Z366⟩,(R Z1470 u61 61),Z2254,(R u63 Z3243 63)⟩,⟨⟨(R Z588 u16 16),Z4142,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1778,(R u63 Z2396 63),Z3611⟩,⟨(R u96 (R u80 Z815 80) 96),(R u98 Z1948 98),Z2706,Z3829⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3961,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1188,Z2140,Z3015⟩,⟨⟨(R u1 Z424 1),Z4091,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u96 Z1538 96),Z2276,Z3335⟩,⟨⟨Z630,Z4158,Z630,Z630⟩,(R u34 Z1812 34),(R u80 Z2479 80),Z3680⟩,⟨(R u82 Z914 82),(R (R Z2008 u111 111) u119 119),Z2757,Z3864⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z3980 u62 62),(R Z299 u66 66),(R Z299 u66 66)⟩,Z1254,Z2180,Z3094⟩,⟨⟨Z492,Z4109,Z492,Z492⟩,(R u34 (R u1 Z1668 1) 34),(R Z2324 u111 111),Z3452⟩,⟨Z666,Z1855,Z2594,Z3724⟩,⟨(R u83 (R u82 Z999 82) 83),Z2030,Z2871,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3927,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1074 u81 81),Z2060,Z2928⟩,⟨⟨Z342,Z4027,Z342,Z342⟩,(R Z1337 u92 92),Z2229,(R u125 Z3208 125)⟩,⟨⟨Z551,Z4130,Z551,Z551⟩,Z1752,Z2374,Z3543⟩,⟨(R u80 Z751 80),(R u34 Z1911 34),Z2678,Z3794⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3948,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1129,Z2102,Z2975⟩,⟨⟨(R Z379 u16 16),Z4060,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u125 Z1480 125),Z2259,(R u63 Z3270 63)⟩,⟨⟨(R u80 Z598 80),Z4146,(R u80 Z598 80),(R u80 Z598 80)⟩,Z1790,(R u63 Z2402 63),Z3633⟩,⟨(R u96 (R u80 Z822 80) 96),Z1958,(R (R Z2722 u55 55) u61 61),Z3833⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3968,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1212,(R u98 Z2152 98),(R u63 Z3024 63)⟩,⟨⟨(R u65 Z441 65),Z4095,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u96 Z1542 96),Z2294,Z3343⟩,⟨⟨Z637,Z4162,Z637,Z637⟩,(R u98 Z1826 98),Z2513,Z3686⟩,⟨(R u91 (R u83 Z952 83) 91),Z2013,Z2782,Z3880⟩⟩,⟨⟨⟨Z304,Z3995,Z304,Z304⟩,(R u91 Z1265 91),Z2193,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R Z507 u66 66),(R Z4113 u62 62),(R Z507 u66 66),(R Z507 u66 66)⟩,(R u98 (R u65 Z1694 65) 98),Z2333,Z3463⟩,⟨Z671,Z1867,(R (R Z2619 u19 19) u55 55),Z3741⟩,⟨Z1025,Z2039,(R Z2881 u55 55),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z3931,(R u83 (R u65 Z117 65) 83),(R u83 (R u65 Z117 65) 83)⟩,(R u18 Z1083 18),Z2064,(R Z2935 u61 61)⟩,⟨⟨Z346,Z4031,Z346,Z346⟩,Z1414,Z2236,(R u125 Z3212 125)⟩,⟨⟨(R u91 Z557 91),Z4134,(R u91 Z557 91),(R u91 Z557 91)⟩,Z1764,Z2378,Z3569⟩,⟨(R u80 Z805 80),(R u34 Z1924 34),Z2682,Z3803⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3952,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1154 u19 19) u55 55),Z2114,Z2994⟩,⟨⟨(R u80 Z399 80),(R Z4064 u62 62),(R u80 Z399 80),(R u80 Z399 80)⟩,Z1500,Z2266,Z3318⟩,⟨⟨Z620,Z4150,Z620,Z620⟩,Z1796,Z2456,Z3641⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1983 u55 55),(R u125 Z2734 125),Z3840⟩⟩,⟨⟨⟨Z261,Z3972,Z261,Z261⟩,(R u96 Z1222 96),(R u98 Z2160 98),Z3071⟩,⟨⟨(R u65 Z449 65),Z4100,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u63 Z1568 63),(R Z2302 u61 61),Z3395⟩,⟨⟨Z652,(R Z4166 u62 62),Z652,Z652⟩,(R u98 Z1836 98),(R u34 (R u18 Z2551 18) 34),Z3697⟩,⟨(R u83 (R Z966 u81 81) 83),Z2018,Z2795,Z3884⟩⟩,⟨⟨⟨Z309,Z4009,Z309,Z309⟩,(R Z1286 u81 81),Z2200,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨Z513,Z4117,Z513,Z513⟩,(R u98 Z1730 98),Z2344,Z3488⟩,⟨(R Z695 u16 16),Z1875,(R u83 Z2636 83),Z3760⟩,⟨Z1043,Z2043,Z2898,Z3912⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R Z3917 u62 62),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1057,Z2051,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z329,Z4020,Z329,Z329⟩,(R u18 Z1303 18),(R Z2220 u123 123),(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨Z525,Z4122,Z525,Z525⟩,(R u98 Z1737 98),Z2361,Z3515⟩,⟨Z735,Z1892,Z2654,Z3774⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z3936,(R u83 (R u65 Z128 65) 83),(R u83 (R u65 Z128 65) 83)⟩,(R u82 Z1109 82),Z2077,Z2948⟩,⟨⟨Z353,Z4053,Z353,Z353⟩,Z1464,Z2250,(R u63 Z3235 63)⟩,⟨⟨Z585,Z4139,Z585,Z585⟩,Z1770,(R u63 Z2390 63),Z3594⟩,⟨(R u96 (R u80 Z811 80) 96),(R u98 Z1942 98),Z2697,Z3823⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3958,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1182,(R u34 Z2125 34),Z3010⟩,⟨⟨(R u1 Z420 1),Z4085,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u96 Z1529 96),Z2273,Z3328⟩,⟨⟨Z626,Z4155,Z626,Z626⟩,(R u34 Z1803 34),Z2472,Z3658⟩,⟨(R u82 Z909 82),Z1997,(R Z2749 u119 119),Z3858⟩⟩,⟨⟨⟨Z282,Z3977,Z282,Z282⟩,Z1231,Z2174,Z3089⟩,⟨⟨Z460,Z4105,Z460,Z460⟩,(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),(R u125 Z2319 125),Z3432⟩,⟨Z659,Z1850,(R u98 (R u82 Z2583 82) 98),Z3719⟩,⟨(R u18 Z986 18),Z2027,Z2805,Z3895⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3922,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,(R Z1070 u81 81),Z2057,Z2920⟩,⟨⟨Z336,Z4024,Z336,Z336⟩,(R u82 Z1323 82),Z2224,(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨Z545,Z4127,Z545,Z545⟩,(R u98 (R Z1745 u66 66) 98),Z2367,Z3539⟩,⟨(R Z748 u16 16),Z1903,Z2665,Z3789⟩⟩,⟨⟨⟨Z158,Z3940,Z158,Z158⟩,(R u82 Z1119 82),Z2091,Z2965⟩,⟨⟨(R Z374 u16 16),Z4057,(R Z374 u16 16),(R Z374 u16 16)⟩,(R Z1471 u61 61),Z2255,(R u63 Z3246 63)⟩,⟨⟨(R Z590 u16 16),Z4143,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1779,(R u63 Z2398 63),Z3613⟩,⟨(R u96 (R u80 Z817 80) 96),(R u98 Z1949 98),Z2707,Z3830⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3963,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1192,(R u98 Z2145 98),Z3016⟩,⟨⟨Z429,Z4092,Z429,Z429⟩,(R u96 Z1539 96),Z2281,Z3337⟩,⟨⟨Z632,Z4159,Z632,Z632⟩,(R u34 Z1813 34),(R (R Z2482 u111 111) u128 128),Z3682⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R (R Z2009 u111 111) u119 119),(R Z2778 u62 62),Z3866⟩⟩,⟨⟨⟨Z300,Z3981,Z300,Z300⟩,(R Z1256 u27 27),Z2186,Z3095⟩,⟨⟨Z498,Z4110,Z498,Z498⟩,(R u34 (R u1 Z1669 1) 34),Z2329,Z3458⟩,⟨Z667,Z1856,Z2602,Z3733⟩,⟨(R u83 (R u82 Z1000 82) 83),Z2031,Z2873,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3928,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1076,Z2061,Z2932⟩,⟨⟨Z343,Z4028,Z343,Z343⟩,(R u91 (R u83 Z1381 83) 91),Z2230,(R u125 Z3209 125)⟩,⟨⟨(R u91 Z554 91),Z4131,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1753,Z2375,Z3546⟩,⟨(R u80 Z752 80),(R u34 Z1912 34),Z2679,Z3799⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3949,(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R Z1151 u19 19) u55 55),Z2103,(R Z2990 u62 62)⟩,⟨⟨Z386,Z4061,Z386,Z386⟩,(R u125 Z1482 125),Z2261,(R u63 Z3272 63)⟩,⟨⟨(R Z615 u92 92),Z4147,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1792,Z2435,Z3635⟩,⟨(R u96 (R u80 Z823 80) 96),Z1959,(R (R Z2724 u55 55) u61 61),Z3835⟩⟩,⟨⟨⟨Z244,Z3969,Z244,Z244⟩,(R u96 Z1213 96),(R u98 Z2154 98),(R u63 Z3029 63)⟩,⟨⟨(R u65 Z443 65),Z4096,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1545,(R Z2297 u61 61),Z3363⟩,⟨⟨Z645,Z4163,Z645,Z645⟩,(R u98 Z1827 98),(R Z2537 u81 81),Z3688⟩,⟨(R u91 (R u83 Z960 83) 91),Z2014,Z2783,Z3881⟩⟩,⟨⟨⟨Z305,Z3999,Z305,Z305⟩,(R u91 Z1273 91),Z2195,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨⟨(R Z509 u66 66),Z4114,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u98 (R u65 Z1695 65) 98),Z2336,Z3464⟩,⟨(R Z692 u16 16),Z1868,(R (R Z2620 u19 19) u55 55),Z3756⟩,⟨Z1032,Z2040,(R Z2883 u55 55),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3932,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1089 18),Z2065,(R Z2938 u61 61)⟩,⟨⟨Z347,Z4032,Z347,Z347⟩,(R (R Z1415 u27 27) u32 32),Z2239,Z3222⟩,⟨⟨(R u91 Z558 91),Z4135,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1765,Z2379,Z3582⟩,⟨(R u96 (R u80 Z806 80) 96),(R u98 Z1932 98),Z2690,Z3806⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3954,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1155 u19 19) u55 55),Z2115,Z2995⟩,⟨⟨Z402,Z4080,Z402,Z402⟩,Z1506,Z2268,Z3319⟩,⟨⟨Z621,(R Z4151 u62 62),Z621,Z621⟩,Z1799,(R Z2457 u16 16),Z3642⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1984 u55 55),(R u125 Z2735 125),Z3842⟩⟩,⟨⟨⟨Z262,Z3973,Z262,Z262⟩,(R u96 Z1223 96),(R u98 Z2163 98),Z3082⟩,⟨⟨(R u65 Z450 65),(R Z4101 u62 62),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u63 Z1569 63),Z2307,Z3397⟩,⟨⟨Z653,(R Z4167 u62 62),Z653,Z653⟩,(R u98 Z1837 98),(R u34 (R u18 Z2557 18) 34),Z3703⟩,⟨Z970,Z2019,Z2799,Z3885⟩⟩,⟨⟨⟨Z310,Z4011,Z310,Z310⟩,Z1288,Z2205,(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z516,Z4118,Z516,Z516⟩,(R u98 Z1731 98),Z2356,Z3489⟩,⟨(R u80 Z700 80),Z1877,(R (R Z2641 u119 119) u123 123),Z3761⟩,⟨Z1044,Z2044,Z2901,Z3913⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
