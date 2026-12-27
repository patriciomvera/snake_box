import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2575691 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 11879686285) (lf 16443482325) (lf 10201186328)) (node (lf 43432789794823) (lf 101167352037526) (lf 4722803383716721393744) (lf 12214255662)) (node (lf 101715094462613) (lf 139100906021021) (lf 139104933028021) (lf 786510)) (node (lf 35736342732825) (lf 13490512009) (lf 8658067521) (lf 35736342732825))) (node (node (lf 11208302727) (lf 62125695688721) (lf 1777753) (lf 10469621788)) (node (lf 7674638247921714299016) (lf 106115288719529) (lf 1908841) (lf 105565330604086)) (node (lf 17044376608779) (lf 4228341791) (lf 2039929) (lf 1876064)) (node (lf 352291) (lf 6241787981) (lf 3326245) (lf 352291))) (node (node (lf 110512261243017) (lf 102816619585683) (lf 14832787659) (lf 1597470)) (node (lf 7748434236364146507923) (lf 1531963) (lf 15235375275) (lf 12483035194)) (node (lf 121506840682651) (lf 106115489988768) (lf 8389615675) (lf 16912449638)) (node (lf 1026919682631073954) (lf 423381800648753166) (lf 3244397) (lf 1026919682631073954))) (node (node (lf 86321394720907) (lf 12685058197) (lf 16980353237) (lf 12886237248)) (node (lf 30238650327047) (lf 1548349) (lf 134706483716307) (lf 136352327729216)) (node (lf 17044242358287) (lf 1876169) (lf 139104597409980) (lf 17044242358287)) (node (lf 8560118009301034123400) (lf 118211795902611) (lf 117657408552976) (lf 8560118009301034123400)))) (node (node (node (lf 1597575) (lf 15906218125) (lf 65426915254295) (lf 10201382936)) (node (lf 9664848006) (lf 66524279136309) (lf 1859683) (lf 1597486)) (node (lf 119309428007063) (lf 139101174472877) (lf 9298262528114529304756) (lf 917582)) (node (lf 53330676293661) (lf 14564270217) (lf 8657969249) (lf 53330676293661))) (node (node (lf 13355835527) (lf 106114751766673) (lf 53332287348761) (lf 10469818396)) (node (lf 1812127763) (lf 136901614297257) (lf 136355080077480) (lf 12214599734)) (node (lf 102814874558611) (lf 1581121) (lf 4722911483303528431672) (lf 16643981408)) (node (lf 1466531) (lf 15906480331) (lf 3227973) (lf 1466531))) (node (node (lf 2885804043) (lf 6863008549520194945170) (lf 14765670602) (lf 827422)) (node (lf 117108525703317) (lf 67623924949019) (lf 13429788191944442740780) (lf 12483166266)) (node (lf 103914386186381) (lf 680003) (lf 68727732084829) (lf 136355683172466)) (node (lf 100066833784994) (lf 62128917192783) (lf 3244411) (lf 100066833784994))) (node (node (lf 112710479126669) (lf 1499191) (lf 16980353181) (lf 14362001443)) (node (lf 100615582834835) (lf 68723570860061) (lf 134156727894226) (lf 14362001475)) (node (lf 3468267126078467915790) (lf 1026937276964864194) (lf 1056891) (lf 3468267126078467915790)) (node (lf 102815948431499) (lf 14430134419) (lf 9664593936) (lf 102815948431499)))) (node (node (node (lf 1335443) (lf 279249018239107086) (lf 4353854987594686316566) (lf 138548666662936)) (node (lf 97317584773263) (lf 66524279136297) (lf 1876195) (lf 827438)) (node (lf 6789122479188201341064) (lf 7084401006900703232156) (lf 8121147479) (lf 14362083414)) (node (lf 53330676293649) (lf 1486229663507824650) (lf 3187075) (lf 53330676293649))) (node (node (lf 7305658333200028598407) (lf 1466419) (lf 119311441764505) (lf 138548935098396)) (node (lf 12013707411) (lf 136901614280857) (lf 1941707) (lf 12214730806)) (node (lf 12550643867) (lf 4722659250934311682080) (lf 136904835801273) (lf 1876080)) (node (lf 1417379) (lf 14027432077) (lf 3162443) (lf 1417379))) (node (node (lf 10403029131) (lf 1482805) (lf 120960373571738) (lf 16241279006)) (node (lf 17044108140563) (lf 103916399583387) (lf 1135037413527748780) (lf 13087801408)) (node (lf 121508719730829) (lf 1728707) (lf 68727731888189) (lf 121508719730829)) (node (lf 12416524455) (lf 62128917192721) (lf 9663922192) (lf 12416524455))) (node (node (lf 1171471) (lf 4353710855362368028694) (lf 6510338135) (lf 835619)) (node (lf 118209782161559) (lf 106115557187765) (lf 133605831098546) (lf 1597542)) (node (lf 35736342749213) (lf 118210990497927) (lf 1007711) (lf 35736342749213)) (node (lf 837764100167843978) (lf 1744981) (lf 85772107743256) (lf 837764100167843978)))) (node (node (node (lf 1543626759) (lf 35737416622121) (lf 972895731106496662) (lf 100066027552796)) (node (lf 114910844559501) (lf 66524816023577) (lf 531481937547378758) (lf 16241279022)) (node (lf 7969822190145161576584) (lf 4362592311) (lf 7986896951) (lf 14362214486)) (node (lf 106113677861009) (lf 1663115) (lf 3350935) (lf 106113677861009))) (node (node (lf 92919001325703) (lf 102816619602099) (lf 136903762026649) (lf 12214255646)) (node (lf 14161207443) (lf 136901614182553) (lf 15906463915) (lf 105565599039546)) (node (lf 1286173) (lf 106115288670369) (lf 1121530463204868280) (lf 16913309820)) (node (lf 1876137) (lf 8707854109071898132620) (lf 3318163) (lf 1876137))) (node (node (lf 11476885643) (lf 16443154611) (lf 53332555767837) (lf 12214255651)) (node (lf 47832447000599) (lf 103366643826842) (lf 576522881690370096) (lf 15369502784)) (node (lf 8117414157133615939724) (lf 1679555) (lf 139104664527037) (lf 8117414157133615939724)) (node (lf 11879653513) (lf 1728595) (lf 102264245534736) (lf 11879653513))) (node (node (lf 25840603750411) (lf 100617327796375) (lf 6376054815) (lf 16241279011)) (node (lf 963853893275631750) (lf 103916399665309) (lf 136905641320661) (lf 16241942642)) (node (lf 53328528793625) (lf 7047028807) (lf 576527830432333886) (lf 53328528793625)) (node (lf 12684992683) (lf 14295916693) (lf 100065759117336) (lf 12684992683))))) (node (node (node (node (lf 1138823) (lf 15906250925) (lf 14832803989) (lf 117657945423896)) (node (lf 43433863536647) (lf 100617260679318) (lf 4722803383716721393696) (lf 12482723886)) (node (lf 119307280507029) (lf 106115557138589) (lf 9298276040563618513108) (lf 827470)) (node (lf 53328528777241) (lf 14564335817) (lf 8658034801) (lf 53328528777241))) (node (node (lf 13355786375) (lf 62126769446957) (lf 53332287348821) (lf 117658213859356)) (node (lf 7674638256168252850316) (lf 106115288719513) (lf 66528037642343) (lf 13087719478)) (node (lf 32437673631771) (lf 4228309039) (lf 66528440295513) (lf 835680)) (node (lf 811043) (lf 7315529805) (lf 3162411) (lf 811043))) (node (node (lf 900812294115631238) (lf 133603213631667) (lf 14832787611) (lf 639006)) (node (lf 86321931657363) (lf 67624059232299) (lf 129757540335786) (lf 12483076154)) (node (lf 86322065875085) (lf 106115221553312) (lf 8255332411) (lf 16241279088)) (node (lf 1368103) (lf 1712209) (lf 3285391) (lf 1368103))) (node (node (lf 95118293049483) (lf 16443220149) (lf 14832803997) (lf 1597603)) (node (lf 47830836371463) (lf 35738222026797) (lf 134706483716275) (lf 138551351017536)) (node (lf 3468267126628559306774) (lf 1745101) (lf 139104597278908) (lf 3468267126628559306774)) (node (lf 1400875) (lf 16309199059) (lf 9664462864) (lf 1400875)))) (node (node (node (lf 1204363) (lf 279249568330498086) (lf 4353854988144777773126) (lf 10201464856)) (node (lf 9597698182) (lf 35737953558569) (lf 13060808269526108487714) (lf 639022)) (node (lf 119307817394325) (lf 139101174472861) (lf 9298276040562678857908) (lf 16241279054)) (node (lf 35736342700049) (lf 15638012041) (lf 8657969217) (lf 35736342700049))) (node (node (lf 11208417415) (lf 106114751733905) (lf 66526426882073) (lf 10469900316)) (node (lf 5570224147) (lf 136901614297241) (lf 128108407095464) (lf 12214640694)) (node (lf 10537361555) (lf 35738222010417) (lf 4722911483302723125304) (lf 16912449632)) (node (lf 1859747) (lf 13758980237) (lf 3260741) (lf 1859747))) (node (node (lf 5033287691) (lf 8929043885775664726162) (lf 120960373571738) (lf 1875998)) (node (lf 954848893111279762) (lf 4501284810151336230938) (lf 16980484301) (lf 133053390143546)) (node (lf 103914386137229) (lf 811075) (lf 68727732084797) (lf 138554706460786)) (node (lf 92370185240710) (lf 53331750412305) (lf 3277179) (lf 92370185240710))) (node (node (lf 112711552966797) (lf 31339772698647) (lf 139103053717661) (lf 14362632278)) (node (lf 118207768879251) (lf 35738221977629) (lf 134156727894194) (lf 14362894422)) (node (lf 1318945) (lf 1630279) (lf 1056887) (lf 1318945)) (node (lf 12550774955) (lf 133605092909203) (lf 133050571571216) (lf 12550774955)))) (node (node (node (lf 1597587) (lf 1450033) (lf 119311441748119) (lf 10469228572)) (node (lf 114909770817679) (lf 66524279136281) (lf 1908965) (lf 1876014)) (node (lf 7969714099905612644488) (lf 9298023808194401697964) (lf 8121147447) (lf 14362124374)) (node (lf 88521223381137) (lf 1679563) (lf 3227907) (lf 88521223381137))) (node (node (lf 84122371432583) (lf 32439284441139) (lf 136903762043081) (lf 286750)) (node (lf 14161191059) (lf 106115288604825) (lf 1941675) (lf 133053121708086)) (node (lf 12550627475) (lf 4722659250934043246624) (lf 136905574121688) (lf 16241279077)) (node (lf 1482915) (lf 15906611405) (lf 3244363) (lf 1482915))) (node (node (lf 13624254603) (lf 12416622771) (lf 14094516378) (lf 16643981342)) (node (lf 17044108140551) (lf 102816351084699) (lf 576522881959002192) (lf 12885540928)) (node (lf 6936696433977169445004) (lf 1859779) (lf 4722929499901061201980) (lf 6936696433977169445004)) (node (lf 11342766217) (lf 14027423944) (lf 10939924496) (lf 11342766217))) (node (node (lf 25840603766799) (lf 4353710854812276670486) (lf 6510338127) (lf 1335398)) (node (lf 118209782145171) (lf 106115557187757) (lf 2007157) (lf 917571)) (node (lf 53328528793629) (lf 109964519030918) (lf 1007679) (lf 53328528793629)) (node (lf 4094009387) (lf 14564368595) (lf 10200793112) (lf 4094009387)))) (node (node (node (lf 2617434119) (lf 62125695688745) (lf 118761685926038) (lf 102265050841116)) (node (lf 114910844690577) (lf 106115288719541) (lf 531481937547378726) (lf 16643981358)) (node (lf 7969822190145161560200) (lf 4362592303) (lf 7986798679) (lf 133055269191766)) (node (lf 88521156264080) (lf 5436448843) (lf 3178789) (lf 88521156264080))) (node (node (lf 110511187370119) (lf 133602945179827) (lf 136903761928345) (lf 12482723870)) (node (lf 12013756563) (lf 7084382990303170461848) (lf 1859787) (lf 13087752250)) (node (lf 51131384569883) (lf 869298094524989600) (lf 136904768684216) (lf 917606)) (node (lf 1482925) (lf 423382350740144198) (lf 3260771) (lf 1482925))) (node (node (lf 13624369291) (lf 12685090997) (lf 68725987057741) (lf 12215148598)) (node (lf 30238650327059) (lf 103366643761306) (lf 1990771) (lf 12885737536)) (node (lf 8117414155484147122316) (lf 1745091) (lf 139104664395965) (lf 8117414155484147122316)) (node (lf 15637815465) (lf 12470512450370236071954) (lf 105562780467216) (lf 15637815465))) (node (node (lf 43432789794827) (lf 101167352135846) (lf 6375989279) (lf 16241680498)) (node (lf 963870385950048390) (lf 139100906021045) (lf 136905641320629) (lf 16644595832)) (node (lf 35736342749201) (lf 14027399367) (lf 8658067577) (lf 35736342749201)) (node (lf 11611234445) (lf 14832836821) (lf 102264782405656) (lf 11611234445))))) (node (node (node (node (lf 1204359) (lf 12684992653) (lf 16443416725) (lf 10201333784)) (node (lf 43433863667727) (lf 1515577) (lf 4722803383716721328160) (lf 12885426222)) (node (lf 119307817394327) (lf 139101174472885) (lf 9298276040563618513076) (lf 1876046)) (node (lf 35736342732817) (lf 15638077641) (lf 8658034785) (lf 35736342732817))) (node (node (lf 10134610055) (lf 62126769446953) (lf 53332287348809) (lf 10469769244)) (node (lf 7674638256168252850312) (lf 136902151184567) (lf 136904835670185) (lf 12214452278)) (node (lf 32437673615379) (lf 4228309023) (lf 4722911483303528562776) (lf 917600)) (node (lf 1368227) (lf 14027432139) (lf 3350935) (lf 1368227))) (node (node (lf 900812294652502150) (lf 133602945163411) (lf 14832722075) (lf 14362001438)) (node (lf 117108257235091) (lf 67624059232283) (lf 1941613) (lf 15369453626)) (node (lf 103914386186389) (lf 581699) (lf 1702428837122293818) (lf 16643981424)) (node (lf 56628540203047) (lf 62127843434573) (lf 3252619) (lf 56628540203047))) (node (node (lf 112710479093899) (lf 16443154581) (lf 16980353229) (lf 639011)) (node (lf 47832447049751) (lf 35738222026781) (lf 134706483585203) (lf 639043)) (node (lf 3468267126628559306766) (lf 1876173) (lf 139104060407996) (lf 3468267126628559306766)) (node (lf 32438747504683) (lf 14295916691) (lf 15369109520) (lf 32438747504683)))) (node (node (node (lf 1335435) (lf 279249568330498062) (lf 4353854988144777773078) (lf 133051108442136)) (node (lf 1187857) (lf 35737953558553) (lf 1089996469384528034) (lf 14362001454)) (node (lf 101715094446217) (lf 139100905971869) (lf 8121147507) (lf 16643981390)) (node (lf 53328528744465) (lf 8560262142083443769480) (lf 8657838145) (lf 53328528744465))) (node (node (lf 13355901063) (lf 105564995944616) (lf 66526963769369) (lf 133051376877596)) (node (lf 10134659219) (lf 106115288703129) (lf 1117020815994978472) (lf 15369420854)) (node (lf 102814874558603) (lf 4722659250934311747632) (lf 136905641238745) (lf 1876070)) (node (lf 10773348927599370633250) (lf 14832771277) (lf 3293509) (lf 10773348927599370633250))) (node (node (lf 2885902347) (lf 8929061900174174208146) (lf 14765670554) (lf 835614)) (node (lf 954862087519248530) (lf 103916399648939) (lf 16980484269) (lf 136351925076026)) (node (lf 121506572181645) (lf 1630403) (lf 68727732019293) (lf 138555109113976)) (node (lf 100066766635142) (lf 62127843434513) (lf 83572547584016) (lf 100066766635142))) (node (node (lf 918828891648401546) (lf 4353710855362368127014) (lf 139103053652125) (lf 1335392)) (node (lf 100615582834823) (lf 35738221912093) (lf 134156727763122) (lf 1597536)) (node (lf 18144022470681) (lf 47834058006599) (lf 1056831) (lf 18144022470681)) (node (lf 11611234443) (lf 16309182611) (lf 136349106503696) (lf 11611234443)))) (node (node (node (lf 873787397950750854) (lf 35737416622125) (lf 118211661586583) (lf 10940022812)) (node (lf 114910844559503) (lf 66524816023605) (lf 1941733) (lf 835630)) (node (lf 7969822190145161576596) (lf 9298010295745849426076) (lf 7986896999) (lf 15369683030)) (node (lf 106113677893785) (lf 13758980235) (lf 3293443) (lf 106113677893785))) (node (node (lf 92918464454791) (lf 32439284424723) (lf 119311441666201) (lf 1335326)) (node (lf 10403111059) (lf 136902151184553) (lf 15906660555) (lf 136351656640566)) (node (lf 12550627467) (lf 106115557171377) (lf 136905574121656) (lf 16242221170)) (node (lf 1417385) (lf 14832738445) (lf 3342667) (lf 1417385))) (node (node (lf 10403045515) (lf 12685058227) (lf 1810525) (lf 16912449566)) (node (lf 30238650343447) (lf 846779546229620890) (lf 576522881959002160) (lf 117660629778496)) (node (lf 8117288054694580748428) (lf 11953940565911115726914) (lf 4722929499900524331068) (lf 8117288054694580748428)) (node (lf 15637749927) (lf 14027423888) (lf 9664053264) (lf 15637749927))) (node (node (lf 43432789811215) (lf 101717107957927) (lf 6510338079) (lf 917539)) (node (lf 118209782145159) (lf 106115557187741) (lf 68727597867123) (lf 1597552)) (node (lf 18144022437905) (lf 117661100425350) (lf 974911) (lf 18144022437905)) (node (lf 7315365933) (lf 14832804051) (lf 10939990040) (lf 7315365933)))) (node (node (node (lf 9597689991) (lf 35737416622097) (lf 118761685827734) (lf 105563585773596)) (node (lf 6493974569610265067656) (lf 101717107974297) (lf 531481937547149350) (lf 16912449582)) (node (lf 1269787) (lf 4362592287) (lf 7986798647) (lf 136353804124246)) (node (lf 105563922071704) (lf 6241755211) (lf 3227941) (lf 105563922071704))) (node (node (lf 92919001391241) (lf 102816485367955) (lf 977398781112287384) (lf 12885426206)) (node (lf 14161240211) (lf 9150418326558640242840) (lf 1859755) (lf 12482887738)) (node (lf 88521223397525) (lf 106115490054320) (lf 1121530463204868280) (lf 16241279078)) (node (lf 1876141) (lf 423382350740144142) (lf 3309923) (lf 1876141))) (node (node (lf 13624500363) (lf 12416622741) (lf 53332555702301) (lf 12482723875)) (node (lf 47830836371475) (lf 846779546229620890) (lf 67627817787443) (lf 12885819456)) (node (lf 8117414157133615890572) (lf 1679561) (lf 139104127525053) (lf 8117414157133615890572)) (node (lf 15637881001) (lf 14430150867) (lf 13087408144) (lf 15637881001))) (node (node (lf 43433863536651) (lf 101167352135830) (lf 53332555800657) (lf 16644333688)) (node (lf 1253401) (lf 103916399599773) (lf 139104664576181) (lf 16913031292)) (node (lf 53328528793617) (lf 14564270279) (lf 8658067569) (lf 53328528793617)) (node (lf 15906218155) (lf 16443449557) (lf 105563317338136) (lf 15906218155))))) (node (node (node (node (lf 1335431) (lf 15906349229) (lf 1761367) (lf 15369175064)) (node (lf 9664848010) (lf 35737953558581) (lf 4722803383716452892704) (lf 548910)) (node (lf 101715094462601) (lf 106115557073053) (lf 9150688575524852891828) (lf 835662)) (node (lf 53328528777233) (lf 15638143177) (lf 8658034753) (lf 53328528777233))) (node (node (lf 11208351879) (lf 62126769446929) (lf 66526963769431) (lf 15369207836)) (node (lf 7674638256168252833928) (lf 101717107875993) (lf 136355080077512) (lf 117659958689846)) (node (lf 32437673615371) (lf 4228243487) (lf 4722911483303528562744) (lf 16241279072)) (node (lf 1400995) (lf 14832738507) (lf 3178821) (lf 1400995))) (node (node (lf 1138699) (lf 133603213598867) (lf 14161633435) (lf 786462)) (node (lf 99516339658901) (lf 67623924949035) (lf 68727060930637) (lf 12483084346)) (node (lf 121506572230805) (lf 614467) (lf 2072701) (lf 16912449648)) (node (lf 100616656707719) (lf 53331750412361) (lf 3187075) (lf 100616656707719))) (node (node (lf 95118293082253) (lf 9002857885867424759956) (lf 14832738461) (lf 1335374)) (node (lf 47832446984199) (lf 68723839311931) (lf 133605898215603) (lf 1597518)) (node (lf 3468267126628559273998) (lf 1876181) (lf 1139544861982818492) (lf 3468267126628559273998)) (node (lf 10994520700901422022666) (lf 16309215443) (lf 9664512016) (lf 10994520700901422022666)))) (node (node (node (lf 1597579) (lf 279249568330465294) (lf 4353854988144777674774) (lf 136349643374616)) (node (lf 97316511015053) (lf 66524816023607) (lf 827491) (lf 786478)) (node (lf 119309428007061) (lf 139100905906333) (lf 8121147495) (lf 16912449614)) (node (lf 53330676293657) (lf 1663051) (lf 3162371) (lf 53330676293657))) (node (node (lf 13356032135) (lf 97318323159184) (lf 136903762043093) (lf 136349911810076)) (node (lf 10403094675) (lf 136902151184565) (lf 1941731) (lf 12214648886)) (node (lf 10537361547) (lf 4722659250934311747616) (lf 136905641238713) (lf 917605)) (node (lf 1384611) (lf 15906513101) (lf 3342661) (lf 1384611))) (node (node (lf 5033385995) (lf 8929061901273685835922) (lf 14765605018) (lf 917534)) (node (lf 1237015) (lf 103916399648923) (lf 15906480301) (lf 138550948364346)) (node (lf 121508719730837) (lf 1663171) (lf 68727732019261) (lf 121508719730837)) (node (lf 11879653543) (lf 62128917192777) (lf 85771570872336) (lf 11879653543))) (node (node (lf 918828892453707914) (lf 4353710855362368126998) (lf 1135028616360984732) (lf 1876131)) (node (lf 118207768879239) (lf 68723839311901) (lf 1099011914909499570) (lf 1876163)) (node (lf 18144022470673) (lf 56630687948871) (lf 1007735) (lf 18144022470673)) (node (lf 12550758539) (lf 8929188018558074372242) (lf 138548129792016) (lf 12550758539)))) (node (node (node (lf 1105927) (lf 62125695688749) (lf 118761685926086) (lf 10469359644)) (node (lf 97316510998665) (lf 66524816023593) (lf 2007269) (lf 917550)) (node (lf 7969822186296669536392) (lf 4362592315) (lf 7986896983) (lf 14362132566)) (node (lf 106113677893777) (lf 13758980235) (lf 3326211) (lf 106113677893777))) (node (node (lf 110510650499207) (lf 63225878470707) (lf 136903762043033) (lf 376862)) (node (lf 12013723795) (lf 136902151184537) (lf 15906660523) (lf 138550679928886)) (node (lf 837755303000948874) (lf 106115557105825) (lf 136905573990584) (lf 16644874360)) (node (lf 1482921) (lf 15906480269) (lf 3277139) (lf 1482921))) (node (node (lf 13624270987) (lf 12148170901) (lf 68725987057749) (lf 1335342)) (node (lf 47830836387863) (lf 103366643826858) (lf 576522881958805552) (lf 12885688384)) (node (lf 8117414157133615939732) (lf 1646787) (lf 139104664527069) (lf 8117414157133615939732)) (node (lf 12416589993) (lf 14027391120) (lf 100065222246416) (lf 12416589993))) (node (node (lf 43433863553039) (lf 101717107957911) (lf 6376054863) (lf 1335408)) (node (lf 819738705199775878) (lf 139101174472891) (lf 139104933028083) (lf 16241279043)) (node (lf 35736342749209) (lf 1646665) (lf 778303) (lf 35736342749209)) (node (lf 11879686315) (lf 16443416787) (lf 10200924184) (lf 11879686315)))) (node (node (node (lf 10134560903) (lf 62126769446959) (lf 118211594469526) (lf 13087506460)) (node (lf 7674566190327676371080) (lf 136901614297269) (lf 531481387455791142) (lf 102266795671606)) (node (lf 17044376608787) (lf 4228341807) (lf 7986667575) (lf 138552827412566)) (node (lf 105563922071696) (lf 7315497035) (lf 3309861) (lf 105563922071696))) (node (node (lf 110511187435657) (lf 133603213615283) (lf 1117012018828214424) (lf 548894)) (node (lf 14161436819) (lf 9150449853405299277976) (lf 1663147) (lf 117660227125306)) (node (lf 103914654638235) (lf 106115490054304) (lf 8389615731) (lf 16643981414)) (node (lf 1876149) (lf 423382350740111374) (lf 3342691) (lf 1876149))) (node (node (lf 7453250302387237781643) (lf 16443187381) (lf 68725987057693) (lf 12483584058)) (node (lf 47832446984211) (lf 102816283967642) (lf 4501537042520552914994) (lf 133053792796736)) (node (lf 18144022421519) (lf 1745097) (lf 139104597410012) (lf 18144022421519)) (node (lf 15637749897) (lf 133605092925651) (lf 9664315408) (lf 15637749897))) (node (node (lf 25840603750407) (lf 828762948696850582) (lf 53332555800609) (lf 16912769148)) (node (lf 84122774184073) (lf 139100906021037) (lf 139104933028053) (lf 14362001486)) (node (lf 53330676293663) (lf 15638012103) (lf 8658067553) (lf 53330676293663)) (node (lf 12685025453) (lf 14564368533) (lf 13087473688) (lf 12685025453))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a3a3a7c3e7082d 0x1a123a8c5e30442 0x176a113c221044e 0x89e11385d5043e) (w 0x1d4e1e484730775 0x12623aac38306d1 0x87419947578a1e 0x1d6e0e2849e8eb3)) (q (w 0x1d7639184a30e51 0x182a3afc42d0c11 0x1d863a28725085a 0x1d7e39f875f0e45) (w 0xda23b1c383087d 0xc643404765886a 0xc740b347678636 0x193c1e885d08ed3))) (q (q (w 0x1db628785788ed7 0x1d523b7c28504f9 0x17142e04771874a 0x82a264c4c90b3a) (w 0x87c199459d838a 0x1dce172862a8b83 0x121a3bac4270a51 0x1a123bbc3d1031a)) (q (w 0xc9431e4779863e 0x3bc20e477b8d42 0x143c28887168efb 0x1cfc28d871c8eff) (w 0x147c35a47818efe 0x144c35347838a22 0x1aba3c1c7830e3a 0x1cfa3c2c50f0a26)))) (q (q (q (w 0x1e163c286b50a3a 0x1e1e0bf817b0bc5 0x1e2618d83170d05 0x1e2e0d482470029) (w 0x142a3c6c2e70659 0x87c105478f84be 0xdec1c1841c8f23 0x1e56251849c8f27)) (q (w 0x59a3cbc4a30a55 0xc940bc879981aa 0x1e7612982488f37 0x1e7e0fc81fd0ac1) (w 0x14ea3d0c1950dad 0x13dc27647a3886e 0x1e9e18e83308f4b 0x1ea637182f50d9d))) (q (q (w 0x1ae23d5c2ad0381 0x1ea63d4830b0602 0x1eb6375866b0029 0xcc23d7c2a70221) (w 0xc2c32a47b1862e 0x4bc00a47b38c7a 0x4c435d865f0256 0x19fc37e80148f6b)) (q (w 0x1b4433080148f6f 0x19b437680148cc3 0x1aec32f80148cdb 0xd0c0ff83148cbf) (w 0x80c1a047b9867e 0x1eaa3ddc3090aca 0x10c43b247ab8566 0x190c23c86fe8ecb))))) (q (q (q (q (w 0x3c00981368f7b 0x11ec23b86448f7f 0x19bc00a47bd8f7a 0xd3c1a884488cdf) (w 0x125424b855e8f83 0x1a8c32d80148f87 0x1a9c147871c8cb7 0x11941b447c58daa)) (q (w 0x1a9c21386b48f8f 0x10dc29b47c98d52 0x1f360ea81c08f97 0x1aa436b828f0e51) (w 0x1c4428887288f9f 0x1ce433f87aa8fa3 0x154a3e9c2f305ee 0x19ac0e047d58a7e))) (q (q (w 0x169c1aa466b8e2a 0x69c0d482d68b4f 0x125424b85608faf 0x1eae3eb87ab0fb3) (w 0x19fe39c867f0381 0x1f5e15682b30f56 0x1f6e32285110ca5 0x16823eec5130ca5)) (q (w 0x14da2ccc1ad0b32 0x4d416d45a189ee 0xcf40fb82d68fbf 0x13ec3e647e185e6) (w 0x69429b853b092e 0x1f8e24b84ea8f9b 0xbdc16c47e58922 0x1fa61f4841a8fcf)))) (q (q (q (w 0x1fae0d281a90505 0x1fb61a68351083d 0x1fbe35485130e51 0x13aa264c4c90359) (w 0x13dc29947f189ee 0x160c2c487288fe7 0x100c0a780cc8feb 0x11e4346426184c2)) (q (w 0x2b413047f78c6e 0x18dc1908682815b 0xc9c18f863a84c3 0xefc321431f84c2) (w 0x1a2c23d86368ff3 0x1944121863a8ff7 0x1ff632a853f0a82 0x1ffe17382e50c61))) (q (q (w 0x18a2400c53f0af1 0x1b2a401c6c705ca 0x18da402c62d05ca 0x1a12403c63d0636) (w 0x201e403831d064e 0x523fcc1670ff1 0x52404c6570d12 0x3323f5c7ed0fd6)) (q (w 0x51e0578403028e 0x199e37386670029 0x552405c2570199 0x125c274480d88ce) (w 0xc9c107480f8922 0x204e0d281ca9023 0x205628d85150e35 0x1b1c32681230c51)))))) (q (q (q (q (q (w 0x1c942c28744902f 0x8e416b47f58fea 0x125c29a481985e2 0x90413e481b8926) (w 0x109c34d481d81d2 0x6ec15e481f8d1a 0x8dc1654821836a 0x20961ee84189047)) (q (w 0x14a2413c1d10391 0x7741c64829885a 0x94c12d82d89057 0x20be0f18210905b) (w 0x42cd85c70b1d 0x13d43294831835a 0x20d60e1849e9067 0x33241bc213041d))) (q (q (w 0x20cc32a43ff87fe 0x16442c780009067 0x164614988288b1f 0x11ba414c29304e1) (w 0xb84197483987ea 0xa34147860e9077 0x7260d281c8907b 0x84241fc45f0aa5)) (q (w 0x12442464841838a 0x11ec323448d8356 0x71413648438e02 0x11cc23a8642908b) (w 0x13cc2af48439086 0x2126172832e908f 0x18f2425c23704d9 0x11843e3484d851e)))) (q (q (q (w 0x114a427c4490f8f 0x141a428c13307d2 0x714107485387fa 0x215e06a826e90ab) (w 0x211a42cc2590ac5 0x110c16d4847898a 0x2176067827090b7 0x157a42fc1330899)) (q (w 0x211a430c56504c6 0xfdc1f7484788aa 0x2196115809c90c7 0x1592433c2e10661) (w 0xd4422948698802 0x171c2d8486b869e 0x21b617b85628b63 0x87634b821d0bd1))) (q (q (w 0x872437c42b0a55 0x89c10e4871843e 0x21ce2798526843b 0x114a43ac2930dc1) (w 0x128c293487787ce 0xac017841e8a4f 0x21ee1fd836890f3 0xa1414982810d41)) (q (w 0x21fe0da82be90fb 0x126a440c3a70899 0x114a441c4a1038a 0xe6443b48858732) (w 0x22261cc844e910f 0x12aa445c4a309a9 0x2236299853703ba 0x204a447c1db0a75))))) (q (q (q (q (w 0x224e13e889183a2 0x17d400a48958506 0x96c1a045f58bfe 0x95419f45ff8686) (w 0x20c244bc79d0492 0x142a119c233046a 0x54a11ac55b04c6 0x52031c063060e)) (q (w 0x75c15e41af835e 0xa0a418c341067e 0x128c26c48998486 0x2276110820e9137) (w 0x90c16f489f8bc2 0x228e150833e9143 0x6dc14d81cb04f5 0x229617982da8397))) (q (q (w 0x229e1a181ff067d 0x14ca454c4f70abd 0x163437148ab894a 0xf4424348ad8afe) (w 0x22c61f3841a915f 0x22ce2328393089d 0x1ec23bec7650ef9 0x15a419748b585ca)) (q (w 0x10a424148b78ae6 0x14ca45cc5710ad2 0x14da45dc4a50866 0x106a45ec53303ba) (w 0x175a45fc41f06fa 0x1d0a460c68100e6 0x282461c54307ce 0x58a462c3ad076a)))) (q (q (q (w 0x4740b148c78ae2 0x220644084529193 0x4da2c8c5130b21 0x58a465c0bb059e) (w 0x13c2466c47901ae 0x14342bc48cf8486 0x234e2bf857891a3 0x235612c84e50a0d)) (q (w 0x15e246bc587065d 0x130416f48d98b16 0x23761e483bc91b7 0xb5a46fc195067d) (w 0x592470c25904c6 0x48c0b148e380ea 0x10b429543218642 0x7402248e58946))) (q (q (w 0x13aa00ec0a70146 0xf2426940458486 0xc94072816291cf 0x23ae0f788a091d3) (w 0xd0a476c42d0905 0x115424148ef8456 0x23ce0e7881291e3 0xcfa47ac1730c2d)) (q (w 0x5e42fb48f78616 0x23ee1b7840e91f3 0x233247ec45f0905 0xa9c14048ff823a) (w 0xbd446f4901838e 0x16be2d783549207 0x442482c5410af1 0x23d40b149078066))))))) (q (q (q (q (q (q (w 0x1a0247ac11d0262 0x128c3ab4909864a 0x215a485c6950d2e 0x12bc2744857864a) (w 0x105c016841a921b 0x24461558536921f 0x12c422484011219 0x243c1b98416921b)) (q (w 0xbc01682809227 0x245e1e484d6922b 0x15e248cc4210901 0x1284269491b8a36) (w 0x9f40158812923b 0x90c340491f84f6 0x9ea490c31f064a 0x13ec0e082a9106a))) (q (q (w 0x247429d48358a36 0xea4224491d8572 0x24341b483a98766 0x239a486c6930d12) (w 0xdbc20548e78b12 0x2496238840a9247 0x17dc27d891d0381 0x24942108429111a)) (q (w 0x195c34583c906de 0x24341ec84c50d26 0x247634b86950a36 0x1a32492c1730909) (w 0x15fc26783e7123a 0xf8c1b484cb0d3a 0x1a3c3498689121a 0x128c473868a921b)))) (q (q (q (w 0x1a3c34b890d0d36 0x18da486c695098a 0xbdc18f491d864a 0xa8413d4927900e) (w 0x24ae1e484809253 0x13aa496c0b904f9 0xd52497c4fb0476 0x246448945a98b52)) (q (w 0x23e431b49318792 0x195c00a80eb11f3 0x1fec49849338d12 0xe4c22484550d16) (w 0x1a5c349868906d2 0x3540b149318d1e 0x24de2c4868e926b 0x24e61e484710901))) (q (q (w 0x1a0c31b80e511e9 0x220448e85790a82 0x1a4c344836908e2 0x1a0434a868d0a36) (w 0x1a5c49b89310d1e 0x24ee3e388a891eb 0x1a4c34488f50d3a 0x1f8441a48f5921a)) (q (w 0x90c152848909da 0x20d618f8807119e 0x14ec49ec1d50955 0x1a5432b8834927f) (w 0x9f241ac6930d1a 0x23342fb82ab01da 0x90c00a863702e6 0x150434181350266))))) (q (q (q (q (w 0x146c32b88350af2 0x47434684710d2a 0x1a4c34483691102 0x119c30b868b06de) (w 0x1a241b483930892 0x24dc498868d0d26 0x1a3c47a86950d2e 0x1a3c49c868a8caf)) (q (w 0x22a444684550842 0x1a4c32b869d09ee 0x1a5c49b89310d1a 0x3c421f4657921a) (w 0xd5241ac417083e 0x160c24045ad8b5a 0xe4c22448cd8792 0x1084466845511eb))) (q (q (w 0x1a3c34587fb1226 0x1a5c349868906d2 0x142a498c6570d36 0x24de27484f104b2) (w 0x1d5a49cc8790501 0x207c466475786de 0x1154347868b0fee 0xda449883930892)) (q (w 0x1a6c34b86930d12 0x160c29246578cae 0x18da292c4a30a1e 0x3ac2fb47f782fe) (w 0x2336210842d0836 0x12ec44683fb0891 0x250609a84529263 0x24c24a1c36f0ea5)))) (q (q (q (w 0x195c27c84e90d26 0x24c61b7849889f3 0xdbc3a9c7530d2d 0xe3c34589130d1a) (w 0xff434a86890892 0x251634786570802 0x1122263c4c709a5 0xfec27489478976)) (q (w 0x18da32bc9450cae 0x128c3ab49219242 0x1a2c48986970d1a 0x13e434d86950d12) (w 0x195c4a284e90912 0x195e0c3848289f3 0x185a3abc9090c6d 0x11542424909924a))) (q (q (w 0x25160b98162924b 0x201a4a4c2f505b1 0x252e48e8681054a 0xcca491c51b1245) (w 0xa9429b494d851a 0x12361a9848c929f 0x932405c0b11015 0x6940e6424d8352)) (q (w 0x140e24b8502839b 0x1422283c4970a0d 0xd341ba4509892e 0x92e0d4824a86eb) (w 0xfba0f8c1a703e1 0x6a412743ef86a2 0xdce1a68372849f 0x922282c4970a09)))))) (q (q (q (q (q (w 0x125c3c742498352 0x142e24b850a8f1f 0x12a23b8c34f0ee1 0x124c25344a98926) (w 0x12ae24984aa894f 0x1342256c4930959 0x6a43ce44d1892a 0x876194821c8f3b)) (q (w 0x218a413c1a5104d 0x125c429486386a2 0x235624b88d490a7 0x247211ac4010469) (w 0xca4403491d8646 0xe461a3839092a3 0xf6a0d0c1a103cd 0x68c24541e78692))) (q (q (w 0xf6e23a879a8693 0x2402245c5850b21 0x16243bb459181da 0x1e3618b878c8eef) (w 0x225a3cdc7d30fad 0x162445747d38352 0x21f614c887c8faf 0x9ba0e5c1b30395)) (q (w 0x11c4207426f864a 0x22be2c68482912f 0x238a480c473090d 0x11d40b148e388f6) (w 0x23962c288e488eb 0x23fcc7bd0ff1 0x165c00045958b2a 0x62c980008b2f)))) (q (q (q (w 0x6b22c9c59b0359 0x16ac1aa41ad8b3e 0x166e2e4854486ab 0x168a2a2c5cb0a89) (w 0x1714000459f8b8e 0x168e2e285a88003 0xd522d4c5c30b75 0x16e42ca43558b86)) (q (w 0x16ae2dc85ac8b2b 0x522cbc5a50b2d 0x6cc00a41a5834a 0x6ae0d580148367) (w 0x520d3c1a70029 0x6c400a41a98352 0x169631a80148363 0x522d6c6730029))) (q (q (w 0x19dc00a45b98cf6 0x170e30a80148b77 0x522e2c67d0029 0x1c0e040158ba6) (w 0x3600681c0800f 0x702008c0110381 0xd2c1a441c18cc6 0x1bbc3374349891e)) (q (w 0x123e1fb88d48697 0x6aa11ac4970469 0x1bbc0e041ab86a6 0x169632085a48383) (w 0x16e22d6c6f10b59 0x1bd42dd45b98df2 0x170e30f85c28b77 0x522e2c6fb0b89))))) (q (q (q (q (w 0x16043c640158bba 0x172617b87aa8b8f 0x23722e5c47911d1 0x5f447145d388e6) (w 0x185628788e48bbb 0x187e00680070351 0x18d600280b91129 0x1032331c2e70f61)) (q (w 0xfdc278466f81b2 0x394137467389d6 0x19de1b583ba84df 0xd0233dc299065d) (w 0x144c2bc467d860e 0x4400388088ddf 0xe3c1de478d801a 0x235617b85648f57))) (q (q (w 0x2022472c0e502cd 0x9ea474c0f301ea 0xa8c2fb4953839e 0xabc15a878c92ab) (w 0x131426949578d26 0x256e1fb856292b3 0x14924aec0cf0839 0xf64205495f89ea)) (q (w 0x243c05a880892c3 0x113402d89638836 0x259e1ee89658892 0x8ba4b4c5430af1) (w 0x25ae1a1833f03fe 0x158c266825b0f19 0x13fc45e85370abe 0x35c0b3496d8d26)))) (q (q (q (w 0x25c628a857892df 0x13fc2af49738d2a 0xf641c7844892eb 0x25e608e85ca92ef) (w 0x18d24bdc0cf02c5 0x98c2834635817e 0x25fe15188de92fb 0xc7c340898185ea)) (q (w 0x107a4c1c325100e 0x25f42b249858052 0x1a4c3c6497d8abe 0x261e0c488ae8f1b) (w 0xda24c4c92b0d2d 0x462235c46b08da 0x13f4275446d83be 0x103c05581e69317))) (q (q (w 0xddc1aa40ab8816 0x2ac1ec85b709f2 0x1a6434386910816 0x79e181800c8157) (w 0xefc1dd804b0721 0xd561d5809e8097 0xeae49980ef11f1 0x1a6c2bc850f0d29)) (q (w 0x23e61f389648b6f 0x24ce43b812f08dd 0x24ca4b2c17f065d 0x13e41cc835d06be) (w 0x7e40f8493387ce 0x263e0978876931b 0x22124c8c0f11161 0x4d44444885826a)))))))) (q (q (q (q (q (q (q (w 0x4d41cc84509327 0x265e4058116932b 0x121a4ccc4f30a49 0xbdc16d499b8792) (w 0x11241c78752933b 0x1d4e346869506de 0x8d44cfc13105b1 0xd741af84ed08de)) (q (w 0x150434184f90486 0x11544c449a18d3a 0x1d4e3a9881f1347 0x1d4a4d2c2630a15) (w 0x15bc34a836f12c2 0x1d4e40f868d0b6e 0x185c31b81731201 0x25f24d3c44d0262))) (q (q (w 0x1a5425183c912b2 0xf7434d86971353 0x1a0c34b83c9134e 0x1a6429f869d0a86) (w 0x10624d3c5b70ea6 0xe3c40480ef0cee 0xf2422684490266 0x92a33bc9930d2e)) (q (w 0xb7c16d89ab84aa 0x19dc1ee89a8935b 0x269c210842d0bee 0x150c34e86830d2e) (w 0x16dc34d86990a7e 0x11d431b46778ea6 0xdf420f80cf0756 0x112402d811d09f2)))) (q (q (q (w 0x19dc1f388f9089a 0x48c4a243ab8ea6 0x108420d80cf0c6e 0x185c34b83c90902) (w 0x1a6434e83e708d2 0x19de22a85430a82 0xf2424281730c6d 0x1a7423486170d2e)) (q (w 0xeac22a86990a7e 0x1e2c16f49458b6e 0xa4c30a49a786e2 0x105c21a85f71353) (w 0x24dc244890b06d6 0x1a0427c835f0d2a 0xf9c34d86931342 0x246420b490b8d2e))) (q (q (w 0x221a48cc3c908aa 0x26244668809026a 0x242c3e3891906e2 0x1a0c4a283e70d2e) (w 0x1a241d584550cee 0x1d4c2db869b0d26 0x16de09682da8757 0x2f41f7467783de)) (q (w 0x2b408d4753889e 0xb6a056c33f0232 0x131a466c2f303d6 0x33c0b343c5878a) (w 0x242e121827a898f 0xda21d5c3ab0d1d 0x1212231c46708c6 0x25cc34c49198792))))) (q (q (q (q (w 0x12c2d885a6928b 0x25ce1b8841c8b63 0xcf24c4c3c90d2d 0x94c12649a1854a) (w 0xb6a4d7c2830502 0x10bc1b449b18aba 0x1640f849b38866 0x10e621c8368936b)) (q (w 0xadc1a149b78876 0xfec1d687549373 0x26ee28485368eab 0x1e323a9c7530891) (w 0x132c1b449bd84b6 0x270615b853a937f 0x115423489891211 0x2626095844c9213))) (q (q (w 0x14d24e1c30b0ac9 0x15924e2c501053e 0x158a4e3c4cd05fe 0x1d4a4e4c50105f6) (w 0x1a344b68943071e 0xeac34786950d2e 0xb44261496d8d3a 0xe4c45984cb0aca)) (q (w 0xb6c05d824a9397 0x12cc2ac89cd85ae 0x15941708964939f 0x255c1548685139e) (w 0xda4252853b050a 0x25b44b388bd1396 0x1a244e389c90f1a 0x1a0c24683ab0d26)))) (q (q (q (w 0x1a6429f869d0a86 0x18dc34789090d1e 0x1a644a2853f0d3a 0x255e06b88969213) (w 0x17dc21d89cb0871 0x1a54246836f12ae 0xeac34986890d1a 0x12344e544398842)) (q (w 0x1a2421c89b312cf 0x10844d183ab0d26 0x150c34e86831212 0x18dc4a2856f0a7e) (w 0xa0a21cc6990d1e 0xa7c29b49098482 0x25b61318508928b 0x268e266830f0ac9))) (q (q (w 0x1e324e8c03d0231 0x1a524e9c30d061e 0x13e24eac68d0a36 0x1a344ebc43307ce) (w 0xeac21c86950a36 0x276e1bf841693b3 0x13ec4a249dd89f2 0x27761f389dc928b)) (q (w 0x1a54474851d0d01 0x23e41f389330836 0x277e1f684f091d3 0x10e44ec88e913a9) (w 0x1a24486893a91d3 0x10cc4ea49d98d26 0x14cc4ee89d493c3 0x23a427b89d913c2)))))) (q (q (q (q (q (w 0x22ba474c3ab0872 0x81c2b149d5831e 0xc240c4868493b3 0x96c4e9878d0c2e) (w 0x25664ac856093a7 0x26ca4f0c4651151 0xda21d4c3e70752 0x90c16c49e3875a)) (q (w 0xf9c4ed87c693cb 0x1a4e349868911f2 0x275e21c89d70755 0x10ec2fb89570c6d) (w 0x1a3c4b0842109f2 0x1a541b7842111d2 0x275c34684390756 0x2586474857892af))) (q (q (w 0xea64d983a913c1 0x168a4ebc36f0d29 0x12c05585b3084a 0x136c343869113ae) (w 0x12c23e80aa8097 0x16c2025c4db13ae 0x24ac2128423078a 0x1a441e4869506de)) (q (w 0x1a34250869d0d0e 0x153426940ab93ba 0x128434b83c90156 0x13044d340ab8d3a) (w 0x258c3c5887709e2 0x24cc48784f9082e 0xf1634488f907ce 0x1a141e487f70909)))) (q (q (q (w 0x24ac21485f71382 0x150434183c50d1a 0x1a3c4b080ab0d3a 0x1a5c1d5843912ae) (w 0x116c22b804a8157 0x2ac22a88f90d1a 0x1a3c47489570d3a 0x274c197404b8872)) (q (w 0x1a144ac828505c2 0x120421485f7056e 0x1a3c1e486930d1a 0x14cc2508537117a) (w 0x12c21c895709ee 0x26f2055c6970756 0x11544548563040e 0x13dc45e85370156))) (q (q (w 0xeac21c89570096 0x2ae179833c8097 0x15e21d5c243123d 0x13fc44643c58a3a) (w 0x13342b0442386be 0x11f6214866e8873 0x13e63e3897506d1 0x168e1e881870909)) (q (w 0x16c61a181d90085 0x1f52062c0c50181 0xbdc16b466f89ea 0x1a160cb833e8d07) (w 0x1e6a344c2a5067d 0xbdc19f83410452 0x1a4e09a88ea8d23 0x1e6e1f580f30835))))) (q (q (q (q (w 0x25c23eac24705bd 0xfb44c447f78a7e 0x23e63eb85d491d3 0x1a2a495c30302a5) (w 0x140429b404b8096 0x255e27e85629267 0x12e02585890d2d 0x1a3a4acc0bf07dd)) (q (w 0xbc418f404b8096 0xcfc0ed81ff0f1a 0xc7a4b0c5310686 0x15b44cd496385ea) (w 0x12c0b584210d2e 0x262647e861692eb 0x25d434549a792c6 0x2586347804b12c2))) (q (q (w 0xcf44bac16b134d 0x12b40ed81dd0686 0x1a3c34e804b0ada 0x12b64b083870842) (w 0x14d44b0c3fd0a11 0x65c11781bb134f 0x15b44c4833f067a 0xcfc0b584210d3a)) (q (w 0x8ac47c49bd8096 0xcf42108697137a 0x1e324dec33f02d6 0x1f5c2ea822b0452) (w 0x1a5c4de853509f6 0xcfc0b5833d0842 0x14d24dec4ad0d1e 0x117c32b49d384c6)))) (q (q (q (w 0x175418f82f50c2e 0x15b44ba46578456 0x1e324ebc69d0096 0x275c1a181ff0cae) (w 0x274c210869d0ada 0x12b434789bd0096 0x12c1528756895b 0x23e2256c4ad0caf)) (q (w 0x262447cc16b032e 0x26260b5804b0ada 0x26f6210868f067e 0x1a544ebc3c91135) (w 0xd0c109856d0d16 0x15b44de89750096 0x1a6c210868f0096 0x26f60e7822e92eb))) (q (q (w 0x17524bac9750d2d 0xa6c3bb878d0452 0xc944c186810bee 0x260e31b81d70096) (w 0x12c2ba856d0a55 0x1a524edc2850842 0x1a6c4ba89db0946 0x12b634e8697095a)) (q (w 0xc940bc89550d01 0x117c4b1861692ab 0x17541e8848492eb 0x1e3430b822b02e6) (w 0x18dc18f82f105ea 0x25d41a181ff0ada 0x175634b804b067e 0x12c4edc56d0905))))))) (q (q (q (q (q (q (w 0xf2434549dd82d6 0x5ac025856d090a 0x1a7434785d50d2e 0x1a6c216898893c3) (w 0x7dc11781db0a76 0xc7c19e813105b6 0x65c0ca89630bee 0x17544f0845f0c2e)) (q (w 0x1a3c34e86970096 0x255424144ad895a 0x175631b804b0ada 0x25d430b89830681) (w 0x1a5c02585d508be 0xf440c684848bab 0x258e151875692ab 0x252c34d842d0bee))) (q (q (w 0x27742eac04b0baa 0x252e34e868f095a 0x252c22f88f90c2d 0x1a3c25685d50d2e) (w 0x195c34d45d58d3a 0x258c2fb85d5085a 0x12b6347804b095a 0x113a2eac8f10899)) (q (w 0x78c10645f791e2 0x195e22f88ae8c2f 0x121a34ec2990d69 0x1640d348f98842) (w 0x258e2a0869e9297 0xcc24bac08502c9 0x14544b44983843e 0xb6c12a82de9313)))) (q (q (q (w 0x44006865a93bb 0x4c416d49e18d5a 0x27a60be87d693cf 0x13a24f0c00713c1) (w 0x158a4f5c3fd07e6 0x2f422449ed84aa 0x8fc16b49ef889e 0x278635689e093e3)) (q (w 0xd0a4f9c17f0c71 0x18e24fac22b0566 0xab419f49f782e6 0x19f24fdc30313f3) (w 0x91c16c467d8452 0x27fe181833e93fb 0x2806183830313c1 0x15c62b885890901))) (q (q (w 0x1a8c32d878b13bd 0xb6c05d82d69407 0xab415989e0940b 0x1b041218726940f) (w 0x1812504c5410a7e 0x1f3e14687cf086e 0x1132505c1870c25 0x2d42294a0d8f8e)) (q (w 0x284612c824a941f 0x1362509c3fb0899 0x1d7426c4a158942 0x284e5098368942f) (w 0x278a50cc0b70351 0x278e229844f07ea 0x13c427482590491 0x106c1be83729437))))) (q (q (q (q (w 0x287e1f48a1d883e 0x13c2510c3e709e1 0x288e1f384e904b2 0xf9c511824909e1) (w 0x284e4408a12944b 0x1aa220ac41508a5 0xbc412547cf8f9e 0x1342513c2db05be)) (q (w 0xdac24f4a298766 0x744126827c893f 0x28ae4d78813036e 0x1762516c21f0f61) (w 0x206c39b4a2f8442 0x167e2cf85929463 0x1072519c1c50939 0x107a51ac38706fe))) (q (q (w 0x1dc1074a37888e 0x25b62ad896c9473 0x113c51dc3b30985 0x81c2684a3d8726) (w 0x290610f820c947f 0x113a24fc1c5093d 0x290e4a083ef07ea 0x1c8a522c3f507dd)) (q (w 0xf8c5064a47838a 0x256c5064a4986d2 0x1186435835f08c2 0x922414c0d91051) (w 0xe9c12a84c3059a 0x256e265855f0ac2 0x158422082cd0985 0x157442d4a4b8abe)))) (q (q (q (w 0x158c167844e90b7 0x292c25884b310b6 0xda41c385350f3a 0x13a405f895b06a2) (w 0x216e4f584f709d6 0x6fc24a8a4b0491 0x13ac27480bf10b6 0xbfc2b0485b89ee)) (q (w 0x94c249861f099a 0x14dc45e85330f3a 0x13a41a880bf10b6 0x241242dc4f709d6) (w 0x210439d495b8afa 0xf2c3fc48418d62 0x1cec03b836f02e6 0x1c9431585e90c9e))) (q (q (w 0x1742525c7090e32 0x177a526c077010a 0x2936526864300e6 0x12a527c8c5089d) (w 0x293c52647fb8ff6 0x22b42414a4f80e2 0x294452086d694a3 0x11541da80a702d6)) (q (w 0x76c5278421089e 0xe1c1b484ab03be 0x124c274835113d6 0xf3426c4a419086) (w 0x2904113820c94a3 0x76c40387fb149e 0xe1c1b484ab03be 0x124c274835113d6)))))) (q (q (q (q (q (w 0x201c3fd8a4f1082 0x13a41a889eb06d2 0x12ac0ed81df0926 0x1d9c3bd4841870e) (w 0xcf41c988408ecf 0x216c0f182d3059a 0xd444f583690a62 0x6dc12481db0926)) (q (w 0x13a405f83870956 0xc8c31c477b89d6 0x2140b34841864e 0x291e52386a89483) (w 0xda2527c5891335 0xd444f58387147a 0x1e9a529c49309d2 0x1b5c2be82ef043e))) (q (q (w 0x1c94323872b0c4a 0x295610f88108f4f 0x1a9438386d3038a 0x18aa52bc8e70c86) (w 0x22b452b874711fa 0x67c05080710f4e 0x147c2064a598f7a 0x29644864a5b81ca)) (q (w 0x4c426184c5076e 0x108442d839307ce 0x13a405f81b70492 0x295c5254a5989d6) (w 0x44452680cf0f4e 0xedc486843d014e 0x130c403880b098a 0x296442d83930262)))) (q (q (q (w 0x6dc12482cf067a 0x294c29884eb017e 0x12ac0ef81db0ef6 0x13a41a889eb06d2) (w 0xf9c25083870926 0x5f42ed490d89d2 0x191a52bc6d70c7a 0x295c3c3864311ce)) (q (w 0x29c08880cf1496 0x202c26283b7087a 0xe4c1f381310986 0x1284025890d02d6) (w 0xb3c19e876703be 0x2fc0db824914a6 0x14c425581db09d6 0x27ac1c383690ef6))) (q (q (w 0x210c24984e906a2 0x133c0f584c2876f 0xe4c21e82b90c3e 0xd96129835d06ca) (w 0x214072817f0ff1 0x1fec325836f0792 0x1c8436c83190e0a 0x1ab4398872d0e2a)) (q (w 0xd9421e8369056e 0xd961a880bf0f3a 0x11f2298c4211245 0x1c8c35786090a3e) (w 0x11f4300477b8e2e 0x1a9437f851d0e02 0x1fe6422804a88fb 0x1fe43b383230959))))) (q (q (q (q (w 0x11f429886a70a3a 0xf9c1b2843b0ef6 0x27ac1ec823110b6 0xedc29a8843050a) (w 0x187a1dbc4eb09d2 0x14c612988cd056a 0x1af432181230c41 0x193c091862a8ff3)) (q (w 0x23f431048458d92 0xb4c124490d8e1e 0x12ac4f184c3036e 0x14d440d8393075e) (w 0x2fc1a8836507a6 0x13ac27483e70706 0x191a1b2c3b713d6 0x193c32686431286))) (q (q (w 0x1e1c52b43b78c8a 0x9ba491c16b014e 0x292e39d89e38a36 0x59a529c58b0e8d) (w 0x248252cc8431246 0xf9c27449219082 0x130c22382da94bb 0x8260f58209040a)) (q (w 0x2845268a59076d 0x1b4a1dbc0cf004a 0x146c4a18579116e 0x237646e86ff0e0e) (w 0x1c2439d836f0781 0x1e9c45688dd0e32 0xc4089807102d6 0x202c4218767076e)))) (q (q (q (w 0xbf40ff88430096 0x6a415d876705c2 0x111c1cc853105b6 0x187c0f58285071e) (w 0x1e741a8849304a6 0x193a1dbc827017e 0x1b4a298c6b11496 0x13541e48767843e)) (q (w 0x134e456853109a6 0x248c31e81890c25 0x1c642e086d4904f 0x134e456882709a6) (w 0x134c32389230f4d 0x1c444f1864689a7 0x14c438c47a78d52 0x1dec23e87a711ce))) (q (q (w 0x1ef414284d3056e 0xb6c09889210ff6 0x130c26282070406 0xe1452e8209076e) (w 0x22341af837f0716 0x1284249861f03d6 0x22f4299879d04a6 0x8c442d83650a6e)) (q (w 0x13a405f83d906a2 0x28fc16d420989d6 0x1b4c042863c86cb 0x3400385b8876f) (w 0x1c32f447d8e6a 0x32269c6c5001a 0x192c00345318c96 0x1dec29885a48ef7))))))))) (q (q (q (q (q (q (q (q (w 0x134e00884d28a63 0xa8c3abc8410ead 0x149e293864c8ef7 0x14c632580110a61) (w 0x1e762b084010a0d 0x4cc16f47a78aca 0x340088660904f 0x1e3a420c6d9000e)) (q (w 0x201a456c4eb0ce6 0x2fc229477b8ef6 0x24861e5848491bb 0x1b523bcc7790d71) (w 0xb5a491c6db06de 0x1e744e349e384b6 0x27323cec2ff099a 0x21a42834a4b85fe))) (q (q (w 0x296601d811290d3 0x278a4ecc9d90abd 0x21a428249e384a6 0xf2c1e8870890d3) (w 0x298630a86dc94bf 0x1dda3bcc7890ef1 0xfac50e4777885a 0x210418d878c8f13)) (q (w 0x20b412582d894c7 0x1a3c19186a894cb 0x15d42b6852894cf 0x1ac4191869694d3) (w 0x1a9c191868c8d2f 0x29b627b856094d7 0xdbc1e68077077d 0xdbc3524a6f8aee)))) (q (q (q (w 0x276e2bb89da94e3 0x27405283b100dd 0x15b40c188ec94e7 0xbc419f4a758aee) (w 0x276e21489da94ef 0x225a53cc0d9112d 0x20cc5344a7b8852 0x29a63298651085a)) (q (w 0xb6253ec2b50685 0x243c07b4a7f8266 0xe1c49e4a818836 0x24fa541c5350a6e) (w 0x2a0c28483fd06be 0x2a16097844e927f 0x137c3284a878732 0x9f43fe83d907ce))) (q (q (w 0x17cc2a3864501e2 0xf541ae83d689bf 0xf5e10f888a87ab 0x44a3fec4e30919) (w 0xc044f34a89807e 0x2a3617b833c9517 0x4da547c4690335 0xbec2b04a9180b6)) (q (w 0xad45464a938a02 0x2a5e154853a952b 0x158a54cc1310899 0x11542b24a9b861a) (w 0x18ec2a08654953b 0x109c29d8652953f 0xa940554aa18842 0x2a96152827a9547))))) (q (q (q (q (w 0x17ea40fc81f0d1d 0x14ea553c6cd0856 0x10ac3024aa9854a 0x10a43944aab884e) (w 0x180a555caab0c1e 0xd0a556c711085a 0x2fc1264aaf8542 0x1c72558c25909ca)) (q (w 0x1bfa555caab155a 0x1eb2556c6010852 0xdfc4894ab38fd6 0x2dc1264ab5882e) (w 0x14c255bc28104f6 0x14c255cc3070606 0x24d255dc2b5055e 0xdfc29d493582da))) (q (q (w 0xdbc44b4abd882e 0x124c21e8532957f 0x2b061b0849706ce 0x135c240854d0af1) (w 0x2b0e1e484730b12 0xadc562c2f5067d 0x17440c88646958f 0xf2435247878f0e)) (q (w 0x162426c4ac98d62 0x8a411589e09597 0xba409182ca93c3 0x2b36063811a8597) (w 0xcc2567c0850d49 0x2b32568c2e50312 0x25b2569c9b70562 0x124c49e496d8802)))) (q (q (q (w 0x281e1518a06927b 0x27ea3c3c78714ad 0x6644fa49fb832a 0x2b1e0ca8ac694af) (w 0x187a56ac5810cc5 0x15ec337461f8022 0x296e23c8a5a8cdf 0x2392256c8430959)) (q (w 0xca43e748e588f2 0x24662c489188f9f 0xf5a3cec1bb0f39 0x10cc55e43d78b06) (w 0x231e2b988c6957b 0x24da3bec0090ef9 0xd9c2114937901e 0x11861b384608847))) (q (q (w 0x195a541c81b1505 0x6fc56946578312 0x15ee2bd88d095a7 0x19ea468c5890af1) (w 0xc6c1064ad78b0a 0xc6618c894c95b3 0x25ba18bc3171209 0x11dc205447988f2)) (q (w 0x25be2c28486929b 0x1702509c86b1425 0xc0444adb8636 0x70430f4087810e) (w 0x187e19288e48113 0x272a48cc4731231 0x11cc52749cb88ca 0x15ee29f857a949f)))))) (q (q (q (q (q (w 0x198a239c47311a1 0x63c56b46638b1a 0xc5e2c0831691a3 0x2b6a2c0c46512cd) (w 0x5cc31849678b16 0x1b142694ad78e56 0x19cc28584ea89a7 0x19ce01289848a17)) (q (w 0x4de0018005026d 0x23f2410c8210679 0xcf24c2c5770ada 0xcf256dc29b060a) (w 0x128424d4add8536 0xa8414d878c95bf 0x93400288128f1b 0x25361b7894c95c3))) (q (q (w 0x2b8e387836f0e81 0x20fe2b9856d107d 0x2b9600681c10349 0x23ea480c3c91201) (w 0x2afa47dc5770aea 0x128c3a64abf8aea 0xb0418f4ae78e82 0x178c1e6870095d3)) (q (w 0x14d412c827c95d7 0x2bbe55c833e95db 0x1c00680110b89 0x13d438f4af18e6e) (w 0x11a42b14af38e36 0x2bde1fb841a95eb 0x20fa57cc0b501ed 0x2bee32386511066)))) (q (q (q (w 0xb6257ec7c70ac5 0xc9c2d24aff816a 0x3c413e4b019012 0x195457d86129607) (w 0x2c1612188ac95f7 0x2c1e12181eb05ad 0x23ea584c4a314a1 0x73c48548fb8856)) (q (w 0x13d439c4b0b8756 0x11f2586c7370e6a 0x442e287b709ea 0x13d65868007001a) (w 0x1c00680110355 0x8e40444b0d8922 0x2c4600881a4961f 0x1422589c1c1001a))) (q (q (w 0x237416c4b1587ee 0xbd44f348dd8266 0x2c5e1f3890e93cf 0x2c66090811f0b2d) (w 0x113a58dc45f1231 0x15b42d14b1d8262 0x8ac29845a38aee 0xd0c17982f1163f)) (q (w 0x137c20d4b21867e 0x194c41984270c8a 0x192c2a38575127e 0x8e411884210ef6) (w 0x2ba431d82430ca2 0x137e2f9875704f2 0x142443184011329 0x194c574863b0a6e))))) (q (q (q (q (w 0x3c42d28645084e 0x8e426f828101da 0x207421085470486 0x2ba431d877b0eae) (w 0xb7a26fc6470be6 0x3b42d281ef026a 0x1d5c40e84df04fa 0x2ba431d85f30ef6)) (q (w 0x61c59085d089bf 0x26560c4863d02d6 0x15dc2b68b238906 0x15b426f8b22964b) (w 0x191c574863b0aee 0x193a26fc5f30ef6 0x24643214b239232 0x2c3c17e82da964f))) (q (q (w 0x240c4034b2985be 0x17cc3bd84df0c26 0x130a26fcae90c76 0x15b44aa477b891a) (w 0x2c3a4aac64f0aee 0xcec595c2290456 0xbd44aa85d1032e 0x18ec3ab88070c96)) (q (w 0x276c3224b2d95d2 0x2cbe14080f513b7 0xcf41798b0f038e 0x18ec3ab864b1656) (w 0x191c309818315d2 0x168c2e84b3189be 0x2cb43098b310b47 0x201c32784df0c8e)))) (q (q (q (w 0xa141528a68965b 0x1d5c2a38243165a 0x137c3238ae90c76 0x65c2e84a69900e) (w 0x2cb617a834112aa 0x1c15081c704f5 0x1d5c16b82f105e6 0x16943258ae90c76)) (q (w 0x29a640385a514d2 0xb5459589550ba1 0x18ec3ab82f5025a 0x2556403864b15d2) (w 0x18ec3ab8b2b0b45 0x2cc6327864b15d2 0x18ec598813505a9 0x2554309880715d2))) (q (q (w 0x2cc626f864714d2 0xcd419b8b210b45 0x18ec4aa86131662 0x193c26f864715d2) (w 0x26ca19bca69100e 0x123407c84c3072e 0x14d40ea890b0502 0x168e00780030a6e)) (q (w 0x194c2d184f3107d 0xa8432584c514ea 0x18ec17982f10a62 0x201c170875715d2) (w 0x15b4170855501fa 0x191c3098a690ae6 0x90c16b455589be 0x20fe47686528b47))))))) (q (q (q (q (q (q (w 0x184c0c185551342 0x191c3ab85770ada 0x155619b880709be 0x1552476c1970681) (w 0x2ba431d8337165a 0xcde40384df0c8e 0x155617a812905a9 0x25565748a050c75)) (q (w 0xa8413e80f313b5 0x255417882f30a62 0x9042aa86130306 0x2ba431d8757066e) (w 0xcde40384df0c8e 0x3cc32284291309 0x14c40c182a104fa 0xbd417882f30c26))) (q (q (w 0x18ec3ab8241100e 0x90453f455595d2 0x1554574863b0eae 0x722aac4df0c8e) (w 0x12041e180a7006e 0x7a40fb81fb0b4a 0xa843298531085a 0x15dc2b6829b054a)) (q (w 0x17440b580fd0eae 0xcfc574863b031a 0x5ac0c1861305ea 0x764038ae90c76) (w 0x90c485802b04f9 0x71c587827c92ab 0x169459789858056 0x18ec3ab81ef03d6)))) (q (q (q (w 0x155400e864b15d2 0x276e32384df066e 0x744ed82a5107d 0x15b440383370aaa) (w 0x137c32387570aee 0x76c1c384aa803b 0xa9419e8537066f 0x2ba431d880705e6)) (q (w 0x155652885d089bf 0x158a2bbc25f09d5 0x21ea41fc48f0886 0x106c20f87ed06fa) (w 0x7ac2d1879c93b7 0x14c41528a6985e6 0x29d6574863b0536 0xa142ba856d0a4d))) (q (q (w 0x194441986530c9e 0x2ba431d82f30b46 0x14c453a81eb054a 0x201c574863b0536) (w 0x149c15088068a4f 0x3c2d245278eae 0xfec29b48338012 0x192c3e34a7589fe)) (q (w 0x2ba431d8a051066 0x18ec2938b2494ff 0x184a592c45515d2 0x2cb62108b2508d2) (w 0x149c0a0833f100d 0x17cc0768116965f 0x169420b86450852 0x2cbc3098b25026a))))) (q (q (q (q (w 0x2cb429d837f0716 0x8e40a38443140a 0x2ba431d82db05ae 0x51e53f85270eae) (w 0x191a53fcb2b0335 0x13345874147828e 0x14ec2658369094a 0xb5c3ab85270c96)) (q (w 0x158c27f8a051066 0x2ba431d81470aca 0xcfc53f89a0964b 0xb5c325843b100e) (w 0x2ba431d85270eae 0x2814419864b137e 0x51c2b2856309fe 0x2a2c5928ae90c76))) (q (q (w 0x51e4938ae90c76 0x117c30982f50b6d 0x2ba431d8647003a 0x16940a38655100e) (w 0x90c11c85088b6f 0x6ec4c2827a9067 0x14d41fe89611066 0x18ec32585b712aa)) (q (w 0x51c3ab852715d2 0x191c22f801c8b6f 0x76c19e82f50c26 0x8e440384df0a62) (w 0x149c2968a8304f6 0x1954574863b0eae 0x113200ec5b7028e 0x1424167896d07ee)))) (q (q (q (w 0x242c26fc27b1342 0x18ec0db81d503b6 0x253c0a3852715d2 0x743ab88071552) (w 0x16de09a85a48a5b 0x1f84419835f0955 0x2aa429688190a62 0x18ec00e8807129e)) (q (w 0x51c3ab852715d2 0x192c178893e803b 0x51e2938ae90c76 0x90413e80b505bd) (w 0x149c574863b003a 0x904413401d8eae 0x14b6574863b0eae 0x9ec13e802b0b6d))) (q (q (w 0xb7c29685270eae 0x190a296cae90c76 0x7457d45558aaa 0x90c403892705ea) (w 0x1d5c574863b0a5a 0x128c32745b785c2 0x135200ec01d0ca6 0x8842e84819898a)) (q (w 0x16dc293833c904f 0x84c59585548b6f 0x15b4325863d0b6e 0x14b4574863b0eae) (w 0x19344a8801d0c9e 0xac05a85a4803b 0x164169827b04fa 0x1d5c2938ae90c76)))))) (q (q (q (q (q (w 0x7bc2d2452d803a 0x2ba431d827d0056 0x149c3ab827b003a 0x51c47d86528057) (w 0x191425e88cf0c86 0x207407980b90be6 0x201c493864d0056 0x9ec13e82d9019e)) (q (w 0x1d5c2938ae90c76 0x26f2015c52d003a 0x201c19e81f71656 0x29bc3224147859a) (w 0x1694326864301ea 0x193c0a3828103de 0x2cac2e882410c6e 0x741668527067a))) (q (q (w 0x2ba431d864b0056 0x9f200ec8070eae 0x664590402b81e6 0x149e4d38aa8828f) (w 0xa02296c5150c99 0xacc2f9455581ea 0xbd43098183132a 0x16de17982f10a62)) (q (w 0x2c9a31bc36f0c85 0x1954323845f0b6e 0x193c17a861305ee 0x23ee40086508b6f) (w 0x258428483f7121d 0x258617d82d8924f 0x265602c805d10ed 0x181c00680110be9)))) (q (q (q (w 0x69a4dec607000e 0x142a4dfc011000e 0x29be15282a1161a 0x4400680070ccd) (w 0x7143524a7f8e0a 0x9840254afb8e0e 0x2c9627b853484c3 0x1582411c5431045)) (q (w 0x147439e4b2785ee 0x39406a8602965b 0x44003866c965f 0x60c2e64b31801a) (w 0x14644254b33830e 0x35c353484b95d2 0x178a597cb2f0bf2 0x520bac17502f2))) (q (q (w 0x1c845984b35801a 0x4400385ac9663 0xcfa59bc72d001a 0x4423e4b39860a) (w 0x1ad40e2873e88fb 0x2cf642185789677 0xf9c44089db0899 0xdfc1c3874e967f)) (q (w 0xdec1c1874e9683 0x2d0e23d83c086f7 0xf024adcae912b5 0xcb25a2c36f010a) (w 0x78c1054b47843e 0x2d2e1708b469693 0x2d362df83490935 0x2d3e07580ef034d))))) (q (q (q (q (w 0x20425a8c0850e01 0x20043934b53810a 0xc9c00e4b558e56 0x1c7c57a862296af) (w 0x146428f871a96b3 0x125c249853296b7 0x21c411386dc8927 0x171c529832c844f)) (q (w 0x8b60eb822c8b8f 0xd4c1a8835b126d 0x130c4e589b490e3 0x294e1148340936b) (w 0x21fa5aec36f077d 0x1cc322487f8376 0x16ae22b85aa96bf 0x16ba024c0490341))) (q (q (w 0x83a0d0c45b08ae 0x16aa024c20b0092 0x8f416c445b88b6 0xa4414485988b57) (w 0x1666170832c8513 0x259a3efc1ef0fbd 0x147438b4b61850a 0x2d961f6885e96c7)) (q (w 0x174a0d0c5970341 0x13042294b67871e 0x188a260c3ed09de 0x2ba42bc44ef8246) (w 0x25925b5c54116d3 0x2ba459e496595d2 0x2dbe0bf871096db 0x19aa5b8c3070cd5)))) (q (q (q (w 0xf6c3014b738566 0x2dc61818b7087b7 0x2dd627d82af0a6d 0xb2a070c0e10b1d) (w 0x54a165c54115d2 0x16341984b778402 0x2dee2c5833296f3 0x2da2568c58d15a1)) (q (w 0x150c5b64b7d8a86 0x208e574882296ff 0x1c6a5c0c4f70ac5 0xc243354b838a86) (w 0x1c6c2668a6c970b 0x2ba41e24b878a86 0x2b5610f8ad4878b 0x1bfa136cae904d9))) (q (q (w 0x2d6c2bc4b89810a 0x36e06d80e096b7 0x1c62070c1c50e2d 0x150457485790afa) (w 0x1a9a5c5c6bf0e3e 0x1ef45c54b6396c6 0xabc19f47bd96c6 0x19142c689649717)) (q (w 0x1f1636a87110f8a 0x1474388858d16d9 0x87c38c49658d4e 0x26dc265893a96db) (w 0xa342d086030876 0x1c6c5b6832d050a 0x1c543e289650a86 0x1a9c35f8ae90dd6)))))))) (q (q (q (q (q (q (q (w 0x1b542c687bd0d1a 0x5fc32247c58e22 0x1f163e2871692cb 0x131438c83d70e2d) (w 0x1a3438e84690aca 0xb9431182e10f7a 0xf5e36a86bf0f8a 0x2ba45ad84691701)) (q (w 0xb84388858d1086 0x1c6a5adc2e50c46 0x2d6c2a18b5909ee 0x1f1417082e507ae) (w 0x151c35386bf0daa 0x128c38c43d78f7a 0x2d661828b848f8b 0x1e0c4218b690d7d))) (q (q (w 0x2d6e388871d0b0a 0x191210bc2170e31 0x86c38c4b6980f2 0x6410b8b690466) (w 0x1c4c37482110416 0x9c40e28ae90cd2 0x191200cc1c515d2 0x2da410b823300fe)) (q (w 0x1c4c37482110416 0x1c741488ae90cd2 0x1e0c1638019038a 0x6635386bf0d1a) (w 0x1a9c0e2878304d9 0x2d6c00c86bf0d1a 0x86e1448b4c8033 0x19a4389820b042e)))) (q (q (q (w 0x86a105c1c515d2 0x1f1400c820b03ca 0x1a9c3348713038a 0x150c3c1871d0d1a) (w 0x6638b86bf16b6 0x1c642c483c50d4d 0x1afc42187110e2e 0x1fc03c859483cb)) (q (w 0x2d645c3866a80f3 0x2c9203fc2af056a 0x1c5c0e2807f15be 0x150c38d885b0912) (w 0x1afc00c81e50ade 0xf5c3de868d0d4e 0x1fe05f82488033 0x1a9a0f2cb2f0c89))) (q (q (w 0x22a2105c68d01c2 0xb9c5164217895e 0x28b438c421b8b1a 0xb9c322817f0d1a) (w 0x1afc388858d0e3e 0x92611d891e8467 0x1b52136cae91311 0x96449f42338466)) (q (w 0x1ec435f42899506 0x96c2b042918b1a 0x143438d42c784be 0xf5e07487ac878b) (w 0xcde2d083371649 0x2c945c0838708d5 0x262438d46698b42 0x1c4e1c385368dd3))))) (q (q (q (q (w 0x1ef64e285010956 0x1ba23e2c23b1315 0x226c38e46698cd2 0x1a3410f87170b1a) (w 0x1ba637f87190792 0x188c19982850cd1 0x1ba414882e105ca 0x1a3438c8717043e)) (q (w 0x1afc57486eb0e2a 0x115448c42918b1a 0x1c4442182908cd3 0x1c444b282330daa) (w 0x96c13d42338daa 0x9144ef429184aa 0x1bae25887528dd3 0x2dbc322496589fe))) (q (q (w 0x294c335498b8daa 0x8cc14d82a116e2 0x8ac5b849df8032 0x8cc4ef833f0686) (w 0x28b6147832e93bf 0x1d2256fc28f0c31 0x194a5a6c5110a2e 0x2ca25acc6b50b96)) (q (w 0xbbc3104b298262 0x2da61b7875a96b7 0x8225b6c03d022d 0x9ba5b7c4e509ce) (w 0x129429d426f8a3e 0x21430f4b8586d2 0xdb42128896970f 0x10e1c5804286db)))) (q (q (q (w 0x297c2ef83c90bd1 0xf442138744884b 0x20ca52fc4850906 0x15f43924b8d8802) (w 0x147c28d86ae971f 0x2e4e14688b69723 0x14d41fd83870879 0x293c3584b958a6e)) (q (w 0x2b3e5678638972f 0x17e25ccca4f0da5 0x17f234ec83d0d3a 0x17ca41ec83d10ea) (w 0x21d62038b2f01b2 0x26fa5cdc0d71481 0x45a4dfc1c1001a 0x1f5a5cec03d0572))) (q (q (w 0xa3c2e04b9f884e 0x2e8e40787349743 0x1ac223ec73508f9 0x187c3504ba58c3e) (w 0x266c3274ba7876e 0x2eae10f89169753 0x11425d6c425090d 0xb642b2848f0972)) (q (w 0x11a418081310ac6 0x123e5d3863c88a3 0x29025d3c1a504f5 0x10144054baf819e) (w 0x117422c85ae880b 0x18e4516865288b3 0x2ec61b78a3288bb 0x2ece042812302c9)))))) (q (q (q (q (q (w 0x18ba45ac8b50c41 0x2b625dac6190a26 0xc741994bb783c6 0x17025dcc17f0b1a) (w 0x7a416d45c18b1a 0x2ef603381589777 0x25825dfc03d0139 0x199a5e0c00d161e)) (q (w 0x2cd25e1c1350266 0x20ea59ac0070022 0x20ee0bf858d063a 0x2f163a385410d91) (w 0x2ef25e3c5430e15 0x24143644bbd861e 0xc340ab4bc98e8e 0x6a45d34bcb818e))) (q (q (w 0x2f360e98280974f 0x2d4a5e7c1c516a5 0xbfc5834bd19676 0x274615389d097a7) (w 0x19b22c3c5871741 0x27a5d0c12d0252 0x20cc29b4bd580c2 0x2f5e37787289067)) (q (w 0x27a5ecc03d0221 0x6442e743b5876a 0xf1438e4bdb8312 0x13ec29b43c5969a) (w 0x147c5b44b4d8562 0x2f7611f82d896d3 0x2f7e00780130b59 0x18ba5f0c7db0af1)))) (q (q (q (w 0xa3c3864adf95be 0x2e445b14be38d4a 0x1c00885c296c7 0x6245bc4be5801a) (w 0xc3c18684d296f3 0x1c5c28b873c97cf 0xc6c1984815902a 0x2fa64b486508663)) (q (w 0x16ea5f5c4690ac9 0x2fb600680070022 0x5525f7c1890c41 0x462189c313040a) (w 0x108c5c24bcd979a 0x2fc627d8534970b 0x1ae25f9c1730c39 0x4b43304bf58a86))) (q (q (w 0x2fe60fb89be97ef 0x2fee32885190c71 0x2ff628c85150d5d 0x2cb65fe8b2d0d65) (w 0x9ca5ffc1730c35 0x109c44b4c0181ca 0xc145864c0386de 0x5f42e74c058612)) (q (w 0xc145784c0782e6 0x209c3274c098612 0x302e0cc8340904f 0x1d1a471c12311c5) (w 0x1952606c5890afe 0x265c5814c0f95ae 0x6ec117499781e2 0x282c2e84c11836e))))) (q (q (q (q (w 0x21431d4a0b980e 0x28bc3644c138d7a 0x188c58d86fe945f 0x2c6e07887190e3e) (w 0x1d1a60ac5430ca1 0x5cc1904c17920a 0x134c2a0867e9833 0x150c2a0874a9837)) (q (w 0x1b3c29f86ca8e97 0xfc1e9474b8e96 0x28e051809d074a 0x238e31288e30bc5) (w 0x3076321817d0bbd 0x194c2e88b9f0c89 0x5bc3124b9f8c9e 0x30865268164983f))) (q (q (w 0x308e38782cb0c41 0x194a277c4ef0d7d 0xe640d74c258eda 0xbcc5294c27869e) (w 0x30ae2e586469853 0x1b72616c1050501 0x17f2617c60b031e 0x17ca618c17f02f2)) (q (w 0x2102619c17f031e 0x8a44de430d861a 0x30d60be81790b9a 0x30de0bc81730be1) (w 0x30dc2f981830c25 0x2fb63988bec9873 0x2e6c35e8c190c41 0x17ea60cc0d716ae)))) (q (q (q (w 0x2ece2f886011766 0x13be37f84ef12e9 0x11e261dca410e11 0x266c38c4c3d810a) (w 0x10b43864c3f8dfe 0x2ea43214c418c02 0x310e0cb84249753 0x1a0a622c42d0d99)) (q (w 0x31265878c47937e 0x6342e74c4b8fb2 0x1d32599cb330be2 0x17ea626c611085a) (w 0x29340b34c45988a 0x314622f862e989f 0x314e310845f0e1d 0x31562418bb31736))) (q (q (w 0x1d3262bc22917d9 0x2ab44864c5198a2 0x8ac0cb8a7c98b3 0x31760cb834298b7) (w 0x73c0ed890b0a4d 0xa0262fc2a1036e 0xf243b04c618512 0x318e24184851882)) (q (w 0x6360be818d0be5 0x6342e881790b99 0x18040c1862098cb 0x31a62bd847c98cf) (w 0x31ae30581830c55 0x27fa636c291156d 0x31542128bed032e 0x31be2438b570c9e))))))) (q (q (q (q (q (q (w 0x229c3278c4318a9 0x1c1c1e48b5718de 0x1092621c4870a36 0x2e6c2984c558452) (w 0x241435e4c6f96ae 0x2e6c2e84c7196ae 0x2e6c3094c7396ae 0x2e6c3274c7596ae)) (q (w 0x310c63883c916ae 0x313a621c48701fa 0x31541838341032e 0x190c62c8a7f01ae) (w 0x316607e840716ae 0x31cc62a830711d9 0x31641e58c7518de 0x117c2438c430536))) (q (q (w 0x310e518808891db 0x31560cb82290675 0x15e262cc30308f9 0xa945f04c6f96ae) (w 0x18ec2a0840715de 0x23b40b58c3902f2 0x23b624180fd16ae 0x1a243ed895b0c9d)) (q (w 0x30e40bc8ab90c76 0x3f420388ed02d6 0x5e4520870e8fb7 0x1f6c32a88ed81ae) (w 0xc2c34247db96ae 0x1fc604487f08d0b 0x2f860bc8b9b0e15 0x146c0bc8b9b0e0d)))) (q (q (q (w 0x129421e4c7196ae 0x2c942d089eb18e7 0x1f5425e88ce98eb 0x3e463bc635016a) (w 0x90c4aa827d18f3 0x1f6e21487da98f7 0x2e0421e8c0513d5 0x2c942d08b95070e)) (q (w 0x2e6c35e443d89ee 0x2eb43428c189737 0x1f6c602c42902f2 0x30644d18a7e98fb) (w 0x5e461e4c7f82f2 0x30642348c7e9903 0x2d5c63e829b1902 0x66a3edc7db02f2))) (q (q (w 0xcf4114820317d6 0xbcc5834c19867e 0x320414d8a7f18fb 0x47423a4c7f8756) (w 0x31fa640c2f305b2 0x2f8263fc7db16ae 0x2d5c5f0c8ed1002 0xb6263fcc7f18e2)) (q (w 0x5e412188ff91fe 0x2c3c47f4c8385ee 0x23fe17b87d90f3a 0x2684642cb2b123d) (w 0x1f640bc88ff054a 0x5e45d68c8305ee 0x1f6c63f8b570852 0x247c595822e8fb7))))) (q (q (q (q (w 0x1f6415289a11832 0x15045cd48ff85ee 0x23b60bc88ed0af2 0x71c07c8635141d) (w 0x2e6e150892904fa 0x23b66388b5711d9 0x13c40e383ed01f1 0x31fe150892904fa)) (q (w 0x23b43ed82a11809 0x101c07e8c7a91db 0x2f8447687db0542 0x25625f0cc7116ae) (w 0x11a454c82d908c2 0x8ac0cd84618262 0xbdc6418a8d067e 0x1f6c15088ed17c2))) (q (q (w 0x1f6e07e8b57080e 0x138c2738b950891 0x1eac26144e38976 0xcf40fb820309c6) (w 0x2141e4862316e2 0x1bfc3c087190596 0x3f4335871f0d7e 0x25ec50e44e38462)) (q (w 0x112408e8141026e 0x3d449c47ab88a6 0x1eac1a783990362 0xf9c4078089114e) (w 0x8ec12284e30f57 0x5e43ed8b57123e 0x107c0178a1c89c7 0x232422948ed8502)))) (q (q (q (w 0x58c04287f89273 0x27ac49b495982ce 0x1e3c2008448926f 0x1e3e45684ed0976) (w 0x10fc231894713d5 0x106c50e813706e2 0x1e3c13b8b3f083e 0x1e3e1f3880f10e2)) (q (w 0x3f427182a50f02 0x1c7c48286be89c7 0x247c11d82450f56 0x5e43ed84e316ae) (w 0x1c64555899a89c7 0xa943c747ab8dfe 0x3f427182a50f56 0x2e6a271c7db02f2))) (q (q (w 0x14d23c7cc7f0976 0xf8c558894f18e6 0x249422448ad8542 0x5e407e88ad16ce) (w 0x1f6c37f83c9010a 0x1c640bc878f0f56 0x1e3e3ed80fd09c6 0x3d40798c271271)) (q (w 0xa841f388ed019e 0x138c3c78b570f57 0x65c4ef44e382f2 0x22b6115819a8f1f) (w 0x6dc18a833f067a 0x10cc2554905836a 0xa944a78535124b 0xc1c19c8b76928f)))))) (q (q (q (q (q (w 0x277e1838c5492f7 0x24161158c5d1209 0x65c19f830315c9 0x65c33e4b6793be) (w 0x1b1c28786cc96e3 0x2e6e1b1843e96ef 0x31ea537c29b14dd 0x31f453783ab0f56)) (q (w 0x2d5c27187ab8486 0x2b72271c17901fa 0x25ac117819b0606 0xa9448f4be18376) (w 0x188c0cb8be0980b 0x251c38f86bf0596 0x95412c8689054a 0x301411880b7049a))) (q (q (w 0x251e27187db01fa 0x313a602ca410dfd 0x2bc2627c17916ae 0x256262ac67f18d2) (w 0x5e45ab8c5516e2 0x31c65208c4098d3 0x1cf2627cc69189d 0x313a634c50d0a1e)) (q (w 0x33c271891f0536 0xc1c0f34947928e 0x25665ab895883cf 0x1d22627ca410e09) (w 0x5e44ac4c738a2a 0x33c07e8be1032e 0x93413c8291067e 0x251c13b84e3016e)))) (q (q (q (w 0xa0440d8288928f 0x1c6a144c2a504fa 0x1c6e38f871d0af6 0x1b343a682cb0c5d) (w 0x2fc50e871a98ff 0x2d5c4d78283000a 0x1f6c27189470512 0x1c5c57985248e37)) (q (w 0x2bce38e8aab0e32 0x320e3a3857b0e85 0x120c24383c918a5 0x2146118c12990f) (w 0x65c1098b57041e 0x8c412a833f067a 0x2f8614d8be104fa 0x3142611c1791759))) (q (q (w 0x31462418c871906 0x3226385857b0e1d 0x1c6118b7118a1 0xfcc21f836117c2) (w 0x2bcc43c841d0842 0x1c6c0e18813005e 0x138c4a3828916ae 0xa2607e81790fb6)) (q (w 0x1cfa38dcc690af1 0xefa4a3c7491312 0x2bce62080850792 0x115c2c783c70b4d) (w 0x1bcc33a872f0e12 0x1c3a1d0c3a10e8e 0x1c0c33286e50342 0x6861d083c9079e))))) (q (q (q (q (w 0x1c6c3a2899b0e19 0xe863a5817916ae 0x18d44d7802f1455 0x6e449f83a0878f) (w 0xa8427181b7156e 0x25c43a443a18512 0x2adc0ea8aa90ebe 0xa841d08421085a)) (q (w 0x2d5c3a58289036e 0x1cfa144c4e301fa 0x2a8a1d0cc6918e6 0x2aa1e7cb0f1656) (w 0x2b92055cb0f1656 0x115e055827b0fc2 0x29fa2c7cc890e19 0x1d122d3cbed1336))) (q (q (w 0x163c4cd86f39906 0x206c1e78aa48e37 0x313c05543cf854a 0x320462a4971923e) (w 0xf3c4b8829b04ee 0x3d440980cf02f2 0x5e45ab8bad187e 0xf3e27182890fb6)) (q (w 0xa9440d8c61123d 0x5e45ab871b12e3 0x26ea1e7c3cf09c6 0x149c255835f070e) (w 0x1c6e152891f0472 0x1bca4ddc3a10af1 0x24322c7c58f0792 0x8ac19e82f51482)))) (q (q (q (w 0x1cea379cb57175a 0x33c379490d8a2a 0x34c0d04aa38542 0x1bcc243848301a2) (w 0x904559804702f2 0x2a8c140827d038e 0x1f6c14483cf0542 0x65c19d40d182f2)) (q (w 0xe8440040d385ea 0xf3e62681a18e92 0x138c07e8b570e36 0x2a8e068842d0512) (w 0x317c29b893f09bd 0xa840dc81b70842 0x3442168aa3079e 0x3f45ab84e30512))) (q (q (w 0x224003889481a3 0xf3e06789588513 0x2c4226fc3e711d9 0x138e00681c1000e) (w 0x256242cc30510b1 0x2a8e0678bad0d0a 0x24e2572c3091831 0x30fc1f38a210976)) (q (w 0x9dc067817916ae 0x3443ed81791546 0x2f8626f8c3e9623 0x1b2221cc3090871) (w 0x5e45f048c39186 0x10fa5f0cb110fb6 0x10fe20d841f06fa 0x1c7260cc4f71505)))))))))) (q (q (q (q (q (w 0x1c7638b87190c2a 0xdf409b87c71345 0x106c20f8b3f0512 0x1fb41f3880f143a) (w 0xa8414d8b1106fb 0xa14152871d01a2 0x31c238ec7db17c2 0x203e06784210b42)) (q (w 0x2bc448c84cd1539 0xa843b08c411812 0x2d5c407829b054a 0x168426f8aaa901f) (w 0xdf45554a9d8842 0x2a7414d82a50542 0x3f438e842d101e 0x9321bec0d102f2))) (q (q (w 0x23b431a88f110b2 0x10e238ecaa304fa 0x203e18484cd10d2 0xa6c15282a10b4e) (w 0x9322d3cc3f0e3a 0x754409891f000a 0x2aa429b8501156e 0x21664a38c44849b)) (q (w 0x10b442c82a50499 0x3f45ab85a70842 0xdf406887db02f2 0x214c57b850686fb) (w 0x214e0cb81568b4f 0x18d41508955034d 0x1f1446789bf06a2 0x1643ec8c7d097a)))) (q (q (q (w 0xbdc2d1824305b2 0x2166068837d0f8b 0x21a613e8b2b1759 0x8ac59581cb08ad) (w 0x30fc5d680f501e6 0x1f6415289a110d2 0x8ac64241cb85ee 0x1f645468bad08af)) (q (w 0xa84624486985ee 0x1f643ce88690536 0x23320e5c1cb05ee 0x2c3c0cd89c70282) (w 0x2aa40ed891f1656 0x1f6415289a10d12 0x73c587486985ee 0x1f64546827d0502))) (q (q (w 0xa84144494785ee 0x1e745d789470536 0x72c21088691882 0x1f6c0bc80fd16ae) (w 0x3441be82f70fb2 0x72e5d480d190b2 0xa263448c5b1571 0x3f419f89051571)) (q (w 0x2dc4298437d81a2 0x3441be829b0542 0x5ac61c818d0ba2 0x72e06880fd0396) (w 0xdf60688b230c85 0x1362144c1970511 0x117c3098289104e 0xf24250865506fa))))) (q (w 0x10b43298aa90c9e 0x34432181cb0842 0x63414485d086fb 0x194c1be818d9872) (w 0x34407e81cb085a 0x397 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,117660227911766),(14,516126),(21,968375087236792467),(33,1049431081818857606),(34,1099011914909311159),(36,90067261218790183321042982),(37,6308741166),(49,58337054090517623562469515),(60,122406174417886809864421391),(63,950361788171845811),(67,1179791),(68,1026919683100868776),(81,61359479320016439129260172),(85,564558995484840857727816499345),(86,66801121396443998319747208),(98,64383048328715367900954771),(104,477900168243207539109505785881),(105,7121285486749087408273),(109,117570471175457090184601610),(112,963817602948653095),(155,102265051635847),(163,7121285486747543805982),(186,79167052046361),(198,75262753538465419214725150),(208,74962329616768164088758334),(210,873790146729820294),(211,873792345753075846),(212,873796743799586950),(213,124804368777350),(214,14905419600110310195234),(215,873791246241448070),(216,873793445264703622),(217,873797843311214726),(224,107214464712872),(228,12215189671),(229,5111645121197187800546137631744025),(230,12215181446),(242,963870386016665623),(243,8412584596254762442891),(248,102266125508746),(260,1121530463943147702),(261,117659958689831),(267,1139547611231707356),(269,37783101264002722010882080),(270,9664208945),(275,105562780344367),(278,105565532856492),(281,117660630597718),(282,136355885326525),(292,1094475876803190952),(293,1089971177462849682),(294,626472924439870445075373162679),(295,1089973376620322962),(304,12483018798),(310,576523981135003707),(311,391843957598208031),(328,103916131229862),(355,139104060121269),(357,562982392370028573),(390,76471642491624498616574016),(393,41875144472763757057525538908229812372),(395,563014830916116539),(396,4722659247085215547417),(399,1523775),(400,3468253615829677219862),(408,4722659249833994739744),(411,1139547611231355057),(420,23757471843),(421,125903880405126),(426,62871706699349633019265160),(434,9298226478424037605530),(438,4353868498393367126038),(441,13423403142),(442,14362927238),(445,133605092892873),(456,181424519471114),(464,16644980855),(468,76473745663674070997852354),(469,1094477526137757864),(474,66800826302568819349110920),(475,105557411618831),(482,136355683942519),(483,8929174500610688868502),(487,56220806676326477937770527),(490,1712272),(491,64684283546847403920375894),(493,64683139596477515096645646),(503,1089988771796639890),(511,977380085656101010),(514,134702188167317),(522,968384983914987671),(529,139104932790485),(530,9664471121),(540,139104597057709),(542,626472924476754926023403176088),(543,9150553451042148909206),(552,1139547057717338269),(555,68915893003520612515586193),(556,123314123386407213708361757),(557,122408351372412926619615298),(558,614073270333000332911726297118),(560,9335142490067218948253),(561,1026942224498704541),(565,9335079443521531822237),(566,70427898814747242860322966),(569,4501537040870077489214),(570,3578947591070816616470),(572,3210012709596625575950),(574,1089970077414260850),(581,544999333096251417),(582,1982691),(583,7084369427269700411424),(585,16711983320),(591,7342335622723857211439),(595,16644907208),(596,16644907176),(597,15638003880),(598,16913014830),(608,9003105580547723968659),(611,5571340082712265613326),(612,307042076661049923723839471650),(616,138554371571884),(617,837768498281513018),(623,1094492919300546710),(625,1026919682631073959),(631,4340896216027646972387025427365919),(634,76171477310752275358351477),(636,76473745632148872733720770),(641,1135043461982863572),(642,1135043461982863540),(643,1117027414004367540),(644,1135041812513849524),(645,9298276039463032750258),(658,544999334170386520),(659,623997044361371742119478616244),(662,7986896926),(664,98967590600734),(674,1801508028924444730),(682,968375087236694151),(696,4538408002222931247184),(699,1094498966681591986),(701,563016481593081918),(704,139104462938299),(707,36574175300271255224442912),(711,76171477310706640390594622),(712,100616656593031),(713,14315123789751604543522),(714,14942159955973048975366),(715,15089733908562725388294),(716,6973445756352803045424),(717,1783493630414962746),(718,3800308532600855978026),(719,11031603344631304355874),(720,1139547611231617208),(721,1094478076094898346),(722,80273610948638),(723,9150688575523980214422),(724,3285347),(725,846779546430816403),(726,80273610948710),(727,15052993570294320398402),(728,60453412252694212653424774),(731,106115557187614),(732,1089951383434608754),(733,80273610948720),(736,34155733365231638236487712),(737,702641815480746012),(738,1116972981198831736),(739,76164724991707386453884976),(740,9334921798841869369497),(741,391843406298734618),(745,508960089509019662),(746,63474287703456819140296736),(750,3579024168757156331537),(762,684627416971264024),(763,61056436064227560790884384),(767,106115020226720),(778,4464621029226963206169),(779,770149624362426382),(783,391843406298734606),(794,14161469587),(795,56630687883294),(811,4612122919274195460125),(813,819735405792378934),(815,837749804301860922),(816,864771402066083904),(817,4612122903329330561056),(819,80273610948686),(820,995357646566055968),(821,963869287847886934),(822,80273610948704),(823,563016481593065532),(825,118211594018951),(827,103366643654795),(829,38690090632502035968426009),(830,869289846577012881),(831,1135006073687965820),(833,1139516821147631786),(834,1139516820946133137),(836,1121502422705299616),(840,76471679376098848704438396),(841,133603213631627),(843,12214730815),(846,1116992773347090489),(884,133605830877331),(885,1090001416717254868),(887,4722915988550946635831),(889,23020803064435165295650383034884630928497739816982),(905,1121530463271854264),(909,76171514204247570609791144),(910,189339183703153308056658619923824246661565599535333407),(933,138554706968699),(935,133605160050886),(936,79172421287985),(937,1089992070465749194),(938,1026942225639678146),(939,1491007),(940,38688024583651682209234961),(941,4353895526037841174575),(942,136347026006112),(943,136349643227225),(944,136349643309145),(945,1117012018828288152),(946,8412692696941886718105),(947,864753256096997423),(948,3468280637427441385486),(949,79171347423262),(950,4722915988551550877758),(951,100617260548153),(952,1026940026280878283),(953,702623118883528763),(954,38690090871222505516490808),(955,4464621025928226742289),(956,12886425663),(957,133056746307754),(958,8412683683694915035271),(959,14362288247),(960,16644751479),(961,136353804632183),(962,16644489335),(963,12886081569),(964,1094492917018550406),(965,8965991420966902775942),(966,869296445190406190),(967,7896075760540889260118),(968,4169256928722152669222),(969,118211527385238),(970,4464643552723060965414),(971,38690090871220856651710520),(972,28412044404924499361996814),(973,1094493471136735379),(974,1139547061408456877),(975,139104596893867),(976,725165861937872960),(977,1121523864993988761),(978,1139547611231568050),(979,9335169527061367193780),(980,851266649557827642),(981,41875610970659916550799641408136544287),(982,963850593868234838),(983,55314591967526261657600136),(984,4722659249834732945440),(985,851266649557827614),(986,86322065752122),(987,1134987379708313724),(988,76169447916704787734986908),(989,1139531664957218976),(990,9335173998771600531624),(991,107214867234971),(992,1802435),(993,16980418780),(994,1139544309341053111),(995,1139536064882999490),(996,1117010367546597430),(997,1121530462063755417),(998,9187573042176412975271),(999,8006855301971831169081),(1000,136353804116064),(1001,7121280982050149761170),(1002,1094477525197996179),(1003,4169401061505165950993),(1004,16980418748),(1006,136347428249630),(1007,12617998475),(1008,869297544769192109),(1009,133606032556210),(1010,16309330098),(1011,1139516821147631770),(1012,118761685434515),(1013,7932924192900087103622),(1014,14430003350),(1015,136351656632416),(1016,626472924476817994559859818664),(1017,1139547611231748312),(1018,2031745),(1019,4722929496051898105918),(1020,102265051004955),(1021,507950),(1022,16443531443),(1023,1134992872366907451),(1024,4722929497701970853950),(1025,837755299443515453),(1026,8929061886975671803965),(1027,1572927),(1028,80273610948654),(1029,116560246309013),(1030,7563885732483294199948),(1031,9335169527058481447085),(1032,216198623187427342),(1033,11275657350),(1034,16242098295),(1035,102265051201563),(1036,1067423488015138864),(1037,16711983288),(1038,842274297670213779),(1039,136353803870254),(1040,74960522106096258035064984),(1041,517946946456313882),(1042,972895731307823254),(1044,36574359866791184122036249),(1045,65289669010057027776749704),(1046,102816753819802),(1047,770149624295243790),(1048,74960522106096258303393944),(1049,623997043402050974995499638963),(1050,74961333870937287085834423),(1051,797171222059466766),(1052,1135028616293875868),(1053,851233660249505823),(1054,1116998270905163831),(1055,9335169510015715664027),(1056,864790096045736000),(1057,95),(1058,102265051283483),(1059,139096073543773),(1060,38688024583653332080656413),(1061,517946396499173414),(1062,864757652734271518),(1063,9335079437474352136386),(1064,118211057508499),(1065,66498041368780108440174737),(1066,3800308532600855977998),(1067,4353683833214512390169),(1069,1139547611231699126),(1070,5571448169104933314598),(1071,120960373448851),(1072,139104060407989),(1073,1103514963975757970),(1074,58336906516558436010918024),(1075,6973445756352802979872),(1076,76473745542057637591834776),(1077,1597594),(1078,1139544860908855483),(1079,38690090871215907775381529),(1080,138555110088899),(1081,9039481123398356893752),(1082,819738700904062999),(1083,133605092835482),(1084,118211594215559),(1085,8412710712439907877058),(1086,7084297404314104045593),(1087,1116998273120706712),(1088,14094540954),(1089,8596714219736106721327),(1090,14094393483),(1091,133605092442251),(1092,14765211787),(1093,4722911480554212614192),(1094,1121530462936432840),(1095,1121515066820534441),(1096,12416508038),(1097,824256599552082054),(1098,100617260548230),(1099,4353868498943659786262),(1100,1094477526070509718),(1101,4722911480553876881456),(1102,4169243409676329164814),(1103,529881862313000388621442007054),(1104,1094477526070542490),(1105,869298094457823392),(1106,869297544030929050),(1107,106115221528736),(1108,1139547611231781084),(1109,1121530462131003561),(1110,7121240442505469853848),(1111,3579091739248066830368),(1112,133605160050838),(1113,16980222106),(1114,47152829682769916481372192),(1115,553978492321464352),(1116,4538335941879778246681),(1117,1121530462063894697),(1118,136905573990569),(1119,118211594494102),(1120,819734300642762767),(1121,968389930844643440),(1122,8154384215269987958920),(1123,553960348433203222),(1124,5718914035301942026262),(1125,851278746333962378),(1126,106115422855322),(1127,1094498968359362743),(1128,4464548950739855573017),(1129,4612235522459623473214),(1130,1139540462862344379),(1131,4464404833902378024992),(1132,4501537040869876047934),(1133,1022428728394137754),(1134,111063292403859),(1135,869298094524833945),(1136,134702725243050),(1137,386280817128675453030432505887),(1138,3210012722241076453390),(1139,508966138500882511),(1140,133605428011155),(1141,1094477526070411403),(1142,968389380955103382),(1143,869295894494970001),(1144,8154037394664548139040),(1145,11879637126),(1146,14765670605),(1147,1139516820946157725),(1148,8006463442074871660576),(1149,73144735016182765631029278),(1150,38690238350587407785787421),(1151,76473745438471547358871704),(1152,4722875442959758254112),(1153,869297544769020057),(1154,76169447916704786996723857),(1155,55616491349509745386070151),(1156,842273746773524627),(1157,1094477526137757862),(1158,7986897008),(1159,118761685926023),(1160,1121530462130856089),(1161,972895731106513090),(1162,109413756493959),(1163,4722875449007676186672),(1164,508960090381475872),(1165,4722915978655342190654),(1166,516151),(1167,101167352135848),(1168,38689205319407381053177873),(1169,963875878675734592),(1170,1121524414884274344),(1171,9298262528113656627335),(1172,869295345343209638),(1173,58337349238422802915295372),(1174,950360688727310483),(1175,1121529913046130869),(1176,4353900032388126924879),(1177,1139547609419415733),(1178,28412044404923949471973401),(1179,9298276039463033053394),(1180,63476058437746262311952406),(1181,76473745663678469782438082),(1182,15638003879),(1183,76171514204266811861926055),(1184,115462278439051),(1185,4169428084752130891850),(1186,1121529912375042229),(1187,76471679376112044857458838),(1188,869297544366366874),(1189,873792346357121158),(1190,4353895520541424107599),(1191,1121530462130938039),(1192,532543),(1193,828762948696940713),(1194,1094477526137757831),(1195,1139544311153000629),(1196,56220806419595459647758358),(1197,563014832191422523),(1198,118761685827607),(1199,4612231017211802476632),(1200,1139513522210095258),(1201,837769594638655542),(1202,76473745672688968176206038),(1203,508942495779250208),(1204,4722897970853902270523),(1205,869295894427861136),(1206,134706416558269),(1207,4464548966684519170080),(1208,76171514204247570341232790),(1209,972895730502123655),(1210,28412671625756449282711578),(1211,14764630091),(1212,698105774689484831),(1213,58337496888945382551404692),(1214,9335169527061367455956),(1215,869298094457725081),(1216,869297544701911193),(1217,38689795484596856615723040),(1218,68915671629080378624761991),(1219,3579091739248066830365),(1220,4722884453457950392379),(1221,117660629778465),(1222,103916332474506),(1223,1094492920508293259),(1224,1094493471136735385),(1225,14765482123),(1226,133605092581515),(1227,534855084556336815274632355976),(1228,1103448436743397464),(1229,38689795628729638756933664),(1230,1139516821147566234),(1231,103366643826845),(1232,1121502422705299632),(1233,139102986281117),(1234,1135043461982617789),(1235,76171514204269013099806900),(1236,4464621029226963197977),(1237,1089975025887764626),(1238,8929066404872709161106),(1239,8929061901822569136274),(1240,9335119975917305544858),(1241,9187505488733838868674),(1242,76473265971754315493507227),(1243,9187505488733100589209),(1244,1121502421899804825),(1245,9150675002046693490750),(1246,810742502202212376),(1247,1026919682631098536),(1248,1121523865061171353),(1249,1139540462862344349),(1250,1139547610493149365),(1251,139102986395821),(1252,1139547609687875765),(1253,139103389196475),(1254,8929070911221921120426),(1255,76473598085222827482857652),(1256,65288746528717261354746001),(1257,1121523863249158325),(1258,3579091739248066830361),(1259,38690090848697360553992240),(1260,139104597278893),(1261,8412710711340798935190),(1262,102816485294234),(1263,869295894763380881),(1264,7121262966551994310710),(1265,102816753819818),(1266,1094478076094898330),(1267,106115422830749),(1268,4169401061505165942801),(1269,133605831155925),(1270,1139544860908757171),(1271,14765605011),(1272,1094478076094881962),(1273,819708462857895969),(1274,869287647553724561),(1275,819708462119526429),(1276,869298094323531929),(1277,106115020071065),(1278,1094478076094660755),(1279,869295895300276381),(1280,7121294492848293650486),(1281,73450582312183234219262006),(1282,103366643761299),(1283,869296444452053046),(1284,824257146489102432),(1285,85771571437601),(1286,9335079437474217869466),(1287,115462278144147),(1288,1103514961828012178),(1289,1026940026146586778),(1290,1049409089505460272),(1291,9150161583441091100720),(1292,873796744135131270),(1293,8966135548799832473746),(1294,118211594076294),(1295,118207567519878),(1296,133605831139506),(1297,133605831139509),(1298,8966135551548611543186),(1299,73147133372170714242826386),(1300,138554371711148),(1301,8929061901821495361670),(1302,38690090632502035968614432),(1303,837748699420827695),(1304,15369437304),(1305,4353900032386247614511),(1306,128107534688406),(1307,968385533603700886),(1308,2914864813214439620625),(1309,1017935025579573418),(1310,124258572648602),(1311,138554371571901),(1312,28412671625756449282711574),(1313,73147908202978552159813771),(1314,1089992620221554834),(1315,100062000963623),(1316,76473524235177996792119450),(1317,76473487157030168680571050),(1318,9664061455),(1319,508960090113040416),(1320,4722875446807444717585),(1321,869298093786661009),(1322,4169256920475211390990),(1323,106114214731921),(1324,65289410570967669760229511),(1325,396364601467789343),(1326,134156727894231),(1327,614056948690868023731555663889),(1328,58032903917492130325921817),(1329,864790096045735999),(1330,73146948904731627220058258),(1331,12214599743),(1332,9335169500120043937965),(1333,117659958689855),(1334,1139547611231781052),(1335,76171292622637906039029932),(1336,819711762869313590),(1337,435806883542358030672054009992),(1338,1139547609755197624),(1339,869297544769216672),(1340,35666890743346460969328665),(1341,4353868498392762753046),(1342,1121502421899878560),(1343,98967590600782),(1344,7969961829223346929810),(1345,136905573728423),(1346,120959836332171),(1347,14765236363),(1348,65289410570967669760229521),(1349,139100771664029),(1350,1139516821147680944),(1351,1139532212565377168),(1352,914332989407846546),(1353,1139547610761617589),(1354,9335174003719671251113),(1355,1121523865061089449),(1356,120960373448861),(1357,1139544860908757149),(1359,138550948356126),(1360,8560117965864955469854),(1362,1121502422369714342),(1363,9150422813659485626426),(1364,1121523865061171383),(1365,136353804386393),(1366,963853889651286094),(1367,869295345208991904),(1368,134704335896755),(1369,6752183951195412414550),(1370,1049457474863251650),(1371,8929061902373466046630),(1372,869298643206905886),(1373,1121502422503882782),(1374,1121514518809747640),(1375,31133418919791602168225814),(1376,136904567341208),(1377,309520677302424758491462221872),(1378,869297544769044637),(1379,1121502422637977753),(1380,100062068351030),(1381,508963939007725616),(1382,65288783476248604570755208),(1383,100059182391311),(1384,3578961118364252373021),(1385,616555801939071663091001532552),(1386,4612194960923368480800),(1387,1134992876326101023),(1388,292760367212609550),(1389,1139516820879220912),(1390,869298094457921712),(1391,9150404801458388541468),(1392,8929061900174174257319),(1393,138546787311687),(1394,1139516820946264216),(1395,1135043453861634153),(1396,516155),(1397,79172421288017),(1398,9187523484988258820246),(1399,7121271967153038532638),(1400,1116991675178483832),(1401,5030413949633290516593359429427231),(1402,139104597016733),(1404,819740354534367366),(1405,100060793004071),(1406,9335151504963860447420),(1407,846779546229465235),(1408,80273610948671),(1409,968375087236792473),(1410,76171477315281164759933111),(1411,1094478076094898349),(1412,38690090848697359345778705),(1413,1094477526137757873),(1414,124806650757288),(1415,8412557571359201657000),(1417,8412526040113757872262),(1418,1135041812513841332),(1419,133605160050823),(1420,123615100178952994481725446),(1421,623977093912152312593907367968),(1422,120959836577949),(1423,7121253957703136583710),(1424,7121285486748013568030),(1426,1139547611231748280),(1427,1139544861982597307),(1428,8412557571358597644445),(1429,68915893003520062491336849),(1430,16241836151),(1431,963870386016215063),(1432,98967590600800),(1433,702645114417979425),(1434,8412526040113757683728),(1435,98967590600806),(1436,1139516820946329760),(1437,1116992771199459367),(1438,70376932425790),(1439,1094500068206264470),(1440,133606300901577),(1441,355825057190371342),(1442,31133308234819161901359135),(1443,38689795484596856615796783),(1444,770149624362426406),(1445,57126467852216594332057647),(1446,1121529912375025817),(1447,7932973744041330139274),(1448,52779712503823),(1449,355810761995763743),(1450,76171255436378943362154558),(1451,516143),(1452,9150404781668655431706),(1453,702630266581557309),(1454,3800452665383265624078),(1455,963817602411536399),(1456,833228057832972320),(1457,14362787959),(1458,133605428256915),(1459,4624867290104531573915252033724550),(1460,3800470679781707800623),(1461,576529479699775547),(1462,65288783422201560281809041),(1463,1121529912039489715),(1464,106114483200145),(1465,64684652625860011387723862),(1466,1121529912375124149),(1467,136351925067834),(1468,3578961118364319481885),(1469,4169256928722756698144),(1470,576525631207751739),(1471,70376663965755),(1472,1139547611231649980),(1473,1089988765822926907),(1474,626472923923361617059356541097),(1475,3210089283435748392991),(1476,963817602411651087),(1477,1121502422705283232),(1478,9298262516566905512115),(1479,8658067552),(1480,12214788183),(1481,4538191809097368862745),(1482,9187577548526832779416),(1483,6715051740377945391136),(1484,7084058684394580738080),(1485,1117012018358452376),(1486,75263602025642968384438417),(1487,74961296671142235483668510),(1488,842259452384034912),(1489,15369650290),(1490,6715119293819445829646),(1491,7158165463545855164550),(1492,4722803383716452499486),(1493,38689795678270883321356335),(1494,5313238807313277190176),(1496,35667149065317487917588527),(1497,3772914469514117149990740868456472),(1498,1116992773615968284),(1499,770151273629868046),(1500,436884901741330463),(1501,846779545893945483),(1502,76472675437228434505547921),(1503,53198971783200660266270860),(1504,626466575550026989830371754123),(1505,102814740168782),(1506,138550948356208),(1507,133049161990203),(1508,76169189401042688966115390),(1509,76472675473257231524511897),(1510,65288783485260751829147798),(1511,3800385093794521276447),(1512,74960115971425228323938335),(1513,1139544308938367149),(1514,62870046285209169762017416),(1515,74958123732081815883071543),(1516,55616823422429918951276689),(1517,702640713217089569),(1518,1094478076094881946),(1519,13087326310),(1521,1116992768381034553),(1522,8412526040113757782044),(1523,9334903783892463099962),(1524,73144734984644371952394270),(1525,139104060145821),(1526,98967590600816),(1527,702614873418768417),(1528,1121529913448792245),(1529,7084252339176946802719),(1530,864793391291850816),(1531,58035339130936131205513280),(1532,1026919682966642856),(1533,133053121749022),(1534,12214788211),(1535,6862891410292029530143),(1536,35666521691353802938302495),(1537,36574359938868021761269782),(1538,529866749744022931138041602070),(1539,702640713216827423),(1541,869298093987930257),(1542,16912490593),(1543,138548935098401),(1544,12148154512),(1545,102258474082319),(1546,133049161834526),(1547,76167049533690842641317947),(1548,1139547611231355047),(1549,9297996781647895527547),(1550,79171347398689),(1551,702614320642777105),(1552,43524797773261525253087258),(1554,74958123732085664173768734),(1555,111611772813446),(1556,869297544030847121),(1557,432393396674625562),(1558,8006715690937836904601),(1559,864774698855833633),(1560,864774697848676383),(1561,83569393803297),(1562,477899263356943534823896784927),(1563,702645111263338527),(1564,85772108308513),(1565,33853391216344491855437846),(1566,26297051441430848226975769),(1569,6789212565475876470904),(1570,9150422813660022513722),(1571,626466575771405937512113602728),(1573,626455997486016870419141066920),(1574,9298275989428407902297),(1577,1134992874514653262),(1579,7121253957702868148336),(1580,73147133381172415805235314),(1581,1121502421430018193),(1582,869295894964707473),(1583,76171513983567890065268905),(1585,74959009202819501461831712),(1586,83572548182049),(1587,702645111263707169),(1588,16241336439),(1589,702645112270495777),(1590,8929075414271926919334),(1591,576527830432333871),(1592,41209151035780927775846870104789999638),(1594,626472924476808980763803721880),(1595,1094477526070386835),(1596,73450139590326015885500550),(1597,8966081492959786098840),(1598,1094480824873967789),(1599,76171477058537498595442719),(1603,623968932629672072047133130784)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575691,get4 s2575691 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575691 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1932144c7d70ba1 0x266c321437d8eda 0x6342d084210fb7 0x19420c6c2a50c9e) (w 0x19340c688279312 0x34431d80fd16ae 0x23dc61c418d8396 0x10b45d4485982d6)) (q (w 0x2164068818d0ca6 0x193a0e5c1cb01fa 0x194c0e582850c2a 0x636068864d031a) (w 0xb5c13e80b51295 0x90c4aa85b705b2 0x145447d81cb8c82 0x2d5c0e586510c9a))) (q (q (w 0x21660688655031a 0xbcc2bd8b070ca1 0xa9415085310ca6 0x2d5c32a88590536) (w 0x1f6a42cc18d01a2 0x193c17b833f02d6 0x1f6e068818d10b2 0x108421688690ca5)) (q (w 0x63406880fd0fb6 0x29a429840fd90b2 0x3f414d82a50542 0x346068818d10b2) (w 0x3f600881a51549 0x340e08089000e 0x2cd20c6c9fb060e 0x5f460385e513f6)))) (q (q (q (w 0x1f6e101822e8bcb 0x1d1c36482cb0c55 0x9f411887d710b3 0x237a434c073098e) (w 0x15e247bc81b031a 0x98c4d048fb8e96 0x285455442639822 0xf4411089e90842)) (q (w 0x252e06885cd0c16 0x17842ef851b1585 0x5f42f385e90bde 0x84c0ed87a3175a) (w 0x2d5c0ca88f71372 0x262450584869313 0x76c4dc4989884a 0x45a47bc19511ee))) (q (q (w 0x12ac202838b079e 0x23dc5058537123e 0x252c4c484211552 0x101618a89a0879f) (w 0x23dc1e781b503b6 0x26242108aa9128a 0x24fc55b43cf9296 0x4144a749459036)) (q (w 0x6dc131897112d6 0xf3e4a583cf128a 0x65c4de83030d11 0x8c416585f113be) (w 0x17ec3088905123e 0x241612a891e8597 0x8ac114818d062a 0xb2c0cc89b90d12))))) (q (q (q (q (w 0x636068881b079e 0x128c1e8822109b1 0xf3e2a0876c8597 0x17ec308860f0c12) (w 0x28aa4a5c0d116ae 0x106c140802f017e 0x253e0788b03083a 0x17a42f78ac30bbd)) (q (w 0x3c45d6878102fa 0xd0c10981cf0502 0x6344a58b5712d6 0x262607888ec92e3) (w 0x1d3438789d70e81 0x25c24ebc5410e8e 0x25c60c6894b032a 0xe5c1dc84b300bd))) (q (q (w 0x5141ba838d06d2 0x3c450c80c90296 0xa0413d80ad0236 0x16440ed81cf03b2) (w 0xd0c1ea80870372 0x10840ca88df12d6 0x634438894b12e2 0x17bc22f85ce80bf)) (q (w 0x2d5c50588690906 0xb2c38b408780be 0xa044098b170bc2 0x216463f84271636) (w 0x1084505891f0462 0x8c42138c7e815b 0x73c140827b1636 0x6dc0da8315067a)))) (q (q (q (w 0x282c0c6894b015a 0x204a02fc08700be 0x74c4cb4087805e 0x3c420d828107be) (w 0xe5e3a589ba815b 0x17e0c68b5700be 0x1cb21dcc18d1295 0x2bc404483c91136)) (q (w 0x8ac62b891f14fe 0x277c4fd83430426 0x92418a48598332 0xcfc1a188a70456) (w 0xee40cc818d10b2 0x2b8455b405f80be 0x17c1cb4249923e 0x14da02fc18d16ae))) (q (q (w 0x247c21b89891562 0x193c28d895a831b 0x309447b87a30c8a 0x150406885f316ae) (w 0x17c326863b0caa 0x10dc056818c872f 0x2b448d8644815b 0x309431d864d0a82)) (q (w 0x3442f98b57072e 0x193431d86550a82 0x18ec326882700be 0x182202fcb5700be) (w 0xa943078b570eda 0xa8c2fd86110a82 0x112202fc0d100be 0x73c49484b11562)))))) (q (q (q (q (q (w 0x11a411785630aca 0x25fc342833d15ca 0x268a056c05f0616 0xa6c15089bd08d2) (w 0x344185897f015a 0x2d5c5d940ad80be 0x2b406885f3186e 0x306461689b8831b)) (q (w 0xe5e15185a1066e 0x1c321dcc0f109bd 0x48c317817312ea 0x2d5c1cb86cd0c5e) (w 0x137e02f818d015a 0x229c182822b14fd 0x2eb40cc833f0686 0x229c1158088904f))) (q (q (w 0xf240cc87310686 0x9f411d8487084a 0x2b44138959019e 0x209e02f818d0546) (w 0x2d5c413842709dd 0xee226fc4df015a 0xf245ae43b98546 0x6341dc84de89df)) (q (w 0x209e1158be489bf 0xd0c4538627060a 0x5ac0b98c07067e 0x2b402f84df10b3) (w 0x93226fc18d0546 0xa8c1d08815086e 0x63426f8c6f049b 0x214277486980be)))) (q (q (q (w 0x23de3a1873d0e16 0x1b1c35e8c1309dd 0x13be47b85430d92 0x13bc47bcb830d7d) (w 0x1c72277c4df10d2 0xa8c277894f0842 0x216402f818d09be 0x63415180ad00be)) (q (w 0x109c1dc864489bf 0x17c1cb8ba90ca6 0x18ea1dcc4df031a 0x6341dc824d17d2) (w 0x93626f8b5700be 0xd0c1848305163d 0x9321dcc199067e 0xa8c26f83b91416))) (q (q (w 0x17e02f80ad031a 0x18243d587f70c19 0x17c0688b570c22 0x2aa434985c4815b) (w 0x9f40ea8343020a 0x25541d58b0b103a 0x2b415182431216 0x2e34226418d80be)) (q (w 0x414078853710c6 0xd0c5528281059e 0x6dc62f893f067a 0xa8c40d881d0e36) (w 0x6843a6424d80be 0x2b45ab818d049a 0x183c17a8688831b 0x2f920d0c16b186e))))) (q (q (q (q (w 0x26e417882f318be 0xa8c563881b0d12 0x934481862e849b 0x5ac0b981a10546) (w 0x63602f80d1031a 0x26f20d0cac500bd 0x68414d82a116e2 0x5ac0be8c370b9a)) (q (w 0x2eb2056c0d1015a 0xd0c0cc8b1b084e 0x6341218b0b04fa 0x17c05682a31206) (w 0x11f4400867e8343 0x2ac08e8c20849b 0x8e412681bd119a 0x63429083a1123e))) (q (q (w 0x17c05682a30342 0x28f426840ab96ae 0xcf416682cf0986 0x6d413e8281039e) (w 0x2c6c21386f2849b 0x634613824d019e 0x20740d0848d1206 0x2ac2c8805f0546)) (q (w 0x66447740ab815a 0x68629f867e831b 0x114a126c62717c9 0x1c7a1d5c44f1072) (w 0x65419d43b98a7e 0x240c50544d185ea 0x17c05680ab0546 0xbc4179882689bf)))) (q (q (q (w 0x13be313833f0686 0x5ac26f81731302 0x17c05682a30156 0x2b648184ee8157) (w 0x267226fcb0b1519 0x1f6c0fb88d50282 0xcfc0cd8a8d045e 0x23e455444ef85ee)) (q (w 0x2ac17b833f02d6 0xb2c30746f380be 0x182c1e886090de6 0x3442e684ef03b6) (w 0x13be02f80ab151a 0x2674379c4450ef5 0x1c6e3ed81f711aa 0x2ac54684df045e))) (q (q (w 0x23244ce44df80be 0x41455487a70966 0x5ac5ab8947019e 0x6d40db82f7067e) (w 0x13bc0e7890b03b6 0x2ac02f8a8d09be 0x834042860089bf 0x664595868303c6)) (q (w 0x2a3419f821309be 0xbdc3ec80d116ae 0x26f226fc0ab00be 0xa8c15282a114d2) (w 0x34405584df0536 0x14b42bc40ab80be 0x194432a853f16ae 0x3442f982a30396))))))) (q (q (q (q (q (q (w 0x51a26fc0ab00be 0x1c6c29841478546 0x4144a344ef9822 0xa8c17b833f1552) (w 0x2e7c07889468a5b 0x13bc0da81db0a5a 0x137c54689031416 0x17cc15181cb028e)) (q (w 0x17e068805f0156 0x1c62055c50f0e59 0x1c62068c60b0852 0x14d20a3c73b0a36) (w 0x319a0e5c52704c6 0x98e2418c6b08e6 0x315a26fc26910e9 0xc045f344ef8456))) (q (q (w 0x1c6e3c782328a5b 0x203a38ec47716b9 0xa7c576478f8376 0x1fde05b8afe8f57) (w 0x2d12400c3251269 0x160c445447788ee 0x1d6618d8758901f 0xb2a413cc351861)) (q (w 0x144c41442cb8b06 0x171e57485c69053 0x161a41cc32310a9 0x66405645878646) (w 0x21662c28528815b 0x2902196c31b0659 0x11c452f447b88f6 0x21a6191827288e3)))) (q (q (q (w 0x1182293c2a50a4d 0x111416d44618602 0x222e40d893e90eb 0x2eaa22ec01d08b9) (w 0xc9c61e48c98b16 0x23e628d8bb091df 0x11ea48dcae915a1 0x132c4da4929864e)) (q (w 0x17143bb85ba926b 0x26fa3bbc5f5002a 0x22462341fd83fa 0x134c5be847c927f) (w 0x2e5410b8c749297 0x2aba10bc4f7087a 0xa6c59c443d8456 0x25665758a16929f))) (q (q (w 0xf145aa49718ea2 0x25224bfc05f16ae 0x29bc63d49818262 0x150450486c118fa) (w 0x1f445ab85790e56 0x20424c4c05f12fe 0x9ec0e187250ea2 0x178c03985791412)) (q (w 0x1cac4c482a30332 0x2d5c02f87d10c8e 0x18de31b864c8fa3 0x2626363836f0d79) (w 0x66a4dac05f0c8d 0x1d7440c446188c2 0x84c60887250f4e 0x17c23082a3151a))))) (q (q (q (q (w 0x1c02230c7d105ee 0x181406b840f06de 0x1c8c23081991556 0x118602f8711136a) (w 0x1c9c23089690d81 0x1762230cb5700be 0x17ea504c5eb0a86 0x297e3068a2b8a86)) (q (w 0x29a638884790c09 0x29a40cc87a111c5 0x1c043e280850d82 0x2d5c0b5805f0652) (w 0x1e043e88461136a 0x2bac3a88a1488c3 0x17c15287250396 0x35c49487008397))) (q (q (w 0x72c0cc86470c0a 0x17c388846102d6 0x72e03b871c81af 0x178c391870115d6) (w 0x1e8602f87250e22 0x1b04546822b11fd 0x6645ab85790a86 0xa9439380d70f42)) (q (w 0x31ea06bc05f08c2 0x9f43f087cd020a 0x1e8615282431216 0x1cac3d08b6b0d81) (w 0x1e8602f846101ae 0x35c3d08397042d 0x1c8a06bc461054a 0x17c38880d70a36)))) (q (q (q (w 0x85e1a884e881af 0x21ba1cbc29b14ed 0xbc423e446195ce 0xc0c19d47a185e6) (w 0x1c00680fc8fa3 0xbc462f81c11886 0x7fc152881b0a42 0x6dc0ed852681fb)) (q (w 0x1c0088b668a4f 0x25ac4828315156e 0x1a2407e81ff1036 0x35c15283430a4e) (w 0x2df4360431592fe 0x21aa293c05f0e4e 0xbdc29347bf8f7e 0x35c18a83c5067e))) (q (q (w 0x7f458786828fc3 0x7f63ec87a7099a 0xf143938b7f0d81 0x17c3f082a103fa) (w 0x21be06b8315129e 0x21bc17b83091295 0xc544a787e10542 0x138a1e2c3c501ae)) (q (w 0xbdc1848ab7039e 0xa9440d86890686 0x35c18a894f078a 0xf1606b88a2862b) (w 0x90c2d181f714dd 0x2fb44ad84d28fc3 0x1af2437c29b0cfe 0x1b242ec86c71612)))))) (q (q (q (q (q (w 0x238e57488a38d9a 0x1c3a47fc3cd0e39 0x24162f78ae714a2 0x228c60b85790a82) (w 0x84c437822911c6 0x35c1a0833f0fc2 0xf163c08315078a 0x24143f0c78112b5)) (q (w 0x2c2c06b843d1146 0x84c18a83c5066a 0x10f44518ae9182e 0xcd4585821301ae) (w 0x21be18a8781078a 0x247c11d8c1b18dd 0x7fc585878110de 0xcd61e28315066a))) (q (q (w 0x21be12182f314dd 0x1b3455387970d8d 0x18423cbc7810d7e 0x1e043f0871f08c2) (w 0x11844ad874c88c3 0x21bc15182850f2e 0xf1406b83350686 0x1b22151c3150f02)) (q (w 0x1e04151874716d6 0x35c19a834310de 0x25c2151c3c5062a 0xc563928b310452) (w 0xd0c10989590e49 0x35c02f82a1087a 0x17c18a8340866b 0xcd415180d7129e)))) (q (q (q (w 0xc541848b30862b 0xa8c4a7805f066a 0x9040d440d781ae 0x1afc21386c08547) (w 0xcd606b84ac862b 0x282c2f18c1f0c8d 0x11862138524878b 0x1afe39584270e3d)) (q (w 0x1d1a3cbcb5716a9 0x14fc3a647e18a7e 0x17c1d0879690df 0x228e0b686248f2f) (w 0x6923cbc7970959 0x2554485802b0d26 0x90c4388c7d14de 0x20d219ac3350f2e))) (q (q (w 0x1c8a3cbc34d06b6 0x1db439148358a1e 0x17c18f86c10a82 0x1b22471c33504c2) (w 0x1caa1e7c73b079e 0xcd4130805f11c6 0x2cc41158aea91c7 0x242e287895a920b)) (q (w 0x238c130805f0e51 0xf9c2244335866a 0x252e067892891c7 0x1a3a4acc29b13fd) (w 0x33c346881f157e 0x1e3c3c6868b128e 0x1a5419a80d70096 0x1ddc336469581ae))))) (q (q (q (q (w 0x3cc22b819b0cee 0xce44a380f101ea 0x1a543c782f70fb2 0xa846254339866a) (w 0x1e3c19c8a8d15ba 0x7f219cc33505ee 0xce41cb833f0542 0xcd43e2833505ee)) (q (w 0xe84293826083fb 0x254c48f433983fa 0xf9c26388ec872f 0x17c3808647010a) (w 0x9840b5831f01ae 0x10e206bc33903fa 0x2cc43ae850f10e6 0xc7e39287230e52))) (q (q (w 0x35c142829b0542 0xcd40fe826100be 0x1c944828a1681af 0x17c1a188a70426) (w 0x98419a80d7129e 0x17c18f433983fa 0xce41508285129e 0xcd40fe826101ae)) (q (w 0x2bc42138b3081af 0x305431d41fd8cd6 0x134c2a1847c8543 0x1cf42a186c6863f) (w 0x1b042a18726866b 0xa2614486468673 0x1d0c22bc5430d91 0x1c642138724898f)))) (q (q (q (w 0x150c36645278e8a 0xc523bbc7490d2b 0xce43bb84271706 0xc5618a86cc8f1b) (w 0xaa3c7c30914a5 0x8ac19d402b8482 0xd5c1a887968f8b 0xf9c1cc89388f2f)) (q (w 0x13b41fe843e903f 0xfac3cd824501e6 0x21ce07987e8887f 0x259a482c3c90e39) (w 0x16ec2fa89398532 0x30cc31e49478cc2 0x74c40949539862 0x1b8c4af86de83a7))) (q (q (w 0x25c606b880692d7 0x25ae36d896b0db9 0x121a47dc77911f5 0x35c4b8858f12a6) (w 0xa6442c458f9556 0x1ae40c785fa92ff 0x90c4498898936b 0x282e2c78c7913ff)) (q (w 0x17ec30ac2990c29 0x2ba435c86c90d8e 0xe642fb4a1581ae 0x321a537caab142f) (w 0x2f245378aab025e 0x29be3c08a0b142a 0x321a2eac3ed0ba9 0x29bc4a385d50256)))))))) (q (q (q (q (q (q (q (w 0x285406b82611792 0x1e04555858f1416 0x257a2c7c0d712a6 0x1b7437186df085a) (w 0x7418e85fd0db6 0x28f41b2431d81ae 0x4d41cc81ef0ef6 0x3cc44a4365891a)) (q (w 0xd944a345d58482 0x163c06b85d50096 0xc7606b8953063a 0x201c0258693128d) (w 0x35c18e8953087e 0xe8447d431d8b1e 0x16c4a348fb81ae 0xf9c21f844d0892))) (q (q (w 0x23ec06b848308aa 0x254c18e82610b1e 0x242c3b0443f81ae 0x10fc622875f189a) (w 0x257c3db431d863a 0x242221fc5b90b5a 0x10fa2c7c81d1122 0x3a42c7443f86ca)) (q (w 0x10fe18e843f0b1f 0x18ac22a812d1111 0x193a40ec8fd0906 0x1d1c40e888982fe) (w 0xc742c7843f0b76 0xb6221fc0d712d6 0x3c4559481d90ce 0xc742c783650f5a)))) (q (q (q (w 0x2e9a1b2c43f084e 0x1a4c43881ab160a 0xd9618e83650b1e 0x242c35c443f91f6) (w 0x1d023d6c6db0dc6 0x15e45bb850f0436 0xdf210dc0d70f5a 0x35c3d6821b02fe)) (q (w 0x1534457421b84c2 0x15362a086c7101e 0x1b3a448c455115d 0x1eb410f854d13ae) (w 0x35c3bc821b04c2 0x5fc54f454d86ca 0x1eb410d854d11f7 0x86e06b83650ef2))) (q (q (w 0x1d1a2a6c76d0db5 0x35c3bc821b079e 0x2644119421b86ca 0x10fc10d8421084e) (w 0x86e06b831d06ca 0xc7612088931211 0x2f021b2c99b0da5 0x17da1e7c2db05fe)) (q (w 0x10b41b2443f80ba 0x1eb64a987798bfa 0xb2e02582cb0bb5 0x2f02449c2a716d9) (w 0x265a1e7c3cf03d2 0xa9c01e89d10326 0x4d416583dd079e 0x163c078841b0cc2))))) (q (q (q (q (w 0xd9421084270daa 0x6a2165c6db0db2 0xc0416c82410cee 0x18f40b9861d1213) (w 0x4a45fb490b8da2 0x257e31e81730c3a 0x35c3d682cb1216 0x1802165c9710436)) (q (w 0x259c14c85f31482 0x11544c947ad819e 0x2072485c2cb115e 0x35c48589470482) (w 0x25c402582cb043e 0x4d40998946903b 0x25c402580d7103a 0x10b463885f2903b))) (q (q (w 0x2bcc2f94947819e 0x2aac20e836b085a 0x12c40e89470842 0x207606b895312e2) (w 0x290a4a3cbb705bd 0x23ac4b5c00b0732 0x282e40e80f113af 0x113c4cb83950ec9)) (q (w 0x22bc476845507ba 0x74c0dc8b491516 0x25ac14081c31026 0x12c10f8967050a) (w 0x207450589ff001e 0xe5610d89710596 0xb6c16c8241034d 0x21ac433c867115f)))) (q (q (q (w 0x12c165821f072a 0x266c333439592e2 0xe561ca890b0266 0x33c0788c050c89) (w 0x2f34449819e91db 0xe643bd419f854e 0x202c0cf83cf092a 0x2a2c4b5841b07ba)) (q (w 0x23b44ff81ef05be 0x86c4b8804b01ae 0xe542138421103a 0xf5e07883d6833f) (w 0xf5c559801310cd 0x12c165821f033e 0xe54213881d12e2 0xf5c0998ab2833f))) (q (q (w 0xe54213819f026a 0x1904484419f903a 0x5fc0c4821b0c26 0x184a1cac2cb033e) (w 0x4a42d2481d825a 0x5fc1ca881d0c26 0x67e165819f0312 0x174227845513a9)) (q (w 0x17441d82da80bb 0x1d8430582990c9e 0x1760cf80d70dba 0x12c0678c3b0c9d) (w 0x265c45987648597 0x10fc5458a1d07ba 0x25ac14081d3001e 0x1cc41e782a713fe)))))) (q (q (q (q (q (w 0x202c1808676872b 0x108420d811707ba 0xa040e98395112a 0xa9c16589ff12d6) (w 0x86c4b883cf00ba 0x182a02ec19f0e62 0x22bc17088d10b1e 0x25c402e85bb0026)) (q (w 0x1760cf80d70dba 0xb2e09a81330b75 0x1b74444819f00ba 0x1de202ec0d7033e) (w 0x25c402580d70f5a 0x8cc2138a16833f 0x17406b819f01e2 0x15e429184d8833f))) (q (q (w 0x25a436f4395843e 0xd942138233167e 0x1b6436d86b90a1e 0x11a44c38620887f) (w 0xf241cc844f08aa 0x148e251821f09b2 0xf1a2c7cbc70d79 0xf1e20d841d07ce)) (q (w 0x148c21084270466 0x293c38345238096 0x150c1e483948cef 0x106c1f3873d0e0e) (w 0x19dc21084270466 0x67c21f85230d8e 0x25c4025821b01ae 0x226c326419f80ba)))) (q (q (q (w 0x87c0bf86430792 0xf24109889a887f 0x113c36980570146 0x5cc30e846900c2) (w 0x1b6c4a987870c7a 0x35c0cf843f02d6 0x28e4b8804b0436 0x17f40cfc0f10fd1)) (q (w 0x1084213842d0466 0x10fe06b86611732 0x11ac5de830d02ad 0x1b4436c803d007e) (w 0x19c1878152861b 0x44414e82a70022 0x5cc30e80c3061a 0x254c3c3863d01d2))) (q (q (w 0x1b64330843f02d6 0x28c02e821b01ae 0x10fe0c98110861b 0x3a4333446b8186) (w 0x6a40d2827e8a47 0xe3408580a48db3 0xfc40981d511e6 0x292413f83750182)) (q (w 0x22cc59f824507da 0x1c142ef85430e16 0x148c36c808b0d7a 0xf0c1e4886b0c02) (w 0x1f5c26c82850532 0x1db4251821f12ce 0x2cfc18f408b8096 0x6bc0d881b307ae))))) (q (q (q (q (w 0x1e5c43985f50696 0x1084213842d0466 0x22e06b876d0116 0x224422683ed1375) (w 0x1d7c0cf82328217 0x35c0858421084e 0x109c3cd82328217 0xfb422688910842)) (q (w 0x16b408585430e7a 0x86c06b808b0d8e 0x25c418680a300ba 0xa8423488e88117) (w 0x5fc2d2861306fa 0x28c186808b0312 0x22e02e89710436 0x17f2051c3c90da5))) (q (q (w 0x109c21682331322 0x150c36f83650842 0x8ca085c6b90a9a 0x67e21084270836) (w 0x18f40b9812f0c39 0x2fcc31e41d58216 0x754330812b04ff 0xf9c634410b8216)) (q (w 0x224422488d90efe 0x174045810b00b6 0x1c1a02dc97101ae 0x1db402d83950792) (w 0x174045810b0096 0x2ea202dc0d712e2 0x2820eac0cf118e 0x177c14088f303a6)))) (q (q (q (w 0xa141e183c903aa 0x128c4b387d709b2 0x16c028821f023a 0x12c02e810b00aa) (w 0x14604580d712e2 0x14436388030f61 0x174085812f043e 0x22c06b89710096)) (q (w 0x17cc40f8a5e80a3 0x8cc1e380cf01e2 0x1442108427085a 0x35c4b8805d00b6) (w 0x2ec05a889480a3 0x22c3b685ad00b7 0x16920e9c05112e2 0x47406780b5118e))) (q (q (w 0xc3645a86bc83ab 0x4ac23487c10db1 0xa141e481d5061a 0x87c251896709b2) (w 0x17d20eac04b0cee 0x16e2186c0b507ae 0x2f41f3865f0a86 0x10b4119830d033e)) (q (w 0x1440e981d5084e 0x25c402e808b0216 0x184a028c0d70436 0x4ac309419f825e) (w 0x6240bf819f0b4a 0x35c045810b00a2 0x23c2028c05d12e2 0xe6443b844f0a4e))))))) (q (q (q (q (q (q (w 0x25c43b685430e86 0x14439d805d0d92 0x193c4ba87088117 0x25c4025808b023a) (w 0x12ec229404b80a2 0x1d0c12283ed09e2 0x16ec364876d0a86 0xb943b788d68117)) (q (w 0x2ec05a812b0c56 0x25c402585bb0116 0x17436480d70dba 0x1b7444480510e76) (w 0x54a025c0d700a2 0x5fc30940518326 0x169202ec27f0312 0x5fc321408b82fe))) (q (q (w 0x11a4226410b8da6 0x1b6c0bf864c833f 0x257c094808a83a7 0x22c33041d580ba) (w 0x1a6c18d85788117 0xe8210dc0d70dc2 0x12c10d8781110e 0x3cc122889484ff)) (q (w 0x171410d87810742 0x1a6a10dc04b04fe 0x11a4317891b043e 0x15041cc874d089e) (w 0x9fe37089d70d9a 0x22bc17089830d35 0x86c13f85730df6 0x12c3a280d70dc2)))) (q (q (q (w 0x115448c870c861b 0xc343bb83ed089a 0x12c3a2827f0b8a 0x264a13fc21b01ae) (w 0x1dda186c70d0cd2 0x1dda186c30d110e 0x171407985d5167e 0x1cdc10d827f061a)) (q (w 0x4d410dc04b0e8a 0x2ba44c1874484ff 0x4bc34d862f05ca 0x12c370827f0d9a) (w 0x171213fc21b01ae 0x86c025827f00b6 0x86e0bf865280b7 0x35c02586e100b6))) (q (q (w 0x16e05f892c8097 0x1b4a12cc25913d9 0x15044c4427f9246 0x117c30e42e595c6) (w 0x2f4278430d8dc6 0x150438740bd8176 0x2a7c60980850697 0x6440c785cc86cb)) (q (w 0x17409681d48323 0x18740c385da83ab 0xe3c5a1418797b6 0xe560798b3e86fb) (w 0xf1e32789390be5 0xf5e0f584cf0ef5 0x290a291c4a5152d 0x287a2a6c00b026a))))) (q (q (q (q (w 0xd3420b457981e6 0xdfc1b9434d86a2 0x17361f4885e86e7 0x792110c22110a9) (w 0x137e13881e589be 0x27c052820100dd 0x130626087d48403 0x6fc0dc82bb1035)) (q (w 0x1cc437a83688bab 0xd440098a1a8beb 0x2bec414466986a6 0xcb6170832c8cef) (w 0x44c08c825d0199 0x24d40fc877a8d37 0x17ec0c0861a8db3 0x1bbe42186ee8df7))) (q (q (w 0x10723afc83d0d41 0x173a014c029004a 0x17ba2e7c17b02e2 0x143c383476180ea) (w 0x2f5c354476f8e1a 0x18140ba86468ef3 0x1794598417598ca 0x42e08587008bcb)) (q (w 0x18742fe816d0c79 0x17c60bb85f08c3b 0x120a3cbc84312b5 0x5fc48c44839086) (w 0x1eb642189208f37 0x644302818b0bc5 0x6462ff8b308317 0x1a922ffc84311a5)))) (q (q (q (w 0x22323eac7070a3a 0x5e448c47d78926 0x1cec28e86b08fd3 0xad44478a7c9007) (w 0x207628e85d69017 0x2dc452b89fb0cfd 0x17c60b885f0903f 0x1fba331c18f0cc5)) (q (w 0x1df23f7c84301ae 0x210c631483b86e2 0x18940b88646907b 0x58a02ec05d0dae) (w 0x3ac08941639086 0xf2432748558186 0x2ac39b48678c86 0x221e07a89728157))) (q (q (w 0x16362c4858d0db9 0x1b4a444c51d0d51 0x1dcc36e488d97de 0x223e1e48c2e8ee7) (w 0x184a448c22b14f9 0x18742f885f30302 0x17c65ad870e8303 0x175a30ec31b1305)) (q (w 0x1de2449c5e7038a 0x210c0b247799086 0x2226444872282cb 0x592242c8430909) (w 0x109424248af823a 0x134615984d0916b 0xfd61fa83fb1225 0x234e6068b8f0e55)))))) (q (q (q (q (q (w 0x54a400c8431001 0x2140b248ed8202 0x1e66421879891e3 0x176e2ed82271471) (w 0x1c92446c88d0e01 0x1ca2484c62b0312 0x27cc354421b8436 0x24860eb83369217)) (q (w 0x168a3f8cb0d0fe1 0x2462491c9e500b2 0x14643a4492d8312 0x143435a47498a26) (w 0x59a3a4c7490d66 0x210c20541679086 0x121e42184868817 0x12020b4c84302d1))) (q (q (w 0x210c20744819086 0x10464218410881f 0xef2206c8430819 0x210c1df43bd9086) (w 0xeee42183ba877f 0x1da21e0c8430781 0x210c2bd47699086 0xc8642183208af7)) (q (w 0xc5a136c84304d9 0x210c32b43179086 0x256e421896e8caf 0x2daa130c84304c1) (w 0x210c46c495f9086 0x1db6421876c91b3 0x23f202fc84300bd 0x210c63748fd9086)))) (q (q (q (w 0x98e421826292d3 0xa2206bc84301ad 0x210c02542899086 0x17de42185f68097) (w 0x1d0a421c84313d1 0x48c0b2496b8b12 0x85e1a9821692df 0x79659781e50c71)) (q (w 0x102a1a9c23b1885 0x364207497187b2 0x25d60e2886892e7 0x10424c1c3d90819) (w 0xe3c1dd498787b2 0x26461b784109313 0x59a4cbc38f0779 0x2d7c2f0499b80e6))) (q (q (w 0xbdc15789cc9377 0x3543b449d5951a 0x27a60e1881093af 0x1da22e3c2850b8d) (w 0x97c15d49ed810a 0x27ce1348b2c8577 0x272505c11d02c5 0x2141df4a15833a)) (q (w 0x287e0678768942f 0x15ac36f805f0ff5 0x1c9c4f986b30aea 0x290651a84aa9473) (w 0x1c9c521c17f0ca1 0x24043a14a6f9472 0x29f6042870a9203 0x15d40b386510d32))))) (q (q (q (q (w 0x15d63288a6f019e 0x2a400d804d0b2d 0x11ec0b2820f041a 0x24f4140401b810a) (w 0x2d8420e853b06fe 0xe843a186991472 0x27cc3598575102a 0x1342108486809b)) (q (w 0x15ac3a1870b0792 0x1c9c51c8a430e4e 0x15d625088f8809b 0xc0c0a4886508f9) (w 0x8ac23e4865860e 0x404063809d13be 0xab423e493d81fe 0x8a4115811b13e7))) (q (q (w 0x27c04e815d0eaa 0x28e637c8735127a 0x140a239c4730e15 0x93c13383fd0d0a) (w 0xab4569811b0262 0x219437c822b08fa 0x18b40a1806900ce 0x27ce15989f294df)) (q (w 0x28e40338a6f0676 0x94076801f10ca 0x1b7c05a812f0b72 0x219631685eb0c1a) (w 0x19c51cc9f30685 0x2dc056824e94df 0xfec234850304ce 0x2b4c566805f10a6)))) (q (q (q (w 0x11f42c480c70606 0x8ac04b86990e86 0x19c03489f314de 0x2efa056c62d0df2) (w 0xc1c181847d0456 0x18b4056893d02a6 0x11f4063892a815b 0x93e51c808f0456)) (q (w 0x19c18388ed13bd 0x18b443280ad049e 0x5f40b9860d0bd6 0x1b7c0b5865102f2) (w 0x11cc3a140ad9486 0x1b2c1858ae90e96 0x11f411584d10676 0x19f44f9804d018e))) (q (q (w 0x54c01e8c58849f 0x19f44f9824f0222 0xfee3e2847c849f 0x11ce4f980c70296) (w 0xf404b87d108f9 0x27cc12784730222 0x5cc2f5862d0cfa 0x1b7c0b5865102fa)) (q (w 0x11f2127c0ad1486 0x27cc088803d13f6 0x51406383fa88e7 0x29a1fdc9f308e6) (w 0xfea239c1130eaa 0x5cc2f5862d16e2 0x290c36f816b02fa 0x2b6328824f015a))))))))) (q (q (q (q (q (q (q (q (w 0x2b430681790ca1 0x93e04c815c815b 0x1c9a1fdc08502d1 0xebc3bd40ad815a) (w 0x11f60728168875f 0x108405689010e15 0x132c2b245038ad2 0x140e28187268cfb)) (q (w 0x1fea3e2c4bf05bd 0xe4c4d947d188f6 0x21962b988f090a7 0x159246cc31b11b1) (w 0xf741b484cb0db2 0x1be43e38449089e 0x7143ca46d98e6a 0x24060428b4291db))) (q (q (w 0x16ba495c3c90e4d 0x135c1bc839f0036 0x24ac50b83bd09b2 0x87c056808507e2) (w 0x1bdc33c85690ae6 0x185c3bd43798e66 0x135c2628327071e 0x162c243439f877a)) (q (w 0xbbc30e43f18792 0xf361e683be8b5f 0x168230bc42911f9 0xa7413e46798752) (w 0x7fc10280a6853b 0x1cce47887fa8def 0x1b5a478c9890891 0x16362c687250b16)))) (q (q (q (w 0x24ae15c82b1137d 0xb6a49ec9e31399 0x364350498985fe 0x1a743af4a398bfa) (w 0x254c0bb86d68d3b 0x290e03981648ebf 0x1892537c51b1679 0x163436b86c11092)) (q (w 0x2ccc0c586d6953b 0x276422084c28317 0x77453f84cd0f3e 0x13dc274885b053e) (w 0x1e420eec5a10fe6 0x15cc0f1868b15f6 0x1a2c5a589cc9547 0x2a4c2b982851546))) (q (q (w 0x14ec38585430d7a 0x163453f84a5152e 0x13e454987090da6 0x1af44e587050dce) (w 0x2a8e0ee870b0a86 0x271c17f88750985 0x150c35e8aa303d6 0x29fa551c1dd0e16)) (q (w 0x1f1c455853713c6 0x133438286e70aae 0x29fc29183689157 0x158c4e484ff1422) (w 0x1b9c16b8a051156 0x148e26689cb0e0a 0x1af218cc1770631 0x77438585430a46))))) (q (q (q (q (w 0xbec45e8a7e8a47 0x150c35e85230ab2 0x2a8c26681dd0e16 0x29b20eecaa30966) (w 0x163410f88190b32 0xa1424685730da6 0x16843f9868b0942 0x77638481dd091a)) (q (w 0x2e4a291cbe30da5 0x5b4322459982ee 0x206631182b30c06 0x191431181730e21) (w 0x4c4416471b8e36 0x180c322816d0c46 0x1c6c178833f055a 0xbd440c416d82d6))) (q (q (w 0x19ac11583410686 0x5ac38d8c2902da 0x5f4322416d9316 0x5b60b685e10e22) (w 0x180e01c80ed0f5d 0x2940a180250225 0x274a0a1c033014e 0xf44242462384b6)) (q (w 0x1c6e1578bf087a3 0x1ebe17882f30cd5 0xaee29982bb0a75 0xc620e6c0270399) (w 0x1ebc19f4319843e 0x19123d7c3430456 0x20e240cc68d1712 0x1a3435386d5043e)))) (q (q (q (w 0x6641ed86449157 0x6445587af0e22 0x206444f88190d4e 0x1a3453586a7038a) (w 0x1ebe29f8b3c87b7 0x1c5a40cc0bf0495 0x26ec44e43db87b6 0x29b449e45e18bc2)) (q (w 0x2dca44ec1f70406 0x6642f0489f855a 0x84c4dd88388bc3 0x1a342f083411852) (w 0x6453586a70e2e 0x1a9c07083db113e 0x82c26f45e18d1a 0x29ac5b186a70bc2))) (q (q (w 0x1a9a105c3db050a 0xa145358b6309be 0x82c00c82f3113e 0x1a3435380e107b6) (w 0x644b386d48033 0x5b434683db050a 0xbec47085608033 0x82e4db853c81c3)) (q (w 0x235a1edc29310b1 0x110c27844df851e 0x6438c45e185b2 0xfa41f3824a8033) (w 0xcfc0eb8bf88d1b 0x15fc47e46a78682 0x227e453858c8e2f 0x22ae2248a910899)))))) (q (q (q (q (q (w 0x212246bcc110679 0x59a424c95102e2 0x269c29d48fd82ee 0x3cc07a85ba927b) (w 0x1b3414786b892a3 0x1a2407e83429317 0x10ac4b940fd854a 0x25ce28a804c8857)) (q (w 0x1ec24d3c4270905 0x15a4042820d0586 0x2ba40b242c3843e 0xb0e57482c29377) (w 0x1fa21aac3a506a9 0x2b446349d388aa 0x25761b4837112ba 0x132c37c873507ba))) (q (q (w 0x293a502c503023a 0x19f41b44a11884e 0x29ae2348b1c8cfb 0x1f041fb895d10c5) (w 0x11244f785030e6a 0x11a4227811d0ca2 0x1c2a281c77b0996 0xfbc3a1869906f2)) (q (w 0x158c18586df140a 0x113c328877b0a06 0x11a422489ef0b72 0xde44d181f086f3) (w 0xec08b437988d2 0x159418586de8a07 0x11a434c84b10586 0x1d0c38586cb015a)))) (q (q (q (w 0x2a221bcc3790ca2 0xdbc47845b98326 0x297c622897e8e6b 0x15a448b86bc91e3) (w 0x245e36484c50426 0x11a42b283790a86 0x1f0433e495d8672 0x297a33ec6c508d2)) (q (w 0x293c0b581790286 0xa843c685dd1412 0x4743da8339121e 0xff422686bd07a6) (w 0x11a42b983f709fe 0x25742b186c906c6 0xde42a184690cfa 0x2576258844e8cfb))) (q (q (w 0xd4053497f88d2 0x245c2ee83d31412 0xce435e83630ae6 0x25fc15087b5023a) (w 0x14b44bf813f0292 0xfde1fb855e8293 0x1af448bca4f0d91 0x243c3c6497f82fe)) (q (w 0xfdc19c897f0842 0x151c3d487b50542 0x11a43e0814909f2 0x67a3c6c3630d8a) (w 0x11a40a4878d07ee 0x5261bc85430cfa 0x132c1c981f10ef5 0x19f4187814906d2))))) (q (q (q (q (w 0x150c36284690f82 0x219435e414986f2 0xce40bf85730ff6 0x151c3d4811d0542) (w 0x45a1fbc3790a86 0x1e8c1f780b90166 0xd7402089b70572 0xce2020c4a506be)) (q (w 0x1a7c54b8421122e 0x10452f81770b32 0x150c362897d094a 0xb840a487c106be) (w 0x67c29685470f52 0x150c23483f70d7a 0x23c208bc2a106f2 0x56c0ab806d0326))) (q (q (w 0x23c2036c7770ade 0x15920adc7770ade 0x10fa08bc469022e 0x177423a8a09019e) (w 0x1ed401d86bd0ae6 0xa840bf806d023a 0x27ec35c406d86ba 0x11a44d1833900da)) (q (w 0x156427983790a86 0x141c132825f022e 0x1a7a036c14906be 0x56c35c80d707b6) (w 0x150c2b78569188a 0x297c3bb84f306f2 0x1fea036c33900da 0xad435c8333043e)))) (q (q (q (w 0x15cc2b4853b050a 0x12942a181790d92 0x140418f833914be 0x52403684691346) (w 0x10cc375415b86f2 0x1b4234835f02b6 0x56e1508149022e 0x2af4363873511ed)) (q (w 0xf240ad80410572 0x140418f83390d7a 0x268c36287c100da 0x150c36484690292) (w 0x56e57a806d86f2 0x23da132c35d1075 0x180c34f82650b96 0x4743da8145027e))) (q (q (w 0xce40bf852d0d8a 0x56c4ae85470f52 0x150c08b814908d2 0x19ec3bb413f86f2) (w 0x5dc2b985691176 0x1ea429686eb14be 0xd7c234854705c2 0xde42a181170292)) (q (w 0x11a42b1813f00da 0xe7a036c2a100da 0x1a9a08bc569010a 0x21ea09fc33f04a6) (w 0x52608881150712 0x251a0adc12902a5 0xde610f8573115e 0x82a04dc09b049d))))))) (q (q (q (q (q (q (w 0xac454985010996 0x93e2b487588417 0x293a1cfc2cd0acd 0x66405343f78842) (w 0x15661938166887f 0x20ca2ccc9731679 0x24f4255835f070e 0x1bd233dc2390486)) (q (w 0x19f6336805f0b12 0x19f42c68b011679 0x19f612081a91012 0x2462375c2d310d5) (w 0x16ec333805f03aa 0x114c22a866d1012 0xd3c1a885690f82 0x19f44b98bde83ab))) (q (q (w 0x9040d4824303aa 0x19f60c7848683ab 0x191a39aca690c8d 0x18223acc64f0b12) (w 0x1dde326872302f2 0x191a3c6cb2b0685 0x1d7e4a986050ebe 0x1e360b581750f1a)) (q (w 0x14da3d4cb8d1729 0x1ed658a83ef07e6 0x191432a86170c25 0x33c46981630be6) (w 0x2a6440d878d16ae 0x8e43da844d023a 0x3d43d482430482 0x185e13b81d501da)))) (q (q (q (w 0x113c43184b10abd 0x12fc229478d889a 0x2e542ad83ef05b6 0x1bca2adc78d14ea) (w 0x158a2abcb950aae 0xb4c2ab856512ca 0x185c167c55b059e 0x3b413b82410486)) (q (w 0x1832169c1d501ea 0x1322abc6110a7e 0x90c167455b8a2e 0x234c3d742cf8482) (w 0x1c4428b82cf0e56 0x90c5ab82d30e4e 0x75407a80ed04ee 0x9dc16784ac85a7))) (q (q (w 0xb4c0ea80f501da 0x75440387fa83ab 0x156c59e41d585a6 0xb4e1d283ae859f) (w 0xe96327821f0c79 0xebe4d989b701f1 0x156e2c688071679 0x2502068c0d10e49)) (q (w 0x1f7c0ea44138826 0x1d1c10f86e28c2f 0x1d9e3b387088f1b 0xebc1d384130a99) (w 0x3c001896d0a6e 0x75430b89931036 0x756121824104ee 0x1c9213bc0850c99))))) (q (q (q (q (w 0x2b021d3c42515d6 0x18921d7c81b0556 0x15043a044138642 0x248455b454d8d8e) (w 0x29344084617839e 0x74441689be8f53 0x1f7e2148a788f6b 0x3f634482f701f9)) (q (w 0x7600e83270d15 0x1c943a888110c8d 0x31b40ff83528d17 0x148421e86890686) (w 0x1c021a9caa5054a 0x10f600e87fb00be 0x10f438485890e01 0xc2411489a0887b))) (q (q (w 0x1c5898ab69013 0xa6c148833e9067 0x25640cb88d68523 0xe5a432c29b0606) (w 0xa6e56d82390536 0x2a941cbc1d50501 0x17842b2487b854a 0x22ee17088d08bc3)) (q (w 0xb6017802d1131 0x7e43da8b0d0fc5 0x96c0e882431142 0x6ac1a888ce8f6b) (w 0x168c3fb87e3834e 0xa0c3da89e491af 0x27fa3dac24304fa 0xcb2478c00518ee)))) (q (q (q (w 0x1c2436985a3043e 0x163400e87fb097a 0x90c13e8285087a 0x81c22384c2865b) (w 0x1c46787b505a2 0x744275825f092e 0x2c1c121828304fa 0x125c14181d1000e)) (q (w 0x90c13e84eb04be 0x13ac09a81a489d7 0xd4414187b511e2 0xcb6121832d119e) (w 0x13ae45088eb0fc5 0x199a467c9390e19 0x23c4275813511e2 0x1c245a386d289d7))) (q (q (w 0xa1421e858d003a 0x13ac4aa801d0ff6 0x12cc2f044eb85c2 0x6dc15484bd0a16) (w 0x15da2f0c5a30486 0x29fa15fc2bf097a 0x178415f829f160e 0x168c46b895501da)) (q (w 0x90c19684eb1246 0x26dc28142bf887a 0x15cc61e432d8556 0x13ae0dd8a4a897b) (w 0xde2281c19d014d 0x13fc57e4577810a 0xe5c13d45e186be 0xd7c1ee8a0c872f)))))) (q (q (q (q (q (w 0x15cc2b48a2c922f 0xda44d98886927b 0x71c15483969283 0xffe1ff8118928f) (w 0xda441d80371429 0x20ee014890f07ba 0x216246bc92311ad 0x22e454e4923884e)) (q (w 0x87419849538ae6 0x15cc3fd85690b9e 0x173e0cf805c843b 0x256611582b30675) (w 0x13a24aec301133d 0x6644ac44e989ee 0x15e6002857892b3 0x18723f7c56b0fdd))) (q (q (w 0xc8c2ce49658b16 0xf462c483d08647 0x17822cecae912dd 0x161402545e186ce) (w 0xc76002831c8b0b 0x275a2d7c58b0b5d 0xc6c3c8496f82ee 0x5ee0bd824e8637)) (q (w 0x245a127c0fd06a5 0xd34489435386ce 0x1e461a68ab486cf 0x832489c3931269) (w 0xc940b14917864e 0xfd61af83f4926b 0x50a4b9c58d0095 0x14744ba41438326)))) (q (q (q (w 0xc662c5831892eb 0x1022c5c1ff1139 0x6fc10540418372 0x14ae2c1852a8417) (w 0x11ea44dc5831135 0xd5c1964325864a 0x11ee40385da865b 0x1e522edc35b0bc1)) (q (w 0x14842c245e18a1e 0x9961b082648b0b 0xfd22c1c5830ed9 0xd5c02043f586b6) (w 0x1db614f87bc8083 0x6a196c0ed0659 0x10dc58b401b864e 0xacc1568006864f))) (q (q (w 0x1ef604287fa8f2b 0x20a244ecb870e1d 0x110c276497d838a 0x25fe17b82d910da) (w 0x2c324cfc92316b1 0x3324d0c2ff05f6 0x213431c40cd827a 0x27ec0ca86a6827b)) (q (w 0x35e3fa80d6909b 0x9ea4ebc0cf0ab1 0xc144ab49e593d2 0x193431b85e092af) (w 0x27a632286530c9e 0x24fa502c0cf02d1 0xe5a49fc2f70fb2 0xcdc10782490386))))) (q (q (q (q (w 0xc2419e87fb0426 0x6ec2b680d7054a 0x16243954a0d836a 0x28365068a158afa) (w 0x6dc06b82a50c2d 0x10f4575871c8c2f 0x66439a4a2d8b12 0x16242b6816b145a)) (q (w 0x185c4194735880e 0x3f41a1894f066e 0xa942908a310e6a 0x1cd65068a1501ae) (w 0x28c462184e304f5 0x20ce06b82a50a42 0x1db2506c5890e45 0x185c4194a15836e))) (q (q (w 0x28b61a1894f929e 0x66a39ac7351419 0xa6c5984a0d811a 0x178c54688090456) (w 0x35c1528a0d11a6 0x73c5204a0d8b12 0x1c4454680f10f46 0x35c152839711a6)) (q (w 0x191a3d1c589141a 0x5ac2c486c10b3a 0x1cd609c87350f46 0xd0c44f894f0e55) (w 0x35c152873501fa 0x19522bec57d0b12 0x21434747358ec2 0x28b23b0c647087a)))) (q (q (q (w 0x19523d1c0d7054a 0x16243b0494f810a 0x1ef4327457d8afa 0x31d23b0c56d087a) (w 0x12bc49d46798cf2 0x168459283870cf2 0xa942908a31156e 0x1674327467981ae)) (q (w 0x15f4364876102d6 0x20de41b87fa941b 0x28341cb8a8d0386 0x15b406b82a50ec2) (w 0x15b441b47618afa 0x1d863b088d2906f 0x193a506c56d041d 0x70c3fd8a0d010a))) (q (q (w 0x84c3d187b90522 0x1d8407e8343113e 0xa9421e81390afa 0x234a09cc56d01ae) (w 0xa9407e889f0f46 0x1d441b40fd81ae 0xc2c2f18647067a 0x162446986250d0a)) (q (w 0x4e406b82a5087a 0x20dc19e457d8386 0x17a446980750616 0x15f431581970c9e) (w 0xa9421e81c301fa 0x29b207ec13901ae 0x202455b833d0fb6 0xa940dd81b50612)))))))) (q (q (q (q (q (q (q (w 0x19e22bec0d710f6 0x13dc2d08217020a 0xa941408ab71066 0x35c43d857d0f46) (w 0x1894527862a820b 0x41449988650842 0x5ac09c82a5087a 0x21ec469857d0f46)) (q (w 0x23fa07ec0d701fa 0x72c39d413980ee 0x185c3b682488afb 0xcde06b82a5066e) (w 0x1c8c19c8ae90b31 0x41402f8c190d82 0x2a3456d80fd04c2 0xcdc082c0d7054a))) (q (q (w 0x80c37988d484c3 0x2fe4419899d0b46 0xe5c17b81cf0536 0x1484518810504c2) (w 0x1e5a082c0d7054a 0x107c36087110a36 0x9f425d8a0e839f 0x19b4122805b0dd2)) (q (w 0x4140db81c71116 0x73a02dc0d7054a 0x21c13c867b1562 0xa94541805b123e) (w 0x1c8c395872501ae 0x3f408284ad00be 0x5ac127817480b7 0x286432380ed1252)))) (q (q (q (w 0x16c5528281019e 0x1bb406b82a5087a 0x41407e84ad00be 0x21e02f84ac80b7) (w 0x73e39585410d81 0x26544d987fd1475 0x2aa41cc88e313ca 0x1d4452884a10a6a)) (q (w 0xa942908a31095a 0x3c08280fd01ae 0x178c03a872500b6 0x29043d54261887a) (w 0x25140db8167019e 0x98408280d7054a 0x1d457488ff0e22 0x178c36087230c8e))) (q (q (w 0x3f4043843d0e4a 0x29343454075820a 0x41407e84ad00be 0xa9403a83970386) (w 0x252c4ff407581ae 0x17c0db86471116 0x3f421e84ad1026 0xe5c02d8003020a)) (q (w 0x191a043c0d7054a 0x93c06781970826 0x1b0406b82a50502 0x6d462d840484c3) (w 0x98440988f3036e 0x1d404384ad00be 0xc08280fd01ae 0xc479407580b6))))) (q (q (q (q (w 0x5d421b8710810f 0x178c391807711fe 0x12b4405805f0e4a 0x21c12782911066) (w 0x5ac344834303fe 0x35c152843d00ea 0x16e02d810501fa 0x6c202fc9b50d81)) (q (w 0x181203ac0f501e6 0x55a043cc391146 0x10b452740d78626 0x3f640e85e681e7) (w 0x4161f5824709e1 0x1b4a127c7871169 0x35449a42619232 0xa4606a892884f3))) (q (q (w 0x194a14dc21b0dc1 0x262c34f413d827a 0x1b8453085fc854b 0x1c92189c6d70db6) (w 0xf1c329433792ce 0x201c02d8756878f 0x1a7c28e86c687d7 0x2e0410388a8880b)) (q (w 0x10f6075846a8827 0x2dea235c76510a9 0x12b631e8807027a 0x191a2ccc2910c09) (w 0x233c30045a396a2 0x87c25645e78e12 0x185e1e483be895b 0x19e632780850e11)))) (q (q (q (w 0x1b3a060c0eb0181 0xbbe3ff861b05de 0x130233dc4fd1535 0x2322260c133048e) (w 0x29142294689898a 0x27ec1e246f3889e 0x1abc072864c8e23 0x103c06c8a5e8ea3)) (q (w 0xad41884761936e 0x1aca3b6c25b063e 0xc7a3d1c69f0a86 0x1eae0df81b9037a) (w 0x10843d5856f0ec1 0x11943a947618df2 0x1d843fec3630726 0x1cf23b0c4070e96))) (q (q (w 0x1b623b0c76106de 0x26cc219848d0726 0xf2433e46d98df2 0x1ff44db833914be) (w 0x1d84359805b0dbe 0x1be436c88f70e86 0x10843d5874b0ad2 0x7e403683108cfb)) (q (w 0x1dec2b2886100b2 0xe4c26584651166 0x17c52746d98e96 0x16c36c89b70842) (w 0x1eac33e85430d76 0x19f42a183390d92 0x225c1b786c680bf 0x2a1c03646d98ade)))))) (q (q (q (q (q (w 0x26ca036c74b08d2 0x1643a9877b0996 0xe64224844f07e6 0x15944c6877a8ec3) (w 0x1b623fec3930996 0x26dc47b8a5f01b2 0x1aec21087ab1366 0x19f42a1805f0f46)) (q (w 0x11943b087fc80bf 0x1b6402f83388db3 0x150c35d87ab0e96 0x1ff202fc58f0cfa) (w 0x1dec23288b300b2 0x1661c9874b0996 0x19f635d85430df1 0xce42c788e7098d))) (q (q (w 0x14cc16384a1098a 0x1d2c280805f1266 0x13343b685368db3 0xda427c84ff0bb6) (w 0x16402f87ab0e96 0x23da29bc06d0cfa 0xe3c22084171286 0x17c3cf89d90ef6)) (q (w 0xa822edc74b099a 0x81441d847b043a 0x6c417081ff0612 0x1e4422083e90aca) (w 0x1e8c0e289430032 0x1dec1c783990492 0x131c036867d0f56 0x13342c783350672)))) (q (q (q (w 0x15cc3a5831f0ff6 0x297c3f482a083ff 0x19f45208b4f040b 0x7b60f6858f098e) (w 0x1c403b80a11411 0x11540f688f70e3a 0x2fe40fc81fb0aca 0x1fec2ed852f03fe)) (q (w 0xc7c2c784cd0792 0xdfc1c584a5066a 0x15cc19c8537070a 0x16402f87ab0e96) (w 0x1f7a0f6c4c70db2 0x24b435c41fb8ade 0x201430e41ff8c36 0x7fa10ec0ad0dbe))) (q (q (w 0x1b42b4821d0a86 0x8120ffc33908aa 0x131c02f81ff1382 0x163c19c845503da) (w 0x7e42b285730ff6 0x1d2c36c831f099a 0x1b40ff88aa83f3 0x15cc3fd858f098e)) (q (w 0xd7c1ba800507de 0x1b6418f84cd09f2 0x1eac33e80590e96 0x297c0fd8338840b) (w 0x17c47b82051382 0x8161b587a303da 0x6c41f4885d0835 0x17c2b7820506e2))))) (q (q (q (q (w 0x1eac33e805909f2 0x13340fc877b0732 0xc7c3a587fb038a 0xcd43d185730db2) (w 0xc2407782ba840b 0x11041f485650362 0xce210ec41d082e 0x23dc2c7838f1286)) (q (w 0x17c19a8205043a 0xe640f684c70cfa 0xc7c26681f90ef6 0x7e6142874b0db2) (w 0x81635c85430dbd 0x15a40ff8b4b0ac9 0x1fec102874b0ae6 0x131c2b981f900b6))) (q (q (w 0x1b6418f84cd0b1e 0x17c29d82850e96 0x17043fd41f983da 0x1bea0ffc3390ae6) (w 0x87603680ad0a86 0x87414281ff098d 0x7e415c82b5040a 0x17e02f81ed0a76)) (q (w 0x102a0f6c9630d6d 0x620fcc56f05ca 0x29720ffc23300b6 0xc42102c7c70922) (w 0x2b043ec8a31056e 0x1f1c10281bf037a 0x13dc10b852108d2 0x6dc2558622840b)))) (q (q (q (w 0x8ce2448882843b 0x2c32102c20500bd 0x92627487a504a6 0x18a215dc56f1261) (w 0x1cec36d8723125a 0x77442d84890576 0x7fc3f88b75053e 0x168445e84a11682)) (q (w 0xd8402f84f70fe6 0x22342fb87008577 0x223c240431f8ad2 0x36430443358906) (w 0xc7c4a6840d0d5e 0x9241ec84410886 0x15bc0db871b138a 0x12bc42d40d980be))) (q (q (w 0x2e5406c87f10552 0x10ec219838703fe 0x115426682bb0842 0x8141b0805f09ee) (w 0x366234805f14da 0xad4124c4690621 0x1574163805f0fe2 0x7fc14289528577)) (q (w 0x1bdc0c543118866 0xcbc2fe418b82d6 0xc3c184818b0622 0x10ec1c183890576) (w 0xd8422a85730ad2 0x36414282e1040a 0x1b5c48c81dc8317 0x15a419784550dba))))))) (q (q (q (q (w 0x6142f142bb8ae6 0x1bdc0c386250dae 0xa1417082bb02d6 0xc3c3f9838b070a) (w 0x62c45e87f10612 0xd842ae82c709ee 0x36606c805f040a 0x2c940c2c3870b41)) (q (w 0x36602f820501b2 0x61e30885410bf5 0xe9c4ef83350da5 0x15a445c8481031e) (w 0xd7422a846f0852 0x306c5a081ff06be 0x129402f871309f6 0x3640e780d9030e))) (q (q (w 0x63e2b7849c8317 0x130a102c569049d 0x80c5fc81b10732 0x19c08c80a701da) (w 0x122437482050326 0xd841ab856f0932 0x11bc0e78c1b00b6 0x12841af835d08aa)) (q (w 0x1534252838b070e 0x2d040ff838505ca 0x1c4c02f84fb01b2 0x28cc3fd418b8316) (w 0x62c0f6856f0ae6 0x2d042a681ff05ca 0x62e06c805f0942 0x15bc24484990a99)))) (q (q (w 0x28e05186dc8327 0xb940ff84330e9d 0x263a102c05f06d6 0xd2c35e424f8732) (w 0xc3e47d89188577 0xc4622a86c90d72 0x15043a3830f0dc5 0x14ea187c4550622)) (q (w 0x7ec0ff418b8316 0x10ec2198187039e 0x62e06c82050316 0x73c02d80d9061d) (w 0x3640c581ed0576 0x1b8c3c6891a8317 0x3f7 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,14362787926),(13,1012658830855564870146263875615),(14,639039),(20,118761685377159),(21,968376736571383955),(22,1094484123408851079),(32,9187568535829147361433),(33,1049431081818857606),(34,1099011914909311159),(36,90067261218790183321042982),(37,1116993321895460961),(38,16241320050),(40,56825306493165181198278796),(44,133054665801851),(45,1581239),(46,12886179873),(47,136905439527035),(49,58337054090517623562469515),(54,133053390495867),(58,7932973750639742083210),(60,122406174417886809864421391),(63,950361788171845811),(67,85772107784223),(68,1026919683100868776),(69,7084207325725359611937),(77,66498631664601462463430801),(81,105559626489920),(85,16644874359),(86,16241279009),(94,133605830647955),(96,64987511238522682488291475),(98,64383048328715367900954771),(102,7822230223706865705106),(104,117657945636953),(105,7121285486749087408273),(107,5111711971772808855189187672096916),(108,1139547609754976379),(109,117570471175457090184601610),(112,1139540460647653546),(121,4464621025927220166681),(126,100065222778896),(130,1094498968694907027),(133,12885540897),(139,599200157652401694960777551903),(155,102265051635847),(156,4169428079254035619857),(158,1116998272918429726),(159,8412584595705744941216),(161,534852967607865303783185719431),(163,14362271856),(164,4624936620792319960538468557439124),(173,56826413324833400558870668),(177,279240771163602966),(178,279240771163602958),(179,279240771163570190),(180,279240221072211982),(182,14362001441),(186,10201727009),(189,4538191806897808728081),(192,105563586494497),(194,9335174031210549158072),(195,1135009370880303128),(197,9187473954738407932027),(198,869295894494912657),(199,553999935684001830),(200,7121235940555579719776),(201,9298181432527863742534),(207,139102315061402),(208,9297969755651815989363),(210,873790146729820294),(211,873792345753075846),(212,873796743799586950),(213,124804368777350),(214,14905419600110310195234),(215,873791246241448070),(216,873793445264703622),(217,873797843311214726),(224,107214464712872),(228,12215189671),(229,3800421136337515962385),(230,12215181455),(231,138550948356192),(233,105559962165281),(234,1121499123834839191),(238,9335174016364390080590),(242,117659959230487),(243,8412584596254762442891),(246,1135009372893569078),(248,102266125508746),(252,9297996750306176327762),(253,76169410743945626542006301),(254,9150548929847785488473),(255,14362820694),(256,515044717463179285298995609736),(260,1121530463943147702),(261,76473745614115781385560217),(267,16376553667),(269,136347495440417),(270,136902620979381),(272,34155954712645874974072846),(275,105562780344367),(278,105565532856492),(281,8597205120342162858031),(282,136355885326525),(292,76472712416300919709663404),(293,1089971177462849682),(294,810742502202245148),(295,133605092466827),(300,139102986346675),(304,7084058684394849173536),(305,3164432270631731106439547773976638),(306,118210990121095),(310,70376462540859),(311,391843957598208031),(315,56080395001871),(316,247715573772009497),(319,117660629655616),(324,648580474654162974),(328,2914833287466285522969),(333,136352327729185),(334,824258249557745814),(336,133053390217246),(337,7158178974346951868550),(338,9150449853955188408377),(349,138550948356174),(351,133603213631566),(353,304567404733485990960005644319),(355,139104060121269),(357,102814740168816),(359,1089941486755831870),(361,133054934393002),(370,1135009368933851207),(375,1135009371148263485),(390,9298023790046486437952),(393,1116998270905221176),(394,1117010367815032890),(395,68727396114491),(396,4169256924873861881881),(397,508942495175229478),(398,102816619348115),(400,265729972281516054),(401,463901001410535466),(402,2914833287466285522966),(403,1121529912307687559),(406,616563055863014316976903454855),(408,4722659249833994739744),(411,432381302113951776),(412,133053390217312),(420,23757471843),(422,14497276099),(425,1139528917520498842),(426,7564079388915934544008),(434,1135009368933523471),(435,118761685926088),(438,4353868498393367126038),(441,15637995654),(444,3793251339715486174726322009661454),(445,133605092892873),(446,914274159763382286),(456,181424519471114),(458,8966144558747664728211),(459,1121499123901980838),(463,76473561164703736450670763),(464,16644980855),(466,105556404985886),(467,1179729),(468,76473745663674070997852354),(469,1135019269840666778),(471,136904567341239),(474,66800826302568819349110920),(475,105557411618831),(476,1135024762096869462),(477,43985767317574),(478,43985767317518),(479,43985767284750),(480,43435675926542),(482,10470162465),(483,9150269643440580198430),(486,508950193299922958),(487,76472970648196653763477643),(488,508960090381090833),(490,1712272),(491,1089983823323029677),(493,36574359997414816983998489),(501,63),(503,1089988771796639890),(504,4169401058206027358240),(506,14832820437),(507,977343248056573984),(509,2914864812663609966614),(511,3732409073848838952774638649884808),(514,102266796171322),(517,531473140380483654),(518,531473140380483606),(519,531473140380385302),(520,531472590289027094),(521,1139547611231649965),(522,968384983914987671),(529,139104932790485),(530,9664471121),(533,4464643538427195088921),(540,139104597057709),(542,64986551913254707258335368),(543,62871263855890825760309384),(552,1139547057717338269),(555,102262836715632),(556,123314123386407213708361757),(557,122408351372412926619615298),(558,74960116007446329566691358),(560,4464634545523806445655),(561,1026942224498704541),(565,4624921765511848427887129443590280),(566,70427898814747242860322966),(568,74958123619489625705545745),(569,310374242490502703344517289643383903584392),(570,3578947591070816616470),(571,3800421135787424604191),(572,3210012709596625575950),(574,3210012722241009303566),(576,576514084792107088),(577,576514084792107040),(578,576514084792041504),(579,576514084523606048),(581,544999333096251417),(582,1982691),(583,7084369427269700411424),(585,16711983320),(591,7342335622723857211439),(595,16644907208),(596,16644907176),(597,15638003880),(598,614076294640013903875803447326),(606,37177679042428883817455641),(608,134156727574675),(612,307042076661049923723839471650),(616,7121285482350571135129),(617,837768498281513018),(623,4464404833902378016800),(625,1026919682631073959),(628,1139547611231699154),(629,9335142475223409205418),(631,869293696008462448),(634,76171477310752275358351477),(636,76473745632148872733720770),(641,515041091276016255618669183112),(642,1135043461982863540),(643,1117027414004367540),(644,1135041812513849524),(645,9298276039463032750258),(657,1116998272918601785),(658,544999334170386520),(659,136353804058713),(661,4464643552723128221752),(662,1139514620849135674),(664,98967590600734),(674,1801508028924444730),(678,138550948356198),(682,968375087236694151),(683,1135040157205880856),(684,211686776753012750),(685,12885901430),(696,4538408002222931247184),(698,8596646656944328073263),(699,3793251339715486237786613404139551),(700,14429905043),(701,68727597850686),(702,4132462529664287891473),(704,139104462938299),(705,549505682576826430),(706,100614307520609),(707,4464621008333423632416),(709,76473745411448850015985837),(710,1572993),(712,100616656593031),(713,14315123789751604543522),(714,14942159955973048975366),(715,15089733908562725388294),(716,45942723276032671159156767),(717,1783493630414962746),(718,265729972281516046),(719,11031603344631304355874),(721,6442835983),(722,80273610948638),(723,9150688575523980214422),(724,3285347),(725,846779546430816403),(726,80273610948710),(727,4612194960922563051549),(728,60453412252694212653424774),(731,106115557187614),(732,65289410557456870878118033),(733,80273610948720),(737,702641815480746012),(738,1116972981198831736),(739,9297992214818832474160),(740,9334921798841869369497),(741,391843406298734618),(742,120960708993171),(743,1139526167331815457),(745,508960089509019662),(746,1121522214183026840),(750,3579024168757156331537),(752,544997684231585830),(754,477899263172476094639711199263),(755,9150269650588613861408),(760,1134992873239355453),(762,116561924391024),(763,7453178230496528367648),(767,563017031550246974),(769,6752269527285920596103),(778,4464621029226963279897),(779,508960089508986894),(783,391843406298734606),(785,136904768463029),(794,14161469587),(795,5839052830),(811,563003285641371677),(813,819735405792378934),(815,837749804301860922),(816,864771402066083904),(817,4612122903329330561049),(819,80273610948686),(820,133603750527158),(821,963869287847886934),(822,80273610948704),(823,563016481593065532),(825,118211594018951),(827,450646747516006546280764792857),(828,7516577807),(829,1139544311152943261),(831,1135006073687965820),(833,1139516821147631786),(834,1139516820946133137),(836,8744265651027836411951),(837,648571126053912590),(838,968389930576674995),(840,76471679376098848704438396),(841,133603213631627),(842,1116994970424639603),(843,12214730815),(845,534854175943384603354314457224),(846,1116998272919207993),(851,8412584595705812050080),(863,1135024762164027481),(885,107214934532267),(887,576527830633398327),(889,1089988771125084306),(904,869294244153655329),(907,563003285641101341),(909,1121529913448865973),(910,463918595744325646),(921,355818457570467866),(922,1134986279256711183),(932,136355683680375),(933,138554706968699),(935,133605160050886),(936,100062403944471),(937,1089992070465749194),(938,1026942225639678146),(939,1491007),(940,1056798),(941,4353895526037841174575),(942,136347026006112),(943,12886147105),(945,1117012018828288152),(946,8412692696941886718105),(947,105558351159343),(948,292751570045681678),(949,79171347423262),(951,16643973198),(952,1026940026280878283),(953,864776897878794299),(954,38690090871222505516490808),(955,10201382945),(956,9150404786069051277374),(957,133056746307754),(958,8412683683694915035271),(959,14362288247),(960,16644751479),(961,136353804632183),(962,16644489335),(963,12886081569),(964,1094492917018550406),(965,8965991420966902775942),(966,1135012667535532079),(967,1139516820207960209),(968,128107601912018),(969,118211527385238),(970,8412584594056007590023),(971,68727396507707),(972,2287643980713756401678),(973,4169401060405050613791),(974,1139547061408456877),(975,139104596893867),(976,8929093430319905046642),(977,1089973376619864118),(978,1139547611231568050),(979,9335169527061367193780),(980,648544737774845983),(981,133056276414587),(982,4722803382616336891921),(983,576529479699947582),(984,4722659249834732945440),(985,851266649557827614),(986,1094477526070411414),(987,1134987379708313724),(988,76169447916704787734986908),(989,1139531664957218976),(990,43434870300687),(991,13087752348),(992,1802435),(993,16980418780),(994,111612981035162),(995,1139536064882999490),(996,1117010367546597430),(997,1121530462063755417),(998,9187573042176412975271),(999,8006855301971831169081),(1000,355818457570467862),(1001,7121280982050149761170),(1002,12214788174),(1003,136905573990600),(1004,16980418748),(1005,130304007536784),(1006,136347428249630),(1008,138546720432240),(1009,73449143448125039587704966),(1010,16309330098),(1011,1139516821147631770),(1012,4169401060405050335257),(1013,7932924192900087103622),(1014,14430003350),(1015,136352394829920),(1016,76473745663674068514472104),(1017,1139547611231748312),(1018,2031745),(1019,103366643605651),(1020,102265051004955),(1021,507950),(1024,247715023881977881),(1025,12214788208),(1027,1572927),(1030,7563885732483294199948),(1031,544997684567400496),(1032,216198623187427342),(1033,11275657350),(1034,16242098295),(1035,102265051201563),(1036,1089987120515678387),(1037,16711983288),(1039,9298028294199628144764),(1040,74960522106096258035064984),(1041,517946946456313882),(1042,972895731307823254),(1043,54408192786748712834834463),(1044,4464503913093844484121),(1045,65289669010057027776749704),(1046,102816753819802),(1047,770149624295243790),(1048,74960522106096258303393944),(1050,8121147488),(1052,463901001410535438),(1054,9150269678078552408096),(1055,9335169510015715664027),(1056,864790096045736000),(1057,508960090112647185),(1058,102265051283483),(1059,139096073543773),(1060,4722659249284775665693),(1061,517946396499173414),(1062,8412584595705207955609),(1063,9335079437474352136386),(1064,118211057508499),(1065,9187505488733838860482),(1067,4353683833214512390169),(1068,4464643554371925901368),(1069,1139547611231699126),(1071,120960373448851),(1072,139104060407989),(1073,1103514963975757970),(1075,6510223390),(1076,4353679326865904680982),(1077,1597594),(1078,1139544860908855483),(1079,1135043453794582643),(1080,138555110088899),(1081,118761685704851),(1082,995407130697097386),(1083,133605092835482),(1084,118211594215559),(1086,7084297404314104045593),(1087,1116998273120706712),(1088,14094540954),(1090,14094393483),(1091,972895730502393991),(1092,12214788192),(1096,1121502421430042769),(1097,819734300173066256),(1098,100617260548230),(1100,1094477526070509718),(1101,544997684231667760),(1102,76166901820095325280665631),(1104,1094477526070542490),(1106,869297544030929050),(1107,106115221528736),(1108,1139547611231781084),(1110,7121240442505469853848),(1111,698092029250625550),(1112,133605160050838),(1113,16980222106),(1115,553978492321464352),(1116,4538335941879778246681),(1117,6973414248747798872089),(1118,136905573990569),(1119,118211594494102),(1120,819734300642762767),(1121,968389930844643440),(1122,8154384215269987958920),(1123,553960348433203222),(1124,4169450602749730758703),(1125,851278746333962378),(1126,106115422855322),(1128,4464548950739855573017),(1129,2064513),(1130,1139540462862344379),(1131,8965964399369407094918),(1132,549504033309073455),(1133,1022428728394137754),(1134,111063292403859),(1135,869298094524833945),(1136,134702725243050),(1137,133605428486346),(1138,3210012722241076453390),(1140,133605428011155),(1141,1094477526070411403),(1142,36574359983907315428810799),(1143,3210089279036695240729),(1144,133603213631635),(1146,14765670605),(1148,3837386685927263756335),(1149,9297996750306780127265),(1150,2398355969803246813198),(1152,355825057190502431),(1153,869297544769020057),(1154,4169428084752130891790),(1155,55616491349509745386070151),(1156,85769423691809),(1157,100059920646177),(1158,7986897008),(1159,118761685926023),(1160,1121530462130856089),(1161,1139534964297400475),(1162,109413756493959),(1163,216198623455862798),(1164,508960090381475872),(1166,516151),(1168,1139547611231297705),(1169,4464643554371925893176),(1170,1121524414884274344),(1171,9298262528113656627335),(1172,355810211233259542),(1173,9187505471138766872729),(1175,1121529913046130869),(1177,1139547609419415733),(1179,9298276039463033053394),(1180,4464621008332886638617),(1181,76473745663678469782438082),(1182,4538444013425616412704),(1183,9334921798841533825192),(1184,616563056268892237742038507655),(1187,1121499123834757255),(1188,869297544366366874),(1189,680086977596620831),(1190,4353895520541424107599),(1191,1134975281120272399),(1192,968374535333167216),(1194,1094477526137757831),(1195,1139544311153041589),(1196,869298093518168209),(1197,544988887132012576),(1198,139100771729565),(1199,70377133752379),(1200,1139513522210095258),(1202,508942496047685664),(1203,508942495779250208),(1204,70376932425775),(1205,133049564938337),(1206,134706416558269),(1207,292764214429425678),(1208,950324398467506246),(1209,1116998272986169441),(1210,463901001544753174),(1211,14764630091),(1212,698105774689484831),(1213,58337496888945382551404692),(1214,36573806464468972835561497),(1215,9335151513209727836338),(1216,106115422896285),(1217,950324398467506198),(1218,68915671629080378624761991),(1219,950324398400258070),(1220,1139513521673158810),(1224,4353895519991332724758),(1225,14765482123),(1226,133605092581515),(1227,111605799575566),(1228,1103448436743397464),(1229,2287607951916737413137),(1230,1139516821147566234),(1231,5030488227547505903712639239061530),(1232,1139535512979595432),(1233,139102986281117),(1234,1135043461982617789),(1235,4722911471757045719072),(1236,4464621029226963197977),(1237,1089975025887764626),(1238,8929066404872709161106),(1239,8929061901822569136274),(1240,9335119975917305544858),(1241,9187505488733838868674),(1243,9187505488733100589209),(1244,1121502421899804825),(1245,265729972281491470),(1246,810742502202212376),(1247,1026919682631098536),(1248,1121523865061171353),(1249,1139540462862344349),(1251,139102986395821),(1252,1139547609687875765),(1253,139103389196475),(1254,8929070911221921120426),(1255,76473598085222827482857652),(1256,65288746528717261354746001),(1257,8153969840669130481689),(1258,626472924439766858985140256938),(1259,680069384403935246),(1261,8412710711340798935190),(1262,102816485294234),(1264,7121262966551994310710),(1265,102816753819818),(1267,106115422830749),(1268,136353803452446),(1269,133605831155925),(1270,2914878323462559227926),(1271,14765605011),(1272,1094478076094881962),(1273,8929093428119875035250),(1274,869287647553724561),(1275,819708462119526429),(1276,869298094323531929),(1277,106115020071065),(1278,1094478076094660755),(1279,1094477526070378630),(1280,7121294492848293650486),(1281,73450582312183234219262006),(1282,680077630673993742),(1283,869296444452053046),(1285,698092029250625558),(1288,4464621025927757422624),(1289,1026940026146586778),(1290,139104932520117),(1291,360331405596942367),(1292,873796744135131270),(1293,8966135548799832473746),(1294,118211594076294),(1295,680079280008585230),(1296,133605831139506),(1297,133605831139509),(1298,8966135551548611543186),(1299,73147133372170714242826386),(1300,138554371711148),(1301,837753101829955608),(1303,837748699420827695),(1304,15369437304),(1306,128107534688406),(1307,968385533603700886),(1308,7084369463005371957271),(1310,124258572648602),(1311,138554371571901),(1312,128107534418070),(1313,2287607951916737445905),(1315,100062000963623),(1316,76473524235177996792119450),(1318,9664061455),(1319,508960090113040416),(1321,869298093786661009),(1322,4169256920475211390990),(1323,106114214731921),(1324,65289410570967669760229511),(1325,396364601467789343),(1326,134156727894231),(1329,864790096045735999),(1330,73146948904731627220058258),(1331,12214599743),(1333,139101778436253),(1334,1139547611231781052),(1335,576527829425643582),(1336,819711762869313590),(1337,435806883542358030672054009992),(1339,869297544769216672),(1341,4353868498392762753046),(1342,1089933785140813839),(1343,98967590600782),(1344,7969961829223346929810),(1346,120959836332171),(1347,14765236363),(1349,139100771664029),(1350,1139516821147680944),(1351,1139532212565377168),(1353,1139547610761617589),(1354,9335174003719671251113),(1355,1121523865061089449),(1356,120960373448861),(1359,138550948356126),(1360,8560117965864955469854),(1365,136353804386393),(1366,963853889651286094),(1369,6752183951195412414550),(1372,869298643206905886),(1373,1121502422503882782),(1377,309520677302424758491462221872),(1379,1121502422637977753),(1380,100062068351030),(1381,508963939007725616),(1383,100059182391311),(1386,4612194960923368480800),(1387,1134992876326101023),(1388,292760367212609550),(1391,9150404801458388541468),(1393,138546787311687),(1395,1135043453861634153),(1399,7121271967153038532638),(1400,1116991675178483832),(1404,819740354534367366),(1405,100060793004071),(1414,124806650757288),(1415,8412557571359201657000),(1418,1135041812513841332),(1419,133605160050823),(1420,123615100178952994481725446),(1422,120959836577949),(1423,7121253957703136583710),(1424,7121285486748013568030),(1426,1139547611231748280),(1427,1139544861982597307),(1428,8412557571358597644445),(1432,98967590600800),(1435,98967590600806),(1436,1139516820946329760),(1437,1116992771199459367),(1438,70376932425790),(1439,1094500068206264470),(1441,355825057190371342),(1446,1121529912375025817),(1449,355810761995763743),(1456,833228057832972320),(1457,14362787959),(1458,133605428256915),(1460,3800470679781707800623),(1463,1121529912039489715),(1464,106114483200145),(1466,1121529912375124149),(1467,136351925067834),(1468,3578961118364319481885),(1471,70376663965755),(1472,1139547611231649980),(1474,626472923923361617059356541097),(1475,3210089283435748392991),(1477,1121502422705283232),(1480,12214788183),(1481,4538191809097368862745),(1482,9187577548526832779416),(1483,6715051740377945391136),(1485,1117012018358452376),(1486,75263602025642968384438417),(1488,842259452384034912),(1489,15369650290),(1490,6715119293819445829646),(1491,7158165463545855164550),(1498,1116992773615968284),(1500,436884901741330463),(1501,846779545893945483),(1502,76472675437228434505547921),(1505,102814740168782),(1506,138550948356208),(1509,76472675473257231524511897),(1511,3800385093794521276447),(1512,74960115971425228323938335),(1513,1139544308938367149),(1514,62870046285209169762017416),(1516,55616823422429918951276689),(1518,1094478076094881946),(1525,139104060145821),(1526,98967590600816),(1530,864793391291850816),(1532,1026919682966642856),(1533,133053121749022),(1534,12214788211),(1535,6862891410292029530143),(1536,35666521691353802938302495),(1537,36574359938868021761269782),(1541,869298093987930257),(1543,138548935098401),(1544,12148154512),(1545,102258474082319),(1549,9297996781647895527547),(1550,79171347398689),(1556,869297544030847121),(1557,432393396674625562),(1561,83569393803297),(1564,85772108308513),(1566,26297051441430848226975769),(1570,9150422813660022513722),(1574,9298275989428407902297),(1577,1134992874514653262),(1581,1121502421430018193),(1582,869295894964707473),(1594,626472924476808980763803721880)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575691 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ac2108b750f71 0x1fec0fd89190902 0xf2402f85730ad2 0x118c2a08631178a) (w 0x11542a086fd0e72 0x36415d81cf0316 0x73c48c8bc483f7 0x5cc54f42058576)) (q (w 0x118c30d8205061f 0x73c0fd86bb0d8a 0x7ee0c580d908aa 0x81637e85410d75) (w 0x1b8c188c2b7030d 0xaec48c81890306 0x118c31881cf03f6 0x1ce41028bc508aa))) (q (q (w 0x2a7a0c1c0d90a82 0xc7e15b818702f2 0x73c18f88fb0dc5 0x73c2a08bc51232) (w 0xaec0c1818b08aa 0x1d3c0ff418381b2 0x1ae20c5c36b05ca 0xc460bf81790622)) (q (w 0x2a7c18889190d79 0x2f1422a81cf03f6 0x306a06cc0d90306 0x60e0df81b9037a) (w 0x11241ec81f903fd 0x10dc21080d90726 0x7e60c18205136e 0x8220c9c4a10325)))) (q (q (q (w 0x12f20fdc4fb125e 0x73c3fd8a9f02f2 0x7e415d81870ae6 0x8261e48bc483f3) (w 0xc462ec85410bdd 0x7e40ff885311c5 0x60c10280d900be 0x2d40d584f083f3)) (q (w 0xe6420d844d1432 0xc7e47183e7121e 0x33601d80cd0231 0xe3c1dd8209039d) (w 0xaac06642098576 0x7fa066c32d01da 0x8140fc831f05ca 0x824196c05f01b2))) (q (q (w 0x15bc4b884488413 0x7fc0e784290412 0x36410281f9063e 0x18c219ac18700be) (w 0xcd21a5c61b0a82 0x62e02f81f90316 0x11f219ac1b31835 0xdd62b98a9f06ca)) (q (w 0x336066837f83da 0xc7c0ff818306ba 0x27bc0c5820503f2 0x11241f1844f023a) (w 0x1fec02f80d90412 0xaac1bf438b8ae6 0x6d41c584ab0a76 0x15cc0fd87fb03e2))))) (q (q (q (q (w 0x8140fc831f03fe 0x824227811d0316 0x14e20f8c05f01b2 0x138419681f90326) (w 0x17c06c82090892 0x7b45b487fa8327 0x12240c9c1930556 0xc7c0ff857303e2)) (q (w 0x62c02f820503f2 0x7c62a682bb01b2 0xc7c0ff85730325 0xaec0c5820503f2) (w 0x17c06c84890a9a 0x14ec2ba81ec8327 0xc7c0ff82b90b22 0x17c06c820503f2))) (q (q (w 0xcb62a682bb0316 0x306c26780cd06d1 0x130c3fd81fb065a 0x60c2b981f10326) (w 0x8140fc831f03fe 0x113c08e89ef0316 0x364104844907c6 0x6c419a40cd80be)) (q (w 0x27bc10280cd035e 0xa02066c0d90412 0x5a40f680cf0556 0x1fec409836506ea) (w 0x7e418f81ff0ae6 0x4740c5805f040a 0x113c0668a9f0006 0x7b2066c20901b2)))) (q (q (q (w 0x1f341ba84e504f6 0x6d415c87fb117a 0x113c224811d019a 0x7e418f81ff0ae6) (w 0x82402f80d9040a 0x7944c140cd8316 0x216c25a856f0892 0x7fc4db84210552)) (q (w 0x22a426588bd1366 0x1f0c02f84f7042e 0x31d20c1c0cd01b2 0x26dc4d98183095e) (w 0x13dc10b87c3117a 0x17c06688a90996 0x61410e418381b2 0x60c3f8825b0c46))) (q (q (w 0x3342098b810f86 0x1d4202fc05f01b2 0x10342058a5b14e2 0x1c32066c40b0c6e) (w 0x135c1e48707101e 0x128c29540d98ad2 0x17cc14c86528307 0x62e4aa89fe830b)) (q (w 0x10842138b1703fd 0x7c602d88308327 0x44a0adc0c302b5 0x7020fcc11904ba) (w 0x13dc45e41c194ae 0x16c185883083f7 0x8260fd87f0840b 0x1a9a10bc0050f11)))))) (q (q (q (q (q (w 0x87616c82db047e 0x106a12dc2af14ed 0x1aa213dc3df0862 0x137442b42b99856) (w 0x201c2c6848b167a 0x1a7435086e10bfa 0xcd61f38672865b 0x2f721bac51b1299)) (q (w 0xbc44f8437f85e2 0x2244908a948717 0xf8e27b897f0716 0x256a021c1df0085) (w 0x24e430241df884e 0x226c0e9875c8817 0x86c2c6821f09b2 0x193c0bf87248437))) (q (q (w 0xbba10dc21b081b 0x243a177c2e105b6 0x8d416d4413926e 0xf9c2268a1b14ba) (w 0x10bc1ef8366882f 0x1154240435f86be 0x10844d9839311c6 0xf24378872d0ad6)) (q (w 0x1e14401851d0e0e 0x147c00c8519009a 0x1ddc48c442984d2 0x11bc12785ad01d6) (w 0x1e4422a835d0fe6 0x22c458b831f06ce 0x1e1440187070852 0x147c00c83e70de2)))) (q (q (q (w 0x1c8c28c804d04d2 0x643c2835f0a3a 0x146402682690a3e 0xc0c183801084d3) (w 0x1814414872886bf 0x247435943678d52 0xd0a214c80700b6 0xe242d841d983b2)) (q (w 0x1e8208ac111022a 0x30a44f9833f031a 0x5bc521418d8332 0xbd442682d482df) (w 0x1d0c110873c85ab 0x17ac02d86b30852 0x1a640c685eb00e6 0x10a43cc418d8ca2))) (q (q (w 0x1944306805b0d66 0x2e2c353418d831a 0x636056818c8443 0x1a640c68a7d0ca1) (w 0x1b42ce862c831b 0x21459e80ad0d96 0x10a4026896b0ca2 0x1c2c3938699031a)) (q (w 0x1c9c1e48116815b 0x1a6405686df043e 0x10a40268b3d0e16 0x114a026c0ad0b1a) (w 0x1d0a056c8af132e 0x1322026c651009a 0xaac13e41178746 0xe8e43b804c831b))))) (q (q (q (q (w 0x156a214c1871679 0x216c026442f8652 0x11f6619860488f7 0x10a6308857f0851) (w 0x209a245ca210099 0x158c24cc25f0456 0x11a418586850682 0x12641a0449d82d6)) (q (w 0x17cc24cc16b067e 0x12f6302847d0bfa 0xf7c1fe88e91501 0x26f462d89a50a0a) (w 0x16c25e83070606 0x11f42fe85f3093a 0x316c4de43df8c0a 0x126418382350606))) (q (q (w 0x11f42fe85f307be 0x8fc3e943df8c0a 0xf9c4ed84ed016e 0x183a24cc05b0c0e) (w 0x155c2fc84bd8dde 0x18442bf87570932 0x1266233805b0c0a 0x144c30887570bfd)) (q (w 0x12742ab805b0bf2 0x131e302847d0bfa 0x131c1f38a990851 0x17e430785130932) (w 0x17cc24e805b0eae 0x17f40b583df0c0a 0x17f40b58b8b08fa 0x209c1a043df88fa)))) (q (q (q (w 0xf7c418816b18b6 0x17f40b585f300b6 0x12f21efc60508fa 0xc0c0c389bd18b6) (w 0x17e41ef82f5060e 0x18442bf805b0eae 0x11f42fe85f3093a 0x181461c81750c0a)) (q (w 0x194c4ad864687bf 0x1ac42c486a88853 0x16c0f584ea88fb 0x7dc27b88208933) (w 0x127617b805b0f3e 0xcfc1a0858b1061 0x12f60dd82f700b6 0x23545c087db1041))) (q (q (w 0x131e0da82f700b6 0x1ca2264c99f0571 0x133e32985ed02fa 0x135e3ba826f0d51) (w 0x191c3b584270901 0x13cc26484cf09ae 0x1e0c3fa85610462 0x80c08e845505ae)) (q (w 0x1eec3538285056e 0xcfc1a0821d1852 0x6ec17b87d90032 0x592240c05b0932) (w 0x132400c44d79182 0x1e0c142848102d6 0x191a264c05b056e 0x8c449186a904de))))))) (q (q (q (q (q (q (w 0x64264811d0fce 0x16c15b8783050a 0x4744d382b884df 0x1e7c22a87f5114a) (w 0x6413784f310da 0xadc240816b00b6 0x17b4072899a84df 0xadc13786b50ca6)) (q (w 0x16c3ab87fb0032 0x9be240819902d6 0x16c15cc5cb09ad 0x191c3b584848993) (w 0x47422a87f50992 0x80c45288d514da 0x6641378a8d03ee 0x643ab848102d6))) (q (q (w 0x7de24c82f700b6 0x8a426381410335 0x127445284bd151a 0x10e2101c49903ee) (w 0x6d40dd82bd09ee 0x16c24c81f70406 0x216c25b83e2836b 0xbdc3ec805b14da)) (q (w 0x8ac54741f7836a 0x1a9c0da893f152a 0x1f640fb805b139a 0x2372101c50105ee) (w 0x7dc4e6824b0972 0xbdc1018b2700b6 0x9bc1298b9484df 0x2bc065426f8406)))) (q (q (q (w 0xabc13340af8806 0x24fc4568a948197 0x8840a080af0196 0x80c13782d905ae) (w 0x2be0da82f70fb2 0x13fc46a84b90ea5 0x7dc02d89cd10da 0x2be05789c905ee)) (q (w 0x1c8c2f181cb0e01 0x2382065c3a70d1e 0x21b446a89cf0966 0x25f4326414180b6) (w 0x72e2f986390ca6 0x20c416384b313c5 0x2bc17b805b067e 0x1c3433b860083ef))) (q (q (w 0x5ac0b342038d4a 0x1fec0e581e503ee 0x88602d8019015e 0x80a133ca4706cd) (w 0x1fec0e58221010a 0x72e02d8019015e 0x745338a4f0d2d 0x2bc555805b0396)) (q (w 0xa2200ec1f702d6 0x2be32786471542 0x291c2f180730d15 0x16c15c80ae80e7) (w 0x6417b833f02d6 0x76c08e805b0eae 0xbdc19f8199045e 0x6d400e85c9151a))))) (q (q (q (q (w 0x1fec526820c815f 0x2bc4ce81e30426 0x1724546833f0332 0xbdc0da801d0eae) (w 0x15f42f4401d80b6 0x6d638e8018815f 0x1e9a0e5c4f10099 0x162436041f789b6)) (q (w 0x162459842038d92 0x8a4115822197da 0xc8c391422f8b1a 0x1c8c2c4873a84df) (w 0x1bd42c486ec8513 0xaf6129833c8573 0x132163c2af0441 0xad416342d78f4a))) (q (q (w 0x76c11042c78b1a 0xb1c4d989330a76 0x234c24a84cd0996 0x7ac4ea43678572) (w 0xf8e21c84f700b6 0x1341f1884b0405 0xa14163843909ee 0xa240e288d3067a)) (q (w 0xf8e2c6805b08fa 0x2e12201c9131165 0x1232240c81b1366 0xd7426584031276) (w 0xb1c110881b0902 0x234c2c68309060a 0x1ea43ac42218572 0xd9c2b08501045e)))) (q (q (q (w 0x71411083e30426 0x163402d847d0512 0x2bc384422191a6 0x8a41d380cb0b12) (w 0x163402d82210032 0xcf4142884a815f 0x11f414481c5015e 0x88400e820300b6)) (q (w 0xc2421c84f7009a 0xa22057c8d30b1a 0x15ac42d8b250466 0x1634469805b08fa) (w 0x1d62057c0af058e 0x642b6856b1802 0x80c057804d046e 0x11f44698221003a))) (q (q (w 0xa240e2858d00b6 0x1fd42c6805b08fa 0x80e4d98932815f 0x2be2b680af0ff5) (w 0x2cf2110c1390e1d 0x85c026422f815e 0x8ce1148a4c842f 0x1f5211bc0af16fd)) (q (w 0x6dc255428980b6 0x1e1438d8b75070e 0x1dc07e42b980b6 0xae458f805b0512) (w 0x1de1198289010a 0x1464352808517f5 0x1de02d8077009a 0x3f632080850dcd)))))) (q (q (q (q (q (w 0x2a4c00e84cb0405 0x17fa101c2af037e 0x304c10186550a7e 0x3f402d8757046e) (w 0x2bc3d742338b46 0x80c02f89688513 0x8cc04282890e1e 0x1dc02d875701fa)) (q (w 0x1bba119c0af009a 0x2bec1384289815e 0x1c3430080d50526 0xabe02d87570c86) (w 0x17cc433842d0851 0x2b3c15780850ca6 0x5ac0cc85a300b6 0x1de526823300ee))) (q (q (w 0x132119c3e70099 0x8fc026423b8476 0xabe27d804c847f 0x13215cc4fd0099) (w 0x136c28342c789da 0xd9e26d8508860b 0x1321f1c78b0099 0x2bc19943e789ce)) (q (w 0x92e26d824a8667 0x120a201c0af090d 0x13dc0264429815e 0x11f605785288873) (w 0x1321f7c4db07dd 0x2bc26a43ed87da 0x121605784848907 0x132243c0af0aa5)))) (q (q (q (w 0x91c02642438486 0x916122804c848f 0x1362197c0af065d 0x2bc3d84495815e) (w 0x127626d88628933 0x132246c4db0919 0x226402644ab91d6 0xea61d4804c897b)) (q (w 0x1602263c4db0ea5 0x2bc13644c989b6 0x13564f5804c84db 0x13226bc8e90099) (w 0x288c02644d9944a 0x138626d89ae89bb 0x289a272ca490099 0x280c02644e789b6))) (q (q (w 0x13c626d896c89db 0x299227bc9fd0099 0x136c3ce44fb89b6 0x13fe285804c89fb) (w 0x132282cb170099 0x2554026450794ba 0x13d626d84f48a13 0x132022c0450099)) (q (w 0x21c4026450b94da 0x148626d89268a3b 0x132294c9950099 0xdec026452b9276) (w 0x14be59f804c86f7 0x257a29bc4db0ef5 0x2d940264539815e 0x1176057845c8aa7))))) (q (q (q (q (w 0x20f2238c0af08e1 0x2bc198455b815e 0x15a626d89cc8663 0xe822b5c4db1029) (w 0x136c2d343a189b6 0x15d626d874a8adb 0xce2131c0af04c5 0x27fc026433989b6)) (q (w 0x12e057804a8afb 0xa822bfc0af0bed 0xe5402642a189b6 0xf5e26d83d6872b) (w 0x1d2205ec0bd0099 0x2bc3d6458189b6 0x162e471804c8b13 0x26aa2c6cbd30099))) (q (q (w 0x19a4026458f89b6 0x16865b7804c8b3b 0x1322d3c9210099 0x13a402645b19142) (w 0x17065ba804c89d3 0x21222e4c4db1629 0x2bc53745d9815e 0x178e38d804c8bb7)) (q (w 0x269a020c4db0081 0x2bc16745eb815e 0xafc02642cf89b6 0x17b63f1804c857f) (w 0x1322fbc7b50099 0x136c16945ff91ae 0x183626d89ac85a7 0x155a193c3270099)))) (q (q (q (w 0x23c4026455789b6 0x188e3f2804c8c3b 0x13aa016c02d0099 0x136c37944eb89b6) (w 0x16626d80588c53 0x132104c2090099 0x255c026431f863e 0x194633d804c8c5b)) (q (w 0x1e8a10ec21d0099 0x2bc3bc466989b6 0x7ee0fd804c815f 0x132036c4db00d9) (w 0x93c02641938326 0x416082804c849f 0x132260c4c10099 0x136c3d5418b8316))) (q (q (w 0xdfe1bf804c8ce7 0x1321c5c38b0099 0x22c402646778d26 0x9ee13d804c8cf7) (w 0x13233ec4db1031 0x105c02644138826 0xcd619a804c882f 0x1320a0c4db0281)) (q (w 0x136c03b404d969a 0x136e3b986c880ef 0x1caa345c515045d 0x13cc243468f989a) (w 0x12161e18484890f 0x10a2279c581045d 0x293c352469388aa 0x1a6621084288d2f)))))))) (q (q (q (q (q (q (q (w 0x1ace35484210d25 0x2e6a365c4290d51 0x1a5c35846d986ba 0x18644fb86978842) (w 0xe4c23284c68dbf 0x1b7c35444c786c6 0x5e43b285f88dbf 0x1ac40598a4f07de)) (q (w 0x1a9431c83f302ae 0x22cc0cf830108d2 0x1b429f81310d6e 0x1b7c21086a30d5a) (w 0x1a6435440b38d52 0x1a8415b833e87e7 0x1a660bc817f0bf2 0x28044f0803d087d))) (q (q (w 0x1a842eb81510606 0x5fc0be86990bf2 0x1aa436f86b302f2 0x1ab435187550c72) (w 0x2ce059875709e6 0x18620a8cb71140d 0x5cc354443f88d2 0x10fe21f84f38c72)) (q (w 0xc2c19f89a3140d 0x10fc0b5890b0d42 0x13ce2798618887f 0x5e4354443f887e) (w 0x10fc34cc5f90c72 0x18e40be86a8887f 0x27ec4f046b38bae 0x1b7e279890b0d42)))) (q (q (q (w 0x2784374c90b0d41 0x1b7c05246ef818e 0xcec37446df82d6 0x52e279816b0296) (w 0x5ac48583430d41 0xc0c4f040998132 0x1d5404d86e90de3 0x5ac35186ad0236)) (q (w 0x26404e86ef09e6 0x266279816b0dbe 0x1a8419d8a571401 0x13cc04c80951216) (w 0x1bc4028409582d6 0x146279816b014e 0x23c19d8a5706bd 0x2d448586a100a2))) (q (q (w 0x25427986ad0cb6 0x2640b58111004a 0x55405983a280a3 0x18402b805501f6) (w 0x44401280510016 0x264279816b0236 0x5ac0a580a680a3 0x13ca02ac051012a)) (q (w 0x54402880550dde 0x146279890b0d42 0xf42798a010dd1 0x118c279405580a2) (w 0x1a8c028803f0d5a 0x4344f0833a811f 0x256279816b018e 0x19c04b8a070675))))) (q (q (q (q (w 0x1a8404a808f02ba 0x5ac02880551216 0x14634c86b309e6 0x87202ac3931639) (w 0x8ba047c19705ea 0x187c00c409580be 0x3c04586ec812f 0x4c23540998012)) (q (w 0xab4159800c8137 0x19b40b985c2814f 0x19b40be80148167 0x436077866c802b) (w 0xcfc0eb825d0019 0x11a4043414b8682 0x87661c864682a3 0x1a420a8c15108d2))) (q (q (w 0xce4117425d8a8e 0x16c21f851902e6 0x8ba1afc16b04ba 0x186c235c5430a32) (w 0x97402d843f06be 0xa84117435f82d6 0x146448e825d06be 0x5ac02e805b087e)) (q (w 0x1a4a12ec3c502a2 0x2dc297443f80a2 0x2f626c848b017a 0x26cc28288850cb5) (w 0x91c11986a31102 0x136635680bd0916 0x4d427683f30a09 0x115435680bd00a2)))) (q (q (q (w 0x1414210843e87e7 0x14a420b443f8d52 0x91c26c843f0cb6 0xfcc35680bd0916) (w 0x1a945cb86a887e7 0x4d427685050842 0x14405e83f3089a 0x1a021f9c2330d5a)) (q (w 0x14406786a51252 0x2b3c5a144178c72 0x107c1b586a50d02 0x162c1c78639082e) (w 0x14436544178466 0x105e20b84550842 0x1a7c31c83210c31 0x2d432d8885049e))) (q (q (w 0x19ec06784bb0746 0x8cc1f984170a0a 0x185c35443f380a2 0x1ac4340836f010a) (w 0xfcc00c86af0d4a 0x1aa40288696882f 0x95c058824a887f 0x44212bc2d902ae)) (q (w 0x2ab438040398072 0x16c48e86ac8223 0x6fc0dc8a6289b3 0x13ce11784ed837a) (w 0x2cdc38e80850c95 0x1c1433587fb0792 0x125c24881a10a0e 0x13b40de81bf0372)))))) (q (q (q (q (q (w 0x189a2e1c7310e42 0x1f64170852d16f2 0x6f40df81b91082 0xc8a296c72109da) (w 0x87c296462783c6 0x6e442082c10ff6 0x1cc427681bd037e 0x253459b452d8b86)) (q (w 0x19ac0fe83d90e0a 0x17c33985071746 0x6e424b84910a5a 0x14b62b781bd037e) (w 0x1fc5d144f389e6 0x1f0a03fc1bf0c46 0x6f40df87d90492 0x124c21b85d48493))) (q (q (w 0x10dc33186068927 0x1fc05587d7075e 0x1b14390849706c2 0x87c27982490cfe) (w 0x6e442084ed0ff6 0x2ae39881bd037e 0x2ac28685c71461 0x1cc427687fb043e)) (q (w 0x2104124867f05ce 0x1b140de81bf0372 0x141c38a40ab89e6 0x11428a872c8493) (w 0x11605584970922 0x144c38a84930e6d 0x8bc02286ad0a3e 0x1fa022c52d09da)))) (q (q (q (w 0x16c49f86c5046e 0x6e40df81bd008a 0x2ac28c807e8157 0x6f40dc81bf127e) (w 0x1fe022805b0d5a 0xf2429285490ae1 0x1cdc0fe8705166e 0x188c5d185a10d1a)) (q (w 0x19fc022805b0342 0x6fc0de81b900fe 0x11203fc731045e 0x147c12440ab89b2) (w 0x1ab424b84910a32 0x1fa022c04500b6 0x11639080450156 0x19b203fc2f50681))) (q (q (w 0x87c241408b8116 0x68635f874c8157 0x237a0dcc0150b49 0x18f20dec1530202) (w 0x6540de41bf88ba 0x7f62f086cc837b 0x1d9403281951019 0x40c0978045001e)) (q (w 0x16c00180f701f6 0x41c0ca81d880cb 0x40e02d800301ee 0x40c46f804503cd) (w 0x16c00180f7020e 0x46c03180a68207 0xc07b81950206 0x18e022806500b6))))) (q (q (q (q (w 0x6f2081c195114d 0x534227405380a6 0xf5420a838c820f 0x14c083815908c6) (w 0x76c4ac80ff001e 0x40419d80c7001a 0x3ec0818045032a 0x3dc031810100ca)) (q (w 0x2a1a029c05b0006 0x4bc0298063029e 0x18e036822e80a7 0x196077834d0361) (w 0x1dc207bc04506d1 0x1143b240ff808a 0x40e02287c68203 0x42083c0450ef9))) (q (q (w 0x1140064011808a 0x1e0228006801b 0x26ca0a6c04509f1 0x1141d4414f808a) (w 0x656022875482b3 0x26da0d8c04508c5 0x11404441bd808a 0x76602284e48113)) (q (w 0x213a0edc0451425 0x11458741e7808a 0xd3602289848493 0x14aa1b0c04513b5) (w 0x1142974369808a 0xebe02289be8753 0xe521e7c045079d 0x1144954395808a)))) (q (q (q (w 0x1056022847287ab 0x1a9a22ec0451651 0x1145fc4463808a 0x526022814888e7) (w 0x1e52248c04509c5 0x1144a04493808a 0x8260228208892f 0x4fa16ac04505a9)) (q (w 0x114047413f808a 0x26e022809a811f 0x52a053c045014d 0x11405e414b808a) (w 0xa7c1a68396808b 0x240431f40bd8376 0x8d611a82c68377 0xa7e0d8812b02ad))) (q (q (w 0x6ea1cbc4a10905 0x1a1c3728347068a 0xd160cc89b88377 0x1a1a3c2f90b55) (w 0x7bc30644d9928e 0x274c2ab44e3826a 0x1caa272c72b0caa 0x2142ac84ed82f2)) (q (w 0x1edc07786550aae 0x1392279c0cf0a7e 0x1c3c27985cd01d6 0x15cc2ba87fb0fc2) (w 0x108420d44e58a7e 0x3dc4178a3c89e7 0x1954042841d06e2 0x13cc1ee84210dfa))))))) (q (q (q (q (q (q (w 0x15cc24687fb038a 0x1c3c29f86b70e82 0x139427983e90f6e 0xcc34d44e58a7e) (w 0x5bc308816b0bde 0xd8c318880102ca 0x5be29f84210ae6 0x10741ee837101ed)) (q (w 0x108437e816f0836 0x1fec29f870f010a 0x4cc098811d0ae6 0x281429f85750caa) (w 0x1edc32a870f010a 0x1fec272811d0266 0x14fc35b85750ae6 0xd8e09a860c82df))) (q (q (w 0x15d40b7800b09c5 0xb6c51f84c282df 0x130e0f78399147a 0x1c26c82a70d1d) (w 0x3dc416839307ae 0x243c20e83dd122a 0x130c3db80f5110e 0x15d4246853f0dfa)) (q (w 0xa9e210816f10e6 0x18c432a81710e65 0xa9c271c11d0262 0x5bc02d86e30e1e) (w 0x5be29f85750ae6 0x1b8c2ba857309c5 0xa9e29f870f00b6 0xa6416f81d510dd)))) (q (q (q (w 0x3c43db855703de 0x14fc02d86e301ea 0x15d4142802b054e 0x7ac1a681a68533) (w 0x1e3419844e383de 0x138c02d86e305de 0xa1401582990502 0x15d4153853f0dfa)) (q (w 0x1edc24684c285df 0x138c177845d038e 0xa1401582990502 0xa9c2ba853f0dfa) (w 0xf741fa844c8057 0x1b8c4b387e08533 0xae015853f00b6 0x1b8c015817f0e55))) (q (q (w 0x14fc32a853f00b6 0xa42015c5730ff6 0xd842e642a782ee 0x277430680b70cfa) (w 0xe4c015857505be 0x303c148855685df 0x15cc48787fb0202 0xe4c01586b70dfa)) (q (w 0x1edc22381310e1e 0x15d432a83990266 0xd8a177c2ef0a7e 0x15d417788510056) (w 0x139c47e86e286c7 0x155c2ba853f0ae6 0x111c08e83fa888f 0x33c3fd8655010a))))) (q (q (q (q (w 0xdc4132841d0e1e 0x1edc48783dd01ee 0xac37e857306c6 0x15d417788510a7e) (w 0x18c4400865486c7 0x15d429f811d0262 0xd8c08085570c1a 0x14fc01586b70dfa)) (q (w 0xd8e2ba82ef10a2 0x1c3c3958c0f149d 0x5bc1d987e100aa 0x15d417785370a7e) (w 0x5e4214416f86c6 0x1adc0e2874085df 0x14fc2b987fb0056 0x8444a7870e8057))) (q (q (w 0x15cc3fd81e30056 0xd82015c16f0a7e 0x304c3fd416f8882 0x16921b1c5430ae6) (w 0x10740ee8371010a 0x157c2b6814f029a 0x12c40a085cd01c2 0x15cc0b787fb097e)) (q (w 0xe4c1a783630056 0x8ac03b893e81c3 0x293410080a1033a 0x2bea03bc06f00e2) (w 0x2141e340a184ee 0x674100414d8bce 0x79a083c1070ec6 0x1da0b7c0f707ba)))) (q (q (q (w 0xdc1c6814f09fa 0x1e4c51a826506e2 0x13240b78a4d0012 0x29ac2b987fb0012) (w 0x5be015836301c2 0x5bc2d280850ccd 0xd8c07088510ff6 0x1ef433340e18ae6)) (q (w 0x10b4177416f8b4a 0x28ac22a83390403 0x2d4075844d0c76 0x17c34a865f07d2) (w 0x1f1442842778a86 0x3f43338bc31432 0x2dc3e242ef810a 0xbbc2d2813310a2))) (q (q (w 0x3842b982770ff6 0x168c242807684ef 0x29ac227845504ba 0x1430681eb097e) (w 0x15cc3fd80ef003e 0x1324070827701ea 0x65454042ef8056 0x159419cc44300ee)) (q (w 0x140f584b305a2 0x3bc00f80f50012 0x15cc07082770ff6 0xbbc098802b0992) (w 0xce6098833885a3 0xe0c116853b0299 0x6741e9809d070a 0x1bc526807100ee)))))) (q (q (q (q (q (w 0xce40a08181076e 0xbbc09882d109d6 0x24002802b0992 0x1fec077801f01ea) (w 0x7e07082770ae6 0x1c626583930a6d 0x1de0dd8b191001 0x1b040dd84590401)) (q (w 0x22cc07b837700ee 0x18ec515861b06a6 0x1b0c03681370cd2 0x7c02f86950cba) (w 0x2400b80f501de 0xac2a180e104ee 0x1de4d88536803f 0xd8c0f781351326))) (q (q (w 0x7e015801f0732 0x199c05683c90be9 0xd441ad83590c82 0x14da070c00906ae) (w 0x133403a8915146e 0x7ac09a802b09d6 0x3161f080c480eb 0x287a0a0c0130131)) (q (w 0x13b432a414d810a 0x676119841e8303 0x176a100c0bd09b1 0xfac117427787d6) (w 0x101c068857e85a3 0x111429b40d18e4a 0x1c4e381eb099a 0x1c92177c947017a)))) (q (q (q (w 0xe7a19cc4550bd6 0x282c25543578972 0x93c422816286b3 0xfac36e864f02ee) (w 0x5dc4a880cf06b2 0x182c02d86dd0c9e 0x1da0bbc3eb01e2 0x4d41cc899303de)) (q (w 0x5dc03bc7e108ae 0x8cc43c417792a2 0x5dc12184bd112a 0x12d445d8566849f) (w 0x40426a83fd0c16 0x79c392839301ee 0x1d1433d88bf0206 0x93c02f8bc51186))) (q (q (w 0x5dc02d86dd0dea 0xdf4327424f87d6 0x22fc20f81e706d6 0x140a1acc7090dea) (w 0xef4545842500de 0xe243928357045a 0x221c132856d10fe 0xe4c07b84970f26)) (q (w 0x5dc384805b071e 0x1bd4151801f0fc2 0x93c22b823900ee 0x232c177883e845b) (w 0xa8c1168a6b089e 0xd641ee80770dea 0x5dc3f08457003e 0x10cc2ad422d849e))))) (q (q (q (q (w 0x1c94484888704ca 0x1bd422a84690206 0xa04116805b0dba 0x1bd415187e102ee) (w 0x8b6127845700ee 0x22427180751311 0x8e411681c704ea 0x1f8437a82410546)) (q (w 0x1d6127845700ee 0x78c0388497020d 0x193c0bd82110bd2 0xbc01383dd083a) (w 0x1b7437a802110f2 0x1fec03b801f00b6 0xa0c0e187e112ba 0x115c03a827d050a))) (q (q (w 0x861f58177049e 0xa0c01085790349 0x5dc127807700ea 0x172c38c40218dea) (w 0x9f414285d8804f 0x2ec05a805b0dba 0x18ac09986c90c9e 0x115c117402f8256)) (q (w 0xfac01788030266 0x9c05a821680eb 0xbc358864f023a 0x5cc392402780ea) (w 0x9c017c62b0c9e 0x24341ca40278256 0x1d601381471006 0x1de1f587d10c9d)))) (q (q (q (w 0x2d632781790e49 0x3ac305870900ee 0x1de01383a9019e 0x17c05dc075045d) (w 0x2dc45f6410787d6 0x65c08d82ad0566 0x105208dc03f0186 0x4242778bed00ce)) (q (w 0x4260cb82ad0566 0x4244fd84ef0685 0x4c061803f0236 0x2d42f54109832e) (w 0x5f4238411b88aa 0x46c30581090bd2 0x113422a80130362 0x193c3a283ed004e))) (q (q (w 0x42603b87250e32 0x424315802f0641 0x1c6432780e50d92 0x67c3a3407780ee) (w 0x5fc26f84db05ce 0x193c39280770dba 0x1d1436483ed004e 0xb9c243407787d6)) (q (w 0x16c12286dd058e 0x1da084c74707da 0x42203bc6b1020e 0x10a2083c6c9178a) (w 0x41c16b87250a4e 0x9c1ca844d08aa 0x10341f68077048a 0x1de03b805b0dba))))))))) (q (q (q (q (q (q (q (q (w 0x141f188db0395 0xfb422980770026 0xb3a03bc00b004e 0x115c05d410787d6) (w 0xd82084c3eb00ee 0x217c00280131432 0x9c05f800b1102 0xfac05d411b8212)) (q (w 0x193c33c88e48177 0x1ac43fd817787d6 0x1c940c487190482 0x5ee1f5862b0dba) (w 0x182c3a281bd1739 0xb845f68b9309be 0x1f84358856909d6 0x12e42b041a587d6))) (q (q (w 0x114c44081a5059a 0x18ac36e87250312 0x16242f487e1033e 0x18ac39286dd0312) (w 0x2ec3f0819f003a 0x8f422a87090236 0x2fc084885f0482 0x4c00280b11432)) (q (w 0x2c603b80270016 0x46e32786791749 0x2c401387c508a5 0x137c2c286b08313) (w 0x10406841a587d6 0xb8422081a50e8a 0x113c25c855e81a3 0x1c6403b800501a2)))) (q (q (q (w 0x4c1f280f707d2 0x2fb439280271166 0xb7c16c896103d6 0xfa400e86dd0162) (w 0x1dc3f080270312 0x257448486dc81a3 0x2c401380d10fce 0xd82068c0770fc2)) (q (w 0x11a40bd418981d6 0x217c2008367003a 0x8f405880bf00ee 0x4c50c8a1c8163) (w 0x2fc0bdc0050016 0x2c601382d90162 0x2ec06884f10899 0x9e01380b100ee))) (q (q (w 0x3dc0208c3d0c15 0xfac3fd8719098e 0xc145f6864f005e 0x34418082ff05f6) (w 0x1c2403b80130fc2 0x9c1f283e90162 0x4241f58075045e 0x1d648682d0804f)) (q (w 0x58a03bc3eb09bd 0x3ac20d40b187d6 0x2fe1f5820e8177 0x842068c3eb0419) (w 0xfac199410987d6 0x59e1f5816682c7 0x5a20b2c3eb02c9 0xfac138416987d6))))) (q (q (q (q (w 0x8361f5832e834b 0x15ea107c3eb04e5 0xfac2ee421187d6 0x8be1f58474845b) (w 0x1652000c1bb0001 0x6ec2cb42418376 0x93e1f588d0848b 0x11e2138c3eb0ff5)) (q (w 0xfac561427387d6 0x1261f5804884eb 0x1e2140c1bb08b5 0x6ec06d40798376) (w 0xb361f5858281b7 0x6a131c3eb04c5 0xfac144401b8376 0x2be1f580ae8377))) (q (q (w 0x99a056c3eb0159 0xfac345426787d6 0x18e1f580628513 0x11aa167c3eb06bd) (w 0xfac0b742d787d6 0x3861f580e082df 0x9c204ac3eb0129 0x4c42d842e79252)) (q (w 0xc1601385ba85df 0xc14165852905bd 0x26741fa846e8643 0xb2c294844d1102) (w 0xc1412380530466 0xb2c1d443218642 0xeb41da42cb8642 0x6641aa858b0643)))) (q (q (q (w 0x404392822d0bd2 0x1c2428283350dea 0x8b6119841f0046 0x1ac411688010c15) (w 0x2c2116c2cb00b6 0x18ac017822d019e 0xbe3278131023a 0x182c39280b50851)) (q (w 0x113421080ef08aa 0xbc11985050752 0x1a4c226402f8596 0x5fc28284210466) (w 0x90c07a8282816b 0xa0e1c981e6845b 0x99408086570e8e 0x4c431588010c16))) (q (q (w 0x1b7437a80b5023a 0x14142108725005e 0x8cc43c822d0d62 0x22142dd402f8c9e) (w 0xbe0138233005e 0x278205ac11d0161 0x2c029422d80b6 0x14e043821c8017)) (q (w 0x83a043c5110855 0x143c601421d8a3e 0x3365c880cc8597 0xb42196c5810659) (w 0xe84168432f8ad6 0x19542d786128667 0xf442eb43578c7a 0xb421acc6b10d52)))))) (q (q (q (q (q (w 0x1cc323435b97fa 0x5f40e7407384e2 0x1132188c311153e 0x414022435f8466) (w 0xd56019835486c3 0x303c0bf881f0dc5 0x5f42f781790c22 0x5921b1c6550e56)) (q (w 0x2141384367823a 0x14242ff827c86ef 0x1cd438e43858486 0x23638f83cb011a) (w 0x1b721c4c78105a1 0x5f4327439f881a 0x5fc31d43ad8bd2 0x5fc37143b38d72))) (q (q (w 0x14fc13b43b58caa 0x2b61e480ac877b 0x1bac0e543c7810a 0x72e0d383510356) (w 0x3f412e80e10cd9 0x21ac3e081310dfa 0x69c16882710a7e 0x3862d681cb0a2a)) (q (w 0x169407e809913ad 0x16c2d6851b1566 0x13a402586ec8133 0x198404c83170dfa) (w 0xd440d5859d00b6 0x197c138826d0cbe 0x2662d681a701c2 0xb42070c53f05a1)))) (q (q (q (w 0x11a43df41a796c6 0xf6c2fd41cb8f82 0x59a18bc6cd188a 0x3ac08640818102) (w 0x3bc01981f8821b 0xf465ff863a8797 0xf4e30781790ca5 0xb44036813104ad)) (q (w 0x8440c087b302a2 0x30e40bc832902d6 0x1944102415180b6 0x54461c816b08d2) (w 0x1440bc87dd07a6 0x4c4047418180b6 0x6041688a9f011f 0xf4c0a88c3902ea))) (q (q (w 0x16c02881790fba 0x6060e281a482a3 0x8160ba8b711575 0x81412bcc5b15dd) (w 0x18a102c1751872 0x95a194c2c10a32 0x54212bcb711576 0x5460b58179040a)) (q (w 0x81602d82d700a1 0x94e12f8253058d 0xb420a8c15107bd 0x1f74168425f9112) (w 0x5ac5b88190858f 0x16c057419182a2 0x16c0a8825e87a7 0x34c19d830b039e))))) (q (q (q (q (w 0x692069c15102d6 0x1fbc12fc05b148e 0x6440698285056a 0x16c028864701aa) (w 0x34e13881510c0a 0xc0c030814b02a5 0x52c1a3866c8297 0x8a41158b311742)) (q (w 0x1a1401580ae8323 0x1402d813109f6 0xe2c0f1826e815f 0x84c12d8191015e) (w 0x8ac1388b310606 0x97c13840af8452 0x24942f141918fde 0x1ca4102825f8b82))) (q (q (w 0x181402d80510526 0x642137c1510d82 0x1b04137832904be 0x191c59880d5015e) (w 0x5ac069822b0452 0x544302805b00a2 0x702057c17500a6 0x6ba069c9fb16e2)) (q (w 0x2ba0a8c0ef0016 0x19fa0c8c16b13ea 0x2ba0d7c303060e 0x13d423e41c19816) (w 0xd0c14282b715e2 0x2cc4022847f0a32 0xc2c1818307161a 0x16c028816b0382)))) (q (q (q (w 0x2bc20e0c191015e 0x2c3402283450cde 0xc2c1818307035e 0x64402d80af05c2) (w 0x1fc0578c0b0382 0x3bc48341af82d6 0x6cc096814a8383 0x52e15680c70382)) (q (w 0x34c0a580891301 0x6bc114819102d6 0x8f416a414b815e 0x2bc0a581290022) (w 0x52e0d782290322 0x31c21e803f053d 0x184097815284df 0x31c0e0826f0366))) (q (q (w 0xb5c02241c1855a 0x2c34269805b00a2 0x34c0a581c104df 0x8a40c8816b015e) (w 0xc0c13740d3835e 0x6bc11480d305ea 0x5cc59840d38322 0xb420a5c24d0a62)) (q (w 0x150416641918056 0x5ac52941af8c9a 0x34c05789590296 0xf440d7864e8383) (w 0x194c3c78c29181e 0x5ac15982b70296 0x6be0698647015e 0x5ac126c2290685))))))) (q (q (q (q (q (q (w 0x295c29841af835e 0xf4a0d7c0af035e 0x8a418489b9039e 0x9be0b580af0382) (w 0x9bc149ca570295 0x1e5a137c0d3015e 0x18ac02d805104d2 0xf441848c0f02e6)) (q (w 0x34c057826f0526 0xa4a0d7c1af0382 0x34c05781af05e6 0x2ed416841af8382) (w 0x5cc02d87cb0383 0x34c05781af055a 0x7060b981c084df 0x9bc0e08205055d))) (q (q (w 0x6bc06983d100b6 0xae43e583d28383 0x81605782ad059e 0xba4411825f07a5) (w 0x1b040918205181e 0x16c02881c10c4a 0x70606981af036e 0xb1c21b82d70099)) (q (w 0x18ec057805b00a2 0x73a0e0c1af0382 0x70459c834b061e 0x6bc15680d302d6) (w 0x6bc1568a77015e 0x1c44069c0af02d6 0x5432041af815e 0x56004800f0026)))) (q (q (q (w 0x3bc2498039000d 0x3ac00581b88073 0x70606983c5015e 0xc1c15985e51571) (w 0x4ac0dc4205878a 0x45212fc3c5025e 0xc1c01c81c1040a 0x34c1e280af02d6)) (q (w 0x209407b4115835e 0x404089803b0046 0x97c077803900d6 0x5ac08a815702ba) (w 0x34c00a83c5015e 0x3bc52c4039835e 0x25ec053403b886a 0x10641f483410372))) (q (q (w 0x52408982050702 0x10d401d81c104be 0x2bc0b581b108ce 0x6bc0698015078a) (w 0x340dc40398072 0x5f432a403b800e 0x11b2035c72b0bde 0x10dc4e082b702a2)) (q (w 0x10740118042822b 0x2c03240238232 0x270408a803b0046 0x540b58437056e) (w 0x2bc01c80c3035e 0x702005c0d3078a 0x14200ac0af01de 0x151c188805b0376))))) (q (q (q (q (w 0xf14481800b099e 0x3072011c0af01a6 0xdac1d38a4d077e 0x9c40878015083a) (w 0x34c05780390046 0x291c0c782d08077 0x144c13887230eba 0x16c028800b099e)) (q (w 0xec20e836b0e4a 0xe4011810f01a6 0x2faa005c015015e 0xcfc1a082b30fb6) (w 0x1ac1e2830b02d6 0x2e05780d30016 0x560d581a90915 0x8e0d581a909fd))) (q (q (w 0xb4201ccb7705a1 0xec404e403b84d2 0xd540804043814a 0x5ac2c5875f0f0e) (w 0xcd428280090016 0x6c421a875e80cb 0x2c02e850500ca 0x9940d840658012)) (q (w 0x24005875f00ba 0x2c02a805c813b 0x40414d850d00c6 0x2740328009086e) (w 0x18e005875f00ba 0x3dc00383711055 0x196004806900ce 0x3240328029013d)))) (q (q (q (w 0x18c1e581130232 0x1743c380ef0066 0x18e005816b0ebe 0x1b02032c1d30e45) (w 0x2c3c3409d8766 0x27c019875e813f 0xb4c282409f8016 0xf2c08c81d708e6)) (q (w 0xa413280f70086 0x27c07781130192 0x18c004805d0ebe 0x10e0b5800b0f0e) (w 0x10c407f81950891 0x18c004875f0086 0x164119409f8016 0x10dc14d8101059a))) (q (q (w 0x243af8043073e 0x2c04f80650016 0x3fc0ca805d163a 0x243af80430862) (w 0x112a021c00b00c6 0x22a031c3e90256 0x1740218063150a 0x8dc04e40638016)) (q (w 0x22c09783a30016 0x27e005805d0086 0xe8c04f851500c9 0x174021808b025e) (w 0x4042dc409f8016 0x4c07580c30362 0x1d7c0318467013e 0x18e005878700ba)))))) (q (q (q (q (q (w 0xfa409585cf06c5 0x1caa04fc00b00ba 0xe6404540a5876a 0x18c0058043013e) (w 0x6c401f809a813f 0x95406b40af88ce 0xfa406080af02ae 0x5ac1cc808b0186)) (q (w 0x1e1c02e875f0086 0x2be2a3834f0016 0x2bc097812b0115 0x2c02e8063013e) (w 0x22fc07b40638086 0x5c431d409f8fda 0x3ac10b40af8c36 0x150c0578bf48183))) (q (q (w 0x15c5ea40af80da 0x6c4045803f06f6 0xd7c1d188810312 0x10c0b581310466) (w 0x5043c3805d0ebe 0x54a02bc0630016 0x2eea063c0c705f2 0xbf40ad808b025a)) (q (w 0x18c021816b00ce 0x2c3c3805d0ebe 0x32616d806280cf 0x15c21b82110535) (w 0x18c18080a50ebe 0x2742069c00b00ba 0x146416840d781e2 0xac06980d700a2)))) (q (q (q (w 0x15c3c380c90602 0x17409680c7001a 0x5ac031800b0ebe 0x15e03181ef00ce) (w 0xf421e81d70829 0x30c06381550022 0x15c045812901d6 0x1d7c031804302d6)) (q (w 0x2c0a0878700ba 0x8f4062405780ce 0x16e401e80f70022 0x26c09480eb0186) (w 0x184034808b0202 0x1e1c0a0806700ae 0x2c0b5875f00ba 0x8a005c0630086))) (q (q (w 0x1b402240118366 0x16cc1c840438356 0x4d41e740578002 0x1b5c196863c80c3) (w 0x19e234862480c7 0xda2034c0e5082d 0x26e21d81bd0996 0x100a062c27700c9)) (q (w 0x9142df40c78812 0x4ec48c40c98692 0x36c03d816481a7 0x8942c980d3045e) (w 0x1dc0b182ed05d6 0x34e1d481fe80f7 0xb4206bc1cb0a39 0x1382075c3a10d2a))))) (q (q (q (q (w 0x304c10f80bf0386 0x1614138800501da 0x1b2436386150bf6 0x1a7c152807a81e3) (w 0xb44036861b01e2 0x1b0c07583a10d7a 0xe8411b86c90cba 0x1ec11b86c080f7)) (q (w 0x2342f7407b8742 0x12540fa8116811b 0xa5414b832b101e 0x2fd419940eb8946) (w 0xd7c1c4407b80f6 0x4743a6862f08d2 0x67c40b40f18246 0x1dfc28782330e82))) (q (q (w 0xe407882d1023a 0xb0c13840f180f6 0x43e07a858481ff 0x166c35e80810001) (w 0x33c30d8121023e 0x47411983a9033e 0x1b02000c6cf0cba 0x7fc35e86c91422)) (q (w 0x1ec07886cd0002 0x20608783a88003 0x44e38680ff0e89 0x4563fc8a110c55) (w 0x45e52783750e75 0xa5c0d682230931 0x1994120820d052a 0xf6408b87090e06)))) (q (q (q (w 0x5c0ff8115033e 0x4742c280810326 0x5e09281270246 0x1c0413882c30e49) (w 0x5e1628113002e 0x3fe3a380ff0575 0x4078807b002e 0x33c07280d2802f)) (q (w 0x44e56f88b681a7 0x4563a6893d03d9 0x1ad407289910e19 0x33208bc56f0e7e) (w 0x24f435440cd884e 0xf640ff8117019a 0x454234819f06be 0x48c16280170226))) (q (q (w 0x1ec08e80f10002 0x5e2e581fe8003 0xa72078c3770edd 0x3c40b241138476) (w 0x9c2078c00105a2 0x27a08ac1651826 0x43c13d82650506 0x168c38685e70096)) (q (w 0x8413882c31376 0xb8c4b2404b8466 0x2c406e8079035a 0x9c44b38295052e) (w 0x1c3438487030cca 0x12c0ff816506ee 0x3c4000811501ae 0xdf42c5404b80f6)))))))) (q (q (q (q (q (q (q (w 0x22fc20f81b106d6 0x1614040810f026e 0x3fc36740798466 0xc7a025c0f10096) (w 0x293c48c842108aa 0x3761418100813f 0x2c2078c37702c9 0x407840ff80d2)) (q (w 0x22fc06e860081e3 0x2c406780d50cf6 0x3760e5823307e6 0x3740ff807b01fd) (w 0x1ec025800101e2 0xe4c349858a81bb 0x19ec21081010e56 0x39406a81ff0c22))) (q (q (w 0x1bf435b80b1019e 0x1ec000804b01ba 0x3d41cc865e8003 0x12e1d483a30af2) (w 0x15a06ec2e70d79 0x1c741e0839b009e 0x374054816101c6 0x47402581ff05ca)) (q (w 0x1af4363865d0a8e 0x5941b282708097 0x42a380390096 0xe642e2403980f6) (w 0x20441a82d08097 0xea41d180f50096 0x1ec1c4811d072a 0x12e00080390a82)))) (q (q (q (w 0x162c1c7890104e1 0x107c09b81b106d6 0x33c1d48a1d117e 0x1c3411980d70162) (w 0x1dbc1bb8078809f 0x13c287872301ae 0x12c1c4854105a2 0x403d80390a82)) (q (w 0x3bc06080428073 0xc5c2a5824e8087 0x11bc1688043030e 0x1b343c285470d82) (w 0x22041cc82990d3e 0x8cc1d483a306be 0x47401c807b0002 0x21642a580768087))) (q (q (w 0x1b34360831505a2 0x1a7c3c280010086 0x2c4021c039054a 0x162c233861a8097) (w 0x40436083930cae 0x35433d85fb0842 0x403d804b019e 0x5c01c869f0d76)) (q (w 0x14e401c869f0086 0x600080390f0a 0x5e0ef809f03fd 0x1ec36986dd0146) (w 0x436b86e10da2 0xe613b81fe8003 0x10e000800b0711 0x4640c780ed148d))))) (q (q (q (q (w 0x173c0a181d704e2 0x103c208842107b2 0x1e1c3af803302d6 0x2c0b6806506de) (w 0x5144cc85628097 0x10841ba83d90b9e 0x33c034860313a2 0x22c3c3875f02d6)) (q (w 0x5b402e84d7150e 0x261c224404f8016 0x12c1e183bb071e 0x5b4380836f009e) (w 0xa6c032800b0f02 0x1d7426b8a870116 0x19444d18b310e4a 0x73c02e817100ce))) (q (q (w 0x40bf8043015e 0x1b4c16586da8087 0x12c0af83be8097 0x1b5c369827f0146) (w 0x2c0b680430dc2 0x8940b140018002 0xa2436340438516 0x6f4300404b80be)) (q (w 0x15e20282d0809f 0xe42025c04b0001 0x16d448c8127073a 0x87c00d81650ba6) (w 0x24343388271010a 0x17c168804b0a2a 0x9b435e401b8002 0x59a00dc01b0e0e)))) (q (q (q (w 0x252c1d4404b818e 0x51a033c08506ce 0x7fc042804b0792 0x9c402f82d100ce) (w 0x14ca033c01b0002 0x8cc21c81590f22 0x1ee56a827080f3 0x1b9c03c870f0d7a)) (q (w 0x1c1c01c80010e12 0x402f801b00ce 0x1b0413687228037 0x1ec39540678036) (w 0x1c9437686c100f2 0x6c03387230072 0x69a00dc00100be 0x11a412e403987e6))) (q (q (w 0x147c164886880cf 0x1ee005816d01ca 0x8da040c4691385 0x2bec107408b97fa) (w 0x2be0d180c88153 0xe2045c05b0115 0xe601d808b00b6 0x188201dc11d01a5)) (q (w 0x59c042836508d2 0x214054408b86be 0x15bc04581ff0c3e 0xec1648123023a) (w 0x204308403b8a86 0x162c47a84b50202 0x2872040c2330362 0x19ec45f8081026e)))))) (q (q (q (q (q (w 0x16c06980450466 0x7fc06787ed01aa 0xe42a0854301ca 0x9c402d803b0162) (w 0x1a4494403b8072 0xec1f981ff0d4a 0x16c13880390a86 0xe400581a68073)) (q (w 0x256459b403b80b6 0x11a41858bbd1796 0x224c3bb88170a9a 0x5f4138807b12ea) (w 0x2c0b680e502d6 0xe408e805b00a2 0x9c2022c03b0592 0xb24022872312ea))) (q (q (w 0x144005816d01ca 0x11601d805b0072 0x5b40728a4d02d1 0x11402d80510016) (w 0x199a034c03904e2 0x18b44d18959000e 0x11a418584d7150e 0x2141b286010c42)) (q (w 0x5cc0bc806902d2 0x144005816d01ca 0x150c138804500b6 0x5a201dc0390076) (w 0x114138803b0b46 0x2c0b6805101ca 0x7f201cc05b0072 0x107c20d836b086e)))) (q (q (q (w 0xe402d80568077 0x66401f869a808b 0xfa41ee8a2f01ee 0x16405680bf0202) (w 0x1aec036801f0d7a 0x71402286c90d82 0x7fc06786c704e2 0x1a7c06a85fb01ca)) (q (w 0xea02bc03900b6 0x9c40e286c90466 0x3940ff80cf0d8e 0x16c34f80d50bf6) (w 0x1af201dc03900ae 0xe4138803b1252 0x1b1c16586bc8077 0x5b4072805f0d9a))) (q (q (w 0xec02d869f0016 0xe602280390d82 0xa84168403b8c72 0x2ea022c5190072) (w 0x5c321405787d2 0x5e01c88670c9e 0x194a01dc05b0075 0x11401c8641002e)) (q (w 0x21a00bc269012a 0xe4323404586de 0x2c0b64017802e 0x190c47c827080b3) (w 0x194c32784a300b2 0x25400b80390c9a 0xec00b80590a3e 0xe6136863a802f))))) (q (q (q (q (w 0x1d6c1b580cf083d 0x195201dc1c5034a 0x62034c64f15aa 0x744248406d92f2) (w 0x1ae400d863a80f7 0x20600b809d002e 0x107202bc43700ad 0xfba043c42106d6)) (q (w 0x67c0ab83f90186 0x1a24285408b88d2 0x193c321896505c2 0x193204ac63d0c8e) (w 0x102c39240398072 0x5c13686da813b 0x6c01c40818102 0x2b201cc081002e))) (q (q (w 0xb4402581ff0466 0x28c1db800100be 0x1b7431e86d30dae 0x12e01c8271002e) (w 0xf2432984a31595 0x206326864f0c86 0x87c040809500d1 0x6c31d864f0c8e)) (q (w 0x5c13880390096 0xe61fb841c8037 0x12e35287c9149d 0x191c433821b04e1) (w 0x5c000863d0036 0x16400b80c48003 0x6000805f0036 0x1c3a00bc5850cd9)))) (q (q (q (w 0x6e38086210e2e 0x202fc08d0e81 0x7c0b240698582 0x23622880008103) (w 0x2051c9e70001 0x8f400040a98472 0x2ee11f80008163 0x2061c2f10001)) (q (w 0x7ac00040c585f6 0x3260f78000818f 0x2069c1350001 0x4c400040d78266) (w 0x38e17a800081bb 0x2078c2db0001 0xb6400040ff85ba 0x45e1808000822b))) (q (q (w 0x208fc2df0001 0xbdc00041218486 0x49612380008247 0x2093c1e90001) (w 0x2294000412985fe 0x4b625e80008257 0x1512097c9930001 0x1324000413180d2)) (q (w 0x4d64e580008267 0x209bc8cd0001 0x2724000413b938e 0x50e42f80008283) (w 0x20a2c99d0001 0x13dc0004147951a 0x54627e80008293 0x20a9ca930001))))))) (q (q (q (q (w 0x20b400041559516 0x566124800082af 0x20adc8850001 0x1fdc000415d869a) (w 0x586563800082bf 0x1220b1c8dd0001 0x2c9c000404980d2 0x59e2db800080d3)) (q (w 0x20b4c6830001 0x2f0c000416d8aa6 0x5ce43a800082e3 0x20bccc290001) (w 0x2c84000417d9206 0x6262be8000830f 0x20c7c31d0001 0x1344000419387ae))) (q (q (w 0x67e58e8000832b 0x20d1c5690001 0xafc00041a59292 0x6a64d08000834f) (w 0x20d6c9470001 0x17b400041af83aa 0x6ce2fb80008363 0x20dcc60d0001)) (q (w 0xde400041bb8416 0x72e2bb80008383 0x20e7c93f0001 0x13ac000402d805a) (w 0x416082800083a3 0x20e9c4c10001 0xdfc000418b8316 0x75e1c5800083ab)))) (w 0x20efc7e70001 0x260400041e98cee 0x7600e800083d7 0xf6c25b0001)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,186),(3,98967590600839),(5,1761313),(6,98967590600843),(8,76171477094560799264915570),(10,7932973730296428019826),(11,824239005419749497),(12,14362787926),(13,1134992873910550560),(14,16980295873),(15,118205755318287),(16,118209781915760),(17,623996740358795194363834056818),(19,1204336),(20,118761685377159),(21,138552894513267),(22,109413688991858),(23,118210050277488),(28,64987068390541580145647648),(29,532377689852138812275197141039),(32,9187428918740993122419),(33,508942495712092192),(34,4464575984433388511257),(36,1342099080389951526),(37,74961296842287817618276384),(38,1121515066619011186),(39,9187455941989701894168),(40,12214255649),(41,10470228001),(42,120960037904541),(43,136903627317395),(44,704545),(45,1581239),(46,12886179873),(47,9298122862643030794319),(48,1139513522344231051),(49,9150449851754152353856),(50,12885737505),(51,139103052914721),(52,139104597409985),(53,138548129792033),(54,7896026203895711924255),(56,139101979623539),(57,12214992992),(58,8188223600),(59,544971293066715168),(60,1139547609352388722),(61,101716906573991),(63,869297544232173725),(64,7932653957673340100634),(67,118207567044679),(68,98968060395688),(69,626462344346448235736973123699),(70,139104865312925),(71,869297542956982386),(74,76473745433927806429167646),(75,7896026148918587023374),(76,94018043199622),(77,9335174016914280358002),(78,5608355186743536115744),(79,64986920654459403883896864),(80,819711210428882959),(81,12953403549),(82,138551351017505),(83,869296444452053131),(84,12282405043),(85,508966138500620335),(86,63472774930821286742712334),(87,513464784553852934),(88,12148170899),(89,5756041752418271371295),(90,85214298890262),(93,12148170866),(94,1121499123834855559),(95,26391433494542),(96,118207768846450),(97,12953559221),(98,16980091061),(99,1417387),(100,1400971),(101,9664462935),(102,819721659145183314),(104,26391433527310),(105,1269899),(107,1269907),(108,9150139065443759693872),(109,14351814606019314769930),(110,1286299),(112,8389574771),(113,12953559197),(117,2515318406498269078384144059670562),(120,12617859226),(121,4464621025927220166681),(123,116561924391106),(126,13086613519),(127,103366039781530),(128,977399330331181209),(129,139103053611202),(130,124259243548786),(131,8188223575),(132,25841342136334),(133,12885540897),(134,968358042658750560),(135,968374535333027937),(136,117657945448526),(137,824258247879999602),(138,12617924762),(139,16980091037),(141,819716710671441952),(143,11946770586),(144,12282388594),(145,16980123837),(146,12013690994),(147,11611234443),(148,16980091053),(149,106114483306650),(150,100616455241842),(151,1802379),(152,219910648062066),(153,16980222067),(154,16980394189),(155,12953428122),(156,4169428079254035619857),(157,16980345005),(158,1116998272918429726),(159,869298094189404320),(160,139104932823221),(161,14765670547),(162,139101174317210),(163,139101174431920),(164,103364428980338),(165,810742502202245153),(166,5571272530368129138719),(167,1121515618656944322),(168,139104865329267),(169,139104932954293),(170,16979935389),(171,12416622746),(172,100617327837352),(173,1720459),(174,828762948294205575),(175,12617703571),(176,136902150955161),(177,13557530771),(178,17594266632206),(179,12953559070),(180,139101174382762),(182,14765154418),(183,80273610948623),(184,10402971726),(185,121509659508906),(186,10201727009),(187,504450990712676384),(188,106114483224721),(189,118211594313875),(190,106115221397657),(192,4353895502947090292758),(193,4464643552723061112888),(194,1116976274834137118),(195,869295893890867230),(196,100615381368946),(197,101167351906418),(198,1121496924475826326),(199,12282151059),(200,138552894472307),(201,112713499254899),(202,869291496448434329),(206,118210788769906),(207,14765605021),(208,1135043459901522009),(209,846776797584769139),(210,106114818744474),(211,12281856078),(212,139103456174248),(213,124804368777350),(214,136901479964807),(215,136901480046743),(216,6752278526787587194994),(217,100615649935474),(218,7896026175310087708686),(220,819748601005752435),(221,9335174025160617795737),(222,1121515617918664857),(223,9150449851747977658398),(224,440743832623805448186019176462),(228,12215189671),(229,440743832623868508477413654559),(230,12215181455),(231,1139516820677820584),(232,1139510772894089331),(233,16375767154),(234,106115020046450),(235,106115020177522),(236,9334971345585199857778),(237,119311106113690),(238,9335174016364390080590),(239,139101174382746),(242,117659959230487),(243,1139526168003281090),(244,12282060914),(245,12953469085),(246,136902151151776),(248,9150454358654194024600),(251,9335169523759611019379),(252,7969808679346279465096),(253,1139547609419292786),(256,1121499123834781831),(257,9335174004269829808309),(260,9335174016363585175666),(262,35738154893344),(270,391843407506751510),(272,76166901937215306555842577),(275,105562780344367),(278,869293696008462390),(281,14430134386),(282,9150580471538992431218),(293,819754100241612915),(294,869295894763405457),(297,115461137539186),(299,9187347831406906712094),(300,139102986346675),(304,7084058684394849173536),(305,47153715324672977752784984),(306,118210990121095),(307,9150404799261445906479),(312,46),(313,391830761847857166),(314,37783285803518647276789808),(316,247715573772009497),(319,117660629655616),(320,14942425704640249831496),(328,2914833287466285522969),(337,7158178974346951868550),(339,2914878327861612371993),(348,139104664068210),(350,869298094323687600),(360,999542),(371,43432857034774),(375,842273747042017394),(386,9262121072),(390,9298023790046486437952),(393,1116998270905221176),(396,4169256924873861881881),(397,508942495175229478),(399,990910679707304050),(400,8154384206473894936712),(401,463901001410535466),(402,2914833287466285522966),(403,1121514514984001650),(407,14362296435),(408,292766964349526048),(410,118207097659506),(411,432381302113951776),(412,995362045619265568),(418,1121502421899747473),(420,23757471843),(425,1139528917520498842),(427,76169410888069609905455134),(428,819734303193088032),(429,12214812787),(431,120960708722802),(432,1017931725500735602),(438,4353868498393367126038),(441,15637995654),(442,463919145969926223),(450,846779546632380530),(459,128100688822320),(463,12885819425),(464,16643973235),(465,118211057238130),(466,105556404985886),(469,1135019269840666778),(470,79172354187297),(471,98967590625448),(475,105557411618831),(476,1135024762096869462),(478,68727195099223),(479,43985767284750),(482,10470162465),(483,63472774930821287749353503),(486,508950193299922958),(490,1121498023584948377),(499,124808731189362),(502,14161174642),(504,4169401058206027358240),(505,118209714733110),(511,3732409073848838952774638649884808),(521,76171477238713925323776114),(529,139104932790485),(532,53332488683552),(535,8188248129),(540,139104933027954),(543,14564114486),(560,4464634545523806445655),(561,869298094256513184),(571,3800421135787424604191),(573,1139547610090487922),(576,76473745537560085748187305),(577,62129655578672),(582,1859699),(583,7084369427269700411424),(585,869296444452053127),(586,62129386946608),(587,75263565325837645441851527),(590,1103499570611110003),(591,7342335622723857211439),(595,16644907208),(596,16644907176),(598,614076294640013903875803447326),(615,136349106503713),(622,124259243827314),(632,134705007009907),(641,515041091276016255618669183112),(642,118761685311602),(643,134155586953330),(644,842274297670066290),(645,1139547610761625714),(656,9298262513267900473459),(657,1116998272918601785),(659,136353804058713),(664,98967590600734),(667,129755929460851),(682,968375087236694151),(683,1134990677236408344),(684,211686776753012750),(693,14362271859),(700,14429905043),(703,909811793634459680),(706,100614307520609),(707,4464621008333423632416),(710,1139513522344271986),(711,851280397144834163),(712,100616656593031),(713,14315123789751604543522),(716,45942723276032671159156767),(719,11031603344631304355874),(721,6442835983),(722,80273610948638),(723,1139547606802047090),(724,3285347),(733,80273610948720),(738,1116972981198831736),(740,1135041810433212531),(741,391843406298734618),(743,1139526167331815457),(745,508960089509019662),(755,9150269650588613861408),(760,1134992873239355453),(779,508960089508986894),(782,102816619323506),(783,391843406298734606),(787,770172164820566063),(788,963881381267652723),(794,14161469587),(795,5839052830),(813,819735405792378934),(819,80273610948686),(822,80273610948704),(828,7516577807),(829,118761685434482),(830,950359589014364275),(846,1116998272919207993),(876,136354006147224),(910,463918595744325646),(936,100062403944471),(943,12886147105),(947,105558351159343),(948,292751570045681678),(962,16644489335),(966,1135012667535532079),(973,4169401060405050613791),(996,1117010367546597430),(997,1121530462063755417),(999,8006855301971831169081),(1003,136905573990600),(1008,138546720432240),(1012,4169401060405050335257),(1013,7932924192900087103622),(1032,216198623187427342),(1043,54408192786748712834834463),(1052,463901001410535438),(1056,864790096045736000),(1057,508960090112647185),(1059,139096073543773),(1064,118211057508499),(1072,139104060407989),(1075,6510223390),(1079,1135043453794582643),(1086,7084297404314104045593),(1096,1121502421430042769),(1098,100617260548230),(1102,76166901820095325280665631),(1113,16980222106),(1116,4538335941879778246681),(1118,136905573990569),(1122,8154384215269987958920),(1123,553960348433203222),(1124,4169450602749730758703),(1132,549504033309073455),(1142,36574359983907315428810799),(1143,3210089279036695240729),(1146,14765670605),(1148,3837386685927263756335),(1154,4169428084752130891790),(1160,1121530462130856089),(1163,216198623455862798),(1164,508960090381475872),(1172,355810211233259542),(1196,869298093518168209),(1202,508942496047685664),(1203,508942495779250208),(1207,292764214429425678),(1209,1116998272986169441),(1211,14764630091),(1236,4464621029226963197977),(1262,102816485294234),(1268,136353803452446),(1270,2914878323462559227926),(1276,869298094323531929),(1288,4464621025927757422624),(1290,139104932520117),(1291,360331405596942367),(1294,118211594076294),(1300,138554371711148),(1308,7084369463005371957271),(1312,128107534418070),(1315,100062000963623),(1318,9664061455),(1319,508960090113040416),(1322,4169256920475211390990),(1323,106114214731921),(1337,435806883542358030672054009992),(1341,4353868498392762753046),(1343,98967590600782),(1344,7969961829223346929810),(1355,1121523865061089449),(1365,136353804386393),(1380,100062068351030),(1383,100059182391311),(1387,1134992876326101023),(1388,292760367212609550),(1393,138546787311687),(1395,1135043453861634153),(1404,819740354534367366),(1405,100060793004071),(1432,98967590600800),(1437,1116992771199459367),(1449,355810761995763743),(1456,833228057832972320),(1457,14362787959),(1460,3800470679781707800623),(1475,3210089283435748392991),(1482,9187577548526832779416),(1491,7158165463545855164550),(1500,436884901741330463),(1511,3800385093794521276447),(1512,74960115971425228323938335),(1516,55616823422429918951276689),(1526,98967590600816),(1534,12214788211),(1544,12148154512),(1550,79171347398689),(1577,1134992874514653262),(1581,1121502421430018193),(1582,869295894964707473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2575691 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x20f7c9dd0001 0x163400041f58406 0x7fe284800083fb 0x202ac0550001) (w 0x2f4000407f80fe 0x80e1518000817b 0x2100c2010001 0x2144000420585de)) (q (w 0x83e30e80008417 0x2017c02f0001 0x1840004211870a 0x6047800080c3) (w 0xd8426e84130045 0x12c35840238466 0x4f421381828097 0x23e327864d0ca6))) (q (q (w 0x17e395805f0e1d 0x92a00bc0170b89 0x1d1210bc58f057a 0x1de35886dd00ee) (w 0x47c0e881ef0111 0xfb411a816c83a3 0x7dc25c816282db 0x92c33e817a82c7)) (q (w 0x17ba0bdc1df003a 0x14fc3f087410442 0x2ff4168802b0772 0x38c0cb846283df) (w 0xa4462419783de 0x18a41d5844f0db2 0x92c04c81a5006a 0x295c11584bf0192)))) (q (q (q (w 0xebc138817b03de 0x15fc1334029818e 0x14c10580191556 0x7bc52b8029032e) (w 0x9c406384bf075e 0x166400d402982f6 0xac210843f04c6 0xd7422a8b950fae)) (q (w 0x114c1d5844f0b92 0x5ac0b384bf17fa 0x295c1158891067a 0xebc15a81ef18b6) (w 0xa40bd8271018e 0x1d04022870e8037 0x21bc29f85570d6e 0x645fe8a5705a2))) (q (q (w 0x1408f80b7143a 0xf32014c1450372 0x1f842f7870f15c6 0xa452682d10a7e) (w 0x19f405b8a1d0032 0x6e408f8089000a 0x5145fe8271026e 0x6645ec40058036)) (q (w 0x12940ed40298566 0x50c2788535117a 0x22433e82b5006b 0x4dc0d181b9023e) (w 0x262002c01b000a 0x1c3200dc62904ca 0x187c17385a3019a 0x6fc4b286a101ca))))) (q (q (q (q (w 0x24642f340458032 0x6c34e8063066e 0x115408180450416 0x12fc229844f07b2) (w 0xb8408b805d0192 0x45c02e807704e2 0x58c125401b85c2 0x6e002801b022a)) (q (w 0x1c3a022c48f0031 0x1adc3a08ae711f2 0xac1dc853f0fc2 0x34419180a080c7) (w 0xb4203bc21f0636 0x9c45fe806380c6 0x2b3c56c401b8036 0x1b5c1b586168143))) (q (q (w 0x640678101083a 0xa4447c83250bfa 0x1b4c25182710d42 0x1b6c37083b7016f) (w 0x9c400280710c7a 0x161c13840718036 0x2cec5a9870c819b 0x1c4138821f019a)) (q (w 0x125456486a8819b 0x33435786b50946 0x12b41388071043e 0x1c6138800500e2) (w 0x6c03880270371 0x173c33e811e80e3 0x18c00d800500e2 0x12200dc27117fa)))) (q (q (q (w 0x1202024c1f30b3e 0x17f4031c01907aa 0xedc2ac80d501ca 0x22cc00d80c71082) (w 0x9c400286a10c7a 0x4a4020884080e3 0xd4c20d80f101ee 0x3942fe8019037a)) (q (w 0x1a8445980cf01aa 0x18f403886d31252 0x10600d800504e2 0x9c2038c1e300ed) (w 0x13c0ee40779022 0x22cc18c8077010a 0x1562027c271043e 0x2bec042896704d6))) (q (q (w 0x10400d8005009e 0x282027c27106b6 0x9c4020821f03c6 0x2d842404077809e) (w 0x1aa2050c2710032 0x2b3c0e880a1120a 0x13c35780770d4a 0x9c402088b30036)) (q (w 0x10410f8626809f 0x9c402786390c9a 0xcc417080f0809f 0x1040278271043e) (w 0x182c07280628083 0x1c2433c82a70ab2 0x193c00d80c717da 0x22cc00286dd0d62)))))) (q (q (q (q (q (w 0x9c0dc804104e2 0x2f3c387401b8082 0x1adc3c686550e82 0x9c400d835b0a7e) (w 0x45c045401b800a 0x2c0b5805d0ebe 0xd6c29f80a50083 0x6ea002c0050036)) (q (w 0x6e05586090942 0x140426283970a79 0x151c07586b502a6 0x13e14286ab0cb2) (w 0x1b6c262896f0035 0x1cec13881f502a6 0x33c04880308037 0x15646088371006e))) (q (q (w 0x32419e80f70132 0x55c1a980b1027e 0x9c400e81df028a 0x1b6a031c8b3018a) (w 0x6c39f80630b0e 0x1cec13881b70392 0x9c404287068037 0x51a00dc64d0036)) (q (w 0x6c3a0407782ae 0x9c45a9870e8037 0x20e4138408b8a7e 0x148c0de81dc8123) (w 0xc6430087011772 0x21400e87090da6 0x22c4598091003e 0x191a045c271038a)))) (q (q (q (w 0x4f40a984c51192 0x74321863d12ce 0x193c32a8091003e 0x14fc00d82710116) (w 0xee2045c00506b6 0x24629f802b113a 0x50422a82610dad 0x26405b86e08133)) (q (w 0x84c03b88b30dba 0xac43e580968133 0x140438482a70c16 0x24c1c6409784e2) (w 0x11c2dd83710062 0x36c21a803f03f2 0xa9c192860b019e 0x641a980f70e12))) (q (q (w 0x164c04b84a90c3e 0x85433a872f004e 0x94404c821f0432 0x22cc00d81b70392) (w 0x9c41098077044e 0x6c04287668037 0xd6c29f809100ee 0x22c1098271000a)) (q (w 0x195403b83a48037 0x9c404582130036 0x6e1ad853f000a 0x9e00e801f00c5) (w 0x1ac4198804f12cd 0x10fc13880270d42 0x1a82013c53f0d6e 0x9c109821f00ee))))) (q (q (q (q (w 0x1abc31c86b70d62 0x7241ad853f0036 0x6e1388005036e 0x9e0618157067d) (w 0x9c168853f0149 0x6c0b5800517fa 0x218425c80fe804f 0x19c22780c504b2)) (q (w 0x1600d8005004e 0xee432a889d0d6d 0x9c41ad853f0056 0x22440bc8a7e8037) (w 0x78c10b8168804f 0xc605f81090426 0x474040806d0009 0xc201fc00506b6))) (q (q (w 0x741ad801f01ae 0x19340e2801b000a 0x259200dc271007e 0x87c021831b0092) (w 0x18f43278967050e 0x192432681c50036 0x6e138803f0c66 0x6c31c8acf02c9)) (q (w 0x6e002811d04e2 0xc61cc80c90a6d 0x1862013c1ed004d 0x117c1c78455033e) (w 0xfe35285d31232 0x21a021c08d02a9 0x24a45278a17019e 0x81c51440478792)))) (q (q (q (w 0x34c064803101e2 0x11c36b4049825e 0x9c402d86dd0da6 0x2a5c030404f8036) (w 0x107424b83730fd6 0x7040a781af0846 0x15e400f80210266 0x11c333406384e2)) (q (w 0xaa424040478cda 0x108c24b804700c2 0x15e42468135029e 0x13c031807504e2) (w 0xe4c0c9404f8036 0x14845208533029e 0x6b405e820101ea 0x9c42bc8049008e))) (q (q (w 0xac03a801b009e 0x57443e402b809e 0x99418985fd050a 0x43c05683dd01ee) (w 0x1b4c37086d70b0a 0x2d842aa404780b6 0x9c42bc8017038e 0xc42ae80f08093)) (q (w 0xc6064812f01a6 0x11c0e0804902b1 0xc400f81510266 0xb4400d802b04e2) (w 0xb42023c02b0742 0xe8400d80470042 0xac1d081910056 0x17f421089108043))))))) (q (q (q (q (q (q (w 0x9cc5278635093a 0xedc36b86d5015a 0xae02d86dd0da6 0x133409d81730a6d) (w 0xd2023c0c70252 0x5c40af80b90552 0x7040e5816f14fe 0x6c100820304e2)) (q (w 0x8041018895060a 0x9c4018802b008e 0xae00d8a150042 0x1cac38f80851209) (w 0xac3a087470e1e 0x84138832f0a7e 0x1b5c50886d48057 0x12636e86d30dc2))) (q (q (w 0x2aac1f8809d0e51 0x2a410180890b22 0x9c401881510396 0x3644238460809f) (w 0x1c3437f84270852 0x87c02787070e02 0x12602d804904e2 0x11dc1ba833912ed)) (q (w 0x1d1438c85270e76 0x6c13880490e12 0x15ac168802b0042 0x293c39540498042) (w 0x14fc3f0870f0342 0x15ac015804905a2 0xdac01c40218042 0x7c2d280f5077e)))) (q (q (q (w 0xd408a401f8af2 0xaa406b818f0172 0x80429885a50406 0xae0188a15008e) (w 0x19140158a110ca5 0x190c00d8031003e 0xb4401088670c9e 0x7e010864d0a2a)) (q (w 0x7c32a853f11b1 0x18f4327864d0a2a 0x9c400d805b0042 0x1b5a00dc0210c8e) (w 0x17200fc05b12e6 0x6c020802181ba 0xf140bc814a8057 0x209c598403182d6))) (q (q (w 0x58403f81750452 0xd60b581ed0062 0x16428b80e115ad 0x1406e800b003a) (w 0x8400d40398036 0x292002c039000a 0x16c02c8065077a 0x1402d801b0056)) (q (w 0x5ac4488034800b 0xf140be81748043 0x8601a8021056a 0x1429f802b0ca9) (w 0x6c08380588057 0x2244018402b8056 0xd60b581ed078a 0xd412b816102e9))))) (q (q (q (q (w 0x14fc083403582d6 0x164005801d0caa 0x16015801b000a 0x9fc2fe8a3914f5) (w 0x47a00dc4070dae 0x6ac064815b07ce 0x1421c847b03a6 0x25452687688057)) (q (w 0xe600282710ebe 0x9c404a80b50055 0x1403c81e50ebe 0x114c1f380fe8057) (w 0x10e42b084b5096e 0x169c1c185028083 0x45c0d4820900de 0xdc02080c50252))) (q (q (w 0xc00288b303b2 0x47446382d0806f 0x6c01c802b006e 0x1e45b1801903ca) (w 0x9c43af809508f6 0x3e40c4401b800a 0x7f410780790402 0xc4a00dc01b000a)) (q (w 0x1a74002802f12ce 0xae138875f0036 0x1a7418989670235 0x9c401580190ebe) (w 0xa44369402b8036 0xde2fe863d0d42 0x7c189828503fd 0xe64b38270803f)))) (q (q (q (w 0xa140c2814d0315 0x140d382710072 0x182c13987188083 0x104017864f0cf2) (w 0x14138875f003e 0x33c08e81b2803f 0x69c138892902ca 0x18f41db8041800a)) (q (w 0x214020404784e2 0x10600281a704e2 0x6e00d801f0055 0x7e300828d0d49) (w 0x1d7c1388967006d 0xd7a015c005005e 0x1fa422a830d01ba 0x18f436b86d30bfa))) (q (q (w 0x1f3a024c005005e 0x33c119867b015a 0x9c4042800505ce 0x13e00f8005005e) (w 0x1862f9828d0c71 0x6c0158049009e 0x1d7c01b402b8ebe 0x8342a888b8806f)) (q (w 0x1c04300870f085e 0x1932024c27113da 0x9c402486390302 0x7c17380608093) (w 0x640f28b630092 0x9c43af80370056 0x1d7c023801b8036 0xae01c864e803f)))))) (q (q (q (q (q (w 0x84417089650c9d 0x7c020802b050a 0x6c13880050ebe 0x7e03e80ae8037) (w 0x48c0f88253067d 0x1c1c1e387228057 0x141a01bc2710c9a 0xe600e8069095e)) (q (w 0xcf41158229039d 0xe415c803b050a 0xd24015819b006e 0x10c11981310b52) (w 0xbc091854704e2 0x1400e80790f0a 0x1aa2015c01b00b6 0x1a942fc86b501e6))) (q (q (w 0x1e4017805b0056 0xb44002801b003a 0x7402d80790f0a 0x412015c01b000a) (w 0x2a0457c83a30976 0x6c02d867b0a0a 0x191a01cc0050466 0x140178643013e)) (q (w 0x18141e386008077 0x47401d82790087 0x8cc01c843303b6 0xe6002802f04e2) (w 0xfca01dc0d505cd 0x1400d805b0072 0x128c01d870c8073 0x9c40e287850936)))) (q (q (q (w 0xdc01184890086 0xac02d823302b6 0x1400d802f04e2 0x26a4323403b8072) (w 0xec2f9864d0ca6 0xfcc01c8005005e 0xe600d805b000a 0x314a01dc8ef04e1)) (q (w 0x210c45c85df0002 0xec38487010222 0x2d8c1688019000a 0x180201dc01b00b6) (w 0x64138803b170e 0x191a01dc01b00b6 0x10e2f9863714f6 0xec56782730bf1))) (q (q (w 0x6401582710086 0x16c01c8b6303ca 0x49c095402b8036 0x8601080348073) (w 0x14c0ba80050001 0x142a000c01b0056 0x7ec10481a9099a 0x26c0008005009a)) (q (w 0x6e000800508f6 0x43422a89190ccd 0xbc18f815b0057 0x10dc119867b00ae) (w 0xd60028001064e 0xee07283570c9d 0x291c2d18a550e49 0x2462021c6470dae))))) (q (q (q (q (w 0x2592023c6d3061a 0xd5c02389290be2 0x11e138804302ee 0x64023803b04e1) (w 0x1e6a01dc01b006a 0x1adc35886a508be 0x18e435086190d52 0x9c201dc01b0076)) (q (w 0x153c4b24045808a 0x1284173870f0906 0x87c5dc82850a76 0x6c13882d1008a) (w 0xa0448c404796c6 0xdb45b483490b7a 0x192432a864d0c86 0x9c40028043008e))) (q (q (w 0x6c01a8b630032 0x1c7400f8b68808f 0x39c323864310ce 0x11c072875101be) (w 0xd400c8271000a 0x11e0bb8270803f 0x11a024c46700a9 0x6f401a8019003e)) (q (w 0x7e000803b0092 0x1adc3588acf007d 0x6c138801f0d52 0x83c0768ba68037) (w 0x4840c682ab03d2 0x5200fc0050002 0xc9c119805702b6 0x6a00ac0050002)))) (q (q (q (w 0xac18f401b803e 0x56c000867b0a0a 0x107a00fc0050466 0x4424480ef093e) (w 0xe4c0f380238046 0xdc00f8101086a 0x8cc01780c102b6 0x6c3c28001000a)) (q (w 0xa3c5e8402b84e2 0x11410f8bb90a46 0x191a01ac2710086 0x640238035011e) (w 0xae00d87850056 0x1abc5678ac90369 0xac35483f30d4a 0xb9a015c00504e2))) (q (q (w 0x6744f4403581ca 0x3b409681c30082 0x7a41078017005a 0x4002801b0056) (w 0x40423288f4802f 0x8cc01780c1003e 0x193a00dc001000a 0xedc482402b8272)) (q (w 0x1b5c02c82710216 0x5c1cf801700ca 0x9c42d180be805b 0xb40bf8a47043e) (w 0x5c1cf8271002e 0x9c4038811e805b 0x71410e823101ba 0x2da201dc2710c9a)))))))) (q (q (q (q (q (w 0x20c01d80df015e 0xe7c433871d00fa 0x144326863d00b2 0x1400b805d04e2) (w 0xb432380170216 0x3a407681b0805b 0x1ea01dc001000a 0xec096827d0226)) (q (w 0x48410280c9018e 0x1740168001000a 0x2c00d4017802e 0x3200dc017003a) (w 0x5c00280d303aa 0xa407183fe801b 0x340538959007a 0x4406981d50072))) (q (q (w 0x66402d800501f6 0x8b2006c001002e 0x7b40c38019006a 0xadc00a8345004e) (w 0x5c0cc805b0042 0xc8447a401d8002 0x7c19a80330202 0x3040ad802f0022)) (q (w 0x6c002800b0466 0x7400080170332 0x4940b681488023 0xe1c253401f800a) (w 0x73401281e10232 0x9600b805b0002 0x8ac0128c5d14e5 0xc0198493000e)))) (q (q (q (w 0xe00080170332 0x754001801f0019 0x1e00b8005026e 0x1ad435787c90305) (w 0x93414285cb0d62 0x643c280010332 0x1c1a006c01700b6 0x245c0428acf0646)) (q (w 0x75c19d81e30426 0x1424980030186 0x16c000819904e2 0x2e1c0b84003802e) (w 0x9c400680030cb6 0x47400b805b0032 0x4400380d301ae 0x23b2001c01b003a))) (q (q (w 0x1934329864f0c6e 0x16c3c282710c72 0x6400e8003002e 0xe00b805b0022) (w 0x295c01880c313f1 0x37400080170332 0x4400e801b000e 0xac32640038006)) (q (w 0x293430f85d10c86 0x186422f8358800f 0x17c00c8073000e 0x40b08021002a) (w 0xc00d801700b6 0x8c01b400d84e2 0x8cc060802f02b6 0x4002800b07e6))))) (q (q (q (w 0x343c282710036 0x1a005c01700b6 0x3402582710006 0xc00580190196) (w 0x652003c01700b6 0x2ec06383af0426 0x109c0f580a304ea 0x133c1e283ad183a)) (q (w 0x64065800700d6 0x6c00080050016 0x16c00687850006 0xe0048001802e) (w 0x2002c3510001 0x4c0004007801e 0x2e1a780008013 0x37437680b30159))) (q (w 0x24001800508a6 0x1b9c0058001000e 0xc00380010b76 0x432080fd0012) (w 0x4e2 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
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
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h79 h95 h109 h111 h112 h117 h123 h125 h128 h136
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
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
  have u55 := (R u119 Z2806 119)
  have u120 := (R u127 (R u119 (R u117 Z2834 117) 119) 127)
  have u115 := (R u127 (R u119 (R u117 Z2843 117) 119) 127)
  have u103 := (R u127 (R u119 (R u117 Z2846 117) 119) 127)
  have u87 := (R u127 (R u119 (R u117 Z2847 117) 119) 127)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2575691 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1114 82),(R u98 Z2160 98),(R Z3928 u103 103)⟩,⟨Z318,(R (R Z1392 u95 95) u123 123),(R Z2456 u176 176),(R Z4017 u87 87)⟩,⟨Z594,Z1536,Z3004,(R (R Z4105 u103 103) u112 112)⟩,⟨Z789,(R u98 Z1829 98),(R u63 Z3268 63),Z789⟩⟩,⟨⟨(R u65 Z117 65),Z1192,Z2223,(R Z3949 u103 103)⟩,⟨Z402,Z1425,Z2647,Z4035⟩,⟨Z620,(R u63 Z1569 63),Z3071,(R Z4134 u112 112)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1916 34),Z3496,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨Z187,Z1273,(R u109 Z2307 109),(R Z3968 u79 79)⟩,⟨Z455,Z1447,(R u117 Z2745 117),(R Z4056 u112 112)⟩,⟨Z701,(R (R Z1656 u95 95) u128 128),(R u63 Z3128 63),(R Z4157 u115 115)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1984 u55 55) u167 167),Z3813,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨Z275,(R u82 Z1331 82),(R u109 Z2361 109),Z3988⟩,⟨Z529,Z1500,Z2946,Z4077⟩,⟨Z735,(R u98 Z1737 98),(R (R Z3225 u125 125) u128 128),Z735⟩,⟨Z1021,Z2094,Z3907,Z1021⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u82 Z1121 82),Z2180,(R Z3934 u115 115)⟩,⟨(R (R (R Z351 u79 79) u87 87) u103 103),Z1398,Z2488,(R Z4021 u87 87)⟩,⟨Z601,Z1541,Z3016,(R (R Z4110 u103 103) u120 120)⟩,⟨Z793,(R u98 Z1840 98),(R u63 Z3272 63),Z793⟩⟩,⟨⟨(R u65 Z127 65),Z1222,Z2230,(R Z3955 u115 115)⟩,⟨(R u1 Z417 1),Z1429,(R (R Z2695 u115 115) u120 120),(R Z4041 u112 112)⟩,⟨Z650,Z1606,(R Z3094 u188 188),(R Z4139 u112 112)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1937 98),Z3635,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1282,(R (R (R u109 Z2323 109) u111 111) u125 125),(R Z3973 u79 79)⟩,⟨Z498,Z1466,(R Z2778 u53 53),(R Z4061 u120 120)⟩,⟨Z705,(R u34 (R u1 Z1668 1) 34),Z3183,Z4165⟩,⟨(R (R Z965 u87 87) u115 115),Z2019,Z3869,(R (R Z965 u87 87) u115 115)⟩⟩,⟨⟨Z288,Z1341,(R u109 Z2365 109),Z3995⟩,⟨Z541,Z1510,(R (R Z2959 u123 123) u125 125),Z4081⟩,⟨(R Z750 u143 143),(R u98 (R Z1745 u66 66) 98),(R u63 Z3232 63),(R Z750 u143 143)⟩,⟨Z1057,(R u109 Z2103 109),(R Z3914 u120 120),Z1057⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1155 u55 55) u151 151),(R Z2196 u171 171),Z3939⟩,⟨Z387,Z1403,(R u98 (R u82 Z2577 82) 98),(R Z4026 u87 87)⟩,⟨Z612,Z1547,(R u63 Z3024 63),(R Z4115 u112 112)⟩,⟨Z797,(R (R Z1877 u45 45) u53 53),Z3318,Z797⟩⟩,⟨⟨Z139,Z1235,Z2253,Z3960⟩,⟨(R u65 Z440 65),Z1436,(R u119 (R u117 Z2729 117) 119),(R Z4046 u120 120)⟩,⟨(R u109 Z654 109),(R Z1630 u160 160),Z3117,(R Z4146 u120 120)⟩,⟨(R u82 Z902 82),(R u98 Z1944 98),Z3661,(R u82 Z902 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1288,(R (R u109 Z2327 109) u125 125),(R Z3978 u79 79)⟩,⟨Z513,Z1481,(R Z2805 u120 120),Z4066⟩,⟨Z717,(R u98 (R u65 Z1694 65) 98),Z3187,Z717⟩,⟨(R u82 Z998 82),Z2031,(R Z3897 u79 79),(R u82 Z998 82)⟩⟩,⟨⟨Z300,(R Z1366 u155 155),(R u63 Z2388 63),(R Z4005 u115 115)⟩,⟨Z548,Z1527,(R (R Z2964 u123 123) u125 125),(R Z4092 u115 115)⟩,⟨Z780,Z1781,(R u63 Z3239 63),Z780⟩,⟨(R Z1070 u87 87),Z2117,Z3918,(R Z1070 u87 87)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1187,(R Z2218 u111 111),Z3944⟩,⟨Z395,Z1413,(R (R Z2615 u55 55) u179 179),(R Z4031 u87 87)⟩,⟨Z616,(R u63 Z1560 63),(R u63 Z3031 63),(R Z4120 u120 120)⟩,⟨Z820,(R u117 (R u109 Z1898 109) 117),Z3328,Z820⟩⟩,⟨⟨Z175,Z1262,Z2265,(R Z3964 u79 79)⟩,⟨(R u65 Z447 65),Z1440,(R u117 Z2736 117),Z4050⟩,⟨Z671,Z1649,(R Z3121 u123 123),Z4152⟩,⟨(R u82 Z909 82),Z1955,Z3756,(R u82 Z909 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1323 82),Z2342,Z3983⟩,⟨Z522,(R (R Z1496 u95 95) u125 125),(R (R Z2884 u55 55) u184 184),Z4072⟩,⟨Z721,(R u98 Z1731 98),Z3221,Z721⟩,⟨(R u82 Z1008 82),Z2064,Z3902,(R u82 Z1008 82)⟩⟩,⟨⟨Z314,Z1381,(R u63 Z2401 63),Z4011⟩,⟨(R Z560 u79 79),Z1532,Z2994,Z4098⟩,⟨Z784,(R u34 Z1802 34),(R (R u63 (R Z3247 u55 55) 63) u191 191),Z784⟩,⟨(R u82 Z1107 82),(R u98 Z2152 98),Z3923,(R u82 Z1107 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1115 82),(R u98 Z2161 98),Z3929⟩,⟨Z319,(R (R Z1393 u95 95) u123 123),(R Z2458 u176 176),(R Z4018 u87 87)⟩,⟨Z595,Z1538,Z3012,(R Z4106 u103 103)⟩,⟨Z790,(R u98 Z1836 98),(R u63 Z3269 63),Z790⟩⟩,⟨⟨(R u65 Z118 65),Z1197,Z2224,Z3950⟩,⟨Z403,Z1426,Z2652,Z4037⟩,⟨Z621,(R u63 Z1571 63),Z3079,(R (R Z4135 u112 112) u115 115)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1917 34),Z3517,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R Z190 u66 66),Z1274,(R u109 Z2309 109),(R (R Z3969 u79 79) u103 103)⟩,⟨Z486,Z1456,(R (R u117 Z2751 117) u125 125),Z4057⟩,⟨Z702,(R (R Z1657 u95 95) u128 128),(R u63 Z3137 63),(R Z4162 u120 120)⟩,⟨Z917,Z2011,Z3823,Z917⟩⟩,⟨⟨Z281,(R u82 Z1332 82),(R u109 Z2362 109),Z3992⟩,⟨Z530,Z1502,Z2947,Z4078⟩,⟨(R Z747 u143 143),(R u98 Z1739 98),(R (R Z3226 u125 125) u128 128),(R Z747 u143 143)⟩,⟨Z1023,(R u109 Z2096 109),(R Z3909 u112 112),Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1151 u55 55) u151 151),(R Z2191 u171 171),(R Z3936 u120 120)⟩,⟨(R (R (R Z352 u79 79) u87 87) u103 103),Z1399,(R Z2513 u53 53),(R (R Z4022 u87 87) u103 103)⟩,⟨Z604,Z1542,Z3017,(R Z4111 u103 103)⟩,⟨Z794,(R u98 Z1841 98),(R u63 Z3273 63),Z794⟩⟩,⟨⟨(R u65 Z128 65),Z1225,Z2233,(R Z3957 u120 120)⟩,⟨(R u1 Z421 1),Z1430,(R (R Z2696 u115 115) u120 120),Z4042⟩,⟨(R u109 Z651 109),Z1617,(R Z3096 u188 188),(R Z4140 u112 112)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1938 98),Z3637,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1285,(R (R u109 Z2324 109) u111 111),(R Z3974 u79 79)⟩,⟨(R Z507 u66 66),(R Z1470 u157 157),(R u117 Z2787 117),Z4062⟩,⟨Z714,(R u34 (R u1 Z1669 1) 34),Z3184,Z4166⟩,⟨(R (R Z966 u87 87) u115 115),Z2020,Z3870,(R (R Z966 u87 87) u115 115)⟩⟩,⟨⟨Z293,Z1349,Z2374,Z3996⟩,⟨Z542,Z1512,(R (R Z2960 u123 123) u125 125),Z4082⟩,⟨Z777,Z1746,(R u63 Z3233 63),Z777⟩,⟨(R u117 Z1058 117),Z2106,Z3915,(R u117 Z1058 117)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1182,Z2200,(R Z3940 u79 79)⟩,⟨Z388,Z1404,(R u98 (R u82 Z2583 82) 98),(R Z4027 u87 87)⟩,⟨Z613,Z1548,(R u63 Z3025 63),Z4116⟩,⟨Z814,(R u117 (R u109 Z1886 109) 117),Z3321,Z814⟩⟩,⟨⟨Z172,Z1236,Z2257,(R Z3961 u79 79)⟩,⟨(R u65 Z441 65),Z1437,(R u119 (R u117 Z2730 117) 119),Z4047⟩,⟨(R u109 Z663 109),(R Z1631 u160 160),(R (R Z3118 u123 123) u128 128),Z4147⟩,⟨(R u82 Z903 82),(R u98 Z1948 98),Z3665,(R u82 Z903 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1316 82),(R (R (R u109 Z2328 109) u111 111) u125 125),(R Z3979 u79 79)⟩,⟨Z517,Z1490,(R (R Z2880 u55 55) u184 184),(R Z4067 u103 103)⟩,⟨Z718,(R u98 (R u65 Z1695 65) 98),(R Z3200 u190 190),Z718⟩,⟨(R u82 Z999 82),(R (R (R Z2058 u103 103) u112 112) u120 120),Z3899,(R u82 Z999 82)⟩⟩,⟨⟨Z308,(R Z1367 u155 155),(R u63 Z2390 63),(R Z4006 u115 115)⟩,⟨Z554,Z1528,Z2965,(R Z4095 u120 120)⟩,⟨Z781,(R (R Z1795 u103 103) u115 115),(R u63 Z3240 63),Z781⟩,⟨(R u18 Z1081 18),(R u98 Z2145 98),(R Z3919 u79 79),(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1189,(R (R Z2219 u111 111) u123 123),Z3945⟩,⟨Z399,Z1421,(R (R Z2616 u55 55) u179 179),(R Z4032 u87 87)⟩,⟨Z617,(R u63 Z1562 63),(R u63 Z3035 63),Z4121⟩,⟨(R (R Z825 u79 79) u112 112),(R u34 Z1906 34),Z3488,(R (R Z825 u79 79) u112 112)⟩⟩,⟨⟨Z176,Z1265,Z2269,(R Z3965 u79 79)⟩,⟨(R u65 Z449 65),Z1441,(R u119 (R u117 Z2738 117) 119),Z4052⟩,⟨Z681,(R Z1653 u95 95),(R (R Z3122 u123 123) u128 128),(R (R Z4154 u115 115) u120 120)⟩,⟨(R u82 Z910 82),(R (R Z1979 u55 55) u167 167),Z3771,(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1325 82),Z2343,Z3984⟩,⟨Z524,(R (R Z1497 u95 95) u125 125),Z2912,(R Z4073 u115 115)⟩,⟨Z722,(R u98 Z1732 98),Z3222,Z722⟩,⟨(R u82 Z1009 82),(R Z2089 u45 45),Z3903,(R u82 Z1009 82)⟩⟩,⟨⟨Z315,(R (R Z1389 u95 95) u123 123),(R u63 Z2402 63),Z4012⟩,⟨(R Z564 u79 79),Z1533,Z2995,Z4100⟩,⟨Z785,(R u98 Z1826 98),(R u63 Z3265 63),Z785⟩,⟨(R u82 Z1108 82),(R u98 Z2154 98),Z3924,(R u82 Z1108 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1119 82),(R u98 Z2163 98),(R Z3931 u112 112)⟩,⟨Z320,Z1394,(R Z2459 u176 176),(R Z4019 u87 87)⟩,⟨Z598,Z1539,Z3013,(R Z4107 u103 103)⟩,⟨Z791,(R u98 Z1837 98),(R u63 Z3270 63),Z791⟩⟩,⟨⟨(R u65 Z125 65),Z1200,Z2228,(R Z3952 u112 112)⟩,⟨Z404,Z1427,Z2693,(R Z4038 u103 103)⟩,⟨Z630,(R u63 Z1572 63),(R Z3092 u188 188),(R (R Z4137 u112 112) u120 120)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1932 98),Z3613,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1277,(R u109 Z2311 109),(R Z3970 u79 79)⟩,⟨Z489,Z1457,Z2753,Z4058⟩,⟨Z703,(R u34 (R u1 Z1663 1) 34),(R (R Z3149 u45 45) u53 53),(R Z4163 u120 120)⟩,⟨Z935,Z2014,Z3854,Z935⟩⟩,⟨⟨Z282,(R u82 Z1334 82),(R u109 Z2363 109),(R Z3993 u103 103)⟩,⟨Z531,Z1503,Z2948,(R Z4079 u103 103)⟩,⟨(R Z748 u143 143),(R u98 Z1740 98),(R (R Z3227 u125 125) u128 128),(R Z748 u143 143)⟩,⟨Z1025,(R u109 Z2097 109),Z3911,Z1025⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1153 u55 55) u151 151),(R Z2193 u171 171),Z3937⟩,⟨Z353,Z1400,(R Z2538 u115 115),(R Z4023 u87 87)⟩,⟨Z605,Z1545,(R u63 Z3019 63),(R Z4112 u103 103)⟩,⟨Z795,Z1850,(R u63 Z3274 63),Z795⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1230 u87 87) u120 120),Z2242,Z3958⟩,⟨(R u65 Z434 65),Z1432,(R Z2699 u120 120),Z4043⟩,⟨Z652,(R Z1628 u160 160),Z3111,(R Z4142 u115 115)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1942 98),Z3639,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u1 Z211 1),Z1286,(R (R (R u109 Z2325 109) u111 111) u125 125),(R (R Z3975 u79 79) u115 115)⟩,⟨(R Z510 u66 66),Z1478,(R u117 Z2788 117),Z4063⟩,⟨Z715,(R u98 (R u65 Z1689 65) 98),Z3185,Z4167⟩,⟨(R (R Z969 u87 87) u115 115),Z2021,Z3895,(R (R Z969 u87 87) u115 115)⟩⟩,⟨⟨(R Z296 u66 66),(R Z1363 u155 155),Z2375,(R Z4000 u112 112)⟩,⟨Z546,Z1514,(R (R Z2961 u123 123) u125 125),(R Z4086 u112 112)⟩,⟨Z778,Z1751,(R u63 Z3236 63),Z778⟩,⟨(R u117 Z1059 117),(R u109 Z2109 109),Z3916,(R u117 Z1059 117)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1184,Z2211,Z3942⟩,⟨Z389,Z1407,(R u98 (R u82 Z2586 82) 98),(R (R Z4028 u87 87) u115 115)⟩,⟨Z614,Z1551,(R u63 Z3029 63),Z4117⟩,⟨Z815,(R u109 Z1887 109),Z3325,Z815⟩⟩,⟨⟨Z173,Z1247,Z2258,(R Z3962 u79 79)⟩,⟨(R u65 Z443 65),Z1438,(R u117 Z2732 117),Z4048⟩,⟨(R u109 Z664 109),Z1643,(R (R Z3119 u123 123) u128 128),Z4148⟩,⟨(R u82 Z906 82),(R u98 Z1949 98),Z3670,(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1319 82),Z2329,(R Z3980 u79 79)⟩,⟨Z518,(R Z1494 u95 95),(R (R Z2881 u55 55) u184 184),Z4068⟩,⟨Z719,(R u34 (R Z1729 u2 2) 34),(R Z3201 u190 190),Z719⟩,⟨(R u82 Z1000 82),(R (R (R Z2061 u103 103) u112 112) u120 120),(R Z3900 u87 87),(R u82 Z1000 82)⟩⟩,⟨⟨Z309,Z1369,(R u63 Z2392 63),(R Z4009 u120 120)⟩,⟨Z558,Z1529,Z2966,(R Z4096 u120 120)⟩,⟨Z782,(R (R Z1798 u103 103) u115 115),(R u63 Z3243 63),Z782⟩,⟨(R u18 Z1094 18),(R u98 Z2148 98),Z3921,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1190,(R (R Z2221 u111 111) u123 123),Z3946⟩,⟨Z400,Z1423,(R (R Z2619 u55 55) u179 179),(R Z4033 u87 87)⟩,⟨Z618,(R u63 Z1563 63),(R u63 Z3036 63),Z4122⟩,⟨(R (R Z826 u79 79) u112 112),(R u34 Z1910 34),Z3491,(R (R Z826 u79 79) u112 112)⟩⟩,⟨⟨Z184,Z1267,(R Z2271 u112 112),(R Z3966 u79 79)⟩,⟨(R u65 Z450 65),Z1444,(R u119 (R u117 Z2739 117) 119),(R Z4053 u103 103)⟩,⟨Z698,(R (R Z1654 u95 95) u128 128),(R Z3123 u128 128),(R Z4155 u115 115)⟩,⟨(R u82 Z912 82),(R (R Z1982 u55 55) u167 167),Z3773,(R u82 Z912 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1328 82),Z2344,Z3985⟩,⟨Z525,(R Z1498 u125 125),Z2919,(R Z4075 u120 120)⟩,⟨Z723,(R u98 Z1735 98),Z3223,Z723⟩,⟨(R u82 Z1011 82),(R u109 Z2091 109),Z3905,(R u82 Z1011 82)⟩⟩,⟨⟨Z316,(R (R Z1390 u95 95) u123 123),Z2446,Z4014⟩,⟨Z565,Z1534,Z2998,Z4102⟩,⟨Z786,(R u98 Z1827 98),(R u63 Z3266 63),Z786⟩,⟨(R u82 Z1109 82),(R u98 Z2157 98),Z3925,(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1120 82),Z2170,Z3933⟩,⟨(R (R (R Z350 u79 79) u87 87) u103 103),Z1395,(R Z2460 u176 176),(R Z4020 u87 87)⟩,⟨Z599,Z1540,Z3015,(R (R Z4108 u103 103) u115 115)⟩,⟨Z792,(R u98 Z1839 98),(R u63 Z3271 63),Z792⟩⟩,⟨⟨(R u65 Z126 65),Z1202,Z2229,Z3954⟩,⟨Z405,Z1428,(R (R Z2694 u115 115) u120 120),Z4039⟩,⟨Z632,(R u63 Z1573 63),(R Z3093 u188 188),(R Z4138 u112 112)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1936 98),Z3632,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨Z194,Z1280,(R u109 Z2320 109),(R (R Z3972 u79 79) u112 112)⟩,⟨Z497,Z1465,Z2767,(R Z4059 u115 115)⟩,⟨Z704,(R u34 (R u1 Z1666 1) 34),Z3177,(R Z4164 u120 120)⟩,⟨Z951,Z2016,Z3866,Z951⟩⟩,⟨⟨Z287,Z1337,(R u109 Z2364 109),(R Z3994 u103 103)⟩,⟨Z532,Z1504,Z2958,(R Z4080 u103 103)⟩,⟨(R Z749 u143 143),(R u98 Z1742 98),(R Z3228 u125 125),(R Z749 u143 143)⟩,⟨(R Z1048 u53 53),(R u109 Z2102 109),(R Z3912 u115 115),(R Z1048 u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1154 u55 55) u151 151),(R Z2195 u171 171),Z3938⟩,⟨Z382,Z1401,(R u34 (R u18 Z2551 18) 34),(R (R Z4025 u87 87) u112 112)⟩,⟨Z607,Z1546,(R u63 Z3023 63),(R Z4113 u103 103)⟩,⟨Z796,Z1852,Z3317,Z796⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1231 u87 87) u120 120),Z2252,Z3959⟩,⟨(R u65 Z437 65),Z1433,(R u119 (R u117 Z2727 117) 119),(R Z4044 u115 115)⟩,⟨(R u109 Z653 109),(R Z1629 u160 160),Z3112,(R Z4145 u120 120)⟩,⟨(R u82 Z901 82),(R u98 Z1943 98),Z3641,(R u82 Z901 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1287,(R (R (R u109 Z2326 109) u111 111) u125 125),(R (R Z3977 u79 79) u120 120)⟩,⟨Z512,Z1479,(R u117 Z2789 117),Z4064⟩,⟨Z716,(R u98 (R u65 Z1692 65) 98),Z3186,Z716⟩,⟨(R u82 Z997 82),Z2028,Z3896,(R u82 Z997 82)⟩⟩,⟨⟨(R Z298 u66 66),(R Z1364 u155 155),(R Z2381 u112 112),Z4004⟩,⟨Z547,Z1516,(R Z2963 u125 125),Z4090⟩,⟨Z779,Z1763,(R u63 Z3237 63),Z779⟩,⟨(R u117 Z1069 117),Z2114,Z3917,(R u117 Z1069 117)⟩⟩⟩,⟨⟨⟨Z88,Z1186,(R (R Z2217 u111 111) u123 123),(R Z3943 u87 87)⟩,⟨Z391,Z1412,(R u98 (R u82 Z2587 82) 98),(R (R Z4030 u87 87) u120 120)⟩,⟨Z615,(R u63 Z1557 63),(R u63 Z3030 63),(R Z4118 u115 115)⟩,⟨Z817,(R u117 Z1888 117),Z3327,Z817⟩⟩,⟨⟨Z174,Z1248,Z2259,(R (R Z3963 u79 79) u87 87)⟩,⟨(R u65 Z446 65),Z1439,(R u117 Z2733 117),Z4049⟩,⟨(R Z665 u79 79),Z1646,(R (R Z3120 u123 123) u128 128),Z4150⟩,⟨(R u82 Z907 82),(R u98 Z1950 98),Z3703,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1322 82),Z2341,(R Z3982 u87 87)⟩,⟨Z519,(R (R Z1495 u95 95) u125 125),(R (R Z2883 u55 55) u184 184),(R Z4070 u112 112)⟩,⟨Z720,(R u98 Z1730 98),Z3220,Z720⟩,⟨(R u82 Z1007 82),(R (R (R Z2062 u103 103) u112 112) u120 120),Z3901,(R u82 Z1007 82)⟩⟩,⟨⟨Z310,Z1370,(R u63 Z2399 63),(R Z4010 u120 120)⟩,⟨(R Z559 u79 79),Z1530,Z2992,Z4097⟩,⟨Z783,Z1799,(R u63 Z3246 63),Z783⟩,⟨(R u82 Z1103 82),(R u98 Z2151 98),(R Z3922 u87 87),(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1191,(R (R Z2222 u111 111) u123 123),Z3948⟩,⟨Z401,Z1424,(R (R Z2620 u55 55) u179 179),Z4034⟩,⟨Z619,(R u63 Z1568 63),(R u63 Z3037 63),Z4123⟩,⟨(R (R Z827 u79 79) u112 112),(R u34 Z1911 34),Z3495,(R (R Z827 u79 79) u112 112)⟩⟩,⟨⟨Z185,Z1268,(R Z2275 u112 112),(R Z3967 u79 79)⟩,⟨(R u65 Z452 65),Z1446,(R u119 (R u117 Z2742 117) 119),Z4054⟩,⟨Z700,(R (R Z1655 u95 95) u128 128),(R u63 Z3125 63),(R Z4156 u115 115)⟩,⟨(R u82 Z914 82),(R (R Z1983 u55 55) u167 167),Z3774,(R u82 Z914 82)⟩⟩,⟨⟨Z244,(R u82 Z1329 82),Z2345,Z3986⟩,⟨Z528,(R (R Z1499 u95 95) u125 125),(R Z2935 u185 185),Z4076⟩,⟨Z729,(R u98 Z1736 98),(R (R Z3224 u125 125) u128 128),Z729⟩,⟨(R u82 Z1012 82),Z2093,(R Z3906 u103 103),(R u82 Z1012 82)⟩⟩,⟨⟨Z317,(R Z1391 u123 123),Z2448,Z4016⟩,⟨Z593,Z1535,Z3003,(R Z4103 u103 103)⟩,⟨Z787,(R u98 Z1828 98),(R u63 Z3267 63),Z787⟩,⟨(R u82 Z1113 82),(R u98 Z2158 98),Z3927,(R u82 Z1113 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
