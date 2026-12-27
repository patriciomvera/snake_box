import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2576342 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 11677769774) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637749927) (lf 6241787981) (lf 62129856716849)) (node (node (lf 711647915559436422) (lf 16643981390) (lf 711647915559436422) (lf 711647915559436422)) (lf 7583703085) (lf 16443482325) (lf 8389615707)) (node (lf 7896026205551422750854) (lf 3825655861) (lf 68725987057749) (lf 3342661)) (node (lf 10671538318) (lf 4094042145) (lf 15638257831) (lf 123155772080156))) (node (node (node (lf 11208351879) (lf 15369420854) (lf 11208351879) (lf 11208351879)) (lf 129205167038635) (lf 61028197556295) (lf 64329148424243)) (node (node (lf 1204243) (lf 128657491050586) (lf 1204243) (lf 1204243)) (lf 1080961228892078224) (lf 66526426882133) (lf 4722929499901061201980)) (node (lf 972878684850651272) (lf 1116994424628740264) (lf 6510338139) (lf 3219847)) (node (lf 6509830173) (lf 11953940565911115726914) (lf 136905372803241) (lf 117658348077086))) (node (node (node (lf 10403029131) (lf 131953878499386) (lf 10403029131) (lf 10403029131)) (lf 11879686315) (lf 132505178579089) (lf 68727597867123)) (node (node (lf 1220629) (lf 16108003440) (lf 1220629) (lf 1220629)) (lf 8929061900174174208146) (lf 123709622509721) (lf 8658067553)) (node (lf 120407194820755) (lf 103366643826858) (lf 4722803383716452892704) (lf 131951059927056)) (node (lf 1384611) (lf 127007083520135) (lf 129207851638955) (lf 1597475))) (node (node (node (lf 112711552868493) (lf 16107724912) (lf 112711552868493) (lf 112711552868493)) (lf 97318524510375) (lf 133605361377491) (lf 1892535)) (node (node (lf 100615582834835) (lf 133057014022256) (lf 100615582834835) (lf 100615582834835)) (lf 9002857885867424759956) (lf 4501428942933745877018) (lf 3326245)) (node (lf 121506572181645) (lf 103916399665309) (lf 860261) (lf 126454038577176)) (node (lf 127005338443943) (lf 14027399305) (lf 1080994218402152652) (lf 16107044899)))) (node (node (node (node (lf 1597575) (lf 131953073193006) (lf 1597575) (lf 1597575)) (lf 12416524425) (lf 14027432139) (lf 4722875450107657584688)) (node (node (lf 114908697059469) (lf 14362124374) (lf 114908697059469) (lf 114908697059469)) (lf 91882494582086001678942224) (lf 52232641470487) (lf 8255332411)) (node (lf 101715094462613) (lf 66524279136281) (lf 68725987057693) (lf 3211625)) (node (lf 2214846493) (lf 576494841190809632) (lf 1044962122311188646) (lf 131951865233436))) (node (node (node (lf 13356032135) (lf 133053121708086) (lf 13356032135) (lf 13356032135)) (lf 129205167022219) (lf 4058707078016750108686) (lf 549502933931933746)) (node (node (lf 5570453523) (lf 14630748250) (lf 5570453523) (lf 5570453523)) (lf 63225878470707) (lf 66526426882121) (lf 1056879)) (node (lf 50031738724379) (lf 33539064487979) (lf 6376087639) (lf 10939924496)) (node (lf 6509830161) (lf 1679561) (lf 1925227) (lf 15369224222))) (node (node (node (lf 11476787339) (lf 639043) (lf 11476787339) (lf 11476787339)) (lf 15906250925) (lf 132506252353681) (lf 112434528969722038816768052)) (node (node (lf 99516339658901) (lf 16644874360) (lf 99516339658901) (lf 99516339658901)) (lf 4094107701) (lf 136904298930389) (lf 1056889)) (node (lf 120409073868947) (lf 102816283967642) (lf 15101296848) (lf 85772107743256)) (node (lf 1482921) (lf 1646665) (lf 1062978719843958954) (lf 1335374))) (node (node (node (lf 1171471) (lf 16644595832) (lf 1171471) (lf 1171471)) (lf 792729753094504590) (lf 8929188018558074372242) (lf 66528306077785)) (node (node (lf 118208171548823) (lf 16241361010) (lf 118208171548823) (lf 118208171548823)) (lf 279253966913847318) (lf 121510733439131) (lf 3309867)) (node (lf 990878240020267148) (lf 516155) (lf 1908965) (lf 136349643374616)) (node (lf 127005338427527) (lf 8560262142083443769480) (lf 7584211051) (lf 16643981347)))) (node (node (node (node (lf 1335443) (lf 102266795671606) (lf 1335443) (lf 1335443)) (lf 1400875) (lf 14832771277) (lf 132506990739664)) (node (node (lf 114910844559501) (lf 131955757547606) (lf 114910844559501) (lf 114910844559501)) (lf 132503030849705) (lf 423386199232135190) (lf 114248065300118170422165562)) (node (lf 119307280490633) (lf 8120639513) (lf 123709890977949) (lf 3309933)) (node (lf 2214846481) (lf 581699) (lf 66527500754985) (lf 10603487262))) (node (node (node (lf 92919001391241) (lf 12482887738) (lf 92919001391241) (lf 92919001391241)) (lf 8633913991695749628042) (lf 62127843434569) (lf 16443662547)) (node (node (lf 14161191059) (lf 131956428636256) (lf 14161191059) (lf 14161191059)) (lf 102816485367955) (lf 66526963769417) (lf 1007711)) (node (lf 102815008792731) (lf 4501284810151336230938) (lf 6376054815) (lf 13087408144)) (node (lf 417827) (lf 1876173) (lf 67627280851019) (lf 133051511095326))) (node (node (node (lf 13624500363) (lf 14630469699) (lf 13624500363) (lf 13624500363)) (lf 8707709976289488486540) (lf 63227757764691) (lf 2040051)) (node (node (lf 954862087519248530) (lf 131956831289446) (lf 954862087519248530) (lf 954862087519248530)) (lf 12685058227) (lf 123709622395033) (lf 3285391)) (node (lf 8043618171440365453450) (lf 4094124061) (lf 63229100089443) (lf 100065759117336)) (node (lf 1876149) (lf 7047094345) (lf 68726792478797) (lf 14631067738))) (node (node (node (lf 43433863667727) (lf 14630469710) (lf 43433863667727) (lf 43433863667727)) (lf 96218677297294) (lf 7852466261) (lf 576527280542384216)) (node (lf 100615985488019) (lf 12416639155) (lf 990912328639266970) (lf 3277107)) (node (lf 990895282651824268) (lf 4228341815) (lf 57731273252903) (lf 10940022812)) (node (lf 1384489) (lf 120410282221707) (lf 7449960551) (lf 100067235512366)))) (node (node (node (node (lf 2617434119) (lf 117659958689846) (lf 2617434119) (lf 2617434119)) (lf 102816082665643) (lf 14832738445) (lf 1085497268139327664)) (node (node (lf 7674638247921714299016) (lf 123159932829786) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 797232803100295312) (lf 14430134423) (lf 68727329366109)) (node (lf 972861642219094152) (lf 136901614297257) (lf 123709890863261) (lf 3309941)) (node (lf 2214830105) (lf 1630403) (lf 108807751488355205353373736) (lf 102265185058846))) (node (node (node (lf 900812294652502150) (lf 12483076154) (lf 900812294652502150) (lf 900812294652502150)) (lf 4094042157) (lf 62128917192781) (lf 16309182643)) (node (node (lf 12013756563) (lf 15435874405) (lf 12013756563) (lf 12013756563)) (lf 133602945163411) (lf 136903762043093) (lf 778303)) (node (lf 102814874558603) (lf 103916399648923) (lf 53332287299617) (lf 123154966773776)) (node (lf 1466531) (lf 47834058006599) (lf 4501501009324950503466) (lf 12214255651))) (node (node (node (lf 112709673787531) (lf 1876163) (lf 112709673787531) (lf 112709673787531)) (lf 4058562945784431853606) (lf 120410953392339) (lf 1990887)) (node (node (lf 47832447000599) (lf 131957099724906) (lf 47832447000599) (lf 47832447000599)) (lf 12416622741) (lf 9150562459341049888920) (lf 3195173)) (node (lf 86322065875085) (lf 8389107765) (lf 8929260084949279064226) (lf 117657945423896)) (node (lf 56628540203047) (lf 15638012103) (lf 110016382146554406048989228) (lf 1876131))) (node (node (node (lf 96216999387271) (lf 15435874382) (lf 96216999387271) (lf 96216999387271)) (lf 3288719377) (lf 14295916693) (lf 16712016089)) (node (lf 118209782210711) (lf 12282388647) (lf 1810525) (lf 3178821)) (node (lf 87421510402190) (lf 4228309023) (lf 495452590436827174) (lf 13087506460)) (node (lf 7046897705) (lf 981896882577490058) (lf 7449927727) (lf 11677581358))))) (node (node (node (node (node (lf 1138823) (lf 15369355310) (lf 1138823) (lf 1138823)) (lf 12416589993) (lf 7315529805) (lf 4722875450107926216784)) (node (node (lf 783705509597364358) (lf 1015886) (lf 783705509597364358) (lf 783705509597364358)) (lf 3288670225) (lf 14832803989) (lf 8389615675)) (node (lf 1253401) (lf 3825655849) (lf 53332555767837) (lf 3162451)) (node (lf 87421510402190) (lf 3825606689) (lf 15504007367) (lf 15369207836))) (node (node (node (lf 13355835527) (lf 126456051843126) (lf 13355835527) (lf 13355835527)) (lf 102816082649227) (lf 4058707078566841499718) (lf 67627683307571)) (node (node (lf 1812127763) (lf 131956025983066) (lf 1812127763) (lf 1812127763)) (lf 1466419) (lf 53332287348809) (lf 4722929499900524331068)) (node (lf 1269787) (lf 1116994424628740248) (lf 6510338135) (lf 83572547584016)) (node (lf 2214797329) (lf 1646787) (lf 132506789159081) (lf 119857371365406))) (node (node (node (lf 11476770955) (lf 133053390143546) (lf 11476770955) (lf 11476770955)) (lf 12684992683) (lf 132506252353737) (lf 66528306159669)) (node (node (lf 86321931657363) (lf 16241279077) (lf 86321931657363) (lf 86321931657363)) (lf 1482805) (lf 136903762043081) (lf 1056893)) (node (lf 102815008776331) (lf 103366643826842) (lf 123709890961617) (lf 133050571571216)) (node (lf 1417379) (lf 1035945575462789314) (lf 129758144512202) (lf 1335363))) (node (node (node (lf 112711552966797) (lf 16241279043) (lf 112711552966797) (lf 112711552966797)) (lf 97318524510351) (lf 120410953375891) (lf 1761463)) (node (node (lf 118207768879251) (lf 136355548954736) (lf 118207768879251) (lf 118207768879251)) (lf 1499191) (lf 4501428942933745811482) (lf 3162407)) (node (lf 121508719730837) (lf 103916399599773) (lf 893029) (lf 128653061865496)) (node (lf 100616656707719) (lf 15638143177) (lf 1080994218402152620) (lf 16107462768)))) (node (node (node (node (lf 1204363) (lf 133052584837166) (lf 1204363) (lf 1204363)) (lf 15637881001) (lf 14832738507) (lf 132507057856721)) (node (node (lf 114908697059465) (lf 15369683030) (lf 114908697059465) (lf 114908697059465)) (lf 97318524526737) (lf 423386749323591750) (lf 8255266907)) (node (lf 119307280507029) (lf 3825639449) (lf 68725718491165) (lf 3309929)) (node (lf 53328528793629) (lf 576494840922374176) (lf 1908841) (lf 133051376877596))) (node (node (node (lf 7305658333200028598407) (lf 136351656640566) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 6862972516324592599178) (lf 1712209) (lf 549502933931802674)) (node (node (lf 10134659219) (lf 15369764960) (lf 10134659219) (lf 10134659219)) (lf 92484965266054652776169490) (lf 66526426882073) (lf 1056863)) (node (lf 50031738740763) (lf 33539064487963) (lf 6376087631) (lf 95667175669776)) (node (lf 1335331) (lf 1745097) (lf 61030211084387) (lf 126454441230366))) (node (node (node (lf 13624270987) (lf 1597518) (lf 13624270987) (lf 13624270987)) (lf 12684992653) (lf 1008921229187940496) (lf 112434676543674628493180980)) (node (node (lf 117108525703317) (lf 1015909) (lf 117108525703317) (lf 117108525703317)) (lf 3825639445) (lf 123709622493337) (lf 8657969249)) (node (lf 120409073868939) (lf 1548349) (lf 15101264080) (lf 86871619387416)) (node (lf 1876137) (lf 5436416071) (lf 129207784521898) (lf 14362001443))) (node (node (node (lf 25840603766799) (lf 1015875) (lf 25840603766799) (lf 25840603766799)) (lf 96768768688294) (lf 8929206032956583854226) (lf 66528306077753)) (node (node (lf 100615582834823) (lf 16644014200) (lf 100615582834823) (lf 100615582834823)) (lf 279253416822489110) (lf 121510733373595) (lf 3211569)) (node (lf 990895282651873428) (lf 516151) (lf 1941733) (lf 10201563160)) (node (lf 6715398561535624495238) (lf 1663051) (lf 7584211047) (lf 16644333688)))) (node (node (node (node (lf 1597587) (lf 12214362166) (lf 1597587) (lf 1597587)) (lf 58827831877675) (lf 15906513101) (lf 132506990739632)) (node (node (lf 114910844559497) (lf 133055269191766) (lf 114910844559497) (lf 114910844559497)) (lf 132503030849681) (lf 14564384979) (lf 68727732084829)) (node (lf 119309428007061) (lf 101717107974297) (lf 121510733455517) (lf 3342701)) (node (lf 53328528793617) (lf 614467) (lf 66528037642313) (lf 10940039198))) (node (node (node (lf 110511187435657) (lf 117660227125306) (lf 110511187435657) (lf 110511187435657)) (lf 1417261) (lf 62128917192783) (lf 16443662515)) (node (node (lf 10403111059) (lf 133055940280416) (lf 10403111059) (lf 10403111059)) (lf 133603213615283) (lf 53332287234073) (lf 1007679)) (node (lf 120407194837147) (lf 4501284810151336165402) (lf 6375989279) (lf 9664315408)) (node (lf 811043) (lf 1876181) (lf 61030076801067) (lf 136350046027806))) (node (node (node (lf 7453250302387237781643) (lf 14631329882) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1433647) (lf 63228026200147) (lf 2040039)) (node (node (lf 1237015) (lf 133056342933606) (lf 1237015) (lf 1237015)) (lf 12148170901) (lf 136904298930329) (lf 3293443)) (node (lf 1286173) (lf 8389107771) (lf 106994141370980030466244642) (lf 102264782405656)) (node (lf 1026919682631073954) (lf 7047159881) (lf 68726792478765) (lf 15033172003))) (node (node (node (lf 87420906365067) (lf 15033172046) (lf 87420906365067) (lf 87420906365067)) (lf 1450033) (lf 5973385237) (lf 576527280542384184)) (node (lf 118208171532435) (lf 101717107859607) (lf 120960977617050) (lf 3326259)) (node (lf 1302559) (lf 4228341807) (lf 495453140528414790) (lf 95667980976156)) (node (lf 3288670247) (lf 129206375243915) (lf 7449960527) (lf 102266258800686)))) (node (node (node (node (lf 9597689991) (lf 119858981978166) (lf 9597689991) (lf 9597689991)) (lf 96218878664843) (lf 15906480269) (lf 1990771)) (node (node (lf 936845489248256140) (lf 14630559834) (lf 936845489248256140) (lf 936845489248256140)) (lf 1080961229026328744) (lf 972895731106496662) (lf 68726792364093)) (node (lf 972878684850667668) (lf 136901614297241) (lf 1008927827197329612) (lf 3252619)) (node (lf 53328528777241) (lf 1663171) (lf 136905372803303) (lf 10603749406))) (node (node (node (lf 900812294652559497) (lf 15369453626) (lf 900812294652559497) (lf 900812294652559497)) (lf 3288702989) (lf 62128917192721) (lf 133605898215603)) (node (node (lf 14161240211) (lf 15436914790) (lf 14161240211) (lf 14161240211)) (lf 133603213598867) (lf 119311441764505) (lf 576527829895462974)) (node (lf 120407060603019) (lf 103916399583387) (lf 4722803383716721393744) (lf 15369109520)) (node (lf 1859747) (lf 56630687948871) (lf 4501501008774590709802) (lf 12215148598))) (node (node (node (lf 112710479093899) (lf 15435874371) (lf 112710479093899) (lf 112710479093899)) (lf 4058562945784431853582) (lf 118211795902611) (lf 1990871)) (node (node (lf 47832447049751) (lf 133056611369066) (lf 47832447049751) (lf 47832447049751)) (lf 16443187381) (lf 1794139) (lf 3227941)) (node (lf 103914386186389) (lf 8389107757) (lf 8929278099347788546210) (lf 119856968712216)) (node (lf 88859811084653856798556166) (lf 13490512009) (lf 110016824881924623227781164) (lf 15435874339))) (node (node (node (lf 96217938927759) (lf 15704342606) (lf 96217938927759) (lf 96217938927759)) (lf 7583703087) (lf 14832836821) (lf 1121530463204868280)) (node (lf 118209782145159) (lf 12282388631) (lf 68725987057755) (lf 3195205)) (node (lf 87421510402190) (lf 4228243487) (lf 128108608643271) (lf 10469621788)) (node (lf 11879653543) (lf 1053954476615417994) (lf 7449731119) (lf 117659421818926))))) (node (node (node (node (node (lf 1204359) (lf 126455514972206) (lf 1204359) (lf 1204359)) (lf 11879653513) (lf 5436448781) (lf 4722875450107926216752)) (node (node (lf 1187857) (lf 119861129461846) (lf 1187857) (lf 1187857)) (lf 7583703081) (lf 9003002018649834406036) (lf 8255332459)) (node (lf 3246879176145877778452) (lf 3825655833) (lf 68725987057741) (lf 3318163)) (node (lf 18144022470681) (lf 576494841190875184) (lf 15504007335) (lf 126454307012636))) (node (node (node (lf 11208417415) (lf 128655075131446) (lf 11208417415) (lf 11208417415)) (lf 129205167055019) (lf 4058707078566841499662) (lf 63228563054643)) (node (node (lf 3422740499) (lf 133055537627226) (lf 3422740499) (lf 3422740499)) (lf 63225610018867) (lf 66526963769431) (lf 4722929496601989447740)) (node (lf 32437673631771) (lf 1116994424628641944) (lf 6510338127) (lf 85771570872336)) (node (lf 53328528744465) (lf 1679555) (lf 9150634525732254580904) (lf 123155906297886))) (node (node (node (lf 13624254603) (lf 136351925076026) (lf 13624254603) (lf 13624254603)) (lf 15906218155) (lf 123709085524113) (lf 68727597867093)) (node (node (lf 99516071190675) (lf 16242221170) (lf 99516071190675) (lf 99516071190675)) (lf 4094074931) (lf 119311441666201) (lf 8658034801)) (node (lf 120407194820747) (lf 103366643761306) (lf 123709823844560) (lf 136349106503696)) (node (lf 1482915) (lf 963880284776317062) (lf 129758144512170) (lf 1597603))) (node (node (node (lf 918828891648401546) (lf 16241942642) (lf 918828891648401546) (lf 918828891648401546)) (lf 97318524477583) (lf 133605361344659) (lf 1117025763931635894)) (node (node (lf 87421443301511) (lf 16107143280) (lf 87421443301511) (lf 87421443301511)) (lf 279253966913945638) (lf 4501428942383386017818) (lf 3211559)) (node (lf 121508719730829) (lf 103916332548268) (lf 958565) (lf 131951596797976)) (node (lf 100617059360903) (lf 14564270217) (lf 1067481769849749676) (lf 16241279011)))) (node (node (node (node (lf 1335435) (lf 136351119769646) (lf 1335435) (lf 1335435)) (lf 15637749897) (lf 15906480331) (lf 132507057856689)) (node (node (lf 114910844559503) (lf 126458199326806) (lf 114910844559503) (lf 114910844559503)) (lf 132503030849709) (lf 423386749323591702) (lf 8255266875)) (node (lf 101715094462601) (lf 8120639541) (lf 123709890978005) (lf 3342697)) (node (lf 2214846489) (lf 576493741410746400) (lf 66528037642343) (lf 136349911810076))) (node (node (node (lf 84122371432583) (lf 12214829110) (lf 84122371432583) (lf 84122371432583)) (lf 8633859947400709554314) (lf 53331750412365) (lf 549502383035138098)) (node (node (lf 10403094675) (lf 126458870415456) (lf 10403094675) (lf 10403094675)) (lf 92487031319405306755432466) (lf 66526963769429) (lf 1056831)) (node (lf 87421711769747) (lf 67624059232307) (lf 6376087583) (lf 100065222246416)) (node (lf 319523) (lf 1876169) (lf 61030211084363) (lf 128653464518686))) (node (node (node (lf 11476885643) (lf 14362001475) (lf 11476885643) (lf 11476885643)) (lf 15906349229) (lf 1080978823225868432) (lf 1117027414004498612)) (node (node (lf 117110136348821) (lf 1876092) (lf 117110136348821) (lf 117110136348821)) (lf 7852236853) (lf 136903762026649) (lf 1056881)) (node (lf 6862900449933387776138) (lf 4094124085) (lf 123709823844560) (lf 10939990040)) (node (lf 1482925) (lf 5973286983) (lf 1941613) (lf 14362632278))) (node (node (node (lf 43432789811215) (lf 1597564) (lf 43432789811215) (lf 43432789811215)) (lf 96768768688270) (lf 1744981) (lf 66528305946681)) (node (lf 118207768879239) (lf 101717107957927) (lf 120410684874907) (lf 3244337)) (node (lf 990895282651873420) (lf 516143) (lf 2007269) (lf 86871887822876)) (node (lf 8486285992611741450374) (lf 58829979639883) (lf 7584211023) (lf 1015843)))) (node (node (node (node (lf 873787397950750854) (lf 13087719478) (lf 873787397950750854) (lf 873787397950750854)) (lf 58827831894059) (lf 14027432077) (lf 132506990543024)) (node (node (lf 792713258540826760) (lf 136353804124246) (lf 792713258540826760) (lf 792713258540826760)) (lf 132503030833297) (lf 119311441748119) (lf 68727732084797)) (node (lf 119309428007049) (lf 136901614297269) (lf 121510733389981) (lf 3285391)) (node (lf 6509830175) (lf 680003) (lf 66528037642281) (lf 95668115193886))) (node (node (node (lf 110512261177481) (lf 119859250413626) (lf 110512261177481) (lf 110512261177481)) (lf 3288703019) (lf 53331750412305) (lf 16309313747)) (node (node (lf 12013723795) (lf 136354475212896) (lf 12013723795) (lf 12013723795)) (lf 102816619585683) (lf 66526963769369) (lf 909407)) (node (lf 102814874558611) (lf 4501284809600976371738) (lf 1843297) (lf 117657408552976)) (node (lf 1368227) (lf 1026937276964864194) (lf 4501501009324950700106) (lf 10604216350))) (node (node (node (lf 86321394720907) (lf 15033983072) (lf 86321394720907) (lf 86321394720907)) (lf 61026184060967) (lf 63228026216531) (lf 2040023)) (node (node (lf 30238650343447) (lf 136354877866086) (lf 30238650343447) (lf 30238650343447)) (lf 16443154611) (lf 136903761928345) (lf 3350935)) (node (lf 3394471143134332141588) (lf 68723570860061) (lf 133606435250403) (lf 13087473688)) (node (lf 1368103) (lf 14027399367) (lf 68727060930637) (lf 15033720928))) (node (node (node (lf 96216999387275) (lf 827470) (lf 96216999387275) (lf 96216999387275)) (lf 3288719405) (lf 14564368595) (lf 576527280542253112)) (node (lf 100615985488007) (lf 12416639143) (lf 120960977551514) (lf 3277117)) (node (lf 18144022454287) (lf 4228341791) (lf 495453140528414758) (lf 100066027552796)) (node (lf 3825606697) (lf 129207314768011) (lf 7449960495) (lf 11677491246)))) (node (node (node (node (lf 11208302727) (lf 123157516910646) (lf 11208302727) (lf 11208302727)) (lf 129204361732267) (lf 61028331806795) (lf 67627817787443)) (node (node (lf 936845489248256136) (lf 15369715802) (lf 936845489248256136) (lf 936845489248256136)) (lf 1080961229026328720) (lf 1777753) (lf 4722929499901061333084)) (node (lf 7969822186296669536392) (lf 136901614280857) (lf 995415378645057692) (lf 3162491)) (node (lf 2214830097) (lf 1728707) (lf 132506789404873) (lf 13087522846))) (node (node (node (lf 2885902347) (lf 126456320278586) (lf 2885902347) (lf 2885902347)) (lf 7315267629) (lf 132506252353741) (lf 1099011914909499570)) (node (node (lf 14161436819) (lf 15705350250) (lf 14161436819) (lf 14161436819)) (lf 8929061901273753084066) (lf 123709622509769) (lf 8658067577)) (node (lf 120409073885339) (lf 102816351084699) (lf 4722803383716721393696) (lf 126453501706256)) (node (lf 434221) (lf 127008023060679) (lf 130307900334283) (lf 12482723875))) (node (node (node (lf 95118293082253) (lf 15436636262) (lf 95118293082253) (lf 95118293082253)) (lf 4058562945784431820814) (lf 133605361361107) (lf 1990839)) (node (node (lf 47832446984199) (lf 136355146301546) (lf 47832446984199) (lf 47832446984199)) (lf 12685058197) (lf 51133398278171) (lf 3260709)) (node (lf 121506572230805) (lf 8389107741) (lf 1876069) (lf 123155503644696)) (node (lf 100617059377319) (lf 14564335817) (lf 132507057873101) (lf 15436374118))) (node (node (node (lf 96217938911371) (lf 16107044942) (lf 96217938911371) (lf 96217938911371)) (lf 62125695688721) (lf 16443449557) (lf 8389615731)) (node (lf 7895918115861830975622) (lf 828762948696850582) (lf 53332555816989) (lf 3227973)) (node (lf 10671571094) (lf 4228358201) (lf 128108608643239) (lf 117658213859356)) (node (lf 12416524455) (lf 1053962173196812426) (lf 1974385) (lf 119858445107246))))) (node (node (node (node (node (lf 1335431) (lf 128654538260526) (lf 1335431) (lf 1335431)) (lf 15637815465) (lf 7315628109) (lf 4722875450107926020144)) (node (node (lf 79724190736521) (lf 123159664394326) (lf 79724190736521) (lf 79724190736521)) (lf 7583703057) (lf 1761367) (lf 8255332443)) (node (lf 84122774184073) (lf 8120639543) (lf 53332555702301) (lf 3162467)) (node (lf 18144022470673) (lf 576494841190875168) (lf 15503777959) (lf 128653330300956))) (node (node (node (lf 13355901063) (lf 131953610063926) (lf 13355901063) (lf 13355901063)) (lf 129204361715851) (lf 4058707078566841466894) (lf 549502933931933778)) (node (node (lf 5570224147) (lf 136354072559706) (lf 5570224147) (lf 5570224147)) (lf 63225878454323) (lf 53332287348761) (lf 1056891)) (node (lf 50029859676187) (lf 1531963) (lf 6510338079) (lf 86871082516496)) (node (lf 6509830169) (lf 1745091) (lf 9150666052578913616040) (lf 10604027934))) (node (node (node (lf 10403045515) (lf 12483264570) (lf 10403045515) (lf 10403045515)) (lf 12685025453) (lf 132505178546321) (lf 68727597867061)) (node (node (lf 117108257235091) (lf 16643981413) (lf 117108257235091) (lf 117108257235091)) (lf 7852171315) (lf 136903762043033) (lf 8658034785)) (node (lf 120409073901723) (lf 846779546229620890) (lf 15101296856) (lf 9664692240)) (node (lf 1417385) (lf 1035937878814244998) (lf 129758144315562) (lf 639011))) (node (node (node (lf 918828892453707914) (lf 16643981379) (lf 918828892453707914) (lf 918828892453707914)) (lf 96218744414351) (lf 8043744303020015894674) (lf 2039929)) (node (node (lf 100615985504407) (lf 136355683172466) (lf 100615985504407) (lf 100615985504407)) (lf 279253966913945622) (lf 121510733439179) (lf 3244331)) (node (lf 846763051944411276) (lf 103915929829532) (lf 1876195) (lf 133051108442136)) (node (lf 127005875364007) (lf 15638012041) (lf 1080994217999302828) (lf 16241680498)))) (node (node (node (node (lf 1597579) (lf 11677958190) (lf 1597579) (lf 1597579)) (lf 8560118009301034123400) (lf 13758980237) (lf 132507057660081)) (node (node (lf 114908697043081) (lf 128657222615126) (lf 114908697043081) (lf 114908697043081)) (lf 97318524493969) (lf 423386749323493398) (lf 8255135803)) (node (lf 119309428007063) (lf 8120639529) (lf 123709890977997) (lf 3244397)) (node (lf 53328528793625) (lf 1597507) (lf 66527500755017) (lf 10469998620))) (node (node (node (lf 110511187370119) (lf 13087752250) (lf 110511187370119) (lf 110511187370119)) (lf 8633913990596238000266) (lf 53331750412361) (lf 16443662563)) (node (node (lf 12013707411) (lf 128657893703776) (lf 12013707411) (lf 12013707411)) (lf 102816619602099) (lf 53332287332377) (lf 1007727)) (node (lf 87421711769739) (lf 4501284810151336230954) (lf 6376054863) (lf 102264245534736)) (node (lf 352291) (lf 1745101) (lf 59930565173323) (lf 131951999451166))) (node (node (node (lf 13624369291) (lf 14362894422) (lf 13624369291) (lf 13624369291)) (lf 15906218125) (lf 1728595) (lf 1117027413064843444)) (node (node (lf 954862087250813074) (lf 128658296356966) (lf 954862087250813074) (lf 954862087250813074)) (lf 12416622771) (lf 136904298930377) (lf 1056865)) (node (lf 8043492070650799079562) (lf 4094124077) (lf 1859683) (lf 95667712540696)) (node (lf 1876141) (lf 5973352521) (lf 68727060930667) (lf 14630469667))) (node (node (node (lf 43433863553039) (lf 14362001486) (lf 43433863553039) (lf 43433863553039)) (lf 96768768655502) (lf 6241853525) (lf 66527500640313)) (node (lf 118209782161559) (lf 101717107957911) (lf 120960977617098) (lf 3162419)) (node (lf 8117414155484147122316) (lf 516127) (lf 1892455) (lf 10469269532)) (node (lf 8486322021408760414342) (lf 129207314784459) (lf 7584210991) (lf 1335420)))) (node (node (node (node (lf 1105927) (lf 12214452278) (lf 1105927) (lf 1105927)) (lf 90068884478223274941366282) (lf 15906611405) (lf 132506722107568)) (node (node (lf 936828446616682632) (lf 14362312790) (lf 936828446616682632) (lf 936828446616682632)) (lf 132503030800529) (lf 14564384919) (lf 68727731888189)) (node (lf 828746454143238280) (lf 101717107875993) (lf 123709890928797) (lf 3277173)) (node (lf 18143888220177) (lf 811075) (lf 108807456308923179341512744) (lf 100066161770526))) (node (node (node (lf 900812294115631238) (lf 123157785346106) (lf 900812294115631238) (lf 900812294115631238)) (lf 7315234859) (lf 62127843434513) (lf 16309313715)) (node (node (lf 14161207443) (lf 15033401440) (lf 14161207443) (lf 14161207443)) (lf 133603213631667) (lf 123709622509781) (lf 909375)) (node (lf 120407060603027) (lf 103916399648939) (lf 53332555800609) (lf 119856431841296)) (node (lf 1400995) (lf 1630279) (lf 4501501009324950700074) (lf 11678277678))) (node (node (node (lf 95117487743115) (lf 1876035) (lf 95117487743115) (lf 95117487743115)) (lf 61026184060943) (lf 102158438020455122562727954) (lf 2039991)) (node (node (lf 47830836387863) (lf 15436054630) (lf 47830836387863) (lf 47830836387863)) (lf 12685090997) (lf 9150593986187843240136) (lf 3178789)) (node (lf 3394471143134332141580) (lf 4094074909) (lf 8634112179769926238370) (lf 10201186328)) (node (lf 56628540153895) (lf 14564270279) (lf 68727060930605) (lf 1876003))) (node (node (node (lf 87420906365063) (lf 1876046) (lf 87420906365063) (lf 87420906365063)) (lf 3288719401) (lf 14832804051) (lf 576527279736946744)) (node (lf 118208171532423) (lf 100617327796375) (lf 120410617757850) (lf 3350935)) (node (lf 87421577519247) (lf 4228309039) (lf 495453140528185382) (lf 102265050841116)) (node (lf 7046832169) (lf 1053962173263995074) (lf 7449927759) (lf 13087653934)))) (node (node (node (node (lf 10134610055) (lf 12214640694) (lf 10134610055) (lf 10134610055)) (lf 102815948431499) (lf 61028331806791) (lf 64329148555347)) (node (node (lf 936845489248239752) (lf 126458467762266) (lf 936845489248239752) (lf 936845489248239752)) (lf 1080961229026295952) (lf 53332287348821) (lf 4722929499901061333052)) (node (lf 972878684850667656) (lf 136901614182553) (lf 1008927826794610844) (lf 3187075)) (node (lf 53328528777233) (lf 1859779) (lf 132506789404841) (lf 10603839518))) (node (node (node (lf 9597722763) (lf 128655343566906) (lf 9597722763) (lf 9597722763)) (lf 7315365933) (lf 123709085556881) (lf 2007157)) (node (node (lf 7748434236364146507923) (lf 16107044965) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8929043885775664726162) (lf 136904298930391) (lf 8658067569)) (node (lf 102815008776339) (lf 846779546229620890) (lf 4722803383716721328160) (lf 128652524994576)) (node (lf 10773348927599370633250) (lf 118210990497927) (lf 130307900137643) (lf 12483584058))) (node (node (node (lf 112710479126669) (lf 15705071722) (lf 112710479126669) (lf 112710479126669)) (lf 4058562945234340462606) (lf 120410819158163) (lf 1892567)) (node (node (lf 87421443301523) (lf 15704490090) (lf 87421443301523) (lf 87421443301523)) (lf 16443220149) (lf 4501428942933745877066) (lf 3309861)) (node (lf 121508719730843) (lf 95509714816837451367415836) (lf 827491) (lf 15369175064)) (node (lf 96218610196615) (lf 15638077641) (lf 132507057873069) (lf 15704809578))) (node (node (node (lf 96217938911367) (lf 16241279054) (lf 96217938911367) (lf 96217938911367)) (lf 3288702993) (lf 14564368533) (lf 8389615723)) (node (lf 7896026202252887867526) (lf 1515577) (lf 68725718605853) (lf 3293509)) (node (lf 10671571086) (lf 4094107697) (lf 15638257863) (lf 119857237147676)) (node (lf 11342766217) (lf 6241755211) (lf 62129856946225) (lf 123156980039726))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23b6143827b0e55 0x10cc2f685250845 0x17ac2f6887891df 0x23ce1ee83b491e3) (w 0x23d646885ef1009 0x23d42f585f91011 0x23de035825a91eb 0x15e247cc2790715)) (q (w 0x163445a48fb83b2 0x12d43b048fd915a 0x22c425a876491ff 0x23fc456490191c6) (w 0xa1c1c548ff91aa 0x241609183429207 0x19c2483c4c50769 0xdac3f849098b1a))) (q (q (w 0xc441c5490b86da 0x243e2938540921b 0x17ac35d4911832a 0xdac18382e49227) (w 0xe6c1cf85c2922b 0x7c0258014922f 0x246e20488f29233 0x9c248ec1a90a81)) (q (w 0xadc1a0491f844a 0x248e13d838a9243 0x5fa492c3510f11 0x1e62493c1810166) (w 0x19c2494c795044a 0x1a3441a492b8b16 0xdac408492d8d16 0x17c4468492f86d2)))) (q (q (q (w 0x85412d49318bd2 0x6540c887389267 0x24de1b487f2926b 0x12942a0493986da) (w 0x24f633786089277 0x24fe0dc82bb0029 0x60a377c71f0ddd 0xd4c1c2494181f2)) (q (w 0x251616d864e9287 0xdcc4a3c27b04b1 0x25262c6857686e7 0x1af44a5c58d0ced) (w 0x9b402585c6929b 0x253e10e828d0bbe 0xe1a482c34b1209 0x1b040ca895186a6))) (q (q (w 0x152423a891a92a7 0x255627a84f30a8e 0x152a4abc36f0711 0x3a40c0495989a2) (w 0x2576074817c92b7 0x20624afc7950ff6 0x25860be80e701d2 0x258e42787cd0029)) (q (w 0x3a408c496580fa 0x1f400a49678982 0x1fc440a87bb12d3 0x21b44b4880e92d7) (w 0xda41c449698fde 0x25be221854a92db 0x524b8c5270a7d 0x211a4b9c1370276))))) (q (q (q (q (w 0x22da4bac8350d02 0x25cc41a49778d86 0x524b9c82f0f7e 0x4e43e8c8530fa2) (w 0x25ce4b9813d026a 0x25e63f7886d0029 0x25ee3ea88550029 0x1efe41787bf0029)) (q (w 0x1c024bec12d025e 0x25fe37083a10daa 0x2212483c4bb120d 0x21ba4c0c52b0a5e) (w 0x221a4c1c8730a46 0x260c4c2c5250a5e 0x1e7c298886e930f 0x3c009814c9313))) (q (q (w 0x14cc29787a0829b 0x1f6400a49899312 0x524c5c3b50fb3 0x22144c6c141028a) (w 0x14ac297884f0f9a 0xe6c1ce84ee931f 0x20543dd80149323 0x206418388949327)) (q (w 0x2064252882a932b 0xc1c45a4997903a 0x50c00a4999903a 0x267633e86a09337) (w 0x1b7415686d10de1 0x222c3e681d28da3 0x1be637c83a0933f 0x1fbe46687ef03a5)))) (q (q (q (w 0x26863d785ed0f3d 0x1b560df86d50dc1 0xb2e1d082cb0e02 0x13ca370c36b0f2d) (w 0x1f40bf49a3816e 0x269e06f817c934b 0x213c4cd49a9827e 0x1341a047cd8f9a)) (q (w 0x1eec4d480149337 0x60a3ddc811102a 0x1f43fc49ab828e 0x50c09f87d0935b) (w 0x89413549af828e 0x26ce03e81829363 0xdac40b49b58286 0x50c09f8014936f))) (q (q (w 0x26ee11285c69373 0x5f24dec36b1039 0x148c29f49bf8282 0x270e35e87b49383) (w 0x22d24e2c45509c1 0x3424e3c6c50d96 0x272616e848302c6 0x24b441f868f1141)) (q (w 0x21742f58860925b 0x1ebc2f487ac9397 0x273e0f38270939b 0x27463d585f70f3d) (w 0x274e4698455113d 0x27563cf85f30f59 0x275e1a983510f1d 0x203a4ecc67d0d75)))))) (q (q (q (q (q (w 0x237a4edc77306ba 0x1e524eec78706ba 0x22024efc36f06da 0xe2a4f0c7b30a66) (w 0x1fdc00a49e386de 0x57406849e58f6e 0x22324f3c0ad0906 0x524f4c86f0bee)) (q (w 0x1eb24f5c84b0f92 0x3424f6c7b10aa2 0x88c13649ef85a6 0x27ce1bd825c93e3) (w 0x16920f6c1b503d9 0x27d630a861307be 0x27de2f885eb11b1 0x20f43d581250f09))) (q (q (w 0x22c436388e293f3 0xecc26b49c7938e 0xf8c30b44d7875a 0x17d440449fb87ba) (w 0x17a440349fd91b2 0x20324fec9fd0bde 0x22ba4ffc7fb094a 0x2262500c7ff0bea)) (q (w 0x280e3c088b709fe 0x28162b584130bcd 0xba2503c6410ce9 0xd741c34a0981b2) (w 0xc940e483229417 0x1ae435588f88647 0x28362558674864b 0x18a2507c2a90661)))) (q (q (q (w 0x22b4508c5510d62 0x22d445b8641115e 0x10c02480949427 0x28560a3817c8087) (w 0x185c30984130bc9 0x180a50bc1cb0416 0xc8250cc5cf0b1a 0xfea50dc1c7039a)) (q (w 0x287627984f70816 0x1240bf4a1f90e2 0x288e15a83429443 0x28961cc839d0935) (w 0x227a513c0f302f9 0xc92514c81b03b2 0x241c24d43258352 0x28b622786269457))) (q (q (w 0x1a72517c4b50ce9 0xaa43144a318b9e 0x1e7a51ac6b11467 0x147a51bc5270a4a) (w 0xe9c4c884f70266 0x28e61cd839d074a 0xfa251dc12d02f9 0x3cc00a4a3d8416)) (q (w 0x15ac2f24a3f81ee 0x197c32d88d29483 0x223432c88929487 0x1aac50c4a459486) (w 0xd541994a198d6a 0xb3c16b8342948f 0x26fe07989be9493 0x97a525c21104bd))))) (q (q (q (q (w 0x293635c86b5042a 0xd24527c2430459 0x1245274a518686 0x2262527c3430692) (w 0x51c529c8730a56 0x19ca527c7d5149e 0x14cc4394a558b16 0x20dc5278a578f4a)) (q (w 0xa8c1298069149a 0x26bc03b8736949f 0x20c41a4879f028e 0xc9429385250a42) (w 0x1ad4526825f0422 0x293c15180690d72 0x22bc292887a864b 0x19043d94325864a))) (q (q (w 0x1ae419282e4949b 0x293e51b8a56864b 0x25ec0a084631439 0x261403e807f1132) (w 0x215443987ff0a56 0x5042318a1e943b 0x21c43fc807f13d6 0x260c4388a39135a)) (q (w 0x293c50e85210a4a 0x260a192c3251307 0xb9a192c32503b2 0x1ae4358862b0912) (w 0x260e4c288728913 0x261619288ad0cbe 0x26b6291852510dd 0x26b4292865f10f1)))) (q (q (q (w 0x2252192c325130a 0x225c44686410ca6 0x198c40b4985948a 0x287e2928325143b) (w 0x50452cc0f102f9 0x148c50f886e94b7 0x7542bc4a1f8a4a 0x297633189828af3)) (q (w 0xc961928a1f103a 0x260c33186551331 0xc1c1924a1f864a 0x297e1f28036864b) (w 0x298646a865f1129 0x298432986551119 0x298e4d68a1e94c3 0x149453186551101))) (q (q (w 0x2372192c325143e 0x19044414a63860e 0x1ed2533c88114cb 0x19544494a4d949a) (w 0x196c44a4a698ca2 0x29b653488e714d7 0x224a537c65b10fd 0x20a2538c8190cba)) (q (w 0x29c653886630cb6 0x2672539c2a305f9 0x28744374a7586aa 0x14942918325143b) (w 0x4cc0bf4325943e 0x29de15182ea943f 0x1a82517c309145d 0x173c3514a798c82))))))) (q (q (q (q (q (q (w 0x29f6154832e94f7 0x25ea53fc30905d1 0x1ae453f4a818282 0x2a0e108833294ff) (w 0x8ba542c3051411 0x8be138826f0482 0xe22543c4770a3d 0x1aac4a84a8984e6)) (q (w 0xd2c1c349518d72 0x9cc1c54a8b8686 0x6d40db8270951b 0x1da2117c22f151f) (w 0x1fc2548c305060e 0x149443f4a93860e 0x149440b4a959166 0x14944404a97903a))) (q (q (w 0x149445b4a99916a 0x51c2794a9b9106 0x14945178756953b 0x13da54fc6410d56) (w 0x12644bd8aa180a2 0xd240c180f701e6 0xa8c1548837028e 0x2a6c4ad8a9f1426)) (q (w 0xc9454a8a971532 0x196c32f86550cc6 0x14944384325930e 0xc944c3ca530a42) (w 0x19d2509ca57064b 0x28dc5094a538612 0xaa419a4325864a 0x97a509c6b90d62)))) (q (q (q (w 0x13e434e4a9583b2 0x2a662e686a2952f 0x1aac28483550d41 0x3cc4f54a9f8d62) (w 0x1494024817d003e 0x2a8400a4aa3946e 0x3dc0798aa18932 0x28dc51c8aa30306)) (q (w 0x48c4378987036e 0x84429185251426 0x2a8e05b817c9427 0x2a9651b8a271359) (w 0x21e403f8a950ff1 0x60c0348049002a 0x84429286b90d6a 0x28e40db89ad0cbe))) (q (q (w 0x2a82553caa5146e 0x26b45528aa701ee 0x2a8651b8a39036e 0x149455081471061) (w 0x28744c38a13146e 0x26b2509c5230a4a 0x284c50ec52514de 0x6ec2b385589427)) (q (w 0x118c54b84f294df 0x17142e686b10d56 0x149432a88810c82 0x26b432f8a6f1536) (w 0x284c30d8a371472 0x5f2550ca1d064a 0x14943e48aa11232 0x26b432f8a6f0b96))))) (q (q (q (q (w 0x284c30d8a371472 0x28fc0c18a1d064a 0x172c1fa85250f92 0x287430d865f14de) (w 0x28e44d683251426 0x2a7c3bd47c9946e 0x1f240a381331062 0x195454d88810c82)) (q (w 0x287451b8525135a 0x13c2e547c9930e 0x17342e24919809a 0x1ae43588a0e935b) (w 0x22cc32d89829427 0x2972509c7c91426 0x284c40e4a1d8f92 0x20dc3c08355143a))) (q (q (w 0x1f2445b81470266 0x1f2452b8123130e 0x18541ef844a9427 0x28fc0be4a1d8c26) (w 0x21cc29987a50faa 0x28de3e488551426 0x28e6024804b0b95 0x197c32d8a6f146e)) (q (w 0x28de3e48855064a 0x122615486410911 0x28de3e48a371305 0x1f240c184991305) (w 0x261c50984f7146e 0x28fc4c14a57949e 0x293c0c18a5707ea 0x1f544c38a13146e)))) (q (q (q (w 0xc9619287c910aa 0xe1a3e4c3070715 0x1ae435587d586a2 0x261e112826c9307) (w 0x1822509c2a905c9 0x206251bc58d0876 0x21a2527c6570caa 0x19442ac4a57860e)) (q (w 0x19842ac4a5d8ca6 0x19a43134a9b8cba 0x2a7e0ec825c8cd3 0xc24550c0d505cd) (w 0x2a9e15482e6954b 0x2aa63ff85270f29 0x9b2555c14909e5 0x9b2556c243048e))) (q (q (w 0x940f74aaf83f6 0x2ac6136827103f6 0x2ace117804d04e1 0x2ad600a8a8f13c9) (w 0x2ade530855114d9 0x184255cca2d09e5 0xa8c1724abb8b3a 0x2afe1a58388957b)) (q (w 0x13da560c1470691 0x1c0a561c39b073a 0x18fc33a47038e3e 0x2b1e2c58572958b) (w 0x5043fc807f13d5 0x6040be804710e2 0x2b2e2c586769593 0xd9a566c1410f7d)))))) (q (q (q (q (q (w 0x2b461508acf8392 0x29461a481b714a1 0x240a569c3e5013d 0x1d0256ac6b90d56) (w 0x94c13d880904f2 0x2b66355894a95af 0xed256dc5cf0c0d 0x143c2774add8a1e)) (q (w 0x2b862c6867295bf 0xa82571c47b0769 0x11dc2a342a1839a 0x185410385a495cb) (w 0x1ac45234ae78c22 0x12f41da4a478d72 0x133c1da4ae9896e 0x2bb6320862695d7))) (q (q (w 0x126a577cae90a95 0x102c2794af195d2 0x2bd62e6869c95e7 0x291a57bc4090a91) (w 0x143456e4a47842a 0x2bee320867295f3 0xa7614f81c70539 0x18aa14fc1d90ae9)) (q (w 0x16343024afd8552 0x29fe0ec8a7e95ff 0x13da580c22704e1 0x1d3400a4b0387ea) (w 0x14ac44e474d8eaa 0x163414f4b0590ee 0x2c1e16f864e853f 0x2c26440852b114d)))) (q (q (q (w 0x5214fc6b5053d 0x14ac4f541c18382 0x110c1da4b0b8fa2 0x2c3e1ef83b4961b) (w 0x205a588c07302fd 0x1d6a589c81b0a56 0x151a58ac7570a56 0x136458bc54b0822)) (q (w 0x21ba58cc3a9075e 0x2c6e4c088710a52 0x2c76445852f10ed 0x2c7e4f5852f12c5) (w 0x6fa590c2b70691 0xf742a3497f92fe 0x14bc4254b238a92 0x14bc4474b25909e))) (q (q (w 0x14bc3994b2790f6 0x14bc3fd4b298e6a 0x14bc43e4b2b8ff2 0x14a43fe4b2d9122) (w 0x159c2ab4b2f8ff6 0x72c01a83b48aaf 0x2cc621d8540806b 0x2032599c35112d9)) (q (w 0x129c29e4b358ca2 0x6fa59bc6b10d4e 0xb1e163861d0da2 0x13da368c4f90a79) (w 0xd4c1984af395e6 0x10fc2a4437586ea 0x2cee36086ba9673 0x156632d865f0ab1))))) (q (q (q (q (w 0x13cc277804f07f5 0x282e3618a0a967b 0x179259fc6c9070d 0x51c1a145e5882e) (w 0x2d0e36686ba9683 0x13dc5a2c5c10691 0x10cc2124b47828e 0x132c1da4b498bda)) (q (w 0x13245754b4b89a2 0x2c3621e8b0c95d7 0xd025a6c3ed0b75 0x15025a7c2d505be) (w 0x12d433b4b51886a 0x129c2474b538b1a 0x6c01c4b5581ae 0x9c25abc09f0136))) (q (q (w 0x17ec35d4aaf955e 0x2d6e104803696b3 0x180a5aec8f50d75 0x3642474b5f8866) (w 0x1cc0bc4b618e9e 0x2d96069848e96c7 0x123a5b3c6bd101d 0x2dae3ca8b6981b6)) (q (w 0x1aec5b6c681101d 0x2dc6217854096df 0x14f25b9c4b50a79 0x7ec0f64b7589f6) (w 0x2de60c5877296ef 0x1a725bdc3bb091d 0x142429e4b7d89f6 0x2e062fb86ba96ff)))) (q (q (q (w 0x13ec4074b83900a 0x1c0638083a0970b 0x14f25c3c6830d75 0x2de627c851316f2) (w 0x15ca5c4cb690fe1 0x202447a8b8b8b1a 0x18fc2e68b7c971b 0x20125c7c80f0d02)) (q (w 0xde45504b8d971a 0x2e460d383869543 0x14ea5c9c6810d75 0x242c35d4b9589f6) (w 0x11f42408546972f 0x2e6e2a78b8c9733 0x19744078681172d 0x1fe42fb852b172f))) (q (q (w 0x2de25cec8050ffa 0x2aa432d865113fe 0x13bc3ca850d0ffe 0x1edc5ce84f7131a) (w 0xeec2114aa98fee 0x10ac3fc85f716f3 0x2e3c3ff8545173f 0x1ff43fd83eb100a)) (q (w 0x120423e865b165e 0x27fc2a387fe88fb 0x2e862fb87f8971f 0x24fc5d1c04b02fd) (w 0xdc43ca87f31372 0x1fc43fb87b706f2 0x2e9618482e69373 0x2e9e1aa81290661)))))))) (q (q (q (q (q (q (q (w 0x20125d4c42b0c05 0x18f44dc8b6f1742 0x16f43fe8b2f08fa 0x11f632d865d1552) (w 0x1fdc3db898d16d5 0x1fcc1b88b86931b 0x120431e893f1373 0x12745c74b6f8fee)) (q (w 0x2dbc279898d171f 0xeec4078b2b0ff6 0x11f41fa87f90bee 0x196c32887f10ff6) (w 0x201455485bd0cba 0xdd6095837488fb 0x26365c683bb0ff1 0x294a554cb870fe5))) (q (q (w 0x3940be4b6f8956 0x1fe42fb8b969743 0x2eae24e8546972f 0x1e540a38ba116c1) (w 0x27fc4dc87f116d2 0x2daa5d0c7fb0fe2 0x2eac4dc87f1028e 0x2e843ff850d09e6)) (q (w 0x2cac2fb83bb101e 0x1fc43fd8b9d0ff2 0x11f432e865b0ca2 0x2cd223ec659100a) (w 0x11f623e89b996ce 0x151259ac49d0a79 0x35c2474b9d897e 0x2d7e35f8b5e975b)))) (q (q (q (w 0x16345af85490ffd 0x23d4328880d0ff2 0x104c20b85cd100a 0xed440785dd1012) (w 0x196440187f708fa 0x2d7e09584e088fb 0x1fe45d7c3bb0915 0x2ece29084de9763)) (q (w 0x2ed6284818b0a7d 0x2ede3f981470f29 0x14f25dcc9df0d75 0x1bf41d04bbb93fe) (w 0x2cac5c78bae8dfb 0x1fec40284170ff2 0x1a0427d8bb2971f 0x9142e5880f07d6))) (q (q (w 0x15125d9c8030bce 0x1ff45d987ff1752 0xed422e847508ee 0x202447a858d171e) (w 0x113c2e687f71006 0x1964402847d0c6a 0x19444068b670cb6 0x20144ff8bb0971f)) (q (w 0x2eac2454ba98ff6 0x2ea43ff87f90776 0xed422e8477165e 0x20143fd8b8f0bba) (w 0x113c32c865b0ca2 0x11f63fb880308fa 0x2eda5c7c4f90a75 0x14ea1b8c37106f2))))) (q (q (q (q (w 0x138a5d4c4330a46 0xfbc56f4bb18246 0x1bfe37f83a095bf 0x1aea5d9c3110e9d) (w 0x20325dbc6810a5a 0x1b143384bbd971a 0x1dc00a4bbf8b1a 0x4bc51f8181025a)) (q (w 0x257c3ca87730e56 0x1edc0ca81a10352 0x10924afc4870fee 0x1b1c29d4a3f80da) (w 0x2b1e56386109783 0x13da5e1c06d084d 0xeec4774bc58296 0x15ca5e3c3eb0ff2))) (q (q (w 0x2e6c2e14bc98776 0x121606584849797 0x17142e1805107f1 0x24e25cdcb9b179b) (w 0x2f025e7c9df028e 0x136c5cd4bc1970a 0x1fe41dd83af0fee 0xeec5b44b9b900a)) (q (w 0x1e540a38aa897a3 0x13cc5d5837117a2 0x1fc45cd87fd0a1a 0x203c328880d0cba) (w 0x1fec3fc85f708fa 0x108a5cdc8050cb6 0x1ff428684ef07d6 0x2e6c573842b172e)))) (q (q (q (w 0x200c3fc85f70776 0x194432d87fb100a 0x11ec2a54b9788fa 0x10cc5e04b9b8a92) (w 0x20344ff88090ff2 0x2e5c3ff865b0ca2 0x27fc2158bc097a7 0x196c4068b970ffe)) (q (w 0x200c23e865115ce 0x2f1c27b4bd397a6 0xeec3288bbc978f 0x2ef6402865b0ff6) (w 0x2e44078ba10029 0x2ef42a7863d1232 0x23d43fb87b70776 0x1fec3288809178e))) (q (q (w 0x1fe432e88050cb6 0x2f4c3fe8b970ffe 0xdc45c784f2977b 0x1e545a38aa8971f) (w 0x1ff45c7863717a2 0x196c3fd865113fe 0x2aa62fb865d0fe2 0x2e45c7c0b502f9)) (q (w 0x2e840ca80150f2a 0x170c31e80510a82 0x1fdc3db8aa90b8a 0x1ff432889ff0cba) (w 0x196c3fd83bb0bee 0x10ac40787f9100a 0x1ffc5e98bbd15ce 0x194423e8803172e)))))) (q (q (q (q (q (w 0x2eac2058bca8f6f 0x2aa640287f90776 0x153c2e1840b15ed 0x1fe41dd8af7971a) (w 0x2c345734b8d900a 0x196c3fd847d171a 0x1edc1da8651101a 0x1fe25c6c8030fee)) (q (w 0x20243fd8b851752 0x170c2a7898c972f 0x20145cb87fd07de 0x2f043fe498d8ff6) (w 0x10ac204841109de 0x1ffc4ff898d15ce 0x200c3db83b5171a 0x203432d847d0fee))) (q (q (w 0x2aa448447b78ca2 0x200c4048b99076a 0x20343fd88050fee 0x2cac3db863f0ca2) (w 0x2b9a484c47d0cb6 0x20144018909173e 0x170c1f586510ff6 0x196c59587b70c5e)) (q (w 0x2a4c33a462f88fa 0x18fc31787ff13fe 0x1944406865d0f6e 0x20345b3865b1656) (w 0x166c308462f8ca2 0x18be32c862e8b37 0xe2a3dbc311167d 0xe7c5374909860a)))) (q (q (q (w 0x27be05789ee931b 0xb022abc1bb0aad 0x6d40f542c18372 0x119e1ce846683d7) (w 0xf0a2adc1bb0ab5 0xe641e243c38732 0xafe0dc82be878b 0x8aa235c39d08d5)) (q (w 0x6dc116422b836e 0xfe61cd83f8845b 0x7ba234c39d08d1 0xe641e341ef836a) (w 0x19362b6864c878f 0x251215ec1b90579 0x15b432749458ada 0x8c60db82308c9f))) (q (q (w 0xfda1fdc39b07f5 0xe6c1fe43f78736 0x246e1cd891a87fb 0x179a2d3c5690b4d) (w 0x15ac2f045e78ad6 0x178e2b585e28bc3 0x29722d2c5690b49 0x6ec54d4a5d8376)) (q (w 0x2a4e2408b0694df 0xdc22acc1bb0ab1 0x6bc10b437186ee 0x165e2b08596842f) (w 0x2442325c5650c95 0x15842cc49118d9e 0x19262b286488b33 0xaaa156c1b10559))))) (q (q (q (q (w 0x158c2ed42ab8362 0x17662b185d88bb7 0x76a22bc39508ad 0x6cc2a941db835a) (w 0x28be3638a2e8aa7 0x250a54dc07d1601 0x2a3c558494386d2 0x2aa63658b30951f)) (q (w 0xb1a558c5170a8d 0xdbc4a942c78aca 0x2c061bc82e692a7 0x14f2583c523091d) (w 0x14942a04b318d9e 0x2e362998b5096cf 0x2d525cbc52116e9 0x14842704b558a4e))) (q (q (w 0x2e7e2998bc29733 0x2d4a4ecc6c313b1 0x1b4c0004b538d8e 0x1b4e36b81be8003) (w 0x6fa36bc6d9037d 0x1b740df46d98db6 0x6fe36f81be8db7 0x1a421d0c6fb0741)) (q (w 0x1c7c38346918e3a 0x1b7e38f86e28dbb 0x1b5a348c71f0d21 0x1c841d046d78e42) (w 0x1b6638d86d88743 0x1b6a371c71b0df9 0x1c1400046db8e2a 0x1bee38286fe8003)))) (q (q (q (w 0x52379c6f70de5 0x71400a41b5836a 0x6ee0dd8014838b 0x520d5c1ab0029) (w 0x6e400a41b7836e 0x70e0e180148373 0x5237bc7c30029 0x1f7400a46fd8f26)) (q (w 0x1c163f380148dff 0x52383c7e30029 0x1fac00a47158ee2 0x1c763ef80148e37) (w 0x74a00ac7290029 0x340e94007800e 0x4600881d2801b 0x154a0e9c7c503a5))) (q (q (w 0x1f622a9c55f072e 0xe7c2ab455f90b2 0x156e2b3855a8e3f 0x29ba390c39f14b9) (w 0x15b45494729873e 0x15661cf85588adb 0x6aa0ddc39f0375 0xe3c37b41ab8f82)) (q (w 0x74e42c81d2871f 0x1bfa37bc79d0df9 0x219438246fd90ba 0x1c1643087068dff) (w 0x1c6a383c7790e29 0x217c38e471590d2 0x5639880148e37 0x2d2238ec6c31285))))))) (q (q (q (q (q (q (w 0x6c416347718a4a 0xdce2f78372858f 0x2e5a3c9c1931719 0x14c45b447c18d82) (w 0x1f163608bb68f87 0xed423b84750a8d 0x1f6631788030fee 0x1f7625484a10df5)) (q (w 0x10241dd8ae715ed 0x1fec40685c30ff2 0x1f6432d86510c6a 0x18bc23e8803100a) (w 0xfb45bc447d8cb2 0x180c2e7880e8fb3 0x11f440385f10b1a 0x1f662f887d88fbf))) (q (q (w 0x1f9e21587e38ff2 0x19ca3efc7df1011 0x1fae302869f06fe 0x250e00680070371) (w 0x1f7e215843d0fbd 0x137a52ec68b0d75 0xf3c4bf4a6f87da 0x163c2c8897e9527)) (q (w 0x2bde00f80fe8b23 0x2d2600580bb14a1 0x2416350890509c1 0x13925b4c35312d9) (w 0x3642464b8d87da 0x2cbc3f187fa9743 0x11f440387fd0cb6 0x200c1da8b9b0856)))) (q (q (q (w 0x2cf23f1c8050fee 0xed4286845d08fa 0x1f8e3f187f71006 0x2ec45d4cb6502f9) (w 0xde458b8795093a 0x1a2c597865d0fe2 0x201c3fe83ed09f2 0x1f8c3fc83bb08fa)) (q (w 0x1aec402865b0ff6 0x196c59788050be2 0x11f440387fd0d16 0x2eac3f385489757) (w 0x196c59787fb100a 0x11f623e88070ffa 0x200c3fb837112a9 0x1f7c40643718fe2))) (q (q (w 0x11f428785490ca2 0x11f640287e31372 0x29723efc0db1601 0x27f435d47e38be6) (w 0x27f62f986ba9373 0x184430b82491481 0x2eae188838694bb 0xe225d8c35b0da9)) (q (w 0x201a476c8ed13b6 0xfc0b44bb793fa 0x6ea5dec12f02fe 0x28fa5e0c0f501e2) (w 0xb740674a3f886e 0x5f40b4816d0156 0x2ce628c8b389787 0x18525e3c35d0711))))) (q (q (q (q (w 0x1c4f24a8d951a 0x19d25e5c00d0022 0x10242774bd18622 0x11f632c847c97a7) (w 0x1a825eac5510c4d 0x1fdc5e64bd793b6 0x1fe429587e697b3 0x145c27c8bd68fcf)) (q (w 0x190428687fd0d0e 0x203c23e880b101a 0x2f5e3fb8803076a 0x2f625edc3090ce5) (w 0x242c35189b90b9a 0x1ff4343880f13b6 0x263427c86571016 0x200c1da850d0a2e))) (q (q (w 0x26e65eb847d0fee 0x26e25ecc62109c1 0x2cba4dccbd70ca6 0xed428689b90caa) (w 0x26e65eb87f71006 0x276c0ce890b070d 0x2f34305867b05fe 0x11243f3872b100e)) (q (w 0x20143fe87730fee 0x19543fd8b9b0ca6 0x263428685170cae 0x120423d89b90ca6) (w 0x2f5c3fb8803076a 0x16bc34e460b88fa 0x13822d7c4df0c4e 0x2f645d347e78252)))) (q (q (q (w 0x4a41aa86870d42 0x2414151862a9373 0x35c24649058d0e 0xd743504b2f8956) (w 0x2f36320868709fe 0x2f5e07a80f113c9 0x179a5ecc5cd0b85 0x2f7e2e58bdd848a)) (q (w 0x6d25f0c60b0a8d 0x1a1c35d4be38042 0x2f9e2f686ba97cb 0x1c2a5f4ca07101d) (w 0x2ebc4024beb8df6 0x1fe452987f10cc2 0x2fb4320880e97db 0x1154265874f093a))) (q (q (w 0x200c1da84b70ff6 0x2fb623e880b0fee 0x17dc3f886611009 0x2fbe32086bb14a6) (w 0x2fb64068bed17c1 0x2fc62fb865f1009 0x1bec3884bf38d76 0x1c242cb47118bb2)) (q (w 0x11545d74bf58dae 0x2fde03b8180975f 0x122a5fcc641177d 0x2de43fc4bfb889e) (w 0x201435b85490856 0x13bc1f583710cc2 0x151c25b84750ff6 0x182c3fb8803076a)))))) (q (q (q (q (q (w 0x20221b8cbed0ffa 0x3ac08c4b7997ce 0x2ff617f838a97db 0x2fba5ffc6890d75) (w 0x1d3c3fc880f0cfa 0x2f8424e84cb17df 0x1fdc40183b506e2 0xdc623e880b101a)) (q (w 0x602600c5cf0d3d 0x12dc5954c0381ea 0x200c1da83710a8e 0x108a1b8c60b0fee) (w 0x29d2305c5f307da 0x17544bf4c0589fe 0x13245f0497f8bae 0x1fdc40183b506e2))) (q (q (w 0x301e33e880e97c3 0x26e2604c5df0c25 0x13fc27049b989fe 0x1a1c5f34c0b824e) (w 0x303e58b8be0981b 0x30460be810b02d1 0x19042ee892b0c21 0x2f2e4018bca9827)) (q (w 0x1aec26f841d0a75 0x305e0fc8596982b 0x18b260ac4551829 0x1b543894c198a9e) (w 0x267411f85d88e27 0x1c3c2ec423f8d3a 0x306e32f8ae68bb3 0x14fa60ec1950f29)))) (q (q (q (w 0x1c3c11f495f92be 0x1fd4400842d0dc6 0x203c320895f0be6 0x27fc25684b1181a) (w 0x203425a874f17ca 0x1b8c22984de92bf 0x10bc216823f0e1e 0x14ec32085f3083a)) (q (w 0x20343fa8801101e 0x2e144af8be5181a 0x18541ef8612847f 0x114e32c8b8287bf) (w 0x170a11fc23f1016 0xffc21146e38aaa 0x29c22b470f8802 0x19d2053c48b091e))) (q (q (w 0xe843848671182e 0x17f43fa88010743 0x307222bc6410a0a 0x27fc2a084f30266) (w 0x27fc3fd848b089e 0x13e422b842f0772 0x203440589ff0ff6 0x196440785090ee6)) (q (w 0x8fc5c088050ffa 0x1dc05b89e4847f 0x13cc27a817d0096 0x1404407445782fe) (w 0xe8211fcb79047e 0xfbc2e1495f8c82 0x2fc411f4c0d8bba 0xffc2da423f8d76))))) (q (q (q (q (w 0x11442454bf1880e 0x107c217842d12be 0x2004407853b0bee 0x1fec35d880d0fea) (w 0x201211fc23f17ce 0x8fc40585f70cb2 0xe1a11fcbf30d76 0x2fcc4ff47f5832a)) (q (w 0x1904518423f847e 0x52c1fa84f49003 0x8fc603880a92bf 0x30762198540982f) (w 0x305a60fc2ff070d 0x1a0c4074c218cb2 0x19745c44c238fe6 0xeec27981470f2a))) (q (q (w 0x305c6108c23100a 0x1e5611f87fb13fe 0x1fc41dd8ba916d5 0x27fc61088050cba) (w 0xeac28f813d0ff6 0x19fc403862f0752 0x1fcc29a8795182e 0x18be11f880f0d06)) (q (w 0x18ba327c2df0c9d 0x308440283bb17f6 0x1ff2317c9ff0ff6 0x8fe317823f16da) (w 0xd14317c2d1057d 0x305a5b5c3490f2b 0xb9a11fc23f0cb6 0xfac477461d8c3a)))) (q (q (q (w 0x2db61f1861091df 0x8a45c4c1390689 0x2fee06180be9753 0x305e27a80bb08d1) (w 0xebc28783ef15be 0x12742688bee9843 0x200c3fb8b0d0a8a 0x20345bc8bef8756)) (q (w 0xdc611f87ff06e2 0x13e42888a750ee5 0x8fc3ff880d0c82 0x8fc3ff8c2106e2) (w 0x304a1b8c80f1016 0x203421e8c0f093a 0x29d611f87ff17c2 0x2c342a44c0f96f2))) (q (q (w 0x203c5918c0e9827 0x1a82607c23f0ffe 0x13e431584e10656 0xdc43fe8455181e) (w 0x203c40586410ff6 0x114c3f98bb7101a 0xdc653a880a8657 0x2eda3f9c5cd0c31)) (q (w 0x2fbc406437186e2 0x29d6405823f0ffe 0x13e428889db1339 0x190411f87ff14ea) (w 0x203c1b8880d1016 0x200c3fb8c1294eb 0x1fde11f87ff0756 0x11543fb84f91209))))))))) (q (q (q (q (q (q (q (q (w 0x19043fd8a750ffa 0xcac1b8880d1016 0x2d22195c453101e 0x6744764371817a) (w 0xe12229c72b0ee6 0x19144bf830f050a 0x1cae35186a10c8e 0x2de23fbc2210bcd)) (q (w 0x13445b0432b8656 0x11f4221854b093a 0x20141dd865d0fe2 0x19f440587fb0cb2) (w 0x8fc3ff880f0656 0x23b624e86769007 0x23b2229c44508a5 0x114c2a584d11766))) (q (q (w 0x144432c88050b1a 0x202423e880d1646 0x172c3fb85c288a7 0x1a0422987fc88fb) (w 0x203c195867d1016 0x8fe401823f0ffe 0xcae60984b70a8d 0x202c33e8bf3047d)) (q (w 0x8fe11f865b101e 0x114e1d4859d14b9 0x2ec3fbc3fb09e9 0x200e59e84690016) (w 0x47c09080ab01a1 0x24161f6842491db 0x2e0a52ec5090a7d 0xed253ac23f0ca6)))) (q (q (q (w 0x2f725a4c5150a26 0x2d862e185cb082e 0x1b9e36c86e7042d 0x115a5bcc4330a7d) (w 0x1a40bf44578266 0x202c6038a749707 0x130c25c83b494eb 0x130e24e89108973)) (q (w 0x133626a84cd0769 0x135623d841111e5 0x13ba479c5dd0c21 0x4dc2794bb3982e) (w 0xd1405c82be976f 0xfac5ec4bdd8682 0x2fce018811e97df 0x2f82603c2410531))) (q (q (w 0x170a5f0c3ab075e 0x2c34479457b8af6 0x8fc3288a7491e7 0x29d62ee83b4847f) (w 0x1fe2607c4550915 0x914115423f847e 0xa2436b86ea982f 0x2e862538ba08dd7)) (q (w 0x2fa611c63f0cf5 0x19044ce40c7818e 0xa0414286d4984b 0x1bec38c8648984f) (w 0x1c6615d83488c93 0x2eda614c6410ce1 0x7ec0f54bb788ca 0x30ae22a848c83d7))))) (q (q (q (q (w 0x19da616c12d02f5 0x30aa617c6090706 0x143c5d94c3181ae 0x1c02619caeb097e) (w 0x138a155c2ab0de6 0x1b0c40746f389fa 0xaa4550423f847e 0x30de28486a0986b)) (q (w 0x30e635b86ad0c0d 0x19ca61dc0e70301 0x5fc3cb4c3d9332 0x2092620c189187f) (w 0x17cc40b4c438d16 0x311e1fa8c45904a 0xb2a624c2230689 0x7d411d840508e6))) (q (q (w 0x264a0aac15702aa 0x84412d4157825a 0x1dd459988108477 0x10162848b308597) (w 0x20aa239c5ed102d 0x8941a44c4b8622 0x313e02681b6989b 0x2b6a628c4b51551)) (q (w 0x4bc0ab4adb8bd2 0x314e114834882af 0x29ea62ac6831021 0x9ec1c44a7b8cfe) (w 0xc341ac838698af 0x9d413b86d298b3 0x146428b83b498b7 0x9d413b81be98bb)))) (q (q (q (w 0x31860a384f698bf 0xd22631c1890711 0x319e1a28c6585a2 0x2084008800d1325) (w 0x6a45a8881698d3 0x9b435a82930e5a 0x190457a4c6b903a 0x2054575882b0c22)) (q (w 0xea435786a91042 0x17dc41186591052 0xf742f68827105a 0x10d43964af587c6) (w 0x27ec149853b18db 0x1fc435a86a9093a 0x209c57a881d0bf6 0x69c5a8453b8bda))) (q (q (w 0x20744fd82930e5a 0x205426684cf0ea2 0x1ad4354849d1042 0x1fc42f688270752) (w 0x14041d04af58bf6 0x17dc35483a18a0a 0x2f443a84c6f8bda 0x204c637881d09a2)) (q (w 0xf24354849d103e 0x2bd441586410a76 0x208c32c8829105a 0x9940f5453b8bee) (w 0x14ec40b41eb8042 0x2bd60038c688a77 0x205a33cc6790c21 0x207440c84fb182a)))))) (q (q (q (q (q (w 0x19e42ee8aeb0972 0x12744108815105a 0x1ad435786b70d52 0x2df225cc829188a) (w 0x19e632086af0d52 0x11ec33c85491039 0x17342ee83b5105a 0x311429d8821102a)) (q (w 0x127461446799052 0x162c4148b7d8d52 0x12e441586790c22 0x17dc40b44b9905a) (w 0x30560c88b688cf3 0x2df2614c58104d5 0x2e6c6354b7d8b16 0x16f42df858903d6))) (q (q (w 0xed423d847509de 0x2df430b86110bba 0x17dc2fd88230fe2 0x20b441486a9093a) (w 0x14ec62284b91036 0x194c41588151042 0x7ae40b85f71046 0x196425cc6791045)) (q (w 0x11cc41341eb83d6 0x1d420f5c1eb08e7 0x2ba45a588191862 0x1ad424e8821102a) (w 0x2df64eb8c368cf3 0x2eca634c07904dd 0x208c32c84ef0926 0x1aa45ca4c6b8bee)))) (q (q (q (w 0x31ac40d842b0d6a 0x205441084d5075e 0x209c21e881d0812 0x20b424e81eb0bda) (w 0x1aa424e8b9498d7 0x7ac416842b0d6a 0x2f463208bd0972b 0x1aa432c8c6f9052)) (q (w 0x20ac3a885f71046 0x2e5440e84c91696 0x1274277882d1036 0xed423a81eb09aa) (w 0x2054410853b18d6 0x4dc5da8774972b 0x7a403d89930f2e 0x16f42df858904da))) (q (q (w 0x311c35a86a90c26 0x20ac320892b0526 0x208c27986a90ca6 0x1fc42f688270bee) (w 0x127440e844b0bf6 0x20a45ca84750856 0x20b42fb88230cb2 0x135429d8c6b076a)) (q (w 0x16f640a882103d6 0x2d2c4158bd10ea1 0x20a441685bd0992 0x208c354849d0cb2) (w 0x14ec63583b50bee 0x20a22dec8151042 0x17dc41186590cf2 0x24ae149826c8cf3))))) (q (q (q (q (w 0x7ac29d86790896 0x89c40d85ed104e 0xfe402585fb0fe2 0x30fc5ca8c6b0b7a) (w 0x16f41fc804f0096 0xd120f5cc6b172a 0x9e45b445bd844a 0x7ae0f588168cf3)) (q (w 0x9b25cacc2b1051 0x7ac6224bb5851a 0x2f4623a846683d7 0x9c261fc58704dd) (w 0x2b72623caaf03de 0x194c4114add88f6 0x13244798aea98d7 0x31ce149826e98e3))) (q (q (w 0x31ae40b85f718d5 0xa4c39684351239 0x1aa424e8617123b 0x1fc42f688270d6a) (w 0x130a63ac8170bf6 0x30fa261cc750856 0xa4c261879700f6 0x7ac29d8c750896)) (q (w 0x17b441385f71046 0x14d440b85fb0fe2 0x17dc41181eb0afe 0x177430a444b902e) (w 0x17cc41285ed104e 0x1fc435a86a9123a 0x130e2f688270bf6 0x102448e857b0c25)))) (q (q (q (w 0x112c2ee81eb0986 0x17b441385fb0fe2 0x17cc41285f71046 0x127435486b5102e) (w 0x1cb460a87968897 0x112413988110302 0x20b40138023044a 0xf142e286110c26)) (q (w 0x1aa432f85830afe 0x1fc4225881d0a76 0x208c2f688270bf6 0x205c2f988250bee) (w 0x31bc3a841eb83d6 0x17745a5882d0cb2 0x20ac225881d03d6 0x2094411882718d6))) (q (q (w 0x205c2f985f70bda 0x127441088150d52 0x112e098817e83d7 0xfea261c0d302f9) (w 0xd2457984f7044a 0x1fc4b580b5016e 0x28540bf814700fa 0x242c1b6892f028e)) (q (w 0x20b229dc36f0f2e 0x2dec411457b940e 0x155c31e86648aff 0x247632c8b948b07) (w 0x20a45cacbaf1045 0x305624e86510ca6 0x127440b891d0afd 0x34c40c881b0d72))))))) (q (q (q (q (q (q (w 0x1a4214457f8a76 0x206c1f686b903d6 0x2b142c1491d8a76 0x60c09f833d17a2) (w 0x20543a88311123a 0xdbc3cb86ad093a 0x3054415892f0afe 0x1ae429d881b104a)) (q (w 0x160e40c88230776 0x24760c0807f0f75 0xdbc3cb83690b06 0x242c49782230afe) (w 0x15ee188857a8b07 0x1964414891d0ea2 0x88c60a882b0b06 0x24bc35c86ad093a))) (q (q (w 0xdbc3cb890b06d2 0x206c40b857f1032 0x15ec41545838a76 0x2ebc41186531052) (w 0x1c64414891d0ea2 0x1f403f896b027e 0x24bc35c86ad093a 0x1e5c485836d06d2)) (q (w 0x205c2bf881906de 0x15ee2c1853b1036 0x160e27184ff1059 0x60c09181310eea) (w 0x1acc40b83ed0af6 0xdbc3cb892f0d72 0x20942bf853b1036 0x9c40f48b948af7)))) (q (q (q (w 0x264a48ec22500fe 0xfe2562c143027e 0x2e562e585c5081a 0xd2403e82a31832) (w 0x205c48e8ac50306 0x1ae4359849d08aa 0x14ec40d836f0f2e 0x15ec112857f1032)) (q (w 0x9c248ec92f1216 0xd24562807f0af2 0x208c112854f0c6e 0x13c0c145798cb2) (w 0x13e2e58b9500fa 0x89440b83bb0af2 0x247441486591046 0x7ac40c857f0af6))) (q (q (w 0xdbc3cb890b125e 0x89402745798a76 0x205c1f68582809f 0x60c09181310eea) (w 0x125c02788251036 0x5f2027c8210ab2 0x1acc027807f158a 0x1e5c29d84970d72)) (q (w 0x15e4497890b06de 0x125e4108af4809f 0x1aea29dc2bb0685 0x20aa2bcc36f0d9e) (w 0x15ee25a84a7149e 0x2d5a2bfc58703dd 0x83604f820d07ce 0x2f7a1f3c20103dd))))) (q (q (q (q (w 0x9aa2c1c6e30aaa 0x2e41a0458783c2 0x1ec636491d868a 0x19257ac7f1102e) (w 0x2f460b4816b0496 0x138a5efc6591051 0x306640b8c1587da 0xafa61fc2150b6d)) (q (w 0xa1c30442d585aa 0x2d400f81b898d7 0x71c14689f498db 0x1aac182838698df) (w 0xb441b34c758d72 0x31d263cc24718ef 0xbdc1a44c7586a2 0x2d40dc4c7b84e2))) (q (q (w 0x31fe1118b6a98fb 0x9c2640c28716d1 0x1f42641c1b7036a 0x1d6a642c0f701e6) (w 0x3dc0c04c87834e 0x31d60cc8c749913 0x9e4599c19d1665 0x2a060a28a809917)) (q (w 0x170a646c4170bcd 0x1d3260bc5cb182e 0xe2a647c75901e6 0x5140bf4c91932a) (w 0xfac2e685c69927 0x325e13d8908992b 0x15da2bac58b0ae9 0x9342f34c9983b2)))) (q (q (q (w 0x327613d825a9937 0x60a11dc23b0b8d 0x258a64fc141016e 0x13d2650c0f501e2) (w 0x328e5e2846908ee 0x3296001800b01fd 0x22b2653c47708d1 0x1a412e4ca983b2)) (q (w 0x32ae056817c84bb 0x22a2656c2790711 0x32c64528caf8c82 0x29d630a89fb14e9) (w 0xb025eac6b117a9 0x4bc0bf4cb385a2 0x1ae4355890c996b 0x32de2a88628921b))) (q (q (w 0x32e62e2840d0b95 0x17b4366843718d5 0x1bc038872698d7 0x1e7c03587329977) (w 0x10cc3994cbd9976 0x32a6654881c997f 0x27ca660c6cb1839 0x36c2464cc384f6)) (q (w 0xfbc28784f4998b 0x3326098817c998f 0x20c43cf81250ef5 0x33362ef85c49997) (w 0x180a667c6cd11c9 0xeec2144cd18d7e 0x171464d834499a7 0x1acc3794c9b9972)))))) (q (q (q (q (q (w 0x195c42246f38d72 0x335e32e880a99ab 0x231400680070dfd 0x3400387be99b3) (w 0x1fc0c04cdb9076 0x269a66fc0e519bb 0x1acc2714ce18282 0x19046024ce38d72)) (q (w 0x6dc0da826a99cb 0x339e0e9800d000e 0x84023891d0ded 0x8641a2826d04d6) (w 0x9ac0238be299d3 0x11545cc4be384da 0x33b60088cda99d7 0xd12379c3ed0de5))) (q (q (w 0x24745f14cef8286 0x339e0088ce699e3 0x864678ccf10689 0x1b861b786e099e7) (w 0x18aa67ac19d0719 0x11dc2354cf788aa 0x3437b4cf989d2 0x2b6a67dc7a9000e)) (q (w 0x4467d4cfd886e 0xbc41a04cfb8f52 0x1e64120824719ff 0xbd41354d0199f6) (w 0x1e6467d82191a02 0xc5c18989df06d2 0x1ab467e42f58dc2 0xbd61b782f499fb)))) (q (q (q (w 0x184c30b84131481 0x340e03f8aac9a03 0x341606f813f0305 0x5f257dc58d15f5) (w 0x1fc0db4d0781ce 0xa34135826f0436 0x342e21a853e9a13 0x2412686c0bd09ed)) (q (w 0x343e35c86b7086a 0x2e52688c17d05e9 0xb5c1a04d138e52 0x80c0fe826a9a2b) (w 0x1adc1f684289a2f 0x1acc6754d198d72 0x34661dd8d189a37 0x343e0348d0f136d))) (q (q (w 0xfea233c47708cd 0x46268ec4f715e6 0x8741174d1f805e 0xa1c67e4d2184e2) (w 0x349603f81829a47 0x2ab610c8aad0689 0x39406f896b02fd 0xdb417a8d1101ce)) (q (w 0xb3c68a4d1186d6 0x204466f8ac49a2b 0xdac1b482f51216 0x10ec43e4d279a22) (w 0x13f43c7443b886a 0x7941384d2989f6 0x50c09f897a9a57 0x28dc3974d2d906e))))) (q (q (q (q (w 0x1ab44228841107a 0x349a51bc3690d6e 0x344a697c2f51876 0x334c41e4d31839e) (w 0xfb433186611066 0x20c441a8d31107e 0x1ae435b813f0282 0x34bc693807d00d2)) (q (w 0x334e17a83691a22 0x219424e8a0710d9 0xdc32e80d10232 0x1efc1d183a70262) (w 0x1ec66981c30e2a 0x1ab4697807f00fa 0xc4c688836905fe 0x349c07383170636))) (q (q (w 0x12745f443a785ea 0xbfc5f080d10232 0x201a5f0c80b101a 0x2f843ff86f31a26) (w 0x1ab400d87f90cba 0x73c07383130246 0x2f3c3fe8d270636 0x1dcc09f814313ca)) (q (w 0x344417a89390262 0xe9e69783a706da 0x2f3e09f883b0021 0xdb45e580e719b9) (w 0x9cc67a801497d3 0x9c4673834b00f6 0x6e40da87070682 0x50c0988be90abe)))) (q (q (q (w 0x74c5e58bcf19b6 0xda417f86ad074e 0xc5c1898d1106da 0x6da1d3c2f51a4e) (w 0xda40e98bcf17d2 0x2f843ff4bcf809a 0x6c3fc865d0de6 0x1ff43b988071a5e)) (q (w 0x51c09882210432 0x39c091836d0d5a 0xc6c18b83a7179e 0xbd46888d270626) (w 0x1fc137431b800a 0x90418d893903ca 0x349c1898317179e 0xc6e1d382f51a22))) (q (q (w 0xfb467184ff108d 0x20fc3bb88351062 0x1efc10e812d0282 0x13409183691272) (w 0x349c1898317179e 0xc6c1d382f51a22 0x4fc10c89e48de7 0xbd45e7831b0de6)) (q (w 0x349c18b831306da 0xbd668883a7009a 0x1ab45548cbf0a81 0x12d43ad431b8d72) (w 0x2c3430b43a7914e 0x1ae43568b508de7 0x1ffc5a9880896a3 0x2f3e406874f100a)))))))) (q (q (q (q (q (q (q (w 0x2a3a5f0c5091849 0x4b45134be9809a 0x289e09f8a26997f 0x1fc03d807d0029) (w 0xbd432a832299a7 0x338e133834899b7 0x209267ac4631a39 0x348c4134d1186d6)) (q (w 0x336e3318cda9a47 0x94c03f836b12d5 0x2e6627d8b989a4f 0x2f2a697c36b1035) (w 0x51c1a24bcb86da 0x34ce15f83429a63 0x34d663e80830305 0x34ca69bc21f0689))) (q (q (w 0x14244544d399492 0x21fa694cd290efe 0x34a429e4a6594ca 0x1d1c32087429a77) (w 0x34fe35686749a7b 0xd126a0c49d0ce9 0x50c0bf8d438092 0x151c58b851c9a8b)) (q (w 0x20641bb87fa9a8f 0x5fc63683429a93 0x352e037842698db 0x31b26a6c3bb102d) (w 0x30543ab4c6d9a8a 0x13fc13882250ec6 0x1d6c3a4876b004a 0x337c0c08123028e)))) (q (q (q (w 0x1fc35c86b302fe 0x1eea6a2c6e11216 0x2b140bf47bb80fa 0xc9c48587bb8f76) (w 0x35163708d450ea2 0x35126a7c1b90691 0x4fc0bf4d4586d6 0x354e1b587509aa3)) (q (w 0x1b844858d271352 0x355422586e09aab 0x349c0bf4d459a8a 0x355e0988d559216) (w 0x125a6acc2251729 0xdac3ba4d5b86d6 0x1ae43598c189abb 0x604012891f1a22))) (q (q (w 0x2b1409181471036 0x13c2a34c199216 0x306427c84fd137a 0x35741b581471036) (w 0x35546ab890b1a4e 0x306611285ca809f 0x20b2693c0d9160d 0xdac3964d5586d6)) (q (w 0x35466a8804e9aaf 0x83a6afc4150a91 0x133c1f183e50646 0x145c28c83b50a96) (w 0xc8e0e581030a92 0x145c586836b1a45 0x10545e84d238396 0x355c1918d2302d2))))) (q (q (q (q (w 0x26f46878d2e8647 0x2dc0558d1d0646 0x99c6ad8d1102fa 0xd8c1b0822504c6) (w 0x4c6a283430692 0x26dc027813f0016 0x242c6a8807b1aae 0x2a8c68e43239aaa)) (q (w 0xdac41449bd8016 0xea41d5851c9a1f 0x187c31e8d0e8a3b 0x137c2dd86a10a9e) (w 0x1ae435b86b30d5a 0xb7c05b83ed09fe 0x26f41b3817d1a5e 0x84411282191a22))) (q (q (w 0x4fc1a183490696 0x357448589b7009e 0x4fc5c78d550646 0x34a4501404f809e) (w 0xc8e28e8b2285bf 0x155a28eca4d1a7d 0x247431e82250cb2 0x155e009853b0176)) (q (w 0x340230fc5cf0f59 0x31a2501c26b044a 0x6dc67d8d1183be 0x348e3ce82190446) (w 0x9ac03c80750369 0x348e3ce8d2304da 0x9a2027c04f0dc1 0x34a614781df00f2)))) (q (q (q (w 0x351621f84450769 0x354600f802504dd 0x355e148828d19f5 0x33a6126824919d1) (w 0x33326aec7a90e51 0x10045494d61843a 0x180c11c81f50592 0x1afc302869f0d3a)) (q (w 0x2a4e09d84f48593 0x17bc3044d6387ea 0x1a0457c87a29acb 0x359e3d4879d0f6a) (w 0x35a62fc827b15fd 0x35ae14a829719f5 0x114a6b6c0330231 0x114e1d583a3161a))) (q (q (w 0x1f9a6b7c52b17c9 0x2c342a247e78d1e 0x2e463678b909ae3 0x24226b9c9ed0c51) (w 0x111c1da4d758d9e 0x35e609e84f29aef 0x1aea6bdc4fb0f45 0x1a0c3da4d7d8bde)) (q (w 0x1afc6004d7f8f32 0x25de36789769b03 0x1ffa6bac1a71ae9 0xbd408d47ff93fe) (w 0x2114255875293ff 0x203425587fa9b07 0x1fc43a786570cc6 0x20ac25587509b0b)))))) (q (q (q (q (q (w 0x1d3425587149b0f 0x1294255875c9b13 0x1da425388b49b17 0x12d43ac4d8b9b16) (w 0xeec2bb4d8d910e 0xeac1d7844c9b1f 0x362c6c688949b23 0x364e27e87e69b1b)) (q (w 0x21ba6cac3ed11bd 0x258a6cbc757094e 0x27b43134d998cc6 0x129c4594d9b949a) (w 0xf8401b4d9d8ece 0x1ecc25287a09b3f 0x25ba6d0c6570cc6 0x1ec26d1c3a91696))) (q (q (w 0x8041374da58cb2 0x16846804da7840e 0x36ae14386069b53 0xad4671cce30305) (w 0x1f44f84dad81e2 0x36c615883429b5f 0x2e326d9c3bb160d 0x31f25c6c6b90d66)) (q (w 0x36d61a183450446 0x1e926dbc36b1031 0x24d649a87270352 0x36e64138433102d) (w 0x171a022c04500cd 0x14444aa4dbb8422 0xd5409283309b7b 0x370606481209b7f)))) (q (q (q (w 0xb826e1c071102d 0x17d449942e18c7e 0x133418e8dc09267 0x371625e8adc863b) (w 0x20542978b131032 0x264a6e3c3251042 0x156a6e4c0df01ca 0x159c390455b873e)) (q (w 0x1ca62b387288e43 0x33e22acc5670ab1 0x15ac2f24cf98176 0x328607c8ca08bcb) (w 0x3722014c0290afd 0x1b0c5b4457f81ce 0x2b6e35f8ada9b93 0x30924a1c0111285))) (q (q (w 0x1afc53d4c258d7a 0x33162988cc494f7 0x2fda6e5c5291855 0x14ac3ec4dcd81ca) (w 0x302e2968c0a8fb3 0x2eba5d3c681174d 0x1af462c4baf8a56 0x149e293857898b3)) (q (w 0x30fa2bcc6cb16f1 0x1b146b446cb8d1a 0x30fe4c88b3c96f3 0x306a6b4c6bd140d) (w 0x1a144004c1b8caa 0x15962b286489003 0x325a324c6cd1901 0xdb464e4c8186d6))))) (q (q (q (q (w 0x10160d08404992f 0x36a24dec1411379 0x74418e4c9d838e 0x36a635e86ba863b) (w 0x28fa5e6c6bd1799 0x14c45974a3f8a66 0x373e36186a0965f 0x2eaa4bfc56312fd)) (q (w 0x14a42724bab8d8e 0x30c62968c309ba3 0x24226e9c36d04b5 0xda45c3490986d6) (w 0x16462b08590970f 0x35ba298c5311759 0x1b1c2a04bad8be6 0x35d61b58d749adf))) (q (q (w 0x30ca401c9911005 0xdb44914c338992 0x1fae35e87ea9bab 0x14f2546c6c91519) (w 0x1441fc4dd78a42 0x250a6ecc5c30b8a 0x1a04605494383a6 0x2e862918ba09817)) (q (w 0x15e2294c529181d 0xaec2ab45798a4a 0x1b2e2fa86ca8aaf 0x3302400c6c51001) (w 0x1b0c33c4c0f8a4a 0x31be0e78c6e8cf3 0x320263fc00b18fd 0x19f46d44c818d9a)))) (q (q (q (w 0x2d362f98b4c9983 0x28fa3f1c52b0fc5 0x1b0452e4a3f8bda 0x2da63678b6894bb) (w 0x2e1a5d5c1a71755 0x1b346ea4b878d86 0xeec21a8d4a9b53 0x18dc4c64d4b8a46)) (q (w 0x62c3c74dd58b0a 0x20ec6764ddb916e 0x37761b786ba99db 0x211c6efc35d1b9d) (w 0x2e2e2f58b8a9bc3 0x30925efcbdf1045 0x13e42794de389fe 0x220c21a87469bcb))) (q (q (w 0x1c9421a877a9bcf 0x37ae1d48a409bd3 0xfe26f6c3551849 0x13ec68d4def8812) (w 0x15a42b586129a37 0x220c1dd88d69be3 0x72433081ec9be7 0x79c0ee89f49beb)) (q (w 0xbf432e8cb29bef 0x1692659c005003e 0x1ab461b45a59bd6 0x4b452c4deb8d66) (w 0x2d9e2198b669bf3 0x2f8a5b2c6b916c9 0x16346c74dfb809a 0x37f65a887449b1f))))))) (q (q (q (q (q (q (w 0x23aa5bdc6b916f5 0x32d26ffc8d70b1a 0x13fc53d4e0180fa 0x170c028822a9c07) (w 0x1ec0c0422b8b8a 0x3c407a8c829c0b 0x1ce421b88729c0f 0x374622a8dd09c13)) (q (w 0x179a705cbf90f69 0x239a706c5c51972 0x320a707c8d30b1a 0x3d417e4e118022) (w 0x4438a4e1383ca 0x38564648007001a 0x225a70bc0f10305 0x53a70cc8930c82))) (q (q (w 0x8741354e1b8166 0x387e02380809c3b 0x346e37f8d1b12f1 0x185a710c0b30685) (w 0x293433a4acb9596 0x389633187fa9c47 0x2dea713c51915d1 0x10dc56d4e298956)) (q (w 0x38b632b880c9c57 0x232446286411199 0x25e43208cd89c5f 0x1c00680110e2a) (w 0x440dd4e319c5e 0x38ce2b38007001a 0x6d271ac2af1285 0x10dc43f4e378022)))) (q (q (q (w 0x15443164e398e86 0x239432088e09c77 0x1e2c27f88a49c7b 0x39063598cb69c7f) (w 0x20aa37ac6db0de9 0x1ec2721c8290c82 0x2f41a14e45949a 0x2062723c1491556)) (q (w 0x27b45e44d879b0e 0x2f2635b87a10f56 0x34360a48d0d0685 0x2632724c22519e1) (w 0xe9423e4e4b83d2 0x13d223ec39f0736 0xd7453d4e4d827a 0x197432b8e449c9f))) (q (q (w 0x39461fa8bc49c8b 0xd2471a83630689 0xd84157833e9ca7 0x395603c8270867f) (w 0x1bda72bcd8d0a79 0x19844c64e5983ca 0x33a46ae85c49cb7 0x33a61b48799044a)) (q (w 0x1bda6aecd5713bd 0x11c37b4e5d80f2 0x398600f80b31cbf 0x178c11287291c19) (w 0x1b840e383690f32 0x16da731c9df0522 0x173c35b86b313da 0x354437b45b78f5a))))) (q (q (q (q (w 0x16de2db87b493db 0x1ec43d982ff0a39 0x195c3d984ab0cba 0x198c3d082f50e96) (w 0x12ac6e5451d8dc2 0x2400786f69ccb 0x355e6ab826a9ccf 0x1eb219fc139067d)) (q (w 0x2cc1a44cfd99fa 0x39ae32b86e09cd3 0x19743d88de30f69 0x4d40a4876d0f46) (w 0x1ecc48e83490696 0x1e6437082b51cd6 0xad41a04e6d86d2 0x396672c89de9cdf))) (q (q (w 0x1b841b487990272 0x1e8c0a58e589ce3 0x39ac3d987b51bc6 0x1b8432e87b10696) (w 0x1e641a48e710eda 0x397a72cce6d06d2 0x9c44ef4e5f803e 0x147472c82fd1cbe)) (q (w 0x1e641a48e6d0dc2 0x30943da4e5986d2 0x9a403a87269ce3 0x247a739c273050e) (w 0xabc1b34e759472 0x173c2e387ac9cef 0x1c9c21b8c390b9a 0x1e7c739804b00ea)))) (q (q (q (w 0x326c1438cfc9873 0x1bdc69487290e4e 0x1ebc3da83391872 0x1b8472c82af1aae) (w 0x39b43cf83690f32 0x38d4123826a9873 0x1b8472c87a91872 0x1eb261cc3690f32)) (q (w 0x273c48f87ab1c82 0x1ec452682a31872 0x1e643708e59056e 0x35ca61cce6b06d2) (w 0x79c71a87ab19d2 0x1ea45268c3903ba 0x1ec41518e6b0d66 0x1e643708e59056e))) (q (q (w 0xd0461cc9df06d2 0x171267ec3690f32 0x2f8a6abce0d0492 0x33a471a85c51cc6) (w 0x39b473386e10f52 0x30e41b48799068a 0x33f41518d7313be 0x1ec4359856f131a)) (q (w 0x1e643708c391242 0x19843d54ce986d2 0x29343708ce919fb 0x30e473589210f62) (w 0x30e61b487990dc2 0x89410885b70f5d 0x1eac61c83690f32 0x83a674c6e10cc2)))))) (q (q (q (q (q (w 0x33a46ae826f0036 0xad471a82f90dee 0x1b8428e87a9055e 0x1e6461c82230432) (w 0x398417e4d7386d2 0x35740ee826f1c83 0x864370851d19f6 0x35761b487991872)) (q (w 0x1b8428e82671c81 0x3041704e419872 0x12ac0d181050cea 0xa4c3a587270622) (w 0xbf413780d301d6 0x1b8428e86ad03ca 0x98468040c193be 0x30437b80b305fa))) (q (q (w 0x864370851d1aba 0x390461c82250446 0x277c1b487990686 0x195c3d98d7319d2) (w 0x277c37086630f42 0x162c5e4879e8183 0x1b8433086630182 0xda43cc89df044a)) (q (w 0x12ac71140c19872 0x3ac3d9874b0622 0x198c17e87a10cae 0x1b8428e86ad03ca) (w 0x30419b87b113be 0x4161b487991872 0xc442558e451a7d 0x41437b80e10e96)))) (q (q (q (w 0xda43cc89df0446 0x1b8432b87b31872 0xb862d28d00820b 0x9842db87af1bee) (w 0x86410887a903ba 0x30e41b48799044a 0x169637086570ade 0x14742d2810505f9)) (q (w 0x277c06083370dc2 0x30661c83690f32 0x33f2082c4ab1ad1 0x1b8433187a10182) (w 0x3792060c6e10cba 0x30943d9451d889e 0x16de0a48be28b4b 0x1a82370c3bb0f3d))) (q (q (w 0x19f46d24bc98d02 0x1afc320869e9873 0xc245044ce98b9e 0x345468b8e329413) (w 0x35762a5832499fb 0x323c0a28ba309ed 0x1d543af8af101ee 0x19046ef4af18eb2)) (q (w 0x13a424c817c9747 0xf54299874b15e2 0x1d7c287850d076a 0x1d6458a8755064a) (w 0x2ba46ae87570a5e 0x2c54297850f0eb2 0x1d543af83250eae 0x121c07b8c8e8933))))) (q (q (q (q (w 0x1cae35e872a95e3 0x1d7c00680110e99 0x1c6a647c75f000e 0x22f4008800d000e) (w 0x37de10c891c9ae7 0x388e0088007036d 0x44006800713d5 0x76440b4e4190ee)) (q (w 0xda41994e5990f2 0x17e42fa88ce8667 0x24de49b823e9cc3 0x24ca731c1250efd) (w 0x2fac2cc493386d2 0x283e3448a0e8b33 0x2d525f5c4410769 0x4ac7314b558776))) (q (q (w 0x399e5d788309cc7 0x20fa735c06f10fd 0x1d62736c6890d0a 0x1aea739c0db01aa) (w 0x1b1c5b94e798d8e 0x2dce19288370ea6 0x1c1c4bd84fd0fa1 0x44003897a9cf7)) (q (w 0x67c00a4e7d801a 0x66c3914e7f8e0e 0xda45094e81833e 0x4a4095876c9427) (w 0x14ac296879e8253 0x1d4406b88188a5b 0x241440b4e839ce6 0x3400a4905904a)))) (q (q (q (w 0x39f64558e7c9d0b 0x1bf2743c06f0849 0x22ec0068011000e 0x33660088cd89d13) (w 0x2352745c4ab1861 0x10a2746c82b03b2 0x1c42144e8f8a66 0xba2748c5f90776)) (q (w 0xda41984e9381b6 0x3a5e13d83849d2b 0x1c474cc3bb1d1d 0x3a760ec8a089d37) (w 0x85a74fc01f02f9 0xda41978331007a 0x38c07681b6842f 0x3a8603888728663))) (q (q (w 0x3a8e2fd807113e5 0x165a752c5f90d75 0x115457e4ea787a6 0x3aa61b780c095fb) (w 0x22e1f0808b006d 0x3aae2fd85f510f5 0x2d2a756c2030535 0x222c3be8519109e)) (q (w 0x6343d54eaf8982 0x1ec4954eb18ec2 0xeec2fb84269d67 0x93c124809a9d6b) (w 0x1ae03587a0849f 0x1aea75bc5010df5 0x1a543394eb993d2 0x2ec61ac8bb09d77)))))))))) (q (q (q (q (q (w 0x337c75ec12f12c5 0x3af675e817e9d7f 0x4c4636cc6d02f9 0x3b0e1268cf09d83) (w 0x3b1628285010e01 0x2dc2763c3f50b95 0x141475b4b718962 0x3b260e68e0c9d6f)) (q (w 0xe1a765c5930e01 0xf443384ecd932a 0x112a767c4b10a82 0x640ed4ed180f6) (w 0x3b4e09a89628033 0x28ca76ac12d134d 0x225c34188931c32 0x3b5e187897e9467))) (q (q (w 0x9b276cc07b02fd 0x1d44f84edb844e 0x3b76284877c93e3 0x13da76fc12f1621) (w 0x1706232863d0b82 0x224a770c5eb170d 0xda41c34a7d94fa 0x3b961a986c31dc7)) (q (w 0x152a2ecc6d90bb1 0xda475c4ee79696 0x262475cc6c30d06 0x20641b48a7d0cb2) (w 0x29f610883530d06 0x1cd4774c4490c29 0xa344cf4eeb8b9a 0xda435d4eed8522)))) (q (q (q (w 0x1a0c36189891ddf 0x29f653e88329de3 0x1cd41f384490c2d 0x9ac13681910042) (w 0x221c38e8273070e 0x1b0c1a987a10fea 0x26247704ef386d2 0x29144ca8ef31122)) (q (w 0x3b8630d86590ca2 0xf4c20385ff0e21 0x309434f823d08de 0x386438e86750ce6) (w 0x22244268895132a 0x224c1a986c30d06 0x17741f785c688df 0x27a4329846e8bff))) (q (q (w 0x21ba237cee11de2 0x194c4ca4ee18be6 0x151c28b8d449de7 0x2d2c77bc54b1deb) (w 0x1cd43be8ef99672 0x3bf632889949df7 0x3bc277fc0330769 0x20cc53e846f1dc2)) (q (w 0x62477d888688df 0x213c44581950322 0x27a253ec18d0eb2 0x153c4d64ef18cb2) (w 0xcbc519869f0422 0x1a0c1b48a61130a 0x224c15483530d86 0x223c77889e90ade))))) (q (q (q (q (w 0x16cc51949859032 0x291453082a9065e 0x26142f8888d0cb2 0xd4c341881906d2) (w 0x2a3c0918a828b67 0x26161b4818102fe 0x1df24d6cee51065 0x68c0ce87591daa)) (q (w 0x1fc03e873512c6 0x26b44c28a3380f6 0x11bc41983530d06 0x37c61649859dfa) (w 0x261632c8984935b 0x258a541cb1b170d 0x3bc603f807d19c2 0x2e1c66f898f02fd))) (q (q (w 0x1d64541886f1de2 0x20644198ee5060a 0x5fc0918e949507 0x20cc40c82a91466) (w 0x2a0c41983530d06 0xc1c7724a839126 0x16cc4c28a829df7 0x1df2237c46f1066)) (q (w 0x68c0ce87591d7e 0x28cc0c0817f0166 0x2616778817e8b67 0x2612519c35514f5) (w 0x260666f8981131e 0x185a4c2c4ff1109 0xda46df498f87aa 0x2d2c2a34a838d06)))) (q (q (w 0x3afe06181009b7f 0x21ba778c61b1489 0x841f34f018af2 0x3c0e3478eee87cf) (w 0x223236fc6df0da5 0x265452a4f058be2 0xc7c2d0867a94ab 0x3c266a2854c9e0f)) (q (w 0x5f40bf80df12c9 0x304c264854692cb 0x26b466f8ebc9e17 0x1f409689629d7b) (w 0x259666f8ebd12ca 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048975366),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,10847144907794660253719),(20,109413622153383),(26,7822338328240803946633),(33,792727552393306248),(34,918845935957803149),(39,12550848575),(53,7895918079570966880271),(69,941344690694856838),(83,836881924411169340971496931398),(96,10603716638),(99,64383048328715367900954771),(130,4612231017210057261081),(148,711654509138894875),(166,878304192523108507),(170,9135411188751258165245873797788206449078548275226),(171,6715331001493094449206),(213,80273610948643),(218,873790146729820294),(219,873792345753075846),(220,873796743799586950),(221,124804368777350),(223,14905419600110310195234),(224,873791246241448070),(225,873793445264703622),(226,873797843311214726),(233,107214464712872),(237,10847144907794660253702),(245,119309226336310),(246,1035923583082487942),(247,1035927981128999046),(262,8597119583838369095820),(267,737849139562564882072722587692),(277,8707921672960638042284),(278,1053937981860438154),(279,8633913992245169733770),(280,1053944579064422538),(285,584378730387581885042152300558),(287,95663820357678),(295,1067467472507117710),(302,5276264235128024588326),(334,131953275027600),(335,36574175471427834958241839),(336,1080963428250878096),(341,16617053857906804222975521130776256530),(342,11289920815357093109778),(350,1089973376620331187),(351,1089971177462849682),(352,1089973376486105234),(355,37178785752499914044407826),(356,11419342045014585244566313304051625199407806750754),(357,56221765929555001138872352),(362,1103514961828012178),(367,123159933321309),(368,614091106010991057464523587752),(378,12416393279),(397,5313171253318463774752),(398,75263159416390583672053896),(401,123709689503900),(402,1835103),(405,8892357587952868188354),(408,7932973744041330139274),(409,549472143847800858),(415,6899906541816393212043),(440,1053958323832209555),(441,508939196640346150),(442,4612235507613666000927),(455,80273610948675),(464,1427417853996346823380293926303540348698820674),(467,9150566928848098377817),(481,126458200129735),(482,117661167575174),(483,126457260597382),(495,132506990485680),(499,1049465169229701263),(507,128657491853515),(508,119860459298954),(509,128656552321162),(510,128657491845258),(514,563003286044213277),(541,131947905556497),(549,102815008792718),(553,8892384612849704247497),(555,66499000536422646266601518),(563,995415378779332754),(564,1089988771796639890),(565,1089990970819895442),(567,7896044233145682206806),(569,131953610055734),(574,131957167513787),(578,73752592536779443454320793),(580,309521584070567438007828676663),(587,819754099772031030),(588,121506236194840),(604,126456051916854),(609,10671570967),(614,9187505488733100589209),(618,1026942225639678146),(619,1117018616703426774),(654,120406858768467),(659,67077592064031),(660,517963990832963654),(662,10603978843),(664,396364600662286361),(669,1094478076094660755),(681,194621209395299),(683,9003105586046356021395),(684,1859799),(685,16242262243),(687,125903880405126),(690,297140974714950986839901093940),(694,136355885326525),(698,1049399193229869094),(700,508960090381475872),(701,819708464468508697),(703,716156463526002742),(705,8966198612941531087050),(707,1040428282691272873),(712,2454431560583041301546289728946210),(715,13282160193960348811304),(716,2434166482744992868098160277864488),(717,1121528814205984976),(722,74959230550247482564509726),(723,1117024664621220008),(727,21270183535851543102898591488895836242),(729,7895994680899423969297),(731,66195846802871445708161179),(734,1058449279075868826),(736,604188190085763263703031169171),(748,2271899778577775211286597128749090),(749,13429788193594314162220),(752,131957302051020),(753,131957302050988),(754,130307833176236),(755,131957301805228),(767,1085496717511073962),(773,3948026620171965292614),(782,37178786009211140923908118),(783,8633787863964255625246),(791,1089975025887764626),(804,563012079787966481),(805,13724936101522781667380),(806,136355885498548),(807,136355885252797),(820,36876702128283715625492562),(828,562982392168710161),(840,117572611304058400652607546),(869,486447590205251631),(872,8154037394664548139040),(873,14315123789751604543522),(874,15089887040847405711394),(875,14499591230488700059682),(876,14647165183078376472610),(877,14794739135668052885538),(878,3187043),(879,10884029392041627942946),(880,711625371812421662),(881,1094504467595583690),(883,2150183021712667094620374800023562),(885,2271877479334687806636249575604240),(887,3186995),(889,72846340947976033335263408),(890,11695686131284848214050),(891,711649014735487006),(892,14315123807345938333762),(893,14942313105852063088706),(894,1035908187906162790),(895,1089951383434608754),(896,15052993570294320398402),(897,3187027),(898,1080944184179867760),(899,702641815480746012),(903,4058707085713667104838),(904,2271899778577775247328590166507564),(905,13466573562360965169186),(906,1116972981198831736),(908,1094477525197996179),(909,1053922586415644778),(910,68723436617776),(911,15705358563),(912,2040035),(916,1859767),(917,170161456641856318416019719584051129450530),(934,684627416971264024),(952,508960089509019662),(969,4722803380417313628177),(970,73146911988722182323912850),(987,544969643799085081),(989,463044587274601270700449153078),(991,837749804301860922),(992,563003285842886688),(993,396364600662482975),(994,4612181467718820020255),(996,4722911452513108885536),(998,64684431147823790921138262),(1000,981864992377716826),(1002,4722645738485893562397),(1004,3948067152569081397327),(1006,122408203798455938494070850),(1007,391843957598208031),(1009,576519582283063358),(1011,3468402267056396263453),(1013,309521886523477860438885892200),(1015,98967590600828),(1017,1085495067505197165),(1018,4722803366122387603487),(1019,8634067138824306376842),(1023,9150593984535890436142),(1024,4612231017211802509404),(1025,73148646153823890047664332),(1142,65289816507438526236926088),(1143,914292853273387078),(1144,15435964527),(1145,596758131887771846590951170242),(1146,131956831797359),(1147,33247747651866065744683025),(1148,4722645736836022140945),(1149,4058747620858488348719),(1150,9150621011627119288416),(1151,9150621011629736509529),(1152,9150666047626010296409),(1153,4722875423716156899345),(1154,579410948569057518894461665294),(1155,8412692696941886718105),(1156,576490992094674969),(1157,12215238719),(1158,544987784935637017),(1159,4722803380417380745247),(1160,53332220182559),(1161,4722915984153504366654),(1162,66524144877606),(1163,15839617219),(1164,129207784136843),(1165,1026940026280878283),(1166,103366643761299),(1167,1058448728514674830),(1168,1094478076094898346),(1169,4722875423716157022240),(1170,1080949679992578107),(1171,10671513742),(1172,8670739917045080899614),(1173,1085463728873414798),(1174,128657491705979),(1175,12483739711),(1176,131956831281259),(1177,481917598943272974),(1178,123155906691105),(1179,102266259095598),(1180,12483674175),(1181,38690090776634818042658848),(1182,316949224232560298457716695088),(1183,8965991420966902775942),(1184,968374535870169230),(1185,1026919683100868776),(1186,136355885252793),(1187,4169459590705384341542),(1188,4464621033075656671270),(1189,4722911480553876947000),(1190,4612231016111619637304),(1191,1085496714558021771),(1192,563002184183513120),(1193,563003283695140895),(1194,8412728728488691384474),(1195,576493740873744415),(1196,123709018415257),(1197,118208171548814),(1198,118208171557017),(1199,1058466873409495179),(1200,716157013415608374),(1201,963850593868234838),(1202,7895994680904189681750),(1203,8302003194510626160776),(1204,5866722219609308495918),(1205,55011991514685236757053486),(1206,576493741612072992),(1207,132506252411081),(1208,4722803382616404000799),(1209,707150362641645626),(1210,119859250683962),(1211,1835137),(1212,80273610948732),(1213,1008886590141939808),(1214,6862904954082770862138),(1215,2535581007851665260734022372622370),(1216,64683988425964918957326415),(1217,427874403951575069),(1218,8043744255183340355613),(1219,1058448728581857422),(1220,14362591327),(1221,64080595611984007657504902),(1222,16242229475),(1223,1085495067035623600),(1224,14765744323),(1225,819735405792378934),(1226,1117010367546572857),(1227,9150593984536427307062),(1228,1117015865104793657),(1229,846779546229497995),(1230,4722929496602459209788),(1231,963869287847886934),(1232,131951999442974),(1233,990912324880752787),(1234,96217939001483),(1235,87421510426771),(1236,102815008759955),(1237,986391133402873998),(1238,716158662683549838),(1239,842260551895662682),(1240,1058448728581857446),(1241,788217356300238987),(1242,842269348257251467),(1243,12214452287),(1244,316950433232094832885995364381),(1245,1062978718233223343),(1246,128657558593683),(1247,120410952949907),(1248,4722803382616874156064),(1249,86870076629022),(1250,36876480672772091640733722),(1251,136355549806721),(1252,121508719665298),(1253,131956831969391),(1254,1080992564033478686),(1255,1040432130981970062),(1256,126454441304094),(1257,8929260079443331440723),(1258,128653464559646),(1259,10469482555),(1260,563013182722654270),(1261,95667981099054),(1262,128653330300989),(1263,11678236735),(1264,136350046027871),(1265,576491541850488863),(1266,783706608773414958),(1267,121508115734677),(1268,126458199400534),(1269,80273610948686),(1270,53199193135121246081597470),(1271,116560246309013),(1272,842269899086766219),(1273,4058499894839288782862),(1274,74962293209726508034556072),(1275,131957099716711),(1276,8486340030308973068315),(1277,132505715417264),(1278,4722915980854365380670),(1279,972861642219094079),(1280,1053965469784858720),(1281,72846340763301508094984358),(1282,131957301846188),(1283,4722929499351238246456),(1284,4464503913093844484121),(1285,562984042040131613),(1286,4722911482202070384665),(1287,4243030393119402549274),(1288,4280162597888548659250),(1289,517946396499173414),(1290,120409073901718),(1291,8892384587557446713513),(1292,37783396483988588099002448),(1293,136351858475181),(1294,8892393616199057277072),(1295,120407194837134),(1296,94018915745931),(1297,846779546565034131),(1298,118761685803158),(1299,118210050646163),(1300,8486484158686758821927),(1301,564565645425489045818807885974),(1302,950326599370039394),(1303,544999333096251417),(1304,38690238463189494776291420),(1305,4612194984015327354909),(1306,4280162592940209168439),(1307,614090803521065516708879917104),(1308,129207784038539),(1309,87421711728787),(1310,65289669010057027776749704),(1311,508950193568473105),(1312,130307833036972),(1313,14429339750),(1314,7651246166),(1315,37782879894063338901184538),(1316,102816753819802),(1317,6309281903255692296206),(1318,1116979576859156510),(1319,16710811702),(1320,8633918497494601515146),(1321,4722911482202137485337),(1322,614088687310567357556127072342),(1323,136352528539703),(1324,100615985512595),(1325,120408805466259),(1326,4612122919273658318877),(1327,977373487780929670),(1328,8053899350),(1329,1117021357562339383),(1330,133049028091982),(1331,136347294523470),(1332,16711041110),(1333,136355750281302),(1334,8053997654),(1335,36876185524866912287866959),(1336,7651115062),(1337,828762947891413043),(1338,596758131740148347258279575728),(1339,806178421851078678),(1340,38690238463192243689455676),(1341,563012083009683516),(1342,117653515804703),(1343,36573806500493921026777110),(1344,8265127720761850642528),(1345,562982392370028573),(1346,391847256132993049),(1347,1008927826727501980),(1348,797207506949996576),(1349,56523849801498870038331424),(1350,72846488431799445792161824),(1351,8486322025257252348046),(1352,136349642858551),(1353,990912328102027403),(1354,33249260347934903093248014),(1355,8154037410059590205548),(1356,8744333220418295660604),(1357,1058442130840871051),(1358,990912328639144095),(1359,33249260347934903160397838),(1360,252231819058208793),(1361,116009148301459),(1362,4464391319254533922841),(1363,4243030392569445408790),(1364,4169401061505165950993),(1365,990912328639144083),(1366,842269349196808334),(1367,96218677321870),(1368,123709555384477),(1369,8633913992245169840270),(1370,7157994304219489812526),(1371,65977879126102),(1372,66499000446330310002368610),(1373,1085497268072218825),(1374,806178421918326822),(1375,851250702478344224),(1376,986391134678106271),(1377,14698438810),(1378,6899902026121131114550),(1379,72846488431793401230016582),(1380,716154810164428846),(1381,72845455270019982231797816),(1382,66195551528853929433546810),(1383,103915392934044),(1384,8855288433028480860304),(1385,8006823787225169404044),(1386,508958988453543953),(1387,131951059410991),(1388,4464621029226829250616),(1389,563012083009585200),(1390,68917073748282960992862402),(1391,1058469622188753101),(1392,4722911482203815600184),(1393,8412710712439907877058),(1394,123709555384531),(1395,74962293209726508034818248),(1396,8412728726839155589314),(1397,9187505493132019597506),(1398,4612235524110098907218),(1399,8412728725739174199490),(1400,7932816107608877383704),(1401,120410617782426),(1402,55011991501149145550733358),(1403,7896026202252887867535),(1404,8412728729038447247554),(1405,38690238458685345393074232),(1406,36876517660835281210138679),(1407,38690090848701209583083568),(1408,252231819058208790),(1409,1058466323049431179),(1410,15369715807),(1411,436897548205604886),(1412,136354072559711),(1413,981864992377716831),(1414,8892357587952331268290),(1415,8597209675625951494338),(1416,87421510361227),(1417,119858982019126),(1418,119856968753176),(1419,15101264077),(1420,1117016417008984216),(1421,14631485535),(1422,15369683039),(1423,963850593868234847),(1424,1094477526070542490),(1425,15101296841),(1426,14362894431),(1427,128657222615135),(1428,117657408626704),(1429,117659421892654),(1430,131955757547615),(1431,544983389170819097),(1432,436900847076180000),(1433,576493191117905937),(1434,8006463442074871758880),(1435,4538335941879778246681),(1436,123708816728209),(1437,4612235518061576962110),(1438,8634067138824709439682),(1439,544969643799281696),(1440,986391685037965471),(1441,549501284328915006),(1442,8670992143371883397274),(1443,71032767710572707816292511),(1444,8412710713539151020189),(1445,8412728726838417309849),(1446,4501487493027436552234),(1447,134702725243050),(1448,3579064710501799034897),(1449,4464621029226963206169),(1450,3800466176182080233497),(1451,62871522110316104501043340),(1452,4722915973706533027887),(1453,900821639964467334),(1454,72544035462848368970809406),(1455,36875705900513246224801823),(1456,1080993118353596618),(1457,716157013214765195),(1458,680091928083611711),(1459,4722875442959758254112),(1460,563003283695075360),(1461,8929066404872709161106),(1462,1085497267132694729),(1463,4722911482202070376473),(1464,38690090776634817505730592),(1465,67706708771828323725033504),(1466,38690238350587407987572768),(1467,1035925232752582790),(1468,544997684567400495),(1469,3800425643785434161174),(1470,386275982495501835262228914205),(1471,38690238350587407785787421),(1472,4722915978655342125118),(1473,10671570959),(1474,783679667718283310),(1475,68726859481147),(1476,846779545692643467),(1477,544997684231815238),(1478,3948013104425213616154),(1479,98416962257043),(1480,436883252742389785),(1481,4722929493302515032126),(1482,1058470171877130378),(1483,4722929486155488100384),(1484,4612235510914348630042),(1485,15101239504),(1486,1121520017039089872),(1487,4058644027621698166801),(1488,436896998114123801),(1489,4612235524110098858013),(1490,4464391319254533873686),(1491,4612095880082298912797),(1492,1058449279075721355),(1493,544988885387018265),(1494,4722884455656772460606),(1495,4243215057748501389391),(1496,15089999657227509891106),(1497,8929215044004330766538),(1498,1085463729074946190),(1499,1094495670428213395),(1500,6420178576768980861022),(1501,5030567472635424364516660964868128),(1502,990879339733221515),(1503,544999334170386520),(1504,1022417731398590602),(1505,66498742214450520209424524),(1506,986403780672577675),(1507,4722929466911148474397),(1508,4722929496600915697724),(1509,810743601982406719),(1510,563016481593057309),(1511,614090803521236669991085342766),(1512,66498447057536491931697290),(1513,990912328639324365),(1514,4280162597888548659282),(1515,6752292044734167334958),(1516,129207784521837),(1517,4722911482203211227161),(1518,8929070911221921120426),(1519,100063209373750),(1520,38690238458685344318980125),(1521,7158129430352400441490),(1522,4722884457306241327166),(1523,4722915984152900263998),(1524,69519950030899164897984651),(1525,72846193301957052722593937),(1526,7969817682696907849863),(1527,129207783759947),(1528,4501501008774590865485),(1529,7969822195092963901585),(1530,2271889873848535090615370251567138),(1531,87421241925767),(1532,4612231017211802476632),(1533,63475173277808086433841299),(1534,833236303968862240),(1535,4722884457306241089595),(1536,38690238463189494776291388),(1537,100615985414279),(1538,38690238436167345779466269),(1539,797232803033186448),(1540,1085496718383251629),(1541,562999986703556637),(1542,1085496717980950733),(1543,508960090113040416),(1544,66498926681891257304948876),(1545,8892357587952868163778),(1546,36876185524866912287842330),(1547,8670987639222433071242),(1548,1058470170803527855),(1549,8892393618398818992328),(1550,38689795628729638756933664),(1551,833236303968960544),(1552,8929282601297611768013),(1553,1121523865061097589),(1554,563016481593065532),(1555,15089945614031377539106),(1556,1049465718582927530),(1557,4243174525351855054870),(1558,716158662482223246),(1559,316949224232560306704590962721),(1560,4243161012903637934105),(1561,616567287988934789903635005634),(1562,4243016880121228550169),(1563,38690238463189493702164509),(1564,1040418383730794526),(1565,100615985504398),(1566,614085966046638405694568333408),(1567,1053963273782313164),(1568,6715308475241841565725),(1569,1053942376617959478),(1570,128655075172406),(1571,8486322025257252274310),(1572,846779546028163211),(1573,1116992766971658265),(1574,1058448728716075162),(1575,873792346357121158),(1576,36574175444404033942659089),(1577,1058448728715903115),(1578,837769594638655542),(1579,4722875423716425457696),(1580,563016478035976224),(1581,14315123789751940145186),(1582,8412728729037172129949),(1583,14905419600110645796898),(1584,986403780672577695),(1585,4722645739035112497181),(1586,851283146058317978),(1587,102816485294234),(1588,792729752825897095),(1589,62129386938385),(1590,873801694353547418),(1591,9150670557827942441133),(1592,616566986015765833424005963970),(1593,1085463728604979342),(1594,427874403884441625),(1595,103915862720668),(1596,103915862761628),(1597,56524034363538295227605134),(1598,873796744135131270),(1599,8929066404873044705419),(1600,508936997617008665),(1601,7158124910807975280774),(1602,8043748777478558138458),(1603,981868288160776225),(1604,118208171458695),(1605,576493191050797073),(1606,131957301944492),(1607,810742502202212376),(1608,614082943732089349876553744416),(1609,120407194714251),(1610,129204025663563),(1611,508967234186854414),(1612,4058752127206894788655),(1613,8855495625550381531290),(1614,1121528814071316649),(1615,986404327542382734),(1616,824246153117778006),(1617,599229175598864247485581377675),(1618,963870386017198219),(1619,1089992620221554834),(1620,8486511180284925698087),(1621,87421241958547),(1622,4722645739035045396497),(1623,981851247072927834),(1624,1089990964712218714),(1625,57128607994349596349423751),(1626,87421711663243),(1627,4501528034771005661234),(1628,129207784546474),(1629,711647911263723535),(1630,86871082655759),(1631,118208171581587),(1632,4612231017211601076286),(1633,4169459582458443063310),(1634,396364601467789343),(1635,1058469622188712090),(1636,102815008792726),(1637,837756402579128347),(1638,1085496717980573866),(1639,16107184252),(1640,4612194985665668907088),(1641,788217355763310608),(1642,102266863288378),(1643,100616991817774),(1644,8929251051358054056050),(1645,14429921343),(1646,96217938968711),(1647,96217938993287),(1648,120407194804371),(1649,56523849896095909200216214),(1650,38690238458685343916318749),(1651,8412526042313250930856),(1652,37783433413509931254767676),(1653,36876480686282890522845210),(1654,837768498281513018),(1655,846779545692659851),(1656,7158183480145401471146),(1657,7158183480145401471149),(1658,8634062633022300250250),(1659,4501528034769931788338),(1660,133055739748507),(1661,810742502202261534),(1662,8375664084311025746090),(1663,846779546699489450),(1664,1085496168627437740),(1665,851276548451590279),(1666,842260551761551502),(1667,100615985512601),(1668,72844938756707060769087634),(1669,38689205319407381053177873),(1670,986399381686542483),(1671,133053121708095),(1672,792729753027223687),(1673,8670996655217579475082),(1674,102816753819818),(1675,101716571013289),(1676,32342566113845914739662862),(1677,4908704644288060514651163515674650),(1678,1053962723422060682),(1679,7969898747490334834823),(1680,6862977020473640075402),(1681,463043982848657011876903919646),(1682,788217356300238983),(1683,3579064714900315496473),(1684,788223404620783751),(1685,824254950485901447),(1686,8264857502583775559738),(1687,119858981978175),(1688,986391685037899935),(1689,73146948904729977818398866),(1690,480374841093338395980164317318),(1691,846779545893945483),(1692,73146948904731627220058258),(1693,65892213129662372327915552),(1694,1089950282781990928),(1695,544999332492337208),(1696,977351496004698168),(1697,846779544618786955),(1698,8412728724089973784721),(1699,1013429777423040668),(1700,963870387493060671),(1701,33249260505578484384784401),(1702,819711762869313590),(1703,58639802099289691192901766),(1704,96768768532615),(1705,100065759191064),(1706,12214829119),(1707,1080993118353236138),(1708,8670987648018593210506),(1709,819754099772031039),(1710,14497218655),(1711,123709823754381),(1712,1085496717980590253),(1713,1058466873409249419),(1714,4722875446807511826479),(1715,8302030238648714092574),(1716,563016481593032760),(1717,8892141388778314014750),(1718,7969898747490334834833),(1719,4464548966684519170080),(1720,72846193360509896266252482),(1721,1053941280395296874),(1722,53330005327897),(1723,72846193301957052991029393),(1724,990912328639144093),(1725,8043492053604476100638),(1726,4722915984152900124719),(1727,102265185591326),(1728,4612235521361185693756),(1729,9150422813659485626426),(1730,783709904019308590),(1731,9150548930945954291766),(1732,74959009283906837427200087),(1733,1117015863091470423),(1734,1117015867252736089),(1735,36574175502955780592230438),(1736,131955691233424),(1737,3579091738697908314141),(1738,1053910488633172043),(1739,963853889651286094),(1740,824239005419749462),(1741,5030636815412618557277451804360734),(1742,8929233021562488823895),(1743,941344690761965702),(1744,824245599737683998),(1745,8892357587951592947865),(1746,127004197142558),(1747,128104850071694),(1748,62126165450784),(1749,4722875450107926020113),(1750,56524034363536646295732371),(1751,842269899086880907),(1752,846779546430816403),(1753,3800466176732373311510),(1754,58639839069350577686372486),(1755,117659958689855),(1756,1080963972637270070),(1757,129758144315435),(1758,8412728727937257545882),(1759,8412728728487684751513),(1760,7969822201690302128264),(1761,819684822149750799),(1762,68917073748282960992985282),(1763,8154438261760695328822),(1764,68723436552224),(1765,517963990832963606),(1766,87421443252359),(1767,563017031415988284),(1768,4501523517975896342554),(1769,495422350444281870),(1770,15235178663),(1771,4722803382617142657056),(1772,1062978719844090060),(1773,1008892086759727135),(1774,576527829895462943),(1775,563017031415988253),(1776,6862738298352341303325),(1777,4612231017210325729309),(1778,120410617364573),(1779,79173159493713),(1780,702640713217220636),(1781,4612208489314705178653),(1782,4612231017210392829981),(1783,119860794843274),(1784,16175112368),(1785,126452159406151),(1786,824258249289425030),(1787,846779546028318867),(1788,100615985537171),(1789,7158129430351393734795),(1790,614061785242710218238216101920),(1791,1117019159747502185),(1792,96217939026059),(1793,4612194984015260254237),(1794,96217938968721),(1795,58639654547857848767987850),(1796,1008885488952279121),(1797,47757034504819776579895326),(1798,1080993118353195178),(1799,9150675058121249792105),(1800,4624869764775942602002249773301894),(1801,6789226075725204021383),(1802,1116991675178483832),(1803,824246153319178382),(1804,1089988765688963158),(1805,8043492070650799120522),(1806,1058442681200779430),(1807,711653962940539014),(1808,846779546229465235),(1809,68915929865476964667949194),(1810,100616991588398),(1811,68917073748281861346967709),(1812,36573806464478319221088278),(1813,4612194984014454849553),(1814,100616991866926),(1815,136355684065397),(1816,9150675030637351862389),(1817,124806650757288),(1818,8412557571359201657000),(1819,564559297457987292910505246854),(1820,1089950282312196177),(1821,4501523526773063172146),(1822,1090003059340124272),(1823,8929206002164486258781),(1824,98967590600782),(1825,9150675031733708955702),(1826,100615918100510),(1827,990912327162749075),(1828,8670843516337842946223),(1829,1089995916138832007),(1830,990912328102273181),(1831,563012083009683485),(1832,1058466323049701515),(1833,68915671624569631903293594),(1834,788223404419457159),(1835,5030592243526353851597226603413536),(1836,1035927975088218151),(1837,16242204855),(1838,52896334436872588398510110),(1839,5829869268257387700254),(1840,128658296397871),(1841,981870484633411611),(1842,4464630029828476837910),(1843,56219293827138005125226554),(1844,842270998262898835),(1845,1089933785140699151),(1846,128655343706227),(1847,846779546565165203),(1848,5829716126075223244830),(1849,963853886832238615),(1850,8670987630975357599883),(1851,6973711533609856630940),(1852,4501550550019692281918),(1853,67707889381477186628796509),(1854,1008905284121591904),(1855,47153494062834282639663137),(1856,684626314707345437),(1857,963870386016215063),(1858,564555065922452710034360025104),(1859,33248928387619565565501457),(1860,1035926881885814886),(1861,4464630029828476887065),(1862,9150620988537844391975),(1863,4058639521273291726862),(1864,31133308234819161901359135),(1865,3210012722792375828511),(1866,549472143847866394),(1867,4722875423716425531439),(1868,33249260460538089728892942),(1869,33249260460538089729024031),(1870,36573806464468972835561497),(1871,87421510344839),(1872,1008859096243494927),(1873,355810761995763743),(1874,4722915978655341985839),(1875,13282160193960348950568),(1876,1294399),(1877,15704383535),(1878,1080965627274182828),(1879,8302030247994227081244),(1880,1035914785915191329),(1881,1085463728873529489),(1882,3800452665383265624078),(1883,122408351372412926619615298),(1884,8486466112952436703291),(1885,38690238467695842578374712),(1887,529893348768813499840763961478),(1888,873801694353547421),(1889,71636012991137276994363562),(1890,123315045737123898500644930),(1891,1058470171944239243),(1892,1080993118353268906),(1893,1010195646232350740450671951938),(1894,614082943732089349876553842720),(1895,38690090862204860699844640),(1896,842269348257308817),(1897,64684431138816591129526358),(1898,87421711753363),(1899,20771641885508747572701023550583504930),(1900,96217939001489),(1901,1058442681200525451),(1902,7895909093815544946774),(1903,87421711687819),(1904,117655194132566),(1905,576493741612138528),(1906,68723436617760),(1907,8412728721890614984857),(1908,1085497267669303441),(1909,72846082630481661670375440),(1910,8892294512816187367510),(1911,576527829895462971),(1912,16308289622),(1913,1040449173881274425),(1914,68917073725759463754014865),(1915,8412728726287990104209),(1916,8412728714190879137937),(1917,563016477834666016),(1918,1094492369409720377),(1919,68916594056362102688456841),(1920,7895715423638069624864),(1921,576521231751929915),(1922,1035945569489346646),(1923,9187577559522083152025),(1924,68917073743777711762456721),(1925,9187564041576979857602)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576342,get4 s2576342 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576342 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3512507c369141d 0x3af62a385490996 0x2b82786c5ed0c0d 0x11bc44b4f0f8d8a) (w 0x3c4613d8dc888df 0x3c4e3fd85fb10dd 0x1a0c23783690d76 0xc9444b88330d86)) (q (w 0x1b0c34186a09e2b 0x29d42a54f1786a6 0x224439a84491736 0x222c139827b04f2) (w 0x1fec38e8a75909e 0x20cc23788971e2a 0x105c1da4f19932a 0x3c7630a89fb1e37))) (q (q (w 0x11245cd8c130a96 0x1c7413982790e6a 0x222c0ec83731122 0x223c10a8897109e) (w 0x2e6c78d8c1286e7 0x1cd422984490c2a 0x9cc13d82791122 0x3c641b9888d0e3a)) (q (w 0x2064427888b132a 0x11bc44b8f150ff6 0xda412c43739066 0x2c342868b1a84b3) (w 0x151c2a5884f1116 0x1c8476488ec9e33 0x144428683b507c2 0x9641088f191636)))) (q (q (q (w 0x2c5c2a58547170e 0xbfc182875909a6 0x213c44581d90e3a 0x20645308a75112e) (w 0x83430c48ed8cce 0x2bac26984170832 0x1cd4224854b0a92 0x9cc13d82791122)) (q (w 0x2982106c84f1116 0x854106825903b2 0xdcc33388ed111e 0x1fec40c8f151e26) (w 0xcba106c83308de 0x3a94446421586d2 0xcbe575854a84b3 0x15242a5851915d5))) (q (q (w 0x5f40998b1a86e7 0x23b6038825e88df 0x152253ac1950f41 0x3a0c3d04ec98892) (w 0x3c5623d8f1c9e27 0x83278cc32d1229 0x4b46cc4f1b8cba 0x37344b0877d025e)) (q (w 0xe1c39a87590342 0xda438e82791756 0xd4c44386cf05c6 0x1fd278ec20d1066) (w 0x3c5c41947f58d9e 0x1d640d38b3e9e2f 0x3b7278fc895110e 0x3b764438f1712ca))))) (q (q (q (q (w 0x1e8278bc4fb1849 0x221c1a987f51dba 0x1fea76ec83306d2 0x1e8478f8edd1e3a) (w 0xda478d8e190fea 0x20cc44b8353110e 0x4cc4b047f5912a 0x13ec28488850efa)) (q (w 0x3c5e1a98f169dbb 0x8f436a8ecf1d89 0x1b3c6128dc90d3e 0x21340ca83530d06) (w 0x221c19287cb1112 0x3b3e44988951066 0x3b3c3d08edd1849 0x1d6478d88931c32))) (q (q (w 0x1fd4188830f061a 0x221c10682e3112a 0x1fd6419889706a6 0x92612082490b8d) (w 0x267a6bbc4411aed 0x1fd2767c297052a 0x192a3fac20d0cae 0x192e339867708e2)) (q (w 0x185a2edc7130bb5 0x3592389c59d088e 0xda44894edd8b1a 0x20cc75c88969e3b) (w 0x262275cc20d0cc2 0xc443ac886f1302 0xd4c3618369070e 0x3ae444a8833112e)))) (q (q (q (w 0x3bac34f49818ff6 0x22446e4827304f2 0x1fd478d8e191e22 0x225c1a986c30d06) (w 0x26064c088951066 0x1512775cbcd0ef9 0x195c4c04f1b9696 0x17c47774981841a)) (q (w 0x3c862d183b49e3f 0x10fc791caeb0a8d 0x1bc6e94f258a92 0x3ca609989549e4f) (w 0xdca795c1a30eb1 0x3702796c517161a 0x3cac39a4f2f8626 0x213c4458f2509a6))) (q (q (w 0x35144ac4f318a8e 0x6640ce87590e6a 0x1434287877d076a 0x3cce427888b0a22) (w 0x1df279ac04b0491 0x1cd40ce8b1b0266 0x213c4458ebd12c2 0x5f279bca7d0f42)) (q (w 0x32842374f398266 0x66423f877d177a 0x3cc479b875909b2 0x1e841718b230a8e) (w 0x3ccc58d446f94fa 0x1fd41068eb908de 0x19043c7446f9302 0x27dc46747f58f16)))))) (q (q (q (q (q (w 0xc1c1c349319262 0x236c2f9887e9303 0x19fc34088a093ef 0x3cc618387749d73) (w 0x2702799cc790689 0x14f42528881086a 0x3cde33e88a49383 0x3cee47584fb114d)) (q (w 0x29da79ec2a31229 0x8646804a7783aa 0x3d063e0881a9e7f 0x2e227a1c2790f91) (w 0x34c6e54b898446 0x3d1e61288289e8b 0xd0c1a4824306cd 0x3d2e3208cf69e93))) (q (q (w 0x3d361c883950921 0x1a727a7c27912ad 0x1bd41af44038806 0x1bd624e8cc486bf) (w 0x235a5e4c4fb1791 0x1a0479b4f519d4a 0x19fc33e88da9e6f 0x3d561ae877a9ea7)) (q (w 0xd227abc3bb11f5 0x3d66112834518ee 0x2c1a72ac2251ca9 0x9aa1dcc3b90946) (w 0x128e112834914ee 0x1d1253bc5fb10e5 0x27064e0853d094a 0x3d6e2f985e910f9)))) (q (q (q (w 0x3d763c68de91275 0x14244758de71275 0x1d0249dc9c11eba 0x270621d87330866) (w 0x3cdc454868711d1 0x3d7633e86fe9e6f 0x17ec7afc5f910f1 0x3d8e33f88ae9ec3)) (q (w 0x3d7a7b2c67f1059 0x21c27afc6bb16b2 0x14f42a084fb086a 0x864145826c9ecf) (w 0x3dae02f83b49ed3 0x1d426e1cdc30f2d 0x1d2a625ca911896 0x3db62438e8301b2))) (q (q (w 0x3dbe3ab85f30ec5 0x1d6a7b8c2211999 0x1d3a7b9c76b0f82 0x7741374f7586da) (w 0x347114f77851e 0x398435d4e2383a6 0x2a7e2fc8a9e9ef3 0x250a7bdc3070fbd)) (q (w 0x375a7bec295052e 0x239a6ebc78709fa 0xc1c4914f7f97ca 0x33664628cd89247) (w 0x3c9a59ac4f91669 0x17bc43e4f2784f2 0xc1c3964f818bf6 0xe1c13c8f838e8a))))) (q (q (q (q (w 0x10ac4884f858712 0x27961b689e49f0f 0x1fe44058baf1009 0x13ec39b4f898ffa) (w 0x35ec3da4f8b8e8e 0x3e36023814e9af7 0x3e3e3c481271145 0x1eca7c8c67d1125)) (q (w 0x307a4c0c7971302 0xd746124c1f8696 0x32661dd8c989f27 0x33da7cac0a9058d) (w 0x36943d54cf78d5e 0x3e6634188a89f2f 0x278a7cdcb7f0eed 0xba27cec1950d9e))) (q (q (w 0x4e47694f9f84aa 0x3e8621580969da7 0x53a7d1c4a50f81 0x375a0a7c003000a) (w 0x375e46e88a1094a 0x3b127d2c2111ba5 0x3e1c04f4fa79762 0x1c0088e849f53)) (q (w 0x239434188409d0b 0x3eb602f81689f57 0x3ebe28980cb02d1 0x3a8a7ccc68f1f31) (w 0xc5c5f94fb19d1a 0x3ece1a8872497e7 0x248a7dac49d1b95 0x76448a49238d92)))) (q (q (q (w 0xdb435d4fb78f56 0x6840d487249f73 0x3ef66a588d49f77 0x23627dfc0e10ded) (w 0x237a7e0c8e50cfe 0x3ae675c88a90d16 0x1b3c18384a50ced 0x11ec24181189f87)) (q (w 0x236434588a288f7 0x3c00986fc9f8b 0x239434088a29f8f 0x1b7636e8c5a9f93) (w 0x3940bcc07702f1 0xd8c1b08cfa98b7 0x3f3626a81689f97 0x1e327e7c361133d))) (q (q (w 0xc1c4404f319e62 0xc1c70a4fd1902e 0x443834fd3892e 0xe227eac00d000e) (w 0x4bc5b14fd786da 0x2ffe5ff87b096c7 0x3400380110e09 0x3f6e0d0877a9fb3)) (q (w 0x3f76309824d1a01 0x3f7e1b2824b02d1 0x3f864498685111d 0x23727f1c68511bd) (w 0x3f9646788d915c2 0x20f44208ae11089 0xeec2528b0695c3 0x211434688dc960f))))))) (q (q (q (q (q (q (w 0x237434588a69fcf 0x3fae341883e9fd3 0x15046f38b7f1bd1 0x1a3433f88469fdb) (w 0x204434688249fdf 0x1eb433f87b48d1b 0x21f413e87329fe3 0x3fd634487b09fe7)) (q (w 0x1e8a4bacf9912e9 0x28fa7ccc7990d1e 0x1a0c3f74ff787d6 0x1a0c4744ced99da) (w 0x19f44214ff98d12 0x1cda7fccff9108e 0x1a0444f4ffb8d02 0x3fee7fd87469ffb))) (q (q (w 0x3ffe1cd83f50381 0x1d926ebcdd7111d 0x1a3c4215001834e 0x1a2445250038d0e) (w 0x1d2a801d003106a 0x2042802c195034e 0x1f42803c81b0d1e 0x4026008800d000e)) (q (w 0x23427ecc8c11fb1 0x3074298900b8776 0x1d5c25a8880a01b 0x30563458c14a01f) (w 0x2112804c89d2011 0x12d43915011896a 0x14fc80784350e8a 0x1cec742500f8a7a)))) (q (q (q (w 0x1d240d287249d0b 0x12d44754e819d02 0x40443a950138ed6 0x4056284878ca023) (w 0x405e3bd85091105 0x150429e84fb1bcd 0x23942848788a033 0x405e29e9017183a)) (q (w 0x406e80784fb2025 0x40763b584a7112d 0x406280ad01511d5 0x17d46eb501ba036) (w 0x407e25387609baf 0x3ef63a28fbd1129 0x40327f5cfef1fd5 0x23a20c7c4a7031e))) (q (q (w 0x1aec7a9cf531fc6 0x227c5cb88d69fc7 0x3fbc7f588dea01b 0x22a41d38f669fd7) (w 0xe9e807901b1f16 0x3d9e43f84350e85 0x225c6c687c11109 0x33044704f8b8a6a)) (q (w 0x2efc3c24fef91ca 0x3fbc471500f8fea 0x408611485caa037 0x340e980071c6d) (w 0x408e2cf8d009c6f 0x1d92812ca830f11 0x3fe435d4d7d9afa 0x40a62e78afea04f))))) (q (q (q (q (w 0x238446c8e3d196d 0x233c3208c00996f 0x300646888d711a6 0x39425ffcbff0f31) (w 0x3cdc7a9895f194e 0x40b633e87eea057 0x1e0c7ea502f99b2 0x13d454384f69fab)) (q (w 0x40c633e8896950f 0xebc1f78b611765 0x379c2848de8a067 0x1d1c55488e49bd3) (w 0x40de0398c92a06b 0x178c2f08413049d 0x178607a8bf6849f 0x21122f1c5091849))) (q (q (w 0xda46604b7396e6 0x1bfc38a87bf12f2 0x40ee097817ca073 0x22a735ce6b0e85) (w 0x5dc72f408b8036 0x2bc60748af082ef 0xcd272fc2e31ed9 0xda45d3433586d2)) (q (w 0x114e1d68452974f 0x182a75ac52f1d69 0x14846c9460b8a56 0x2d363458b4c9b27) (w 0x32ca479c3b111e5 0x2d47104cb38042 0x352e2fd8d4a9c43 0x3a426d1c3a31b45)))) (q (q (q (w 0x14945b84e918a5e 0x2bfe3628afe8a4b 0x3d5a47cc36d11f1 0x2c8154b718bee) (w 0x27d66f889f49eaf 0x1c426d6c13f1b59 0x1a1c57e47118ac6 0x17662b185d895fb)) (q (w 0x2a7a7a1c36d1e85 0x6447a74a9f86ee 0x32662fb8c989e9f 0x176a491c3771245) (w 0x1b1c33a45638ac6 0x3db62fd825a8bb7 0x19ca815c36d0709 0xdac3e4503d8d7a))) (q (q (w 0x2f263608bc88f93 0x30aa5acc53316b1 0x17ec7de45218a42 0x3ef61bb82ea9857) (w 0x26e281fc6851c75 0x14cc5f349b986d2 0x148e291893a97cf 0x260249dcf531801)) (q (w 0x2cc0bb49818182 0xe961d288f282ef 0x3a4a479c3ad1b45 0xda45534c0186f2) (w 0x14963638524954f 0x305257fc5eb15fd 0x3d5c7fc4c158a56 0x3a4e3648f429b47)))))) (q (q (q (q (q (w 0x3c523e4c6c90f91 0xdec5ac4f159be2 0x33a633f8ce896b3 0x40ca65bcfc1196d) (w 0x30ac4404f43981a 0x3d5e0258ca29857 0x40ce07a80f1036d 0x21f443c8a65177d)) (q (w 0x238c65b88d0a083 0x11dc1d787f6996f 0x3d5c3fbcd1d08d2 0x3d5c8198d4ea087) (w 0x5fc0be8a59003e 0x388a6a7c1471586 0x33ac37f4245848a 0x14d44d78e7b12c6))) (q (q (w 0x3d5a73dc1430246 0x19f42d750458016 0x114415385908b5f 0x189c31485d10ba6) (w 0x19f432085510d96 0x234c1dd887e854f 0x174633088d288a3 0x20c22e9c6e10f55)) (q (w 0x38aa365c83d0776 0x1a2439746e184fa 0x411e34487529c57 0x1362824cedf12f5) (w 0x20ca825c54b1736 0xd546f1504d9b06 0x20d427f8776a09f 0xb446fa82fca0a3)))) (q (q (q (w 0x19dc6608dfe9beb 0x1ebc0c28788a0a7 0x152448d8bb2830b 0x151c2658c12a0ab) (w 0x372c1dd889e9827 0x400c35d5057891e 0x416621b8eb4a007 0x2d5a7a6cf4d1099)) (q (w 0x3832569c54b15a6 0x12ac3b14b57849a 0x7744d8505b911e 0x417e15a81b8a0bb) (w 0x20ce41984a5106d 0x23c446885f710f9 0x2352831c6bb20c3 0x21144718f1d9e3a))) (q (q (w 0x89423e8cf0a0cb 0x41a62528dcaa0cf 0x414e33b90531c1d 0x2352835ceef1089) (w 0x15e4440506d9226 0x418e7fc9062a0df 0x41c646d85f111a5 0x41ce46f85f111ad)) (q (w 0x27d2782cf05111d 0x17dc43942e185c2 0x17dc4415075915a 0x152c6cf8120a0ef) (w 0x414e829901aa0f3 0x3e6e4238f9b106d 0x41ee45b84a5112d 0x41f641f85f11079))))) (q (q (q (q (w 0x41fe3c285f10f0d 0x420644f85f11141 0x203c4029029100d 0x1d92814c809101a) (w 0x19f44724185830a 0x23aa842c8e12107 0x422647390878cfa 0x1cba845c67d16b1)) (q (w 0x31463a9883718a2 0x13ba164c97f0591 0x3de411f497f88c2 0x42362f988789ef3) (w 0x235a3e2c5f70f89 0x2efc3d5508fa0ee 0x20f2848c7af0f66 0x22b2849c8410bd6))) (q (q (w 0x39f284ac8b10bd6 0x39f64cf8e15094a 0x20f27facff50f31 0x1a2442050978d12) (w 0x224425288b0a133 0x1a24422509b91c6 0x211284fc8e7213b 0x398c3d150a19066)) (q (w 0x86471141298252 0x238c2f588d49cc7 0x21146288840a147 0x3b6e03a8eda98a3) (w 0x404c4808afb0ecd 0x23fe82984b511fe 0x40a2480c1b71c19 0x2bee47a822906da)))) (q (q (q (w 0x31e44ef8143068a 0x277c14e8edf04e6 0xa7457d8348853b 0x9cc4f289df0286) (w 0x50c76f8f32853b 0x3cce1888da895f7 0x414a809c7050e9a 0x3cdc814cd7d0622)) (q (w 0x429629a8d8d1a9e 0x429e11f88f501fa 0x32dc60ecc1d2081 0xc443a650a98452) (w 0x3d4c23e81b8a157 0x429c17e86bb1b46 0xa7614e8b7711ea 0x2aaa23ed0ab20a5))) (q (q (w 0x2ee479b90a78da2 0xbf407880b7200a 0x36345bb829d056a 0x2f3a14ec8f50a6a) (w 0x3dd429a836d0622 0x1aec6d18f5c979f 0x3d7629a8d8d206a 0x35ea81acedf202d)) (q (w 0x3d5c7c58d7d031e 0x14d46c680472082 0x7fc0f6418f9b46 0x326c5a18cb69afb) (w 0x4e480b4f8b931a 0xbf415190a91f16 0x10ac0c7809d1afa 0x40d46b7853d01fa)))))))) (q (q (q (q (q (q (q (w 0x23d47ae90131b46 0x36345e7823f053a 0x429480240fd8a6a 0x23d45e7823f01fa) (w 0x63e09f8a5881fb 0x23d4814429d93be 0x14d46c6829d047e 0x2dc8534d7d81fa)) (q (w 0x7544a34f5d9e6e 0xd241088f5d05fa 0x35f479b90850292 0xa7411f82b511ea) (w 0xa7629a8d8d01fa 0x3f414e818f2009 0xa765fc876681fb 0xc443b2876b0ec2))) (q (q (w 0x23d449c9053128f 0xbfc5e788fe9afb 0x363447a8d7d01fa 0xbec1a440fd8a6a) (w 0x14d46c6831a979f 0x1d9418885da8637 0x14d46c6831b1c7a 0x5fc0988e7a8637)) (q (w 0x2bec1344d7d8d66 0x60c111834905ee 0x2b0c0c18e0700f6 0xc6c03d8d7d028e) (w 0xbf218dcea901fa 0x2bee15a80f11b5a 0x176c69e8aa91c79 0x4fc17f818300f6)))) (q (q (q (w 0x30418d8afb01e2 0x3f429a8d8d06de 0x2aa60d48cd28637 0x5fc0a181a70e99) (w 0x40140c790051552 0x24c41128c9a9a7b 0x23fc1888f729afb 0x1daa6d6c5351b1a)) (q (w 0x24ec65b829d853a 0xfd4151834b0622 0x328c1a4834511fe 0x35f429a8d8d0446) (w 0x35f46d6847d131a 0x24ee4c685351b1a 0x272c1128d5717c5 0x52c23e49cb9262))) (q (q (w 0x363449d89cb1b5a 0x3f8a23ec98d0a6a 0x26346be8349044a 0x272e126891c9277) (w 0x24c411285c51c1a 0xad449d81491b5a 0x263469e831b08fa 0x37e481c40fd81fa)) (q (w 0x3045bf87771dbe 0x1adc1b7884718a2 0x3f429a8d8d06d2 0x36344a388fe8637) (w 0xd4c5e4447d8a6a 0xc6c830847c91ff 0x24ee0d387528637 0x69c23e85eb0ec1))))) (q (q (q (q (w 0xc6c800893b06d2 0x34ea07ec65d01fa 0x198c07e431b8272 0x277c0a1817c81fb) (w 0x11f44d489e488fb 0x25e223ec9df01ce 0x251e37f86fd17f2 0xbd40738afb136a)) (q (w 0x1c125fcc47d1d52 0x39c628cafb136a 0x2fe417a836f0182 0x60223ec0fd08fa) (w 0x1ffa5fcc0e71552 0x1ffe29a866306da 0x3662404c36d1011 0x3040738afb136a))) (q (q (w 0x11f425287ff06de 0x1ec223ec0fd05ea 0x2d0a69ec7ab1c16 0x2afc1a14d7d9b46) (w 0xad45ae8f370292 0x198c47a8d7d128e 0x2afe23e823f04f6 0x4e46838e452121)) (q (w 0x39145df4d7da01e 0x35f44a389a90f56 0x3f455f81a1032a 0x251e23e88f51fde) (w 0x2fe255fc9191935 0x65469e8bf99352 0x30764a380fd183a 0x1c1255fc223157d)))) (q (q (q (w 0x8942e28e0d1396 0x24c47f749cb957e 0x26344a38c1d1396 0x3b5c5bc494788fa) (w 0x21344468da918b2 0x14d4331907b0f96 0x8fc25884ad094a 0x29c433e907a9397)) (q (w 0x1c0255fc2e30cc6 0x30943ed885b1762 0x16346ff85950baa 0x182430385611c1e) (w 0x272c29b853904f6 0x14e611f84b1095a 0x14e42cac6632135 0x251c23e853511ea))) (q (q (w 0x1fac76b86728a73 0x223470c8c590b1a 0x198c83d87cb109a 0x12c425684a50a6a) (w 0x17ac331888c8fb7 0x198c53e8da09397 0x2afc4e587db17f2 0x14e42ca8535094a)) (q (w 0x3f429a847d128e 0x14e63498b3088fb 0x2d7223ec65d08f9 0x165623e8ff91272) (w 0x38143978287146d 0x21041b780c101ce 0x11f42ca906306d2 0x198c23740fd81fa)))))) (q (q (q (q (q (w 0x3f22cac4a508fb 0x26d44b140fd8cba 0x363417a80e715f6 0x1a4e3318535094a) (w 0xd141a182b5036d 0x50c09c876c8fb7 0x272e0738fbe928f 0x28de09f81310e0d)) (q (w 0x2afe3df868f0fa1 0x5f2598c0c3022d 0x2d763a686f71396 0x2de609780e70e91) (w 0xd225fcc2271d8d 0xe2a60ec225056a 0x1bfa300c5410c02 0x34f63e886870cba))) (q (q (w 0x2b0c0dc81b70691 0x1a244184d3d9a7a 0x180630086ba9afb 0x36660d081950ed9) (w 0x1eaa6d6c1950f3d 0x69c5ae4dff832a 0x46c52f811696bb 0x382e0ca86f694bf)) (q (w 0x228a707cd99026a 0x244a722c8410d1e 0x2354471880d06da 0x1974473491381fa) (w 0x39c6c685211cf7 0x2202290c89501a6 0x34c0738d8d1b66 0x1ecc33189b5112a)))) (q (q (q (w 0x17ac35d853506de 0x244c07e88e311aa 0x220403d8dfc9daf 0x3c417a81831b1a) (w 0xdbc3d9866315f6 0x3d7635d8dfd8a6a 0x23542f58ed70e2a 0x419448980fd11c6)) (q (w 0x1f44a0491381fa 0x3b5e1ea83c69283 0x23727b9c6871cf5 0x239c651868507ea) (w 0x3dcc453800b0cba 0x211434188ea9f17 0x229a7c5cf8b1f7f 0x315c4064f739ee6))) (q (q (w 0x23743428e7a9fc7 0x1f6c1a58fe3183a 0x3e2c38a86b310d2 0x39ee07e88e31226) (w 0x119427984f920dd 0x1c547b98e7b213e 0x244c07e88e31f16 0xdbc83649138cc6)) (q (w 0x3f447181430f66 0x3c744224e7b9226 0x39ee07e88e31cf6 0x17ac09f8ddd0f65) (w 0x39ec38a88e311aa 0x3f4832891301fa 0x4fc0a187149cf7 0x3f47b98e7a9e3b))))) (q (q (q (q (w 0x5240a587149ee7 0x244e48980fd1ee6 0x39ec489865d213d 0x3b7c38a491381fa) (w 0x1e343a287b31bf2 0x244c0d081a9032a 0x375c73c40fd81fa 0x2f92489cbbb06da)) (q (w 0x1dcc3c5907f06da 0x42047dc4bbb89fa 0x19744898bbb0ffa 0x333463b4913934a) (w 0x244c1148349068a 0x4062489c65d131a 0x244c6838d8d1dbe 0x40225ddc53501fa))) (q (q (w 0x36bc557833f051a 0x1ff26d7c22300fa 0x1cdc1888daf11f2 0x3b7c6838bbb0eb6) (w 0x1e7a489c0fd1226 0x1ec42528bbb975e 0x244c3d587a30f42 0x39da489c6630cba)) (q (w 0x8a41a48345199a 0x49c6758f049b5f 0x1aec838907f09fa 0x19744c68daf06de) (w 0x14f427d9072824f 0x377478284a519d7 0x3d840b98bb89b5f 0x2ee60b989df047e)))) (q (q (q (w 0x345dc829104d9 0x28e4666833f0ad6 0x49c6d782290b8a 0x19744c6891301fa) (w 0xdbc5c08870824f 0x49e4898127113e 0x49a19fc0751255 0xb7c7c941278cc6)) (q (w 0x37d2489c8a90efe 0x30944074b819492 0xd2c1b6880b170a 0x2e164f280130fb6) (w 0x40325dcc1270d76 0x2ee42fc888d094a 0x49c5c2823f0cc6 0x13ec52c8978970b))) (q (q (w 0x1a4c1b780c10a7a 0x2e14093836f0182 0x33363498ea89773 0x6e2130c26105c1) (w 0x8941a485cb0736 0x33ac35d42e1983a 0x129478286ba99d7 0x17c438d4ceb99d6)) (q (w 0x2ee46754daf8dfa 0x49c4c68b8505c2 0x1cda5c2c65d0cc6 0x21c40c1807b16a2) (w 0x3043fe869301e2 0x3302349c36f06da 0x1ff44548b518bf2 0x49c3e8889f0d26))))))) (q (q (q (q (q (q (w 0xaaa5dccb85114a 0x140433886290b1e 0x2fc4454864118b2 0x214419382e30a7a) (w 0x227c2a880a11136 0x129433188848557 0xb8445090810556 0x1a4c4c688a51772)) (q (w 0x19745c281270fa2 0xaae7af8936824f 0x235a349d08d119d 0xdf469f489b9e2e) (w 0x211c3208bc906fb 0x210a5c2c3691086 0x12941b4883d1cce 0x12945ba88469773))) (q (q (w 0x220c53288fe9793 0x1aec5e48bf18bee 0x226c093846f1772 0x226e093846f1792) (w 0x129444d8b7511d1 0x1974331812708de 0x1a7c11e85909137 0xd4c6e48c590ce2)) (q (w 0x14f420085010c82 0x9aa2c8c3690a82 0x22a25bac29103ba 0x227c3e788510b22) (w 0x12943e7c8a5106a 0x177c637485188de 0x49c44d88509773 0xf2c2bb41278cc6)))) (q (q (q (w 0x49e32e81268797 0x49c2bbc65d1e6d 0x1440058ca2824f 0x2b0c69887db10a3) (w 0x312662487da9137 0x328a637c083193d 0x30741708d3f87ea 0x14463d89b49baf)) (q (w 0x31ee0058ca30096 0x49c1b78d4f0181 0xd2417c82709bbb 0x2c651804b00a2) (w 0x1a7c2c587f29947 0x77413047f38ce2 0xd2417f821905fa 0x36bc15a80b7167e))) (q (q (w 0xd2c07e84f30d76 0x1b440938ac31892 0x49c6ee8f791946 0x115c63789e484c3) (w 0x13e43b9895f09e6 0x19041a586a11bd6 0x277c405880f1136 0x21441a2445786da)) (q (w 0x34fa368cac30fb6 0x2d4437f48518016 0x2ddc30949e58dfa 0x16fc17e81ed0402) (w 0x13e427984f5016e 0x190459f86a105fe 0x234a0f6c2b50692 0x8fc4f281ed1d4a))))) (q (q (q (q (w 0x1b441a588511ea2 0x9846eb8457047e 0x198c093898d01fa 0x7b43ff8f7883db) (w 0x98627c8ab88403 0x38644478c250aa2 0x198c83d888d1126 0x14d41008c490696)) (q (w 0x7b425281271586 0x115e66687fe8403 0x8fc33184a504b1 0x3b1a0f6c1ed08ae) (w 0x7b412cc2e1044a 0x7b6093898d0402 0x170c27a85cd152d 0x7b449c82aa8403))) (q (q (w 0x19041be8a788557 0x19042a8826106fb 0x20f44218847107e 0x17dc43d426186d2) (w 0x330422bc6930be2 0xf2c75b469384c2 0x84c13581bf03aa 0x19ac1f585b90422)) (q (w 0x1fcc27a830f0d32 0x13e42158c59070e 0x372429e854104e6 0x1f9483888db06a6) (w 0x210c46988c310c6 0x158a1e5c2610d26 0xca41098387061e 0x18b42dd85b50c86)))) (q (q (q (w 0x13d422783eb0c4e 0x154427c840109e6 0x41cc46f853d0a82 0x235c3f688e9108e) (w 0x84e2fe82610796 0x13d41fa8a590f7d 0x211c060837d09f2 0x9861b4836f1086)) (q (w 0xca641e85f71061 0x372413989fb0235 0x2dc22f80b1076a 0x17dc43b875713d6) (w 0xed41e483a086fb 0x22e445d86fd08be 0x19042fe837d10b6 0x3794194835314f2))) (q (q (w 0x29e459f82ff0622 0x8041fa832906a6 0x303456186411982 0x117c77f8b308403) (w 0xfd437f8f67016e 0x13cc27a876705fe 0x13e43c58bab070e 0x2b0c29e854116fe)) (q (w 0x8044218353118a 0x84c130898d181a 0x235c83b86ba8403 0xaac10982610402) (w 0x165407e812703da 0xbf20f6c65d03da 0xed41ef8b770406 0x90c2df902f0396)))))) (q (q (q (q (q (w 0x2dc22f83491702 0x257c3ed8d3d056a 0x3fe456184f309ea 0x8064c68f53181a) (w 0x2fc5c0816306cd 0x58e15a83490486 0x34f40b180e11cad 0x2b0c72887db0cc6)) (q (w 0x80427c8ff91ea6 0x14d407e812703da 0x37cc33e845082c7 0x3e4444b42018916) (w 0x84c25282008427 0x7b40b1844f0cc6 0x49c7fc8f5304b2 0xfa2093c98d03da))) (q (q (w 0x49a01ac5a3006a 0x1a0c36541278cba 0x4d469d41639be6 0x80618d812683db) (w 0x9663e88d1b12c5 0x48c12c813f1d51 0x22944b9891284b3 0x3d4c29a825919d6)) (q (w 0x80412cc663064e 0x3aa44ec4201824e 0x14d483d8f051126 0x49c0a18663094a) (w 0x80609382590402 0x9661b48b851069 0x80412c8f5319d5 0xaae7a987ce84c3)))) (q (q (q (w 0x804155866304c1 0x178a100c2010b2a 0x1c1c37f897906ba 0x98609e81490296) (w 0x14d47308eef1f35 0x24dc19f8fec8557 0xaae026813b0556 0xc6e1b48acd1d51)) (q (w 0xe3c37e81ab0b21 0x6ae3df86ff12f2 0x19045be437d9ea6 0x41c4839907d20fe) (w 0xc6c1be81370d76 0xaae1308f530556 0xaaa1bec5091b9d 0x3f410082610b2a))) (q (q (w 0x11545cc4201824e 0x1f4437f897912c6 0x246409181ed1e6e 0x3bac44941ed931a) (w 0x41ec25288851da6 0x80429a866303da 0xd745f041ed824e 0x52438386ff12f2)) (q (w 0x49c48c81ed027a 0x409a0f6c201131a 0x2fc446b425984b2 0x9642378bc90f82) (w 0x227c2fb887084c3 0x7b412c82610557 0x9660f685950cc6 0x30da0d5cff90355))))) (q (q (q (q (w 0x17dc3bd426186ba 0x986130838f8f0a 0x3fe41308b7f0fe9 0x6ac09b9027211e) (w 0x16544c689190636 0x49c10081ed04b2 0x1a0c44141278cba 0x6a40d387228357)) (q (w 0x8060738b1103db 0x1e8c3d687e30f3d 0x1eb460a879e84b3 0x1eac5dd87b084c3) (w 0x2fa18dc1950f46 0xc6a1b8c2b506e2 0x2d7218dca75094a 0x5cc52c817d0402))) (q (q (w 0x1e6452688fe8403 0x6543d187b10f6a 0x49c100831a8743 0x68451b431b8cc6) (w 0x69c5bc43c98286 0xf2e02381810342 0x1f4437f8baf13d5 0xf2c1e485950dfa)) (q (w 0x1e145d7877a87bf 0x4b40d0877f0f16 0x11f409383df094a 0xf7e18d81270792) (w 0x10066cc81391c1d 0x49c18d83df0742 0xe860ca8f988637 0x1c1a18dc65d0635)))) (q (q (q (w 0xf2c09983df8342 0x39c21e5ca5b0402 0x1b446bc834b09f2 0x65433187b108d2) (w 0x24d470580551f5e 0xf2c6cc90050a6a 0x158e0ca8bfe88a3 0x8fc6ff85f908a2)) (q (w 0x49c18d83cb13be 0xed44fd8bf288a3 0x6543d48fcb1ad6 0x2fc7a1836108be) (w 0xad433183710fb6 0x4c4c68535126a 0x401406180e10016 0x8aa1b8c3cb1b32))) (q (q (w 0x14142e687110466 0x309434f87ad0a02 0x19c41a9858f054e 0x1e6c2fe8a4d0f6a) (w 0x12943cc823f0f22 0x6543d88ff508fa 0x3f44c6845106e2 0xc6c1e589df1bfe)) (q (w 0x382a115c65d024e 0x8ac119c13b026e 0x49c18d83cb1b32 0x6546cd87b08457) (w 0xad47a980bf089e 0x30c0708dff05c2 0x26346cc90051c16 0xdc60ca87a8854f))))))))) (q (q (q (q (q (q (q (q (w 0x3ebc04d803317d5 0xcfc02a80750086 0xa9a021c293001e 0x36641b880430cba) (w 0xf2c8028535126a 0x3f4093822b0636 0xa9c7548562854f 0x2744093831b0796)) (q (w 0x49c18d83cb032a 0x119415c80be854f 0x382c07080c3054e 0x401411580fd0086) (w 0xdc46cc8535126a 0x8cc093831b0796 0x49c18d83cb1b32 0x20343318c2a824f))) (q (q (w 0x49c38a8b11024e 0x250429089b28457 0x229c29a87150456 0x3dfc453422b824e) (w 0x235440685f906da 0x3d72119c65d024e 0x239c343906b0bee 0x197409388d50bee)) (q (w 0x229c11582331102 0x1aea115c201024e 0x20342fc836d2112 0x8ce32e812711aa) (w 0x211484f8f1f11b9 0x23544c68c7b17f2 0x1c54119865d1282 0x1f6a115c22b024e)))) (q (q (q (w 0x21a457d8dfd183e 0x3bba100c00b0402 0x17dc1008845213e 0x8ac119888111aa) (w 0x2202100c65d024e 0x235445388eb0f8a 0x49c10087b31d52 0x1e8c29988708403)) (q (w 0x1aac645422b8a5a 0x9bc1398b328467 0x8cc59581e500fe 0x11bc29788310ef6) (w 0x4cc2f08b290d56 0x19746a780f502fa 0xa9e16b82fc8467 0x21da119c2331311))) (q (q (w 0x21e215cc7a90a66 0x1d5a18dc7ab0a66 0x14cc43e43cb831a 0x80c73144518f5e) (w 0x1d5a290c26f04e2 0x1e3a296c74b0a66 0x8ca2b1c8471306 0x21e2119cb1b0cc6)) (q (w 0x21f22c7c89f0a56 0x32c22c8c8a30a56 0x19d42caca650a56 0x8ce33182328b6b) (w 0x16e63588de10eed 0x373a2ddc2230691 0x14cc4f5464393ae 0x14cc441466b8dee))))) (q (q (q (q (w 0x190c2dc46718f6a 0x2b547d9872e8b73 0x14342344643870e 0x1a1e19284f709ea) (w 0x21ea349c53310fd 0x1ec234cc7ad0a66 0x286434c46938d26 0x16e635885b88d97)) (q (w 0x2e2a368c6631311 0x24343ab47c18aa2 0x225429788808f8b 0x1fce52d86d08f9f) (w 0x1f1629787c51101 0x1fcc58f8c930da1 0x12c34347f58466 0x1fcc58f81450fea))) (q (q (w 0x198c368865d0466 0x1ae435586428467 0x8cc3318b1a8c87 0x1a1e2a483248467) (w 0x1b462b4856b0c21 0x1fce1a482a31421 0xf1a3fac44f17a9 0x14ac41a43d987b2)) (q (w 0x14ac44147ff9062 0x118c55548519152 0x3c009866a91ff 0x1fe429587fc8cd7) (w 0x244e13c8fd6921b 0x205a49bc5951b9d 0x14ce11987970a66 0x19c2335c0090cd5)))) (q (q (q (w 0x127434986ab140e 0x1514260852d0612 0x26241928b9d13c2 0x2f4c59e452d8a66) (w 0x1164586845092bf 0x14b4215895f0d96 0x278433582b9064a 0x262432f831b0caa)) (q (w 0x124c56f452d8ce2 0x151c19246cb95d2 0x14b4365c6cb1307 0xc944c482b90cd6) (w 0x14b64c4865b0456 0x2bba4efce5f1e25 0xc94296850f0cd6 0x200441249e58572))) (q (q (w 0x232443483b4940f 0x1262508c4bf097a 0xfd424d833117b6 0x1a645b085c509ce) (w 0x163466885cd0b9e 0x197c4f0831b0c82 0x11441ea85590caa 0x19ac3388b0d076a)) (q (w 0x1aac15c86930a66 0x10ac286850f0d6a 0x14b419289e50a86 0x294c24c42b98cb6) (w 0xc94355849d1696 0xae615c89888637 0x19ca198c4bd0a95 0xae411544518d56)))))) (q (q (q (q (q (w 0x203437088e28457 0x220447588dd0e8a 0x3c0098b0a8573 0x66459f452d8012) (w 0x19ae0a38c6c8a67 0xd2c4eb835d108e 0x67439146718456 0x1a6607b8bf68d27)) (q (w 0x1aac2da46e18456 0xd7429945b5893a 0x1ae40cc8a0a8a67 0x371c40b49898612) (w 0x14cc3c149e18466 0x1c1a4f2c6b9119a 0x3c009886d0a66 0x1ae44f28add0012))) (q (q (w 0x284418483250a22 0x130424c84b70a1e 0x14ac450450f864a 0x25342c8453390f6) (w 0x105c32f8c1b0b1e 0x14b41848ae910a2 0x27842878b051612 0x127426086870932)) (q (w 0x26fc2af450f864a 0x143e2878d5c8d0f 0x5f24a6c0e91c09 0x117461f4a1199f2) (w 0x2be42a44a53875e 0x2c6c53ccb2514eb 0x143e192850f163a 0x29e23e2c2870f89)))) (q (q (q (w 0x31d44184a79963a 0x2ae62978882952f 0x1c92566c4ab0ead 0x1d2256ac1990346) (w 0x68c3b246938d26 0x3dc24d4add8e82 0x24060e189009657 0x11ac58583bf1655)) (q (w 0x2c6c25e83ab0456 0x14ac4524b2b864a 0xcc4287452b90fe 0x2d4658d8331864a) (w 0x24025aec3bf0935 0x18d427b49018376 0x225a5bbc3f51472 0x14bc3bd4ab99572))) (q (q (w 0x14bc43f4b798efa 0xc6c4f04b7d9126 0xc6e1d683a90746 0x26f42e0c5c10e31) (w 0x329400f80ff18fa 0x31b40bf817d0ada 0x2e161158233028e 0x1ac43558a990c21)) (q (w 0x2b645964b9989f2 0x21e441883551732 0x19645c2820d0a5e 0xf8c24e83a30466) (w 0x27844ac84990612 0x14445bc87cf1aba 0x2d44192850f1646 0x19ac11543e38662))))) (q (q (q (q (w 0x2df4320831a90f3 0xc946ae8b2307c6 0xcc455c87cf0a1e 0xcc6625838a8637) (w 0x205a1f1c1a30029 0x143e11988190a5e 0x27863ab852f0eb1 0x2a5a56cc6551635)) (q (w 0x143c119820d0a5e 0x152c25f8b1a952f 0x29e25a8c31b064a 0xc6c2a584cf097e) (w 0x377a18dcb51064a 0x26941154a798d62 0x46c104808a96a3 0x8ac074895b12ce))) (q (q (w 0x2e1618d83250a86 0x3dc0c080230935 0x1243f94b998456 0x2e64585814302fe) (w 0x11dc51a87ff144e 0x2c1411583b50b2a 0x150c1198b130a5a 0x2c2418d8411064a)) (q (w 0x14cc32d852b0aa2 0x14ae58d865f0b1e 0x150c1158a110935 0x2d423f9c31b064a) (w 0x8ac119807d17d2 0x243453f8b149423 0x3cc5958a1101d2 0x14ac1ea87f301a6)))) (q (q (q (w 0x2c2432d865f0b1e 0x8cc5898b1b0456 0x14ae58d86550636 0x1642486c4c10a8d) (w 0x10ac192832b1432 0x14b45828b1b0636 0xc9250cc8511612 0x28642c7490d921a)) (q (w 0x14ac2998b1b0cbe 0x1c12295cb1b0caa 0x257a299c13f0286 0x2be41954a1988b2) (w 0x2cae18d83250886 0x13e42888a790f11 0x29e43c14b9d864a 0x2eee19284f90a22))) (q (q (w 0x19042a88a35105d 0x21947e38993028e 0x3c434885f1586 0x14ac11582330012) (w 0x2f26249895e946b 0x238c71e8b9d0a8e 0xc944df8a351656 0x196c295831b0456)) (q (w 0x143450c4b2b8cbe 0x2cac43688e5161a 0x2866295831b064a 0x22ec5dd87f512bd) (w 0x22f446688c51c5e 0x196c32f8a1910b2 0x260a3fac52b0636 0x255419248bb9792))))))) (q (q (q (q (q (q (w 0x2d444054a198a56 0x290c37f8a7f028a 0x196c119882911ce 0x290e295822b137e) (w 0x17f435588011fc9 0xc1c50348018c82 0x200611984f91002 0x200415c8a110e29)) (q (w 0x3dc07484991486 0x35141ea87f301a6 0x17f418d850d15f2 0xc944df8a350fea) (w 0x196c32f852b0456 0x8ac4df8a351176 0x197c32d852b0636 0x203c50889788573))) (q (q (w 0xf543f9829f01ee 0x196c18d832515f2 0x235c119882d10da 0x22ec11589bf0cbe) (w 0x237c47488d70aa2 0x197c15c886d11d6 0x1fd4295831b0cb6 0x40dc3708686853f)) (q (w 0xeb41d8844d0456 0xc6c3fa85fd053e 0x2cb214fc6550a56 0x2c7415ccb0d1c9e) (w 0x2c9c55c850d164a 0x13e4288829f16f2 0x1a1e18d83250a56 0x1b8646088610769)))) (q (q (q (w 0x2b22244c4891061 0x11d426c80e5148e 0x14bc41889831646 0x5141068b79163e) (w 0x48c0a381410266 0x8cc192895f1432 0x14ac26d831b0456 0x2c745938b250d0e)) (q (w 0x1a1e14f8ab9053e 0xc243f9c0d9154d 0x2de45198b2c8feb 0x13e42868511161a) (w 0x2c94192852b0636 0x200614f8b1d164e 0x151c264865120a9 0x2c7455c88311002))) (q (q (w 0x83429786870a56 0x13261928233053e 0x5fc0be89bd15ed 0x8ac0a3829f0466) (w 0x2de2264c4c90a56 0x2c9c58e8ab90572 0x13e414f831b164a 0x134c2a385110a1a)) (q (w 0x14ac19284c90d0e 0xae632d8b1a853f 0x13e43588353126e 0x132658487ff10a2) (w 0x2ca456a87c50419 0x2c346a2865b165a 0x143424c831b0466 0x2c92295c3250a22))))) (q (q (q (q (w 0x196c58e46878cb6 0x2e72295c6870a56 0x2c3447188e51c7a 0x1a1e18d83250a1a) (w 0x190a358ca9716f1 0xc6c6a2868715aa 0x14441198c4b0932 0x16e2321c3250a1a)) (q (w 0x29e22dcc8cd1c5e 0x21b443287070c82 0x24007801310d2 0x13e429585b90c86) (w 0x132619284c90a22 0x2df429783090911 0x143c55c820d0f9e 0x195435844898466))) (q (q (w 0x12642648ad90a22 0x35044c14499864a 0x2c2418482b90b2a 0x2c4c58a84990d56) (w 0x12fc2a344c98466 0x12641928b1b0992 0x1f3c4c4850e8993 0x8ac79483248a1f)) (q (w 0x2de2295cb1d1322 0x196c55c852b0a1e 0x196c4f084990992 0x1ddc3388b3e8a1f) (w 0x158c35c8951108a 0x4cc25b8d4515aa 0x8ac19289550a8e 0x126426489910636)))) (q (q (q (w 0x8cc625850f0912 0x13cc05880ce8913 0xd944f2813302d6 0x7440e783b31192) (w 0x8ac1198c4b0912 0x1b2a058c4990992 0xc9405889e10ebe 0x1264264829f1322)) (q (w 0x3c8a244c6510163 0xa7c4c886551842 0x195458e450f864a 0x2c4244850f0a57) (w 0x2c42058c4990992 0x24fc2e044898286 0x7c32d8ca501fe 0x21e40be817f0ada))) (q (q (w 0x8ac0a38ac30466 0x246c4c14499853e 0x13cc27a8b1d08ba 0xae40a384990cb6) (w 0xae6058831b0456 0x126648c8a3902fd 0x2c3423b8b991616 0x163c228858d0b22)) (q (w 0x150c513865f0ab2 0xa7c115831b064a 0xc242968b051636 0x260a228c2331626) (w 0xc242ca84510b6a 0x8cc58a8b131612 0x6da228c2b90162 0x8cc31783490452)))))) (q (q (q (q (q (w 0x89404144c9853e 0x2d458e83491a8a 0x7c264800b01e6 0x143443c817d02fe) (w 0x51c561831b064a 0x5f2287c29f0456 0x13cc1928547092a 0x255224ac22b028e)) (q (w 0x2b0c2878495163a 0xc9415c8451028e 0x194415cc0b10456 0x143c561895488a3) (w 0x14ac2288ad9028e 0x8ac19280b10572 0xcac2418b848163 0xae6192831b161a))) (q (q (w 0x243458b83f916c1 0x6040be80470ab2 0x3a419284c1053e 0x2c1429682b90456) (w 0x2c215cc0b11636 0x8c0e24451921a 0x13a45c2849b13ce 0x33840c0817d008e)) (q (w 0x130411580e9144a 0x11460588451064a 0x110c21e8af91b7d 0x5fa24ac3250636) (w 0xa7c115814516ee 0x3fcc72c825c89d3 0x37340728ac90302 0x1ae432c84e913d6)))) (q (q (q (w 0x338426d82330d6a 0x2c9458e84950456 0x8ac0a28b0284bb 0xb644f34495853e) (w 0x3940be8119023e 0x11a41f0849513d6 0x2d2c2a3850d15f2 0xc6c670825d1842)) (q (w 0xc9411580b1053e 0x8342978b1d164a 0x8ce11982b908a2 0x39426484e9163d) (w 0x51c43c89a902fa 0xae42288b250466 0x1a4a058c22b0162 0x6643bb422b95aa))) (q (q (w 0x2c435d42338ea6 0x1b1435e88e484bb 0x3d6c2f688d8853f 0xc6e3e488448573) (w 0xc9635e86bf11c5 0x11460c881890e49 0x254a24ac0b116bd 0x36b443944c9860e)) (q (w 0x143e0ca88ae89d3 0x14ae43981a90e65 0x14fa296c1a90e7d 0x6543d1452f8162) (w 0x163e28787ac8ac7 0x372441687c911d5 0x1d6c0cc877e8b23 0x1e8c0c4877e8b2b))))) (q (q (q (q (w 0x16e60c687488b6b 0x14f2321c1a70ec5 0x2c459a453d8162 0x1a1e4b78c5c8ce3) (w 0x1a4e1d483ab0a35 0x342a296c52d115d 0x68c39c46ab8162 0x25ea0f6c1ed0eba)) (q (w 0x3a1c3a346b1834e 0x1ad605888831bce 0x1ae645085f310e1 0x3bba2b1c5631131) (w 0xa5480446bb8162 0x105c5734295852e 0x2c459d46cb8822 0x3d6c15c887a8e4b))) (q (q (w 0x1f3e222854a8f8b 0x1eba3ffcedf0e35 0xa7c475461f8c3e 0x16e60c485b8853f) (w 0x1cca270c0b109c1 0x22ba400c79f0322 0x1cc04b46438c86 0x1e040c487a490a3)) (q (w 0x17cc45748799b32 0xa4c38948a190e6 0x30c07181188e27 0x24360588f029177) (w 0x1eba49bc3511dc5 0x12524a8c79f0866 0x67439b44958d1e 0x260e03a8e0a92bf)))) (q (q (q (w 0x23aa4c4cb8b0f55 0x1c8a4f0c6c30d92 0x6640ce874d0912 0x251c5888ad493cb) (w 0x5cc4f287490e0e 0x1d2c0cc876c928f 0x60403b822a93cb 0x251e513894701ee)) (q (w 0x220a2dcc5b913c9 0x6243c749e59eaa 0x28461b68c56940f 0x22a214fc325053d) (w 0x302c3cf4a198d86 0x7643964a338ef6 0x71c8114a358e7a 0xe9e05883a69487))) (q (q (w 0x2f8a523c1e918d1 0x29e609c8135036e 0x278a53fc93f14a1 0x2c426f4a9784e6) (w 0x2ae6098895c89bf 0xd1a564c4c10a95 0x312c81543478422 0x169e6d385a695ab)) (q (w 0x1d3256cc1350375 0x69c6404b039dbe 0x21cc43e88170eae 0x2b6609c8ad8960b) (w 0x6da584c6c3199d 0x2c4e1a48b0b8446 0xe1c139834b19e1 0x2c5e0c887aa962b)))))))) (q (q (q (q (q (q (q (w 0x3d7a0afc15f0681 0x7644134b1b8162 0x64c3554b1d91a2 0xb1e16386728327) (w 0x2092355c0b11cf1 0x1c9a58fc81b0fc6 0xe2a592c76d033a 0x3f6c4394b15962a)) (q (w 0x1e240d088b0964f 0x22d40ca87b29653 0x20740ca87969657 0x2cd6621881a965b) (w 0x29ba59dc9e30f3d 0x2c92537c0b10d16 0x152c224845188a2 0x29965328880964b))) (q (q (w 0x2d4644085f311b9 0x2d7e44185f311bd 0x138c058841d0a7d 0x2c4245441d8162) (w 0x14fe05885408917 0x123a271c0b109c5 0x2c4248448f8162 0x1236058848c8923)) (q (w 0x1092272c0b109c9 0x2c421344258162 0x108e0588422884f 0x2762214c0b10851) (w 0x2c466045418162 0x29e05880a693b3 0x2f924dcc0b11371 0x2c43874b778162)))) (q (q (q (w 0x29760588a5c8e1f 0x2e1a11fc0b1047d 0x2c42024b798162 0x1f9e05887e6880b) (w 0x24125bec0b11add 0x2c45c949058162 0x27f605889fc970b 0x406a5a1c0b11685)) (q (w 0x2c44e24b878162 0x2e2e0589002938b 0x2dfa5c9c0b120ad 0x2c47a64b7f8162) (w 0x16be05885ae9733 0x49a29cc0b10a71 0x2c407e41278162 0x1806058860081fb))) (q (q (w 0x9c2058c0b10401 0xad417b81b9003e 0x2e7600f8d2a8403 0x33625ddc6c111d1) (w 0x194c4694bc98406 0x3ad44694bd38776 0x2f6e36188e897ab 0x277e74189df0f2d)) (q (w 0x12325f0c6c3112d 0x1b0c46b4be581b2 0x2fc636188cc97d7 0x123a5fbc6c310d9) (w 0x7645424bff81b2 0x220c0378746950b 0x1b0c4414c0b8d86 0x306e3288bda982b))))) (q (q (q (q (w 0x108a60fc6c311bd 0xeec2484c2b87d6 0x205c3ef879e986f 0xfac2124c3f90de) (w 0x9b401081ee9887 0x31a6638867a98af 0xf9e13583e704d9 0x220c43884551465)) (q (w 0x11542484a3390de 0x13fc5374c6f8776 0x1ae035873494df 0x1e2a638c06d1d69) (w 0x14242974c759df2 0x13e42974c7b8f16 0x322e02a81689903 0x1c02651c28712ad))) (q (q (w 0x602257c4af0966 0x372447444b381e6 0x330633088289963 0x394a666cf150a95) (w 0x9045e44ccf827a 0x1a6e34d88e88483 0x2f260be812d0dfd 0x1bfa668cb631b9a)) (q (w 0x25a675c07700e6 0x33443a14d0b9aee 0x1d9c0d0878b0352 0x33460ca87b1034e) (w 0x342e08380cb1a15 0x37c0728edf0dfd 0x1d9c3c5874319a2 0x69c0d081a90f62)))) (q (q (q (w 0x37c37f4cd1832a 0x13540904d1b81ca 0x46426a809e9a57 0x5960b2809e9a77) (w 0x972048c09102e1 0x17b443f4d3d9ff2 0x21fc2fd825c9a7f 0x96c1f58dba9a83)) (q (w 0x1d0c13e8e6b084a 0x9726a7c87f0bda 0x343c12e4d5d9e6e 0x35be03e8bb49ad7) (w 0x4626cdc5ed04b9 0x314a4f3c54713ce 0x1b0c35d4c538286 0x4c46838d6a8d77))) (q (q (w 0x23a436186bb1086 0x144479b81910f62 0x3344459819d0f16 0x23cc470887f0bda) (w 0x23140ce878b18ba 0x1d0c66888b310ca 0x3cdc0738d6a8d77 0x1b0c03990370302)) (q (w 0x35ae2f688e90d76 0x4fc0a089391715 0x346c37f817d1c0a 0x373436185ed1ad6) (w 0x2e2e43f88e90d76 0x2e2c3d8818918e9 0x22cc46286bb10ca 0x19845734b8b99a2)))))) (q (q (q (q (q (w 0x105c47983071052 0x152c26988e71696 0x22cc5c588e10892 0x1aec462886519a2) (w 0xa4c815880a98eb 0x105c63a861504e6 0x152c3c58b4b06ba 0x2e2c47084491df2)) (q (w 0x231447486c30d76 0x1aee66888b310ca 0x2e2e7a98c211e6d 0x27a63ac00b1bf5) (w 0x44602f81690222 0x22cc43288c51d79 0x30426b5c6bb19a2 0x1e2c0c887b1082a))) (q (q (w 0x2d2c6b58743033a 0x1aec2a38865118a 0x22cc2a48cd11166 0x236a6d6c6bb19a2) (w 0x238473589331a9e 0x10ac5a5843d0826 0x219446285490a8e 0xda435d8cd11166)) (q (w 0x202c13c81311086 0x4b409786ff19be 0x1ec40ce878b1b5a 0x1aee6b587430322) (w 0xdb44218ed11015 0x354437f493386d2 0x1ec47028ed90166 0x1d9c0d18743031a)))) (q (q (q (w 0x1a1a6a7c2730d76 0x23842248ec91e2a 0x9cc6a7880b04f6 0x33444598865118a) (w 0x6643c581a30e86 0x96a6a7c6bb0ece 0x1a467580b5068e 0x210c098844b1992)) (q (w 0x24cc1c2871d0696 0x68c3a181990f16 0x1aec3b3818d0f62 0x17ec43f43478d86) (w 0x239c188834719d7 0x231428b8d4506e6 0x1d0c66888b310ca 0x1d9c0cc878b0346))) (q (q (w 0xc441a34d6b8d76 0x238457585ef11ce 0x23146b58ec90a8e 0x33444598b3910ca) (w 0x6643c581a30e86 0xd1e47486bb0ece 0x20a4182871d11d1 0x38147688e071086)) (q (w 0x353c1a3823f00f6 0x6643c5893310ca 0x6343d881a30e86 0x21421a3c6bb0ece) (w 0x150c1f2834700aa 0x6643c58ef718ba 0x6343d881a30e86 0x334445986bb0ece))))) (q (q (q (q (w 0x5a22a1c8c510ca 0xd1c428c055025e 0x150c2a48d4508fe 0x1ec43a1878b1dee) (w 0x1d9c0c681a30332 0x231466888b30d76 0xdb45a1434790ca 0x126c32f83c68a87)) (q (w 0x24ce0ec89488d77 0x236a5a1c0711d1d 0xdec1f585b10476 0x10943038b590b9a) (w 0xd7450845b18bda 0x1a4634886f899a3 0x224c252865311cd 0x17bc2a14d4f8cbe))) (q (q (w 0x243e5dd890e9ad7 0x314a6d6c0d3091d 0x1ca46ac89b505f6 0x36ee03484289b5f) (w 0x13d26dfc42b0845 0x1b482c4dc7828e 0x377615a8e689baf 0x34726f0c0d30921)) (q (w 0x379e0a48de5816e 0x9c26f5c437084d 0xbdc71a826b1e6a 0x14441b34df58446) (w 0xbc617883489bf7 0x311a134cc7904d1 0x2ab40064c79844a 0x117454e4dfd955e)))) (q (q (q (w 0x37f61118dfc9c0f 0x6e2707c4370849 0x90c1a482b51eae 0x399244dc1471136) (w 0x177c64d4e2f81b2 0xaa43ef4c9b8b8a 0x91c125809e9c9f 0x394e27f89c48497)) (q (w 0x286272bc3ed1ba1 0x186c46b8baf1866 0x12fc5f0849d1836 0x2fc44f08bf7182a) (w 0x30ce4f0865312ee 0x2b1a72ccbaf1431 0x306c35488df0aa2 0x10342cd8df311ae))) (q (q (w 0x2fdc575843d1866 0x12fc5f08b0917e2 0x3962563c97713c2 0x166c46b8ac71842) (w 0x186c60a8c33081a 0x12fc5f0849d1836 0x27845fb8aeb087a 0x1b0c4bb8b0917e2)) (q (w 0x166e20583f8881b 0x1e3a563c6c3108d 0x286422a86c30fce 0x1b0e56389e11836) (w 0x25da3f3c1230669 0x2faa563c40d0a96 0x27843298c339d6a 0x39662158c1517c2))))))) (q (q (q (q (q (q (w 0x10ac60a8c3317c1 0x2b1c4f0865300d2 0x9b411286c29867 0x183c72c8c0b047e) (w 0x317457c898d1bb2 0x186c35684f90ca6 0x11245f089e11836 0x2c245638443087a)) (q (w 0x30cc4bb8bf117ee 0x1b0e4bb840d0a8e 0x2fae1dd865317d5 0x302e00680071c21) (w 0x151a305c60b1431 0x110c2068a1995f2 0x2c245638bf117ee 0x10ac60a860b12ee))) (q (q (w 0x2fac3618c1f158e 0x195460a8be113c2 0x34545ee440d93c2 0x1b0e62b826a8c17) (w 0x21024bbc7210b89 0xd4450749e18552 0x2c266a28548958f 0x213a19ac2a90669)) (q (w 0x9475f4be18caa 0x19541078121023e 0x195c14b831f0062 0x1f543c04beb8b42) (w 0x9723eac40d106e 0x10342974bf1881a 0x30562f888ae97ef 0x376260fc90b047d)))) (q (q (q (w 0x33ca619c5c30812 0xdac12e4c57851a 0x38460c6890899e7 0x2c5272ccffd11ad) (w 0x8c48f4e5f844a 0x399e1838c009cc7 0x97249ec93d0715 0x6243bd4e699f02)) (q (w 0x1034754825c9cd7 0x39541598e4a9ce3 0x39de139826a9c97 0x1fea73cc5cd1375) (w 0x181c2e689bb0476 0x11bc21b85ed081a 0x8ee1f6888f07d6 0x225a707c5ed1c1d))) (q (q (w 0x221273dc89313b2 0x197477e4e87970a 0x1df40d0852e9d4b 0x13e4445884f1692) (w 0x3bca75fc6cf0756 0x30244cf4ec78cc2 0x3bb413585870afa 0x3b043d04c09844a)) (q (w 0x272771c84f14fa 0x36c2775c079005a 0x3b22777c9631da6 0x221c779c449199a) (w 0x3bfe42781a71dfb 0x373476f89a912c5 0x29f653e87a09e07 0x3bfc3ac846f1e06))))) (q (q (q (q (w 0x1df40d08efc9dff 0x258a77ec84f1dfe 0x1e844d48dcd0912 0x3b8a244c46f0312) (w 0x11bc77e8ecf06c2 0x1d6478187a09dc7 0x3bf644381a7032a 0x12260cc84890eb1)) (q (w 0x2b52771cee30efa 0x258c71087fb0696 0x1dc6508aeb04f6 0x332459c8ef70ff6) (w 0x3b4477c844b1622 0x3b8c448888b109e 0x12243be846f081a 0x3b4628c8fac95ab))) (q (q (w 0x29f256acad514f9 0x1df42378ad50262 0x12243be8efd0912 0x6a4443448988de) (w 0x11ba53ec4890e6a 0x3940be8ad58262 0x3b8c0c887a09dc7 0x1df2771c4890e6a)) (q (w 0x122439a8ee3033a 0x3b8e24487351e56 0x304a6c8cd911785 0x2ef277ec8f318ba) (w 0x383a5deceaf0216 0x1444442823b8476 0x3bf44488bbd0a8e 0x1fec6db886f04f2)))) (q (q (q (w 0x341c0be896300d2 0x3b4c4d4844b0b66 0x6443ac877d0f42 0x3b8c23781a3033a) (w 0x213c244873514fa 0x13c11d44899116 0x8ee037827d041a 0x39c79789e71a0d)) (q (w 0xf84442886f0476 0x152c2a38c5d0a22 0x3be439a89650ff6 0x213c4458efd1122) (w 0x11bc0988c108477 0x2d2c7578549082a 0x54c445884f0476 0x16ce683820c8477))) (q (q (w 0x22144b2c4fb112d 0x2fda53ec4f91b8e 0x21bc21a8a7d0912 0x1cd407289630096) (w 0x26a4781817d02fe 0x2b5411d88870b66 0x16ce2668c908477 0x1cd444889951205)) (q (w 0x221c77c8efd09a6 0x222c427849d172e 0x1034237804f0912 0x2244767809e9207) (w 0x240e481889694fb 0x2b56237813d110a 0x2740ac801f0231 0x25c25cbc02d013e)))))) (q (q (q (q (w 0x47a5dec01f1f42 0x225c27d8bbd17fa 0x4f4442848902b2 0x4825deced3005a) (w 0xb42448bbd17fa 0x22143d089031da6 0x11bc027823b027a 0x222c4278ef9110e)) (q (w 0x25944b84903881a 0x9cc56a8b970856 0x1e84244840d1206 0x3b4c11d813d110a) (w 0x213c77c888708de 0x248c44848859116 0x25961b18fce9207 0x2b56445884f1df1))) (q (q (w 0x1c025cbc0891f99 0x12b433e86410806 0x14f429782ad0962 0x1b4c36a84f90dde) (w 0xb1411c816b06be 0x40405083870696 0x7c44a8b0113c6 0x46417f831f01a6)) (q (w 0x21343e588890242 0x54c19388190912 0x83420681f1009e 0x35dc48141f18f42) (w 0x27c3fd889506bf 0x15403a831f0406 0x213c08081c1023e 0x32c40c84891116)))) (w 0xc444281f10186 0x201cad5110e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14942159955973048975366),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,10847144907794660253719),(20,109413622153383),(26,40047374898444427758836872034806734993),(33,4888625281333112397053201380155531),(34,918845935957803149),(39,12550848575),(53,7895918111459421577231),(69,114910240563337),(72,66498631664601462463430801),(83,102158438020457321854566470),(88,614087780763781117068073500769),(96,10603716638),(99,64383048328715367900954771),(126,74962256289190918019350625),(130,4612231017210057261081),(136,4462667441652123926058495919726737),(147,74961887142613322904313953),(148,981871590654828571),(166,878304192523108507),(167,981871590655615111),(170,9135411188751258165245873797788206449078548275226),(171,6715331001493094449206),(175,8154303151577884762267),(177,1035930177131700295),(178,66800826230520022209536136),(187,85222285762590),(188,716157013214765191),(194,8855148809893817745441),(199,102816619421843),(201,4722803382616336883729),(213,8255029307),(218,873790146729820294),(219,873792345753075846),(220,873796743799586950),(221,124804368777350),(223,14905419600110310195234),(224,873791246241448070),(225,873793445264703622),(226,873797843311214726),(233,107214464712872),(237,10847144907794660253702),(245,119309226336310),(246,123155504037921),(247,1035927981128999046),(248,19732658531457078437289524411265763125643346452566),(256,480377259277109102104450097290),(262,117660227911766),(265,133055269265494),(266,549472143847866410),(267,737849139562564882072722587692),(277,85772108693537),(278,1053937981860438154),(279,8633913992245169733770),(280,1053944579064422538),(281,837755302798901281),(285,963857741969039446),(287,11677450286),(288,8929057396574412693618),(290,1067478468093370536),(292,129206173704365),(293,936852637952909448),(295,1080994218401472654),(300,8634058098084845961246),(302,70376932360254),(304,8633787845820836724762),(308,57128349699393020943892622),(330,8892312527214696603738),(334,73145620441881157005148184),(335,16644964481),(336,1080963428250878096),(339,6973693518111768363158),(341,126458467835994),(342,11289920815357093109778),(348,131957099716687),(350,1089973376620331187),(351,1089971177462849682),(352,1089973376486105234),(355,21270142968552826840369607530464477202),(356,766339072268365679193342763348224099478623042353416699938),(357,56221765929555001138872352),(362,1103514961828012178),(367,123159933321309),(368,581900129672843494267743715462),(376,842274847426166938),(378,12416393279),(397,9150422761980157100064),(398,75263159416390583672053896),(401,123709689503900),(402,136355549028477),(404,126456320352314),(405,8892357587952868188354),(407,9187505493131415617730),(408,74960116115567355374207008),(409,549472143847800858),(410,4501523500381562552346),(415,1085463728873414795),(419,16241279009),(431,310373079781171478727025589722088561041440),(440,125904685375521),(441,9187505493131415535773),(442,4612235507613666000927),(446,4612235521360111566877),(455,126454307086364),(464,8043618172537729196065),(466,8892389116998885998797),(467,74961444281149462984532000),(476,436896997912944662),(481,126458200129735),(482,117661167575174),(483,126457260597382),(484,6899798441129268748321),(485,83568118472735),(492,128108541304966),(495,5756041752418271895585),(497,5387097863744825597977),(499,8597218666330316988586),(507,128657491853515),(508,119860459298954),(509,128656552321162),(510,128657491845258),(512,6899793937529641377825),(513,294039525560395098288201154898690250424406),(514,68725987016733),(518,129),(526,2596450520188270024089781601042458),(529,495439944778072134),(530,495439944778072078),(531,495439944778039310),(532,495439394686681102),(541,131947905556497),(549,102815008792718),(552,86871888756769),(553,1085496168560730313),(555,15705358447),(563,995415378779332754),(564,1089988771796639890),(565,1089990970819895442),(567,14362820694),(569,131953610055734),(573,995412625906122888),(574,12483747926),(578,73752592536779443454320793),(580,14362001441),(581,48384350765126),(582,48384350765078),(583,48384350666774),(584,47834259308566),(586,414381199000559647),(587,819754099772031030),(588,129207784169611),(593,581888342240237841663614443542),(599,123314123386405014953541657),(601,118208171499662),(604,126456051916854),(609,10671570967),(612,4612231007312573554719),(614,9187505488733100589209),(618,1026942225639678146),(619,1117018616703426774),(623,549489738181656650),(624,549489738181656602),(625,549489738181591066),(626,549489187821797402),(628,123155906150433),(647,1053965465220816927),(654,120406858768467),(656,68915671633582329186009230),(657,74959156848846727807688736),(658,544988886527975456),(659,67077592064031),(660,517963990832963654),(661,123154966626337),(662,1053965467771551777),(663,576514084792041504),(664,396364600662286361),(665,8855279415932480438384),(668,4612240025509494980640),(669,1094478076094660755),(670,576514084792107040),(671,576514084523606048),(672,68727195156542),(673,67077793497135),(681,194621209395299),(683,9003105586046356021395),(684,1859799),(685,16242262243),(687,125903880405126),(689,1008926173902356513),(690,297140974714950986839901093940),(694,136355885326525),(698,1049399193229869094),(699,14631231611),(700,508960090381475872),(701,819708464468508697),(703,716156463526002742),(705,8966198612941531087050),(707,1040428282691272873),(711,1053965468711075873),(712,1116992767105826848),(714,981870490875019297),(715,13282160193960348811304),(716,2434166482744992868098160277864488),(717,121510666264714),(722,74959230550247482564509726),(723,9150666052577034363022),(727,316950433269082905423695798354),(728,40211743303207456632460107328354770958),(729,2542580353287965391902749645984694967147560992),(730,981871590655082529),(731,66195846802871445708161179),(732,86871888822305),(733,842270998598467723),(734,1058449279075868826),(736,604188190085763268651303256211),(744,133053188816998),(745,1035914781552861214),(748,277331515939561726010775109666),(749,544999333096521784),(752,100615985438855),(753,4612231017210728382493),(754,130307833176236),(755,131957301805228),(767,1085496717511073962),(768,316949526463956654768890773536),(773,8929070911222122463402),(782,37178786009211140923908118),(783,8855491084563197567006),(791,1089975025887764626),(801,1053965468308422689),(804,563012079787966481),(805,921066079429888121172562214964),(806,136355885498548),(807,136355885252797),(820,36876702128283715625492562),(821,986394983640031391),(824,995414823251222560),(828,562982392168710161),(835,72846193360510446021918877),(838,1053944579600900150),(840,168800493185677839290464912911126164422714),(841,123160135155913),(844,118208171483271),(845,1089933789302071357),(853,549505682375450686),(856,8264798946442770391065),(858,5313220800061794500655),(860,128657491091546),(861,7969961829224554872966),(865,8486322025807343861928),(869,74962293182703810289180872),(872,16175112400),(873,14315123789751604543522),(874,15089887040847405711394),(875,14499591230488700059682),(876,14647165183078376472610),(877,14794739135668052885538),(878,13097638680887109738530),(879,10884029392041627942946),(880,1080980472493310064),(881,1094504467595583690),(883,2150183021712667094620374800023562),(885,2271877479334687806636249575604240),(887,3186995),(889,72846340947976033335263408),(890,977328953398583327),(891,711649014735487006),(892,14315123807345938333762),(893,14942313105852063088706),(894,1035908187906162790),(895,1089951383434608754),(897,3187027),(898,1080944184179867760),(899,702641815480746012),(903,495447091603677254),(904,277331515939597768003812868140),(905,1085494517279613073),(906,1116972981198831736),(908,1094477525197996179),(909,1053922586415644778),(910,68723436617776),(911,15705358563),(912,2040035),(914,563017031013376062),(916,1859767),(917,170161456641856318416019719584051129450530),(934,684627416971264024),(952,508960089509019662),(969,4722803380417313628177),(970,73146911988722182323912850),(987,544969643799085081),(989,463044587274601270700449153078),(991,837749804301860922),(992,4464630041924447559750),(993,396364600662482975),(994,16108044399),(996,66524144861216),(998,64684431147823790921138262),(999,123709555286161),(1000,981864992377716826),(1002,67706708789828976325885984),(1004,3948067152569081397327),(1005,58639839069354975732777094),(1006,122408203798455938494070850),(1007,391843957598208031),(1009,576519582283063358),(1011,698125016411553834),(1013,309521886523477860438885892200),(1015,98967590600828),(1017,4243142982560129671193),(1018,4464630027627574779929),(1019,73148646149317537614151818),(1023,70728027219216661935603818),(1024,86871082909729),(1025,73148646153823890047664332),(1028,131953073193023),(1049,8265105217604838694970),(1064,8117283551094550700171),(1084,123155906789409),(1090,64684246671375855040733270),(1101,40213589250093881487463612610918867078),(1104,128657893744736),(1117,7969961800084342595720),(1142,33248374904214966652682271),(1143,914292853273387078),(1144,15435964527),(1145,132506252288153),(1146,131956831797359),(1147,33247747651866065744683025),(1148,576491541783379985),(1149,4058747620858488348719),(1150,9150621011627119288416),(1151,990912328974688403),(1152,8855495607955443761286),(1154,70728875557744629156069390),(1155,8412692696941886718105),(1156,576490992094674969),(1157,12215238719),(1158,70376126898235),(1159,73144218381231418583023647),(1160,53332220182559),(1161,576493740806635537),(1162,66524144877606),(1163,15839617219),(1164,129207784136843),(1165,1026940026280878283),(1166,103366643761299),(1167,1058448728514674830),(1168,1094478076094898346),(1169,544997681010171936),(1170,1080949679992578107),(1171,10671513742),(1172,8670739917045080899614),(1173,1085463728873414798),(1174,128657491705979),(1175,12483739711),(1176,131957100691567),(1177,36574175502955779451183151),(1178,123155906691105),(1179,576493191654801437),(1180,12483674175),(1181,837753100084658209),(1182,2596448044913133964965615501705248),(1183,8965991420966902775942),(1184,7932924206644854997131),(1185,1026919683100868776),(1186,136355885252793),(1187,7932942212247070113825),(1188,4464621033075656671270),(1189,4722911480553876947000),(1190,968370137823649937),(1191,1085496714558021771),(1192,1080950778497736734),(1193,563003283695140895),(1194,8412728728488691384474),(1195,576493740873744415),(1196,123709018415257),(1197,118208171548814),(1198,118208171557017),(1199,981863889644036125),(1200,716157013415608374),(1201,963850593868234838),(1202,7896057746692873887830),(1203,8302003194510626160776),(1204,5866722219609308495918),(1205,55011991514685236757053486),(1206,576493741612072992),(1207,132506252411081),(1208,4722803382616404000799),(1209,707150362641645626),(1210,14631256187),(1211,136905037275306),(1212,80273610948732),(1213,1008886590141939808),(1214,6862904954082770862138),(1215,1094495670428688586),(1216,74960116142588953004081182),(1217,433326771706860244160326934561),(1218,8043744255183340355613),(1219,1058448728581857422),(1220,69519064343966153659957278),(1221,64080595611984007657504902),(1222,16242229475),(1223,1085495067035623600),(1224,14765744323),(1225,819735405792378934),(1226,1117010367546572857),(1227,9150593984536427307062),(1228,1117015865104793657),(1229,846779546229497995),(1230,4722929496602459209788),(1231,963869287847886934),(1232,131951999442974),(1233,990912324880752787),(1234,96217939001483),(1235,87421510426771),(1236,102815008759955),(1237,986391133402873998),(1238,716158662683549838),(1239,842260551895662682),(1240,1058448728581857446),(1241,788217356300238987),(1242,842269348257251467),(1243,12214452287),(1244,4722929496051092512797),(1245,1062978718233223343),(1246,128657558593683),(1247,120410952949907),(1248,131951059804241),(1249,86870076629022),(1250,4501523518525920698394),(1251,136355549806721),(1252,121508719665298),(1253,6752197464743073595422),(1254,1080992564033478686),(1255,1040432130981970062),(1256,126454441304094),(1257,8929260079443331440723),(1258,128653464559646),(1259,10469482555),(1260,563016481593212990),(1261,95667981099054),(1262,128653330300989),(1263,963870386419859479),(1264,8855274888140710928435),(1265,576491541850488863),(1266,10469621821),(1267,68010047157495888950247560),(1268,126458199400534),(1269,80273610948686),(1270,53199193135121246081597470),(1271,116560246309013),(1272,842269899086766219),(1273,4058499894839288782862),(1274,9150670557827942449320),(1275,133056611369071),(1276,8486340030308973068315),(1277,132505715417264),(1278,576527829694013502),(1279,972861642219094079),(1280,1053965469784858720),(1281,72846340763301508094984358),(1282,131957301846188),(1283,85770228736031),(1284,4464503913093844484121),(1285,562984042040131613),(1286,4722911482202070384665),(1287,517946946456313882),(1288,576522878737309728),(1289,517946396499173414),(1290,120409073901718),(1291,8892384587557446713513),(1292,8412728727938734293186),(1293,136351858475181),(1294,8892393616199057277072),(1295,120407194837134),(1296,94018915745931),(1297,846779546565034131),(1298,118761685803158),(1299,118210050646163),(1300,8486484158686758821927),(1301,564565645425489045818807885974),(1302,950326599370039394),(1303,544999333096251417),(1304,38690238463189494776291420),(1305,8043744273329510309966),(1306,8486322008206566809616),(1307,6899798441129537486876),(1308,129207784038539),(1309,87421711728787),(1310,65289669010057027776749704),(1311,508950193568473105),(1312,130307833036972),(1313,1085496168560328873),(1314,7651246166),(1315,1040428282691068039),(1316,102816753819802),(1317,6309281903255692296206),(1318,1116979576859156510),(1319,16710811702),(1320,8633918497494601515146),(1321,1094503367077224661),(1322,614088687310567357556127072342),(1323,136352528539703),(1324,100615985512595),(1325,120408805466259),(1326,563003285104230429),(1327,55616786497414924738887814),(1328,8053899350),(1329,1117021357562339383),(1330,136355683147854),(1331,136347294523470),(1332,16711041110),(1333,136355750281302),(1334,8053997654),(1335,4612167953620799184925),(1336,7651115062),(1337,828762947891413043),(1338,8412728727938197422274),(1339,123152752181295),(1340,58639802126322834567553158),(1341,563012083009683516),(1342,529901207598243683830258860118),(1343,601709588411321238805166506118),(1344,8265127720761850642528),(1345,562982392370028573),(1346,3800421126440300699673),(1347,8265127745504016564378),(1348,797207506949996576),(1349,56523849801498870038331424),(1350,72846488431799445792161824),(1351,8486322025257252348046),(1352,136349642858551),(1353,990912328102027403),(1354,33249260347934903093248014),(1355,797207506547114015),(1356,8744333220418295660604),(1357,1058442130840871051),(1358,990912328639144095),(1359,463901001410535438),(1360,252231819058208793),(1361,116009148301459),(1362,4464391319254533922841),(1363,517946396499173398),(1364,6457076578413041164321),(1365,990912328639144083),(1366,842269349196808334),(1367,96218677321870),(1368,123709555384477),(1369,8633913992245169840270),(1370,7157994304219489812526),(1371,65977879126102),(1372,968376734893449369),(1373,1085497268072218825),(1374,806178421918326822),(1375,8043618165941666365563),(1376,986391134678106271),(1377,14698438810),(1378,6899902026121131114550),(1379,517946396431851546),(1380,123709488234649),(1381,72845455270019982231797816),(1382,684613669787197518),(1383,103915392934044),(1384,8855288433028480860304),(1385,68009751991583457846370444),(1386,8301998689811487137878),(1387,131951059410991),(1388,1022419930287661190),(1389,563012083009585200),(1390,1080947483117223969),(1391,1058469622188753101),(1392,614090803521065507914061922360),(1393,8412710712439907877058),(1394,123709555384531),(1395,74962293209726508034818248),(1396,8412728726839155589314),(1397,9187505493132019597506),(1398,4612235524110098907218),(1399,8412728725739174199490),(1400,968361341193633816),(1401,120410617782426),(1402,55011991501149145550733358),(1403,7896026202252887867535),(1404,8412728729038447247554),(1405,6899911046515867771027),(1406,4280162589091381600311),(1407,544997684567400496),(1408,252231819058208790),(1409,48060594291948071934803992),(1410,8855446061762875080751),(1411,4464575989931483717654),(1412,8412728728488221622417),(1413,7158178969948368552070),(1414,8892357587952331268290),(1415,8597209675625951494338),(1416,87421510361227),(1417,58639802135330033620893830),(1418,480377258981920638682679148576),(1419,1035914782559182865),(1420,1117016417008984216),(1421,1035898291227181103),(1422,8855473083357954695207),(1423,70730204047597450312532022),(1424,1094477526070542490),(1425,15101296841),(1426,8892344072202022518817),(1427,123155771932705),(1428,1080987066341130273),(1429,1117015863494377505),(1430,1008906382692761633),(1431,544983389170819097),(1432,6789108968389319221384),(1433,576493191117905937),(1434,1053962171786944566),(1435,4538335941879778246681),(1436,123708816728209),(1437,5829747630929233707040),(1438,8634067138824709439682),(1439,544969643799281696),(1440,986391685037965471),(1441,4058639521273291857951),(1442,8670992143371883397274),(1443,71032767710572707816292511),(1444,8412710713539151020189),(1445,8412728726838417309849),(1446,481939042305957930),(1447,134702725243050),(1448,136355146301551),(1449,4464621029226963206169),(1450,3800466176182080233497),(1451,8855504637700055998634),(1452,576527827814703135),(1453,900821639964467334),(1454,7969961829224621981831),(1455,15704490095),(1456,1080993118353596618),(1457,716158662482206859),(1458,680091928083611711),(1459,4722875442959758254112),(1460,563003283695075360),(1461,8929066404872709161106),(1462,1085497267132694729),(1463,4722911482202070376473),(1464,3800470679781707800623),(1465,74961665795205130460020768),(1466,1085468127255675049),(1467,576523981604741182),(1468,8389509179),(1469,3800425643785434161174),(1470,544988887132012576),(1471,4722929486155286315037),(1472,467997858884264306003884032134),(1473,10671570959),(1474,576529479162880062),(1475,9150675063618673688638),(1476,846779546028187787),(1477,1089994819244761211),(1478,3948013104425213616154),(1479,98416962257043),(1480,436883252742389785),(1481,69521277926219656408457238),(1482,1058470171877130378),(1483,4624926718783162830414067023356047),(1484,14361845782),(1485,15101239504),(1486,824254950485975175),(1487,4058644027621698166801),(1488,436896998114123801),(1489,4612235524110098858013),(1490,4464391319254533873686),(1491,562999985160208413),(1492,1058449279075721355),(1493,544988885387018265),(1494,4722884455656772460606),(1495,4243215057748501389391),(1496,15089999657227509891106),(1497,8929215044004330766538),(1498,1085463729074946190),(1499,1094495670428213395),(1500,9150670557278186627245),(1501,133049564938337),(1503,544999334170386520),(1504,1022417731398590602),(1505,66498742214450520209424524),(1506,986403780672577675),(1507,4722929466911148474397),(1508,73145878858448118838509682),(1509,810743601982406719),(1510,563016481593057309),(1511,842273747041992855),(1512,66498447057536491931697290),(1513,9187568482495182266439),(1514,73148498102417163108868110),(1515,6752292044734167334958),(1516,129207784521837),(1517,16241401970),(1518,8929070911221921120426),(1519,100063209373750),(1520,16711704662),(1521,7158129430352400441490),(1522,396364601467789337),(1523,4722915984151893491743),(1524,69519950030899164897984651),(1525,616566985314505793359047762065),(1526,7969817682696907849863),(1527,129207783759947),(1528,8188182590),(1529,7969817691493336531089),(1530,2271889873848535090615370251567138),(1531,53332488618016),(1532,1058470171944280203),(1533,63475173277808086433841299),(1535,396364600662482969),(1536,391843957598109727),(1537,100615985414279),(1538,38690238436167345779466269),(1539,797232803033186448),(1540,4888642616122358569327925799542870),(1541,68915929865478614002499726),(1542,1085496717980950733),(1543,508960090113040416),(1544,66498926681891257304948876),(1545,8892357587952868016281),(1546,1053965465556934752),(1547,8670987639222433071242),(1548,1058470170803527855),(1549,16711164018),(1550,8670811988390866796691),(1551,12215238702),(1552,8929282601297611768013),(1553,1121523865061097589),(1554,563016481593065532),(1555,15089945614031377539106),(1556,1049465718582927530),(1557,914291202865094726),(1558,716158662482223246),(1559,316949224232560306704590962721),(1560,4243161012903637934105),(1561,1062978719844090065),(1562,4243016880121228550169),(1563,463918595878543382),(1564,1040418383730794526),(1565,100615985504398),(1566,614085966046638405694568333408),(1567,7896026205546523066418),(1568,6715308475241841565725),(1569,914291202865094670),(1570,128655075172406),(1571,8486322025257252274310),(1572,58639839069354977142194310),(1573,136351656902713),(1574,1058448728716075162),(1575,873792346357121158),(1576,4868241350068433632791428345151600),(1577,1058448728715944075),(1578,837769594638655542),(1579,8892204445222357557421),(1580,563016478035976224),(1581,716157013416091783),(1582,8412728729037172129949),(1583,14905419600110645796898),(1584,986403780672577695),(1585,4722645739035112497181),(1586,851283146058317978),(1587,102816485294234),(1588,5050924178894888847593540584751288),(1589,62129386938385),(1590,873801694353547418),(1591,4243215057748434214934),(1592,3800421136337515831313),(1593,1085463728604979342),(1594,873795096478441611),(1595,103915862720668),(1596,71032878246906568029356166),(1597,599210131844018519090729189408),(1598,873796744135131270),(1599,8929066404873044705419),(1600,995365892903272480),(1601,7158124910807975280774),(1602,8043748777478558138458),(1603,981868288160776225),(1604,118208171458695),(1605,8117274542246028517515),(1606,131957301944492),(1607,810742502202212376),(1608,614082943732089349876553744416),(1609,120407194714251),(1610,129204025663563),(1611,508967234186854414),(1612,3837386685927263756335),(1613,8670987630975223414938),(1614,1121528814071316649),(1615,986404327542382734),(1616,824246153117778006),(1617,4722875422615034650641),(1618,963870386017198219),(1619,1089992620221554834),(1620,8486511180284925698087),(1621,87421241958547),(1622,4722645739035045396497),(1623,981851247072927834),(1624,1089933785946259488),(1625,6973707030560253272199),(1626,87421711663243),(1627,74962330121231253120090162),(1628,129207784546474),(1629,711647911263723535),(1630,86871082655759),(1631,118208171581587),(1632,133056410042422),(1633,4169459582458443063310),(1634,396364601467789343),(1635,1058469622188712090),(1636,102815008792726),(1637,837756402579128347),(1638,8892344074954157342896),(1639,68916852234211894783967389),(1640,4722929494948627873821),(1641,788217355763310608),(1642,102266863288378),(1643,100616991817774),(1644,1089970077414260850),(1645,14429921343),(1646,96217938968711),(1647,96217938993287),(1648,120407194804371),(1649,56523849896095909200216214),(1650,38690238458685343916318749),(1651,8412526042313250930856),(1652,4612231017211802509372),(1653,133048558280751),(1654,837768498281513083),(1655,846779545692659851),(1656,7158183480145401471146),(1657,70376932360247),(1658,8634062633022300250250),(1659,4280162600086766542898),(1660,133055739748507),(1661,810742502202261534),(1662,8375664084311025746090),(1663,846779546699489450),(1664,1085496168627437740),(1665,851276548451590279),(1666,842260551761551502),(1667,100615985512601),(1668,72844938756707060769087634),(1669,40047618242778414478615080542409965708),(1670,986399381686542483),(1671,133053121708095),(1672,792729753027223687),(1673,8670996655217579475082),(1674,102816753819818),(1675,101716571013289),(1676,32342566113845914739662862),(1677,8928940288138948984946),(1678,1053962723422060682),(1679,7969898747490334834823),(1680,6862977020473640075402),(1681,463043982848657011876903919646),(1682,788217356300238983),(1683,3579064714900315496473),(1684,788223404620783751),(1685,564567458777279935919544238216),(1686,8264857502583775559738),(1687,119858981978175),(1688,986391685037899935),(1689,73146948904729977818398866),(1690,480374841093338395980164317318),(1691,846779545893945483),(1692,73146948904731627220058258),(1693,37887480772766443021092091777892057224),(1694,1089973372995878974),(1695,133048558297199),(1696,8928800659505586618415),(1697,846779544618786955),(1698,8412728724089973784721),(1699,1013429777423040668),(1700,963870387493060671),(1701,3800466176182080364561),(1702,819711762869313590),(1703,1089998111067873369),(1704,96768768532615),(1705,100065759191064),(1706,12214829119),(1707,1080993118353236138),(1708,8670987648018593210506),(1709,819754099772031039),(1710,1089990965181923390),(1711,123709823754381),(1712,1085496717980590253),(1713,1058466873409249419),(1714,4722875446807511826479),(1715,8302030238648714092574),(1716,563016481593032760),(1717,8188207151),(1718,7969898747490334834833),(1719,8892118868581959327883),(1720,72846193360509896266252482),(1721,1053941280395296874),(1722,53330005327897),(1723,8892357580805304238225),(1724,990912328639144093),(1725,981871586695684126),(1726,102262836715598),(1727,102265185591326),(1728,4612235521361185693756),(1729,9150422813659485626426),(1730,783709904019308590),(1731,9150548930945954291766),(1732,74959009283906837427200087),(1733,1117015863091470423),(1734,1117015867252736089),(1735,36574175502955780592230438),(1736,4868323061665927315697924033347724),(1737,436899197137412125),(1738,1053910488633172043),(1739,963853889651286094),(1740,86871888371745),(1741,576527830096666686),(1742,8929233021562488823895),(1743,941344690761965702),(1744,824245599737683998),(1745,133055269396603),(1746,127004197142558),(1747,128104850071694),(1748,62126165450784),(1749,4722875450107926020113),(1750,83019034189894),(1751,8670951602178875580575),(1752,846779546430816403),(1753,3800466176732373311510),(1754,58639839069350577686372486),(1755,117659958689855),(1756,1080963972637270070),(1757,644075225155715142),(1758,8412728727937257545882),(1759,941312800562167878),(1760,7969822201690302128264),(1761,819741997224288271),(1762,68917073748282960992985282),(1764,68723436552224),(1765,517963990832963606),(1766,87421443252359),(1767,563017031415988284),(1768,4501523517975896342554),(1769,495422350444281870),(1770,15235178663),(1771,4169428079254035488785),(1772,1062978719844090060),(1773,1008892086759727135),(1774,842273747041968275),(1775,563017031415988253),(1776,83018967040070),(1777,4612231017210325729309),(1778,8634062599486994276490),(1779,8634062617628936134794),(1780,702640713217318993),(1781,4169459600052776476686),(1782,4612231017210392829981),(1783,119860794843274),(1784,16175112368),(1785,126452159406151),(1786,4766930814040091064588401508540555),(1787,846779546028318867),(1788,100615985537171),(1789,8302030249096155398316),(1790,68915671611061580860604555),(1791,1035914782559707169),(1792,96217939026059),(1793,4612194984015260254237),(1794,96217938968721),(1795,8966108532151682556063),(1796,1008885488952279121),(1797,5829828728713110102049),(1798,1080993118353195178),(1800,576490992094666777),(1801,6789226075725204021383),(1802,1116991675178483832),(1803,824246153319178382),(1804,1089988765688963158),(1805,8043492070650799120522),(1806,1058442681200779430),(1807,711653962940539014),(1808,103366643605651),(1809,1026919682631098536),(1810,100616991588398),(1811,68917073748281861346967709),(1812,36573806464478319221088278),(1813,837748703783444496),(1814,100616991866926),(1815,4464630029828477083673),(1816,9150675030637351862389),(1817,124806650757288),(1818,8412557571359201657000),(1819,1026919682631073959),(1820,1089950282312196177),(1821,4501523526773063172146),(1822,1090003059340124272),(1823,8929206002164486258781),(1824,98967590600782),(1825,9150675031733708955702),(1826,1080983769819603056),(1827,990912327162749075),(1828,8670843516337842946223),(1829,581900431904289392926215250055),(1830,990912328102273181),(1831,4243142982560129671199),(1832,1058466323049701515),(1833,37783433386475137605541914),(1834,8670811983992216232071),(1835,36876480731318336772235290),(1836,126458467934310),(1837,16242204855),(1838,52896334436872588398510110),(1839,581890458266250522592629162016),(1840,128658296397871),(1841,8670866033785418596487),(1842,4464630029828476837910),(1843,544983387358937119),(1844,1080934287500886063),(1845,85767141728287),(1846,128655343706227),(1847,846779546565165203),(1848,10604200046),(1849,963853886832238615),(1850,8670987630975357599883),(1851,96218677297201),(1852,1058456975657263213),(1853,8929187968523516428350),(1854,74961665921321318558793817),(1855,47153494062834282639663137),(1856,702645114417979425),(1857,963870386016215063),(1858,810742502202146832),(1859,65894352951990316872417342),(1860,1035926881885814886),(1861,4464630029828476887065),(1862,9150620988537844391975),(1863,4058639521273291726862),(1864,3800421135787424604191),(1865,544965794635972625),(1866,549472143847866394),(1867,4722875423716425531439),(1868,33249260460538089728892942),(1869,33249260460538089729024031),(1870,36573806464468972835561497),(1871,87421510344839),(1872,1008859096243494927),(1873,355810761995763743),(1874,133605024776249),(1875,13282160193960348950568),(1876,1294399),(1877,15704383535),(1878,1080965627274182828),(1880,1035914785915191329),(1881,1085463728873529489),(1882,463918595744325646),(1883,122408351372412926619615298),(1884,15705260155),(1885,38690238467695842578374712),(1886,8412728728487013326993),(1887,66801232171499971442032720),(1888,873801694353547421),(1889,71636012991137276994363562),(1890,123315045737123898500644930),(1891,127007955009593),(1892,132506252443793),(1893,1010195646232350740450671951938),(1894,614082943732089349876553842720),(1895,8892294512816187121750),(1896,8301958157414907936913),(1897,7896048723000072126550),(1898,87421711753363),(1899,126457864577158),(1900,96217939001489),(1901,1058442681200550027),(1902,38690090848697359412887599),(1903,87421711687819),(1904,117655194132566),(1906,68723436617760),(1907,8412728721890614984857),(1908,1085497267669303441),(1909,7674638264415126954119),(1910,8892294512816187367510),(1911,529895163227562166648887623766),(1912,16308289622),(1913,1085491218274975889),(1914,68917073725759463754014865),(1915,8412728726287990104209),(1916,8412728714190879137937),(1917,563016477834666016),(1918,8892357587951122882713),(1920,7895715423638069624864),(1921,64684431147824890902618198),(1922,1053968771004096598),(1923,9187577559522083152025),(1924,68917073743777711762456721),(1925,9187564041576979857602),(1926,4722875449006535335984),(1927,544999334170386488),(1928,563012079788089376),(1930,8892326058356624605360),(1932,4538444011226526048294),(1933,68917073743773313179074713),(1934,9150427321111833264248),(1936,72846377841457033391915177),(1937,9187505493132220924098),(1938,9187505493132220842129),(1939,495439392874512401),(1942,75264524628598619060584605),(1943,7969817698090674757768),(1944,1116992773615460380),(1945,544997680473178137),(1947,16242131067),(1948,120407194837142),(1949,1117012562409168989),(1950,98414411309094),(1951,72846414752945833545949355),(1952,65893172346843405939556384),(1953,8929282601847367581901),(1954,680106771759169623),(1955,73146727264544375395811382),(1956,842272098311438490),(1957,37783433413509929778208818),(1959,576493740806627345),(1961,16242262139),(1963,599229175598796675348692066443),(1964,8670811983992618975386),(1968,15435948079),(1969,1053965466496622688),(1970,100063813394486),(1971,1089950282312065105),(1972,842269349196734606),(1973,68916594038347704447410317),(1974,2914864813214439653390),(1975,128653061906456),(1976,1085496717980688557),(1978,95667712679960),(1979,824254950418817166),(1981,544983387359035423),(1982,8892357563211104788625),(1984,16107036719),(1985,1116992772810154000),(1986,614073270923579870046956412960),(1987,114905475383327),(1988,73148498570839353648144430),(1990,8043492070650799079567),(1991,8855419025868774957083),(1994,37178785865093753489162280),(1995,86869069840414),(1998,53330072436767),(1999,33549979142802918573727766),(2001,4612231007314721300512),(2002,770176012641493006),(2003,2535548817784198423396314847182882),(2004,53198086249403780589879327),(2005,131953878589552),(2007,8080633257327412322444),(2008,614087779435331775747003375647),(2010,977344347165614102),(2011,69519064343934264601337886),(2013,85771571437601),(2014,247725470450499606),(2015,136351925100664),(2016,131957099815024),(2017,544992736026746935),(2018,1080992568060108912),(2020,131956026073200),(2021,6973711525362110013470),(2024,136351656296505),(2025,9150404814659709632569),(2026,810742502202245148),(2027,576493740873867296),(2028,1080962878159519856),(2030,1085496168627544240),(2031,66497893785832964094115988),(2032,1089999767046414422),(2035,1117021362931589240),(2036,1117021365079072888),(2037,15704998011),(2040,128653464657950),(2042,1089973375009251358),(2043,914292852065034257),(2044,16241868923),(2045,119856432111632),(2047,8670956114573656211590),(2048,1080947480969617441),(2050,86871619936289),(2051,981886985562972214),(2053,8855473044873370263623),(2056,9150422813660022513722),(2058,1116978477548707933),(2062,963853891463290969),(2063,8486186877131357364311),(2064,1058470170803527819),(2066,72541305124040277894774815),(2069,576493741410746415),(2070,810742502201974899),(2072,117655999504470),(2073,7158160953350030549130),(2075,120407194738827),(2077,87421711728779),(2078,563016481660272696),(2079,517972787932577842),(2081,599233709255209286277610487951),(2082,73148092724462484783751307),(2083,837753101829955608),(2084,67705712670180088998838368),(2085,9150598488137800417432),(2086,9150548933144977547322),(2087,4612231017210325721117),(2088,8043618171438351753274),(2092,4169428079254035374094),(2093,8634040080387332194393),(2094,8670811988390934077609),(2095,7158178974346951868550),(2096,16108011631),(2099,8855495604659660652719),(2100,4464630033127280664598),(2106,126458870489184),(2108,557138306461838821665126088838),(2109,1008923972597653593),(2113,131949650665584),(2114,133057014095984),(2115,136347697217651),(2116,136355683197048),(2117,4722929496050287108127),(2119,15436054639),(2121,1080990366889271354),(2122,1080990369439408224),(2123,1035930177131929702),(2124,1080966173405634672),(2125,9150666047630171045977),(2126,1116994970424639603),(2128,9150593984536695742522),(2129,1117024664419237999)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576342 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd7c04f83e91ed5 0xc7c101820b112a 0x7c01187fb023e 0x7c4065840300f2) (w 0x2064244888b109e 0x22140188ad5110e 0x3b3c08885b283e3 0x10ac21984f91122)) (q (w 0x222c427853f0a7a 0x2b54443804f0912 0x2214106840d0392 0x167c30b4111893a) (w 0x17c220809e86bf 0x2e5c0658d768807 0x133444a89951596 0xc4445884f0806))) (q (q (w 0x7c424e8885081a 0x19d429c88968883 0x22544ca84890c02 0x222c427805f099a) (w 0x103456a8887009e 0x22440f8849d041a 0x2b544438fa90882 0x1e840f8849d0062)) (q (w 0x9cc088886e8883 0x16ca088c1f10882 0x14fc215809700be 0x13c244888b109e) (w 0x10340188ad5110e 0x7c61398111041a 0xd2c4ca86511a65 0x8342448a111b52)))) (q (q (q (w 0x4840618441881a 0xa3c10187fb03e2 0x7c644280310392 0x7c429ccf870139) (w 0x1e840188ad5110e 0x3b3c29c41f18222 0x2b5444381f11122 0x4443d080310392)) (q (w 0xd2c640816a83e3 0x80c04e842b070e 0x13c244812105fe 0x10340188ad5110e) (w 0x12740888885041a 0xf54015453983e2 0x15402f81c1076a 0x42410181fd012a))) (q (q (w 0x16ce06180cb0062 0x254107805f161d 0xa3c22087fa841f 0x47c0808025041e) (w 0x213c6bb88910b66 0x221401881c91116 0x32c0f8849d0222 0xfa2107c5390186)) (q (w 0x47c0e083b5004e 0x80c103805500be 0x30c107809d012e 0x7c424e85390196) (w 0xc4445884f0222 0x19c46e040278476 0x7c678088908223 0xcc04b82079aee))))) (q (q (q (q (w 0x87c029840b076a 0x32c06184f912c6 0x213c02e816702da 0x259444384891116) (w 0x2b54442820d004e 0x59c02a8eee80a7 0x2594442899f0192 0x14e029820d004e)) (q (w 0x14bc2158a970139 0x3c0c3d0848905fe 0xc7444a86c709f2 0xb4427805d133e) (w 0x59c0b5841900a6 0x8340138965110a 0x1b1c0888ad5110e 0x1744cf831d112a))) (q (q (w 0x213c0b581670832 0x9c4b288870912 0xb456a8885041a 0x13e40f8411180a6) (w 0x267c02e816d1a16 0x222c42781110192 0x9c4b288870912 0x44656a8885041a)) (q (w 0x5b404b84f9040d 0x32c064899f00ba 0x7c6244888b109e 0x133444a86c70ce1) (w 0x5ac0b381190832 0x14c016811103e2 0x221c244888b109e 0x2214106802712ca)))) (q (q (q (w 0x95473d405395aa 0x10e415682890c36 0x1b6437d86ef0dda 0x8e40f981bf0da6) (w 0xe2c1c382e705d2 0x14f429784b1095a 0xc742068895132a 0x174043899f0586)) (q (w 0x5ac0b384f90832 0x3b4c08080a10186 0x222442780d3003e 0x214244884d0f96) (w 0x221c02783271032 0x9c4b28f0315aa 0x14f2050c053041a 0x46424e8111881a))) (q (q (w 0x5ac0b384f9010e 0x259456a88870912 0x284029820d004e 0x10ac2198a7c810f) (w 0x1224016886f0a5e 0x2846a189628143 0x1740b684f9081a 0x21c06180c9133e)) (q (w 0x9c4b28053110a 0x9e1068ad5110e 0x1d62029c48301a1 0x73414d4087804e) (w 0x8c1e240a18392 0x7c65b3888681a3 0x5fa103c67f1b01 0x83e6828dcd0f9a)))))) (q (q (q (q (q (w 0x225a12ac21304b9 0x9ec2068489178e 0x24243ac42898efa 0x1ac22582888537) (w 0x83c14d428980d2 0x1c4437420f8912 0x9ec144820f0f42 0x35241068069081a)) (q (w 0x2a7a107c7fb1032 0x83c3fd881904f6 0xa2635f8896841f 0x17bc6a4867d04b9) (w 0x223432c88930ff6 0x83e44b8289041e 0x21e3be8305010d 0x1f3a1e2c0bd057d))) (q (q (w 0xa04163440b89a2 0x22542c6838b050a 0x224c24480a50ca2 0x97417282e9111a) (w 0x296193888d0bd6 0x122424e84d303e1 0x196475280a483e3 0x103410688191126)) (q (w 0x1c8470640a59b6e 0x91c76386c2858f 0xb1c0e681c717ba 0x83410785fd044a) (w 0x2adc2ba42c7932a 0x221a21cc67b14c2 0x10ac1e88eb706e6 0x181c302877d037e)))) (q (q (q (w 0x1a7c1bf835d06b6 0x173c21c863f1462 0x2224163888f0bd2 0x222c426884f0f96) (w 0xc1c4ca82ff081a 0x225c40c83010606 0xb1e052861b0426 0x103416381f110dd)) (q (w 0x20641828759132a 0xb1e2f4825c83e3 0xb1a1e8c5eb04b9 0x213c72f888f1fc2) (w 0x29430d81f10912 0x834107840d1b6e 0x7c633f8896814b 0x17a41448db704b9))) (q (q (w 0x1c846ab41f183e2 0x754112826b0bfa 0x83c05281f1111e 0x265472f40a5841a) (w 0x36dc0f8888f014a 0x213c106820f081a 0x7dc5fa40a58912 0x16241ea80d083e3)) (q (w 0x167c0f0835f04de 0x83e2b78a6081a3 0xa261398db71921 0x199c2c589952079) (w 0x2ec2758aaa858f 0xb444b183f9189a 0x26c467880211472 0x172c427860f130e))))) (q (q (q (q (w 0xfe611285c51972 0x1af433384890511 0xb1c1fc86168513 0x8941448587133e) (w 0x294448820d1ac2 0x184c7618d008513 0x122413987c8858f 0x265433943f99032)) (q (w 0xfe452a82c68873 0x294448820d109e 0x110644b86bd0cce 0x110221cc6670871) (w 0x282a220c8970512 0x12b63338489132a 0xfe4680858b0871 0x386414484410432))) (q (q (w 0x2244106820f0d7a 0x1992107c897014a 0x1d62144c20f0cce 0x19ec44384cd1aea) (w 0x34545a7860d18d2 0x222c4278cb90b8a 0x97221cceed04e6 0x89421c44419e0a)) (q (w 0x10e644a88910882 0xfac43789e90849 0x185c03485cb0856 0x1b0c1f3826d193a) (w 0x110229cc0a51122 0x36dc21c8539044a 0x2941068819081a 0xa2444a820f0426)))) (q (q (q (w 0xa261fc8894841f 0x31346e785b71309 0xd2c4b282d10efa 0x84c70c828919e2) (w 0x22540e4884f112e 0x22444c68c090ca6 0x83c2ad8225014a 0xc242ed420f841a)) (q (w 0xa261838b3e8427 0xfe60138e930e69 0xe241c5835d010d 0x2e42043c8190912) (w 0x1d6418284af1762 0x1414284877d004e 0x206442687cb1112 0x17ec6a48254804f))) (q (q (w 0x83e10787fb10de 0x83a12ac5f504b9 0x1684766420f881a 0x294448840d0912) (w 0x225c2448a0a8873 0x10e475289650efa 0x13c1a5820d041e 0x12b43be4439841a)) (q (w 0x36dc25688968883 0x12b41fc877c895b 0x9721fcc8190912 0xe1c1988ebb1f3e) (w 0x103440c84891d06 0x22546db858b112e 0x4c422044ad932a 0x10e444b820d0686))))))) (q (q (q (q (q (q (w 0x33243be44419b6e 0xa8c17380d31416 0x122425687a10882 0x36dc10688971032) (w 0x22541fc8995112a 0x19fc770825c87f3 0x8fc6788225111e 0x225c206884f07f2)) (q (w 0xfe66db8439041a 0xfe421cc651041d 0x9cc21c8c9087f3 0x10342448db707f2) (w 0x19443e4889487f3 0x9cc10788190912 0x110624483888873 0x1224035823b0535))) (q (q (w 0x1df41ae844080d7 0x21c1bb840d00d6 0xddc44b840d153e 0x3afc703406b9032) (w 0x35dc22488871d0e 0x222c42786170856 0x9c2974087881a 0x225c20684891222)) (q (w 0x10ac22487a1110e 0x9dc39a8617010e 0x2244106806b04f2 0xfe444b820f014a) (w 0x20642fc83770872 0xb1a013c20f1de2 0x4d41b3406b9e7e 0x72449f89630692)))) (q (q (q (w 0x196476d86c303be 0x9ac30985df1c92 0x83c1fc806b044a 0x2944488439109e) (w 0x21e10680270ff6 0x31d45f1813f0101 0x18dc51c423b84da 0x21c11d8c4d127e)) (q (w 0x894135826d0042 0x213c10783f900d6 0x1fec21c80a51122 0x1eca013c20d004e) (w 0xd8467340879386 0x395c41240a586c6 0x836414881b102e 0x20b2107c5310f2d))) (q (q (w 0x204214dc82b0d7a 0x20aa163c369009e 0x14f21fcc8230ca6 0x9463e44398536) (w 0x2dfa220c91f189a 0x1b0441644ad8d82 0x10e652784388a63 0x2a3a199c3530665)) (q (w 0x14e61118c7f0cb2 0x197c48c820d004d 0x9c454785850cb2 0x48c0a2804d200e) (w 0x249c4c9817f0302 0x2b1429c89b4841b 0x8364938993041a 0x2c7a2bac7e31035))))) (q (q (q (q (w 0x664165891f028e 0x5fc1638817081a 0x354413980e50ea2 0x6043ba820d004a) (w 0xb2e163825c841b 0x194c4148e431809 0x17dc411882d0cb2 0x20443ba88170596)) (q (w 0x4fc0a090071036 0x83403f807d1326 0x167e2fb825c8597 0x20b2165c40d0595) (w 0x208c32c882919ca 0xb1c40b868f0b3e 0x3d1a2d0c29b1056 0x1a0c2cf88230cb2))) (q (q (w 0x255427c882d06aa 0x205441085a11036 0xa6c41582c7102e 0x20944de85748b43) (w 0xa6c2d08811189a 0x31f41638775102e 0x264c165817d102a 0x15d6106807f00fa)) (q (w 0x12742a5842b084d 0x208c2fb83bb091e 0x3cc01385750ca6 0x1a440b817d01a6) (w 0x83403f807d1326 0x19f4416420d8596 0x109e6ea826a8597 0x31f22bac4651a39)))) (q (q (q (w 0x31344d2817d00fe 0x20aa2d0c1310896 0x208457585b3984a 0x19244134605902a) (w 0x68c1a986050d0e 0x146427c88151042 0x1d4476c872d105a 0x8344d2817d0afe)) (q (w 0x152420a81688c0b 0xa6c2cf464997a2 0xa6e32c86511046 0x401c30286719052) (w 0x264c0558dbd0c92 0x269476c817d00fe 0x205c40a882102fe 0x1816408820d058e))) (q (q (w 0x124473283bb07f1 0xa6c41483f988aa 0x34c07b829b804e 0x206c80381810ea2) (w 0x55c099807f19be 0x83416388170c0a 0x3ae414d87508c0b 0x34c2bf80f31036)) (q (w 0x5f46de807f1326 0x4c422585a1134a 0x208410682c70c0a 0x1d42106c817102a) (w 0x14fa14dc81707f2 0x379c3fb43f98a62 0x51c4d58c7f0882 0xa4c5b388268883)))))) (q (q (q (q (q (w 0x1d440cd8d510af6 0x2cc2bf87751326 0x3b6481b8181143e 0x2074298881700f6) (w 0x10d41fc45a1841a 0x83440e85a10e5a 0x25ac50f43f9902e 0x1d443ba8ce119be)) (q (w 0x207412981a5033e 0x324c4c941a5841a 0x1d446708cdf12d6 0x1cb40d283f90af6) (w 0x83440e82530b42 0x55c6c98774834b 0x15fc0be43f988aa 0x207466f83f9134a))) (q (q (w 0x18160d2881b041a 0x6040be807f07f1 0x206c302829b01a6 0x696106881d034a) (w 0xa6c62689bd1035 0x5f44b580d318fa 0x2054562817f134a 0xfe60d2881104a6)) (q (w 0x1104069829b1035 0x20541fc807f0302 0x69440884870c36 0xa6c66f87ba8537) (w 0x206a0d2c1a51022 0x25ac4088141121a 0x3a466f8181158a 0x2074298825312c2)))) (q (q (q (w 0x197c41185f7041a 0x1cb214dc817004e 0x13f421a881b0b42 0x205c0cd84390a7e) (w 0xa6c3a8857b0a62 0x25aa0cdc20d103a 0xa6e0bf817d01e6 0xa6c0ab819b0ee9)) (q (w 0x66e0d2802704a6 0x66c14dc07f1911 0x123a0cdc1a5004e 0x83432d8651132e) (w 0x20a432c88230776 0x6960cd8a71102e 0x20741298af50301 0xfe60d280d3041a))) (q (q (w 0x10e60d280d31c09 0x6043ba807f02ad 0x1cb429f819f02fa 0x69406983f90872) (w 0x20a432d8651132e 0x83440e85310336 0x67e2218af88337 0x1c142a88a2d017d)) (q (w 0xd24626822311b2 0x24c412e41a591a2 0x69419d8e0d041b 0x38f48428c511d52) (w 0x197439488e311c2 0xb5c16e840d0cae 0x7744608e351fb2 0x2dda0d2c1e703ca))))) (q (q (q (q (w 0x171445183f99262 0x197439485b711c2 0x90c126824710c2 0x79c2998ea9081a) (w 0x83221cc1a503ca 0x3464451420da10a 0x2244034889b10fa 0x83475486630306)) (q (w 0x2c844c685c511b2 0x934121840d0872 0x23440f28861034a 0x218462441a583ce) (w 0x1c12106c1a503ca 0xd0221cc1350272 0xbe60d2821905f2 0x89414f83f911c1))) (q (q (w 0x228c73786570cba 0x38d44cd87050292 0x7740f388c105f2 0x3aa40f2820d034a) (w 0x6960f2820d0a66 0x11c7ab8fc51ce1 0x9c473a89b520c2 0x1974330898d0cc6)) (q (w 0x776111800b034a 0x9ac68b82471fb1 0xbe60d2820d85ae 0x3aa417c833b02f9) (w 0x9c403f8ea885f3 0xbf415a83370e0a 0xbe60ee81a505f2 0x247c4688e3b11b1)))) (q (q (q (w 0xad4382807f139e 0x115435981dd0546 0x224417c8d311146 0x69432e88e10cc6) (w 0x110667f82fc87f3 0xbe617c81a507f2 0xad419e8d250e09 0x35a447243f983ba)) (q (w 0x195c3b288e30956 0xfe417e82ff05ea 0x3aa4331889105f2 0xbe60d2865d11c2) (w 0x1ebc43e90611d31 0x172c034807f07d6 0x234465b891f044a 0x6441c443f9931a))) (q (q (w 0x224415183f889fb 0x197433086570cc6 0x77415a8705034a 0xbf4106844083bb) (w 0x2e1a0d2c1a503ba 0x195c0d282251262 0x69632e82f90cc2 0x3d438285330b75)) (q (w 0x1c120eec1a501e2 0x6941388b9d008e 0xa7c7548c62841b 0xd2c4308be304e6) (w 0x79421c87890f5e 0x37740ee8349041a 0x6444ab41dd834a 0x1f43a0840d0f5e)))))))) (q (q (q (q (q (q (q (w 0x9ac100807504e6 0xd2c0ee82f704e2 0x8020eec1a510c2 0xd1417b8271008e) (w 0x69443081dd0682 0x19844988e7083bb 0x1a1443082232066 0x23640d2865d11c2)) (q (w 0x69632b81dd044a 0x21120eec1890f0d 0x6243c64201860e 0xa7e20385d8841b) (w 0xbe662982290f29 0x18c41a1856d09e5 0x16221fcc6510c66 0xa442c343c18782))) (q (q (w 0x11062558bfe8873 0x3362298c4a50a79 0x36c248431d863a 0x15ee4fb825c8adb) (w 0x224a2d0c3790181 0xbc08e460597aa 0x18c632b8810805f 0x239a319c3eb1cf1)) (q (w 0x1a1618888290cae 0x16c635380710b61 0x1afe48f85851319 0x89413681fb123d) (w 0x1b0679e882883f7 0x1b4e6e689af1db1 0x3e3236cc30505c9 0xc1455046ed8172)))) (q (q (q (w 0x46c1f28ae28ddf 0x4d40b34701822e 0x1d661148cee8e6b 0x3c523cace210305) (w 0x64465147bb89aa 0xa344a147cb8d9a 0xabc5ba826b0f9b 0x1d740c687a49033)) (q (w 0x422c45b4885a00a 0x22263d288b310e6 0x1232446c4a70e45 0x1d9a28ec53d0a3a) (w 0x220a447c76b0cfa 0x3c8a44ac747147e 0x11244dcc5d1672 0xd747a74045881e))) (q (q (w 0x103446b87850e7a 0x167c4e9848c881f 0x10341b6825c9207 0x23842a1880a921b) (w 0x249e13d88e48a87 0x1e921f9c3f30b8d 0x4e464549559af6 0x22aa4abc879126a)) (q (w 0x3824458437186e2 0x3aac48649619382 0x25ae11285c492cb 0x261641e868311ad) (w 0x40fa347c68f1131 0x212c1da499588aa 0x388a4cdc44510ee 0x9724e0c1fd1492))))) (q (q (q (q (w 0x26da4e1c1730b42 0xdb43fc49b785c6 0x26dc0cd80c08ff3 0x88c5e749b78ff2) (w 0x35a444149d38286 0x1d5c44089e98956 0x384c17f82f50cae 0x9c432e833d10fe)) (q (w 0x212c09f8c8303ca 0xda4418866310de 0x60c06087f9136e 0x63c4f54a118182) (w 0xda44188a1100fe 0x26d44db87f90182 0xda441887f90182 0xda44e98830831f))) (q (q (w 0x63c07a80f113d6 0x63e06087f9136e 0x63e0c781731d51 0x1e7a3fcc4a50a7d) (w 0xcec2db43cb8796 0x274e79086f2936f 0x2daa508c14b0dfd 0x5245084a2d9496)) (q (w 0x244e35389129423 0x60a273c4e70935 0x292e03f8a3181ea 0xc5c17e4a55828e) (w 0x23720f1c0eb03c6 0x1a9c6d54a618cae 0x76479e4a7d8d5e 0x9162b58244951f)))) (q (q (q (w 0x3d4a54bc4a50bb5 0x19447a94aa18cba 0x1b4c81b8a50956f 0x1ed43b58747028e) (w 0x136c0c48199033a 0x7c4de81c08da7 0x2b2e50f817d0092 0x22dc3b58ef90e8d)) (q (w 0x3fc40ca818d0322 0xd8c1a487ef1596 0x1b4c3c7813d06c2 0x3ae47f5886d119a) (w 0x3fc46de850e8da7 0xd8c1a48d731596 0x3ae47f5813d06c2 0x1b4c33f885f117a))) (q (q (w 0x373481b871a8a1f 0x3fc43b1873f19c2 0x1e1c0c48199033a 0x3ae4369867f0a1e) (w 0x1c6c33f89788a1f 0xe961d783a48da7 0x28da466c0eb1395 0x10fc4cd49cb8286)) (q (w 0x28de0078c749337 0x2d0a10dc21b1add 0x17b46f54acb8bf6 0x25262f5894895ab) (w 0x3342093c6c7024d 0x2b0c6de46c78d9a 0x15d600585748d9b 0x2b9a3ddcdf10f75)))))) (q (q (q (q (q (w 0x2dec0c74ae38da2 0x2bd6714818e95cf 0x97a12dc37b04b5 0x17e454a4b0f86f6) (w 0x2c7e1bc82e8952b 0x23da365c3a90d95 0x74c605437b86f6 0x1b9e0d786e683a7)) (q (w 0x150247bc36917e1 0x15840f84b4386de 0x244e0c8891283e3 0x3b725a7cb8d031d) (w 0xeac01a4b678d8a 0x9660608258806b 0x1aea59dc40d1675 0x50c6fe4b7b81d2))) (q (q (w 0x2e361b68f8496ff 0xbe2068c29101a1 0x10dc53e42f98016 0x1806367860094fb) (w 0x97220ec6a90839 0x10341c446a98d92 0x49a1b7c36f0d93 0x1b144a541278cce)) (q (w 0x2a561bb8a949297 0x4112365c3b10d95 0x111c01a4b9d8296 0x2dfe03e8b7e806b) (w 0x326a021c13b0085 0x143c1a14bbd844a 0x19fc0ee4bc79fd6 0x3fc45e3813d140e)))) (q (q (q (w 0x3fac2878eb91682 0xc1c32888dc83bb 0x1e1c412835d070e 0x3d4c35986a711be) (w 0x3fac09e81dd1542 0x196c013450f9d72 0x7c413d81da978f 0x331424884a90ae2)) (q (w 0x1b94156864b0152 0x1b6c36b86f10e2e 0x36c60087df03e6 0x8e41ab865b004e) (w 0x23ac183838b070e 0x20b43f688cb156e 0x1a9c287867f0f1e 0x3d4c30d8aa10d66))) (q (q (w 0x5c09e832703ba 0x3fac0a581490da6 0x3e5433a40179d72 0x2092054c6a7091a) (w 0xc1c54541db9eca 0x77447586b30d4e 0x2a840ed80171fd6 0x8e6139836e83bb)) (q (w 0x7767a9865103b9 0x21ea156c3f90c79 0xeec2b64357986e 0xab422783568a1f) (w 0x3ae47a9871f119e 0x5c0ee867f01b6 0x19647f58aa103b6 0x2a847a98bc71ea6))))) (q (q (q (q (w 0x7760728d24802f 0x1b4a1abcf63116d 0x5fc0be801f137a 0x3fc47f58eb9028e) (w 0x51c1a48a21002e 0x3fac75c80171fe2 0x237433f88ea802f 0x26bc345871a8ae3)) (q (w 0x1a2c467464b827e 0x214c345885e8d4f 0x1b9628788808db7 0x38522ddc14b0b75) (w 0x2a5c3d246f19a52 0x288618387968e2f 0x1e8a545c27503e1 0x1862345c7ad0d16))) (q (q (w 0x115424a45a38b46 0x1eac2e98948978f 0x2f563d087b30f5e 0x1d025fac60f1865) (w 0x1bc82c4bfd80de 0x14fc392901c97ff 0x22dc34188369813 0xfde20483f69817)) (q (w 0x102629f8de90a79 0x7ea49dc93b106d 0x171a61bcd591472 0x253c14686151bde) (w 0x20b24a7c5df043a 0x318e40d8c518d02 0x2112634cfdf02d5 0x20c263ac7530622)))) (q (q (q (w 0x32263cf88710256 0xff2645c21d0d85 0x35458f43fd8096 0x1400580809923) (w 0x326e6ca88a89927 0x9863d1895504c1 0x24f20bac1750849 0x23f461e493d850e)) (q (w 0x25564e388b1116a 0x20424e3ca210f65 0xc1c47142018402 0x38c5984c3d904e) (w 0x328e48388ba993b 0x21f265bcea10f49 0x2fa668c7af00e2 0xd7442340bf81c6))) (q (q (w 0x28a24ebc9d70eee 0x339672c81d918a2 0x339e3d186810f69 0x23523e6c2910f99) (w 0x1702677c8810bee 0x3cda2e0c1490576 0x1a9c5144cf18cb6 0x5c15b8b3503b2)) (q (w 0x13da15bc92d1e6e 0x172a353c4f5194e 0x1512122c5c3048a 0x396a496cae3097a) (w 0x196c2354a298c36 0x329e71f88e888d7 0x1eaa67fd00b10f9 0x20a2682c82301b6))))))) (q (q (q (q (q (q (w 0x2192685c8110d12 0x20b268cc82f0d12 0x67439c4c5598aa 0x1d4a694cfbb0f02) (w 0x20c2699c76b0d06 0x1a0c41741ab8356 0x10cc4204d4390da 0x1cbc34187469a93)) (q (w 0x1ddc341878e9ad3 0x35d63288ff89adf 0x122c6628d4d1a09 0x122e24585d3091a) (w 0x14f429f842f1d89 0xf411a86e69a0b 0x1eca11ace95042a 0x5526a6c74b0622))) (q (q (w 0xa3c67d4155879e 0x16dc38c43cf8516 0x19f449487b11a46 0x94c3da8ce71fe2) (w 0x35ee19383cf0f3a 0x4f46de4d819afe 0xcdc68b81169b2b 0x19da68bc0b5015e)) (q (w 0x141429b8c271d96 0x191c3228a7b070a 0x1e6c06087ad040e 0x1ebc20687a70f22) (w 0x81c494826a840f 0x7f410587b31406 0x71c12982ff063e 0x313229bc7b5064e)))) (q (q (q (w 0x1e469184011a2e 0x19161e78031130e 0xd7c3d989c7040d 0x2e5c2cf87ab0ca6) (w 0x14dc5988121119a 0x1ed43ce87a90182 0x2c3d2840d0062 0x1e7c43c80c3026a)) (q (w 0x1ecc4e3894a840f 0x1ac26687ab0f5e 0x369c24e841503c2 0x3ddc04e809504de) (w 0x348c06182070242 0x21e4018879d0f52 0x1e941a585370c8a 0x2b6a035c3cf1b02))) (q (q (w 0xe0430a87af12a2 0x1eb43d287b5040e 0x22403c80750dee 0x30c0b581670bca) (w 0x1e403a84010dee 0x392443c87a5038e 0x34ac0b540898f3a 0x9bc09a80c303fa)) (q (w 0x2743ce87a91a46 0x1ac04483cf0062 0x1ae1e78d8110f2 0x351c044c4830241) (w 0x30943d984d3063e 0x3af420584f915f2 0x1ed43ce87a90f62 0x134c4a241fd8062))))) (q (q (q (q (w 0x2b408c81170996 0x7f429d85571c42 0x1ea477c876d06ba 0x348c01887b50f3a) (w 0x3be41b341fd879e 0x71c3ce87a903fa 0x275412e406b80d6 0x81e20681fd8182)) (q (w 0x7541828abd1899 0x1e4135879714f2 0x94c4c3892920ba 0xe06193879d0182) (w 0x7f229bc0c104b9 0x3f2c1e78d7b0702 0x1d2c20685b906c2 0xdcc222889a83fb))) (q (q (w 0x14ee7f882068703 0x1b622abcf5304b9 0xabc72a879703aa 0x4d41a086f70546) (w 0x39242de8ba9079e 0x304129853b1252 0x7f43a583270f3a 0x13e42d241fd8b72)) (q (w 0x26ec30f453b8f62 0x359c35185cd1dd2 0x102c27c8af90b36 0x27c43ce87a91d7a) (w 0x21e420687b50696 0x15c1fd459b83fa 0x1bda022c04500c2 0x1d41fe8af91c8e)))) (q (q (q (w 0x3bac04f809b0066 0x15e3ce8e490f52 0xfdc57c84cb0a8d 0x11402b84451a8a) (w 0x1163ce8e490f52 0x1e743d484451431 0x15c70187a280af 0x132c3d787b506ba)) (q (w 0x1eb43d48d450892 0x3ba2030c79d1c92 0x13fc53d87af1532 0x1a2c3d187ad06ba) (w 0x10343da879d1c92 0x34344f886f687ef 0x1140308eeb07ee 0x7f443c876d0b36))) (q (q (w 0x7f40e4806a808b 0x1ae2058a7480c3 0x15a1fbc79d0f52 0x1e8c1fb8d450996) (w 0x1e743d487ad1c06 0x15e3da835d0f5e 0x19f431486531499 0xa8c15987b1131a)) (q (w 0x24a470683410a9e 0xc9c12987b500ae 0x15e1e7828b0526 0x9c21fbc9c70709) (w 0x13e475e43fb83d2 0x29ec1fec79d0f52 0x1ed43d6834b0f5e 0x1ca41fb459b8526)))))) (q (q (q (q (q (w 0x3834390840d0182 0x15c1a5859b1252 0x11413982930516 0xc9c129876d10f2) (w 0x392c6ab404583fa 0xa4c1e783410dee 0x24a47248ba9123a 0x15e193879d04a6)) (q (w 0x27347f8840d0a6d 0x1140308fcb00ae 0x3bac224826087ef 0x1e74091813d14f2) (w 0x27b438042618526 0x29240b5805f0562 0xa4c13081670686 0x1e743d480c907ee))) (q (q (w 0x3f2c5c4805703fa 0x93a0fec061008a 0x9446fb8c571cba 0xf3c67d821900ba) (w 0x15c3ce8b8903fa 0x11602280611f96 0x167a02bc0c30e69 0x2ba477a40618182)) (q (w 0x21a0fecb3915de 0x194c29d40879836 0x1ed41ae87b50cb2 0x1ea43ce8c5d0eda) (w 0x13e46ef876c849f 0x29343da8d6718ba 0x9463d887a90f3a 0x9643518bef09bd)))) (q (q (q (w 0x13e432a87a108aa 0x1ec457c87a31ace 0x1034128824f131a 0x1ed462e876d06ba) (w 0x972128c7a90f3a 0x21c6b380c113a2 0x21e12782510c36 0x2d82060c2110b95)) (q (w 0x108c2b983eb0a9e 0x9662fb8756849f 0x98639e8eb50e65 0x20fa1e7c58d1931) (w 0x1f021fbc8410bd2 0xb6408c44df8776 0x1bb41a042d9823e 0xa8c00b4537868a))) (q (q (w 0x166e0c487788a77 0x108627284210921 0x35ca272c1910e59 0x174c4c445a58be6) (w 0x1e222f2c7af0f66 0x36aa30fc7af0312 0x3f4461f4645886e 0x1a2e5d787fc8c8f)) (q (w 0x24421d2c3a515d1 0x1d1236cc48f083e 0x172a376c8b50352 0x1cd6112839f0736) (w 0xacc00b47a39cbe 0x6843ae47ad9ea6 0x6643c047c18e92 0x233621a8c709137))))) (q (q (q (q (w 0x1522488c5590b95 0x37c627492998ba 0x381476c8eb319be 0x25462fd89d8928b) (w 0x262649f8b470559 0x2be24e6c93f1899 0x1fc37e49ed8816 0x5f40c0813f14eb)) (q (w 0x20f41b68805136a 0x1eba53ccea906d2 0x1e5a53dc7410322 0x1cec77e44e589ca) (w 0x6340c887230e62 0x2a6606181188e77 0x1eb471b8d11127d 0x3da413780171ea6))) (q (q (w 0x5b24f8c9f1130e 0x2c02a80cf05ba 0x4cc74f8a1e819f 0x2cc62528b7c957b) (w 0x32ba59cc4750231 0x18b6316862908aa 0x2432487c90f1165 0x37fc47e4b4791ea)) (q (w 0x103413d8d6516ce 0x6544584b899656 0xbf25c4cb890f5e 0x92c1b24bef8626) (w 0x306e06b8fb48497 0x2ce2160c65d0581 0xb0417e4b3988f2 0x1a3e34788368583)))) (q (q (q (w 0x309e3ad86810ed5 0x79410c828d04d5 0x1ea40c48782987f 0x315e0c48706989f) (w 0x2d2a638cf811219 0x10662a58ebd0832 0x1dec657c5fb1219 0xeec4a44d0d8d02)) (q (w 0x28662058a189a2f 0x93a0bac17509c5 0x19643c2858d0776 0x8340ba83ed0f0e) (w 0x13e43b68a070d02 0x10ac32887890bda 0x1de475e854b0ef6 0x16d422885b9189e))) (q (q (w 0xa820bac879164a 0x30943c7424f8392 0x7fc09381ee8543 0x16347e141ef803a) (w 0x34ae252894a9a47 0xc34187866f0591 0x3c407a87068593 0x9742f6877a9acb)) (q (w 0x1b163c6867d0d8a 0x1e125abcb570b89 0x1b143c585eb0cb2 0x4bc09687149acf) (w 0x2dfc1118c649af7 0xedc2144c659b6a 0x3606143873e8853 0x22b26d3c4bf0a95))))))))) (q (q (q (q (q (q (q (q (w 0xdb466b4daba03e 0x36d60cd890a99af 0x36de330836b058d 0x2a6c48f807f0371) (w 0x24e254dcc4d183a 0x1fc3df4dc79992 0x300a6eec17f134a 0x4bc3df8c0380fe)) (q (w 0x377e754812d06d2 0x3aa470b8a310f7d 0x1efa6f3cddf06d2 0x3aa46f3807f1bf2) (w 0x377c4d2892f06d2 0x112a6efcea9125e 0x31bc37f4de780fa 0x3aa46648dde98df))) (q (q (w 0x328432e8c6e9bd3 0x37a406980f101ea 0x3aa46ef8de7031e 0x37a60278dde98df) (w 0x31bc2258df914e9 0x3aa46ef8de91bce 0x36ec0c14a759b6e 0xeec6f04c6f8d6e)) (q (w 0x29be537818e9bbf 0x63c1f683bb18dd 0x11545374c6f9d52 0x356432e871b0dfe) (w 0x3c426d8bc11942 0x9a2537cea901ea 0x50c624834905ee 0x3d4007807d0446)))) (q (q (q (w 0x29bc6b242699d52 0x9a653a8ea904d2 0x258c37f89950e35 0xbde15182b50dfa) (w 0x292417e82670305 0x356417b83491e92 0x198c26d865d131a 0x195c38a42f79d52)) (q (w 0x4fc32e86ff1bc6 0x3aa453a8db705ee 0x3aa217bc35d04d2 0xbde13482f719ba) (w 0x26346ac8c6f0f0d 0x1df44da84db0cba 0x1df63c28ea90cc6 0xbdc3be8cdd1395))) (q (q (w 0x36dc7548269136a 0xdac754819b14ea 0x210c3208cd484d3 0xda4134892f0cba) (w 0x414435686810d42 0x9a44eb84db06d2 0x29646ee426994ea 0x1dcc6f18e2c85ef)) (q (w 0x307c32e880b13b6 0x307a356c26906da 0x307a3b9c36d19ae 0x20123bec36d1c4a) (w 0x11540c7836d1bbe 0x36dc13487730efa 0x3aa413486ad1b8e 0x17f4192825c84d3))))) (q (q (q (q (w 0x23742f48fe706d2 0xc246484325908a 0xcac0cf8aee8d5b 0x3b7c65f86fe8ee7) (w 0x37547b8477d8d32 0x16dc4d88f59189a 0x24be79b8ff9044a 0x8945ab8d5720cd)) (q (w 0x26c67a98bf0932b 0x181246dc8db0bd2 0xdac41486610cc6 0x1ec43f8e3911b6) (w 0x2194624460580d2 0x236e1b588291462 0x20a481986050305 0x150c1b58c4d0b76))) (q (q (w 0x17f435b86b310ca 0x22941b488430692 0x150e75488e904d2 0x181603f807d0dfd) (w 0x39c4738af50ecd 0x18140c1865701a6 0xad4449866111a6 0xdac40588290cc6)) (q (w 0x150c1b4884306da 0x9a447445439d52 0x3aa44edc147114a 0x150c518c3691086) (w 0x98c50b8cd88a87 0x2bec64f82431492 0x16ec68e87f70692 0x23a413488a51682)))) (q (q (q (w 0x3aa41b588290cc6 0x202c626854311c2 0x276c1b4884306da 0x16ee75483691086) (w 0x1f3446d833704d9 0x231415a82af0c0a 0x16ec75483691086 0x343c2a188e11462)) (q (w 0x150c1b6880a8a87 0x2d2a2ddc25d0a87 0x16ea46dc4c11716 0x2f6c2dd49db9e6e) (w 0x28c679b8d40942f 0x1bfa537c2c319b1 0x150c69e4a7599c2 0x150c5dd8d3c95eb))) (q (q (w 0x23cc57c8c129783 0x307e5dd85ba9827 0x2eac637c69511d1 0x21fc2fd8a170bb6) (w 0x202c2a18311096a 0x2a144694c918ece 0x195c3298a6d1052 0x3244473880b0a86)) (q (w 0xc143424a858ece 0x202c20688f90d0b 0x23e63b387430346 0xd1c20685430715) (w 0x333666685489923 0x9cc54288b310ca 0x2a1445984491922 0x36a447048f991f2)))))) (q (q (q (q (q (w 0x1a141a3880b11f2 0x33ac40546858ece 0x23144328c1291f3 0x23e450b8f370d0a) (w 0x1444363878a950b 0x2a144708f37068e 0x23e450b88e91016 0x23e450b88db0a8e)) (q (w 0x1b1e46288650d0a 0x1b1c45984330b61 0x97443f880b04f6 0x103440585430bde) (w 0x17401a8cd88b63 0x27404f83b50046 0x2194462802d0806 0x20a40ec8b0e8047))) (q (q (w 0x22cc4058005024e 0x172c10888d30d8e 0x23e450b8f53131a 0xb64120802291b7) (w 0x1a9c23b8907023e 0x231427b8a8709ea 0x1a1401686c710ca 0xe1c336853c8047)) (q (w 0x1e2c284835d0d4a 0x236c37f8023027a 0x40842e585c30b9a 0xd1c459840d0a86) (w 0x202c43f80710d8e 0x3cdc7a9898d181a 0x3fe447485b111c2 0x224a011c8f9142e)))) (q (q (q (w 0x3a3c1db83bb1456 0x1a1443288c509da 0x3034469880b00e2 0x285c79b8f53131a) (w 0xfac2d888e111f2 0x198c0ec8a2c8483 0x121c405854314e2 0x126a23bc46311a6)) (q (w 0x224c48384770852 0x8c1f582411d22 0x1a1443288c51ff2 0x234c405887f00e2) (w 0x3cdc7a9898d181a 0x16c447088f9142e 0x1bfc1fa90208047 0x2c1c44980ed01c6))) (q (q (w 0x263401180d31ff2 0x1b1c459868511a6 0x23e450b8f531e6e 0x7c4339402390fe) (w 0xe2c63782c504ea 0x1f941838b01070e 0x285c2d8840d0a86 0x1494011856f11f2)) (q (w 0xd1c43f88b31016 0x9060118cc10d8e 0x198441480db1489 0x8e011856f0482) (w 0x103422c87f91125 0x3cdc36383471166 0x35dc21588f9142e 0x23840118865118a))))) (q (q (q (q (w 0x310c27b42418b62 0xb1409e8c7a858b 0x1c44748ff90482 0x202c011842b10fe) (w 0x1b1c1a388b3081a 0x8e47c8a171e6e 0x10941f58c8109dd 0x142428186908483)) (q (w 0x3d4c2d488c310c6 0xe22214cf3709b6 0x14f41ae8a0b02aa 0x48c09e878b0852) (w 0x150c46188630fca 0x1b1c1a388b3081a 0x35d447483271e6e 0x23e450b802311ce))) (q (q (w 0x3c1c5378c5e82ab 0x11b42408fd70df6 0x1f943c5851f06ba 0x103440588c310c6) (w 0x133447486c7068e 0x11b643288c50d0a 0x2d245f580330639 0x194c4c68f7108da)) (q (w 0x5542798af3099a 0x1c4120842d085e 0x10344058865118a 0x3cdc0b983471166) (w 0x23e450b8f531aea 0x8c47386850d8e 0x55643f85b111c2 0x20a45368bd30ad9)))) (q (q (q (w 0x113c01188e70cae 0x3f5a011c87f02aa 0x23a413c852f0d2e 0x8c3a1854304ba) (w 0x103436388b3068e 0x1b1c4598f671016 0x8e4058ceb0046 0x29d20aacd1b1791)) (q (w 0x1ec43428dcd206e 0x3b043c5431d8046 0xd2c1a9835d1086 0x8e01187b110ca) (w 0x150c18e8cad0e85 0x8c1a3840d1016 0x103440585431462 0xf4c33785988047))) (q (q (w 0x8c47441f983f2 0x2eec34d86068047 0x337c7008154863b 0x8e482e41558046) (w 0x31345b5834b1bea 0x88c00588c50b7a 0xa4c47042398046 0x9400f891e88db)) (q (w 0x31f40598c4c804b 0x8c01288650dfe 0x319411c87b088ef 0x8c0128865118a) (w 0x1afc48c423988ee 0x8c23b8239008e 0x285c4fb8239868e 0x16ea11cc2391ea6))))))) (q (q (q (q (q (q (w 0xc4477244779ea6 0x140e11c8af48903 0x358228fc22513ed 0x129420245258b0a) (w 0x1c440de85648b33 0x10bc2168471096a 0x14bc25686a10d46 0x18140c041bd8a12)) (q (w 0x23a4341833288e3 0x128e2518f528667 0x150c1c4831d0a5d 0xa3c66c431d9776) (w 0x224a256c0230516 0x14260aa8d9d0efa 0x219472f8ee51085 0xc1c1a380230a86))) (q (q (w 0x7940f381268acb 0x9ac62681d50d82 0x3cdc43282250b6e 0x239c7fc80231ea6) (w 0x16c660f848714d2 0x1ec3d880db0945 0x2f416288291ece 0x8437f887f183a)) (q (w 0x16dc034826b0692 0x2f044c38225173a 0x150c43285b11126 0x8c60f8f531e6e) (w 0x3d9c219846c8947 0x150c1c4446d8046 0x128c1398bbb068e 0x10ec18e45b18696)))) (q (q (q (w 0x12b43e6874311c2 0x128c1398347118a 0x3d4c11285b10682 0x10a218ecc1f0046) (w 0x10940c983b907fe 0x1a43a1887f1ece 0xbac0ea891f1caa 0xc74157882901b6)) (q (w 0x28441938bbb0a86 0x34c43d883410546 0x16f409e878b044a 0x3cdc0118f530b62) (w 0xf34214431d983e 0x64c5cf87930a0e 0x34c43d883271776 0x16f409e878b044a))) (q (q (w 0x3cdc0118f530b62 0x64e251846d183e 0x1d9c47384c70239 0x75400e8e11122a) (w 0x3d4c01187431caa 0xb4c414823904e6 0x1d0c25682af1a2a 0xc74449887f0326)) (q (w 0x34c450882a30f62 0x8942d885bd0682 0x3cdc7a98bbb0046 0x307c7fc84a3183e) (w 0x9cc1a38cb08327 0xd8409885bc855f 0x3d6409f8470863b 0xa441468cd9063a))))) (q (q (q (q (w 0x238218ec2390046 0x27dc0c9831d1a7e 0xabc421431d8326 0x14247b342af863a) (w 0x14d41a3853d0a5e 0x2e84449431d9776 0x13cc37f844f08c6 0x13e427d88a51ac6)) (q (w 0x64c4fb8767063a 0x17dc2e8431d91d2 0x24da1e6c19310fe 0x1d9c5dd8347060a) (w 0xf34414831d0f16 0xc746a88d24863b 0x6f218ec2af0046 0x4b4474878b06aa))) (q (q (w 0x48c199821117c6 0x8c4328863063a 0xabc3578bbb068e 0x21fc2f685f30ece) (w 0x8ec0be41bd8326 0x261c112807b00fe 0x27dc0de88430472 0xabc0c9802310ca)) (q (w 0xc76292826a837b 0x2f8a11cc23902f9 0x219411c813f0a3e 0x8e615781930046) (w 0x2f8c0a08ca70a5d 0x38147b383330422 0x21940918a371a36 0xabc5dd83470046)))) (q (q (q (w 0x8e442181bd02aa 0x9b44d3860482ab 0x346c0be42398046 0xabc0118239044e) (w 0x64c4fb8155037a 0x6f62fb887e82ab 0xabe0c9823991a6 0x20a4487841f0f85)) (q (w 0xd1c3308d4f148a 0x15bc0aa87b10a6a 0x5560c9887f055e 0x239a0c9c1e91ca9) (w 0x2f6c47486530aca 0xc72157c6611052 0x171210ec21d051a 0x1a1a18ec6130afa))) (q (q (w 0x2f6c2bd43338f76 0xabe1578f530a86 0x1d9a1aacbdb08ed 0x1f2418288e709a6) (w 0x22cc1a385430716 0x41621a3c40d02aa 0x2d8453484eb1706 0x263446988e713b6)) (q (w 0x21fc22188e1055e 0x2c8c5ed84450e86 0x5f21e6c1551166 0x26345b0850309d6) (w 0x17346ec43ff855e 0xf342c683ff0c06 0xea4157898d11a6 0x2f6c22188e10856)))))) (q (q (q (q (q (w 0xf360aa88b31646 0x19921ffcbdb13b5 0xffc5b0850309ce 0xf74157898d0cce) (w 0x554459844307aa 0x416453443dd97b6 0x239c47082af11a6 0xf343d8806d07ba)) (q (w 0x1d0c43f84431646 0xb8c0aa88b3088a 0x9cc1a343cd86aa 0x554459896f13f6) (w 0xf764ca8ff8868f 0x1d9c24e83091295 0xcbc4738ee70a96 0xea41e6834711c2))) (q (q (w 0x5544598865118a 0x8a197c2af11a6 0xd1e157898d07ba 0x2be41a3832b0cc9) (w 0x23143338a171e6e 0xabc0aa88b310ca 0xd1e197835505c6 0x21fc2a283bb1b7d)) (q (w 0x29b465c83eb15d6 0x35d457c82251832 0x234c43288c51e6e 0x8c1aa82af131a) (w 0x22cc1a388e7065e 0x234c0de8a1702aa 0x18341f341bd855e 0x13ac3078548865f)))) (q (q (q (w 0x333c626892f068f 0x26542ef8b751c6a 0x3fe44b58c19044a 0x21944628f531e6e) (w 0x26340aa88b30046 0x8e0de8829055e 0x150c12e82af0471 0x151a011c023081a)) (q (w 0x17b43b241558a22 0x196c01141bd8eae 0x196c14e87688473 0xa7625f8761093a) (w 0x2c3436585dd1259 0x2ba425f829d0eca 0x197c25b875f0eaa 0xabe6798750853b))) (q (q (w 0x1d8c33f85f30cc6 0x1d5c3b4876b0d7a 0x97214ec4bf053a 0x1dac35e865b111e) (w 0x198c3a8836b0ed2 0x197c32a876104b2 0xf3632d8b6a86ab 0x309450784dd0c55)) (q (w 0xf7634186410552 0xf9e3a785fb0ead 0x1d346a882930379 0x3b6403d81810166) (w 0x8a1f3c3e71c02 0x4b40db43ff8cb2 0x4b43a6441f825e 0x1a6465f874c8853))))) (q (q (q (q (w 0x33c428443b9dbe 0x11b66528b62819f 0x11c62f08df91605 0xf9c80286cf055e) (w 0x40143e084db184e 0x8a157c1ed0eba 0x37943a644778ca2 0x1d84447859e8947)) (q (w 0x1d5c6a986530ca2 0x1d84699859e895b 0x128c01186591312 0x1d54256876913b2) (w 0x1d5c6a983e70d9e 0x2af43a680b70ed6 0x5f40f6847108da 0x1f043ae90050266))) (q (q (w 0x1f0421d82af0eb6 0xf9e3ae81ed200a 0x205a12cc2590ec1 0x209a036c72d00da) (w 0x229a21dc76501b2 0x3541aa446d9b96 0x11c632d860a81ab 0x9a251ca8311c9)) (q (w 0x186c33244ad9d6a 0x139e312847689bb 0x3a3a281c4f90929 0x35473943b7876e) (w 0x141e0a289a481ab 0x3cda284c40d1cd1 0x1a04475451f8ca2 0x3cec45a4525914e)))) (q (q (q (w 0x1d143e588e28a5f 0x9c413580750f9a 0x1ecc1a2834b0692 0x1d64648c6716fe) (w 0xa8c17580db14d5 0x2dfc2d087b30692 0x75441588c918ce 0x15c203ac0751642)) (q (w 0xdba29ec021130e 0xd141a5853d1cee 0x1ecc1a58bf11512 0x2c841a2882b0b42) (w 0x1bc43a2436f881a 0xdbc106819106c6 0xdbe3d9834518ce 0x1fc6818aaf1c29))) (q (q (w 0xd1403a893f06de 0x33bc434834918ce 0x79448f855680eb 0x1d121b7c40d1d52) (w 0x3aa41b7807909fa 0x79473b8a4b0f66 0x1d4677834b0c5e 0xdbe1a2840d000a)) (q (w 0x42242068cef04b9 0x1c5415a804f00ea 0x2dfc754404f86de 0xdbe464804f18ce) (w 0x33bc1b78f3717e1 0x3d4c4fe453d80ea 0xdbc29e8bf911ba 0x1d44c68881009e)))))))) (q (q (q (q (q (q (q (w 0x972027c349081a 0x3aa420685a90ae2 0x23aa03ac8810bda 0x385415980231686) (w 0x39241a0828b051e 0x1ecc434807511ba 0x16da03ac8810bda 0x23ac34088a71512)) (q (w 0x974206822510d2 0x22042f680750696 0x1ecc1068ea9044a 0x8f43754075881a) (w 0x1a0427f82c30d46 0xe240fa88eb06ce 0x229c4a7834b162a 0x238c14985b71c92))) (q (q (w 0x231c754820d00ea 0x21412988690fd2 0x10343d9878d044a 0x10e46cd88e280eb) (w 0x1034112804f1102 0x38541238426841b 0x8946338349068a 0xdac330882a86df)) (q (w 0x1554844836f041a 0x3852106c225009e 0x89463381fb155a 0x38541068bbc86df) (w 0x18ba106c22518ce 0x3cda1c4cc930cc2 0xf141b5825d058a 0x21a41c48a9b1056)))) (q (q (q (w 0x1a41a28c670692 0x17b40f0865906de 0x1d1421c88e3086e 0x8340278587051e) (w 0x83620682251102 0xb16206908904b9 0xb4c37781170ed1 0x19844158bdd0c16)) (q (w 0x9415182250cb2 0xacc162436f8f66 0xce472488c90f9a 0x29f2162c869041a) (w 0x238c5f38a3f0c66 0x22044158379058a 0x103467787450f66 0x238c7fb8c18858b))) (q (q (w 0xb144908819131a 0x6c3d9874506de 0x1c54132807f00f2 0x232419c80b91c92) (w 0x2204106804710d2 0x9cc27e40b9844a 0x21a43d98c9317c6 0x2e41a0834b041a)) (q (w 0x2e62068745044a 0x1d2162c07f1e39 0x2e403c8715026a 0x3aa410682c5008e) (w 0x20aa03ac20d058a 0xb1438a836b14b2 0x2e6754807f00fa 0x1400b893f1ea5))))) (q (q (q (q (w 0x15c44fe420d8016 0x220405c840d11ba 0x10344fe42c580ea 0xde638c802286df) (w 0xa1c6c08ce90e8d 0x28640c481748713 0x21e432d84890b36 0x5d662784510b72)) (q (w 0x164c2548431185d 0x339c1fe835d0e56 0x1e7c3d98a190f6a 0x1e6c3c889a10f5e) (w 0x5d43b6879d0f4e 0x313c754865b0912 0x194443c85b908a2 0x21c75e4175881a))) (q (q (w 0x1144627879d07fb 0x16e443c817509a2 0x187c6b3825c884f 0x16d420686810312) (w 0x166c6a28a0700d6 0x3aa40ba84cb084e 0x21e42dc8451189e 0x23cc1fe406b8ca2)) (q (w 0x114462781758f3a 0x21e403585b904bb 0xa4c686823e87fb 0x2c945a584170c2a) (w 0x304c3c785b51d7a 0x3aa41fe859b0312 0x1ac22485b9189e 0x2e12035c45110f2)))) (q (q (q (w 0x313411f43fd881a 0x1d8c33f876a882f 0x220c33f887a884f 0x13f633f88ce8863) (w 0x14f621883bb1be6 0x3a5a2a1c1910e79 0x1f8c4514555881a 0x155e2068ea911b2)) (q (w 0x159620685ed0c11 0x18e031805d0899 0x1136393818d0e45 0x11340d181910e95) (w 0x15ee1a98a0e889b 0x15f60d881ad1f79 0x2fb22c9c40d1385 0x4d403181c307c2))) (q (q (w 0x18e1b1816b02e2 0x423a2d0c40d16b1 0xc0411a45b186a6 0x1b6211ac1f50552) (w 0x3872253c0d7094e 0x2ff443e45bb851a 0x1e74038884a8ba3 0x180e2068b1a8bbb)) (q (w 0x8a302ca650bb5 0x1974011446188c2 0xace15980228c13 0x8a309c63d0045) (w 0x186c2ad4615927e 0x189631d80228ab7 0x8a315c6350045 0x10341c5462f8c6e)))))) (q (q (q (q (q (w 0xe36206838c8717 0xafa1c2c40d0709 0x103429f42bf8c36 0x18ce20686748a7f) (w 0x19ca31ac40d0ced 0x11740114637881a 0x11a630d846888bb 0x8a232c4650045)) (q (w 0x103430346398c72 0x18ee206869c8c0f 0x193231ec40d0d3d 0x186c15e464d8c36) (w 0xaee15d8022857b 0x25b21c3c40d070d 0x10344b84651881a 0x196e206899c8cb3))) (q (q (w 0x263232ec40d13c5 0x103460246658c36 0x19be20687e28cdb 0x26e2339c40d16dd) (w 0x10345bb4675881a 0x1a1637180228cef 0x2eca348c61b1005 0x186c610469b8c36)) (q (w 0x1a7e5db80228d3b 0x8a350c40d1211 0x186c63f45838b06 0x1a962068b328d47) (w 0x2eb235ec61b19f1 0x186c69c46bf881a 0x1b1e206902a8d83 0x38c2365c61b1c79)))) (q (q (q (w 0x103450646cf8c36 0x1bc620689808dc7 0x3d3a37dc61b1f11 0x103429146ff881a) (w 0x1c462068fd68a47 0x2b8238cc61b17b9 0x186c5c3472b881a 0x1d3e30d8ff88e87)) (q (w 0x368a1d3c40d074d 0x186c7a147678c36 0x16be20685ae8efb 0x3f23c5c61b1739) (w 0x186c7fa40fd881a 0x2c620680b08f23 0x8a198c40d0661 0x25fc011479394a6))) (q (q (w 0x1ec653f80228f4f 0x8a3e0c61b1715 0x186c3fb47cb9642 0x182e30d860a8fc7) (w 0x24da16ac61b05a9 0x10345c647e5881a 0xfe61fc80228fd3 0x167a2bac5750045)) (q (w 0x1034786459f881a 0xbe630d82f88fef 0x1472298c40d0a61 0x186c481451d881a) (w 0x186c44447f9881a 0x10346044803881a 0x20a630d8b6a9017 0x3d4a421c61b1e6d))))) (q (q (q (q (w 0x186c44748518c36 0x1026206840890c7 0x1a9a156c2ad0045 0x10343d146a78c36) (w 0x219630d8d0a8f47 0x18243dc40d1279 0x10343224061881a 0x21fe2068d048c8b)) (q (w 0x2226206861b1ab9 0x8a128c61b04a1 0x186c68c45c18b82 0xf4620683d0911f) (w 0xf12449c9cd0045 0x103412043c58c36 0x95620682548483 0x410a206c61b1361))) (q (q (w 0x1ac01148a58c36 0x1ae30d86048047 0x31aa302c9ed1d79 0x9a46aa461b91fa) (w 0xdac5f848b39a5e 0x23168308bf09187 0x233e40d82691059 0x2fc2469c7c517e1)) (q (w 0x2b1246dc5f304d2 0x27ac2f9864b1186 0x6ec0a38d590e36 0x198c0a1829b027e) (w 0x27ac1b5836e8c97 0x118468e48c38536 0x1cd4414889291c3 0x230c38d88e7844a)))) (q (q (q (w 0x289c171864b0536 0xf1c1ec898e9187 0x198c4c943d98936 0x230c331819a91d3) (w 0x83460e819a9187 0x192c14d88e90026 0x2144470420d9186 0xb8c51388e719e2)) (q (w 0x192c14d88c3041a 0x26d403e8538841b 0x836325820d1282 0xa6e147828b0019) (w 0xc03e8227188d 0x14e609789b2844f 0x192e41885f3107d 0x20fe44c84a5114d))) (q (q (w 0x8fa066c0cd02dd 0x1ff22fac6b70bea 0x1ade407823f04d2 0x4122157c1a7055d) (w 0x303c41848c38d32 0x2fc2470c841106e 0x23e616388e783d6 0x1af624d86bd0471)) (q (w 0x18f2481cbaf1045 0x219447b49098b9a 0x167c411490f9022 0x24b675a88229243) (w 0x24be27784750d35 0x150616385411059 0xb1c5f8493783d6 0xed420a8bc2927b))))))) (w 0x32945cb8bd0927f 0x24fc1d784b708fe 0x2c8c2a4817f02fa 0x23fc1330a22))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14942159955973048975366),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,15704932475),(12,10847144907794660253719),(17,86871888511009),(18,1058448728514551943),(19,14362787926),(20,109413622153383),(23,65289410679054060817121415),(26,596752388456989396940082192529),(33,596756015787733446905841197195),(34,6899870500373311791134),(39,74961887160650264221007992),(41,995394484165582994),(43,6936818031167041331340),(48,711635818246692894),(49,2676388908199960593009285006975809549772161162),(53,74957865446140135911047224),(54,819734300642762767),(58,9150643509288452087928),(67,1013431425616298014),(68,8154433775209471484040),(69,114910240563337),(72,66498631664601462463430801),(80,131953543487662),(82,68915745429563624255717533),(83,102158438020457321854566470),(84,20439334824658866588895419905951989782),(88,74961887300266249642098785),(92,9150427329907120865343),(95,64987511238522682488291475),(96,129207784521771),(99,64383048328715367900954771),(102,66498779238556251163148428),(103,544757696220778661555605741707),(104,8892371099301103132841),(106,83566574952471),(126,9150666050926625734753),(130,4612231017210057261081),(136,53332488683552),(147,1035928528602734689),(148,981871590654828571),(166,878304192523108507),(167,981871590655615111),(170,123709756735645),(171,6715331001493094449206),(175,8154303151577884762267),(177,1035930177131700295),(178,66800826230520022209536136),(186,72846193360475807177383966),(187,85222285762590),(188,716157013214765191),(194,8855148809893817745441),(199,639039),(201,8671010148973494280327),(205,100067303481398),(207,72846193360510446223368386),(210,1080966727188471920),(213,12483256398),(218,873790146729820294),(219,873792345753075846),(220,873796743799586950),(221,124804368777350),(222,131951596789784),(223,14905419600110310195234),(224,873791246241448070),(225,873793445264703622),(226,873797843311214726),(233,8412526041763293757582),(237,128655075270710),(238,788217356300263559),(241,824256599686324359),(245,119309226336310),(246,123155504037921),(247,1035919732711039073),(248,277330306866150144393750085666),(252,277330306792439746886575341625),(253,1058448728514699406),(254,8412728725738234290321),(256,1116994974383554617),(259,128653464649758),(262,118210050777247),(263,55011954359957520329916441),(265,4464634536726706446361),(266,549472143847866410),(267,737849139562564882072722587692),(269,1085463729074856075),(270,1085496718316134573),(275,8671005642625087955083),(277,85772108693537),(278,1053937981860438154),(279,8633913992245169733770),(280,1053944579064422538),(281,837755302798901281),(282,20273059675297900691747828174088970286),(284,1761394),(285,480377259018836667924221132934),(287,11677450286),(288,542281209871246917803211751438),(290,1058470170803470504),(292,129206173704365),(293,7674696817259408662664),(295,131953543487632),(296,8302030238648714027038),(298,67077390450735),(300,126454038650904),(301,4058499894839557218318),(302,72846082378269090373705758),(304,8486150840086859743246),(308,8389353535),(324,544969643799273504),(330,8892312527214696603738),(333,8412526042863006523531),(334,1013429227599626264),(335,277331515939638287204440408098),(336,5755929149780385038364),(339,6973693518111768363158),(341,126458467835994),(342,68312389427989571186147442),(343,1008889885925007393),(345,102816485367922),(347,8634112174265387573287),(348,131957099716687),(349,102816350888050),(350,837769598330101875),(351,819754100241612915),(352,56221839838157080735432850),(354,1116995523670302840),(355,12214329398),(356,11419342051820731104335681278551938559786135003170),(357,100063813460022),(362,1103481976277581939),(364,972877035583225992),(367,123159933321309),(368,581900129672843494267743715462),(376,842274847426166938),(378,12416393279),(379,6863013050369701003322),(380,71031291804385585078034547),(397,9150422761980157100064),(398,72846488553457116522037415),(401,123709689503900),(402,9150639005135713271921),(404,126456320352314),(405,8892357587952868188354),(407,72846525437937515333279914),(408,9150404799259163885600),(409,72846193360510444545376413),(410,4501523500381562552346),(415,1085463728873414795),(419,72846525401902672409665691),(426,14429650968),(427,128657893843040),(431,1085494517749383337),(439,67077390590014),(440,125909115060257),(441,9187505493131415535773),(442,4612235507613666000927),(444,842266599142613106),(445,4058499894839557218321),(446,4612235521360111566877),(448,9187505493130475708561),(450,34088887451696),(451,34088887451680),(452,70727473654747819485397041),(453,34088618950688),(454,32989107322912),(455,126454307086364),(464,8043618172537729196065),(466,596758131887771846591286796482),(467,9150566928851252551712),(475,7342299580731087904782),(476,436896997912944662),(480,8560329705973458714759),(481,126458200129735),(482,950359589014364275),(483,126457260597382),(484,6899798441129268748321),(485,86871619780641),(486,7932942224892393373842),(487,36574175471421786570547247),(488,67077793439806),(492,596756620140142962901867741318),(494,37783396492986988374745143),(495,5756041752418271895585),(497,5387097863744825597977),(499,123155503128600),(505,1062978718434410635),(507,1080992565912526906),(508,1103502317779632242),(509,1040427732599685255),(510,68726859456574),(511,1892466),(512,6899793937529641377825),(513,8892253978219175354504),(514,68725987016733),(516,702640713217277984),(517,123708548259985),(518,128650578870334),(519,8486204914619946229791),(523,8670811985640677687342),(524,68917073689722417646280845),(526,302090920856209824533436432410),(527,7158106903557298151558),(528,302090920634826372702982586390),(529,495439944778072134),(530,495439944778072078),(531,128653062004760),(532,48060594305462168882036760),(536,15704481870),(540,1085494515534741673),(541,8855256894083166822423),(544,544983388365709337),(549,102815008792718),(550,86871620321313),(552,86871888756769),(553,1085496168560730313),(555,15705358447),(558,120410819158130),(560,120410953375858),(562,120410684416114),(563,995415378779332754),(564,963886882650996851),(565,981902930495561874),(566,74961444137018329305636886),(567,14362820694),(568,7932946731241806676138),(569,131953610055734),(571,2039922),(573,995412625906122888),(574,12483747926),(575,4624946528846954662411009099276440),(576,563016477834477593),(578,73752592536779443454320793),(580,14362001441),(581,8486322015905900060754),(582,48384350765078),(583,48384350666774),(584,47834259308566),(586,414381199000559647),(587,819754099772031030),(588,129207784169611),(593,8854941590977798987805),(595,4095614081361433059353),(598,7896026175310087708686),(599,123314123386405014953541657),(601,118208171499662),(604,126456051916854),(609,10671570967),(612,4612231007312573554719),(614,9187505488733100589209),(618,1026942225639678146),(619,1117018616703426774),(622,1117019165787865203),(623,36574249303445074409611343),(624,549489738181656602),(625,549489738181591066),(626,819742003264143393),(627,136895842115635),(628,123155906150433),(638,1053968765031506022),(641,995345550931353631),(643,120408268595339),(644,131949583122479),(647,3800421137437027655711),(654,66194370657973198062354454),(655,16711893115),(656,68915671633582329186009230),(657,9150287701273154871328),(658,136354072584312),(659,67077592064031),(660,517963990832963654),(661,123154966626337),(662,1053965467771551777),(663,1117015867520909405),(664,544988887400505376),(665,8855279415932480438384),(667,65893393987035604224016527),(668,788217356501565579),(669,15704481843),(670,1053968764896993351),(671,53332220182560),(672,100063276548150),(673,1035907085977788447),(681,194621209395299),(682,508940846780317743),(683,8855491117550761017423),(684,1859799),(685,15705333875),(687,125903880405126),(689,1008926173902356513),(690,508963937866866736),(694,391858252256043039),(696,136355146326136),(698,1053962719663906930),(699,14631231611),(700,508960090381475872),(701,563013179299782682),(702,30239724167190),(703,716156463526002742),(705,8855495628300301713522),(707,1040428282691272873),(711,1053965468711075873),(712,1116992767105826848),(713,67077591719967),(714,981870490875019297),(715,13282160193960348811304),(716,563016480385064989),(717,107212852961311),(719,67077122154558),(720,67075511279647),(721,8892393607402762928297),(722,8633886968998272032847),(723,9150666052577034363022),(727,37783212025555049519997010),(728,126451286777915),(729,74960115993963020622987318),(730,981871590655082529),(731,66195846802871445708161179),(732,86871888822305),(733,1085496714558021798),(734,1058449279075868826),(736,9003069574291767058546),(744,1080943082922696719),(745,1035914781552861214),(748,277331515939561726010775109666),(749,544999333096521784),(750,107212987293711),(752,100615985438855),(753,4612231017210728382493),(754,74962256289177171707748382),(755,131957301805228),(762,11677851755),(767,1085496717511073962),(768,36876406899304394714972192),(769,126452024983599),(770,8412728727937257513105),(771,508967238280806448),(772,1499250),(773,6936818046562150465651),(777,1099002567986659442),(778,7158178972145177116786),(781,74961887327249360606584849),(782,37178786009211140923908118),(783,1080950782457413665),(786,124808731189362),(789,15235440754),(790,65890958719550058559889458),(791,15235178610),(792,136901680382006),(793,66528238829624),(794,66527433523256),(795,66528238960696),(796,14161436786),(797,563017031416119388),(798,563017031416119356),(801,1053965468308422689),(802,508967238280798225),(803,9150548930946356854834),(804,68010194627865137105731722),(805,128655343607866),(806,136355884990579),(807,136355885252797),(808,32989308649504),(812,436899746758787103),(813,563013732813996092),(814,30789547065375),(818,15436898419),(820,36876702128283715625492562),(821,986394983640031391),(822,4612208499212188868637),(823,58829979639870),(824,6715164344662280880182),(825,544999332425162777),(826,563013181447299101),(827,63229301317694),(828,562982392168710161),(834,1062978720179503218),(835,72846193360510446021918877),(837,539794449644794092324284653614),(838,1053944579600900150),(839,1008926175781675104),(840,70730278001254219290083443),(841,123160135155913),(844,118208171483271),(845,8117553798412569755763),(846,8670983144970533838963),(847,990912325082046578),(848,30239791251481),(849,6899902034917157068915),(850,32438814482449),(851,8080637785666051260531),(852,67078330368062),(853,549505682375450686),(854,544965794031984665),(856,8264798946442770391065),(858,5313220800061794500655),(859,14631157806),(860,128657491091546),(861,7969961829224554872966),(862,8154433776309922652310),(863,517972787127246910),(864,56826413437437135541125235),(865,8486322025807343861928),(866,74959156763271189135605788),(867,32989107322927),(868,34088887386144),(869,1080930438875078768),(870,1026944424796725402),(871,9150395803062139527283),(872,16175112400),(873,1053922586415644795),(874,15089887040847405711394),(875,14499591230488700059682),(876,33551270559020860517376022),(877,128657491779707),(878,13097638680887109738530),(879,10884029392041627942946),(880,1080980472493310064),(881,544999332425170969),(882,74957828498603295002517535),(883,262473513392659557448776220682),(885,2271877479334687806636249575604240),(886,1117015862554853409),(887,30239925461017),(888,9150404802557564420126),(889,72846340947976033335263408),(890,977328953398583327),(891,711649014735487006),(892,14315123807345938333762),(893,69521278191946877897465902),(894,1035908187906162790),(895,32988503203857),(896,564567458592812495182448738452),(897,3187027),(898,1080944184179867760),(899,702641815480746012),(903,495447091603677254),(904,32988570443808),(905,1085494517279613073),(906,1116972981198831736),(907,67705675614545858427027486),(908,6936818044912748806259),(909,1053922586415644778),(910,68723436617776),(911,15705358563),(912,2040035),(914,563017031013376062),(916,1859767),(917,74962256289192566078259256),(922,129205704024239),(925,8892344039765488967711),(929,9150665987699942211646),(934,684627416971264024),(935,12483256435),(940,1058449279075737739),(947,117657073311859),(952,508960089509019662),(953,72846193360509346443264194),(958,8670987648570161209459),(965,8080637777418975797363),(968,837756400364838942),(969,1053963273782337650),(970,6936818032266620067982),(977,8670811983985236181024),(979,990912328974811250),(982,128655411290235),(984,579414578187675272741955616882),(987,544969643799085081),(989,1085489020795371696),(991,837749804301860922),(992,1013427577660858483),(993,396364600662482975),(994,16108044399),(996,66524144861216),(997,842273747041992818),(998,8892357563211104788655),(999,123709555286161),(1000,981864992377716826),(1002,67706708789828976325885984),(1004,3948067152569081397327),(1005,58639839069354975732777094),(1006,122408203798455938494070850),(1007,391843957598208031),(1009,70730241085215083955568755),(1010,32439351377949),(1011,698125016411553834),(1012,9150404794860983148576),(1013,309521886523477860438885892200),(1015,98967590600828),(1017,4243142982560129671193),(1018,4464630027627574779929),(1019,508966136890122288),(1020,4665493987573493269055468105875478),(1023,70728027219216661935603818),(1024,86871082909729),(1025,1008893185667891247),(1028,131953073193023),(1029,529884280496789116841288515616),(1036,596756014607177867081553363110),(1044,6899902032168378056819),(1049,8265105217604838694970),(1055,9150593986729276547159),(1057,14630740083),(1064,15704481907),(1073,83571139043352),(1074,837769594504372278),(1084,123155906789409),(1085,299615645720150700367336964113),(1087,1010196854678518973768973959200),(1090,123155906756641),(1092,119854485848126),(1094,5608458770086332391440),(1095,107214866964595),(1097,581890458266250536891381235826),(1098,648586523646181407),(1101,1008892084880678937),(1104,128657893744736),(1106,579422134970230590950306078835),(1113,14631223359),(1117,7969961800084342595720),(1121,67707778714529591104512096),(1122,131956831371326),(1126,3800466176182080233489),(1127,119858981756982),(1129,131957099806782),(1133,563017030812000335),(1136,8855446063957603205152),(1139,977381182885314614),(1140,968354193495605302),(1142,33248374904214966652682271),(1143,914292853273387078),(1144,15435964527),(1145,132506252288153),(1146,131956831797359),(1147,8188182587),(1148,119309226426422),(1149,4058747620858488348719),(1150,9150621011627119288416),(1151,990912328974688403),(1152,8855495607955443761286),(1153,569507428439228404984684601398),(1154,70728875557744629156069390),(1155,8412692696941886718105),(1156,1067421839351775292),(1157,12215238719),(1158,8188182575),(1159,837769593967460406),(1160,129207046324394),(1161,553975742669774865),(1162,66524144877606),(1163,15839617219),(1164,129207784136843),(1165,1026940026280878283),(1166,103366643761299),(1167,1058448728514674830),(1168,8486321996114086576182),(1169,544997681010171936),(1170,1080949679992578107),(1171,131949717233711),(1172,8412728721890346549405),(1173,1085463728873414798),(1174,69519949634541161170780174),(1175,8117553800061971415155),(1176,131957100691567),(1177,36574175502955779451183151),(1178,123155906691105),(1179,119309226369078),(1180,12483674175),(1181,1008908581313396769),(1182,100063746310198),(1183,37887460534932656155899285778122096792),(1185,1026919683100868776),(1186,8892204438073652748433),(1187,7932942212247070113825),(1188,544997684231585830),(1190,968370137823649937),(1192,4612231017209520439343),(1193,563003283695140895),(1194,74962256289213461228847200),(1195,67707963308071667656384545),(1196,123709018415257),(1197,118208171548814),(1198,118208171557017),(1199,981863889644036125),(1200,131956428898385),(1201,963850593868234838),(1202,15704473647),(1203,8302003194510626160776),(1204,5866722219609308495918),(1205,1062978719843836079),(1207,132506252411081),(1209,707150362641645626),(1210,14631256187),(1211,136905037275306),(1212,80273610948732),(1213,1008886590141939808),(1214,6862904954082770862138),(1217,433326771706860244160326934561),(1218,126456320450662),(1221,64080595611984007657504902),(1224,14765744323),(1225,819735405792378934),(1226,1080993118353318063),(1227,9150593984536427307062),(1228,1117015865104793657),(1229,1013426478417846350),(1231,963869287847886934),(1232,131951999442974),(1233,990912324880752787),(1234,96217939001483),(1235,87421510426771),(1236,102815008759955),(1237,986391133402873998),(1238,716158662683549838),(1239,842260551895662682),(1242,842269348257251467),(1243,66195846811884692344004763),(1245,1062978718233223343),(1246,128657558593683),(1247,120410952949907),(1248,68915671633577930871070874),(1250,4501523518525920698394),(1251,1116992773749678110),(1252,121508719665298),(1253,842260551895662620),(1255,1040432130981970062),(1256,126454441304094),(1257,596756016009261034817843495081),(1258,128653464559646),(1259,12483526717),(1260,563016481593212990),(1262,128653330300989),(1263,963870386419859479),(1264,8855274888140710928435),(1266,10469621821),(1267,68010047157495888950247560),(1268,4464630027628849856537),(1269,80273610948686),(1271,116560246309013),(1272,564559297716259728187762786427),(1273,4058499894839288782862),(1274,9150670557827942449320),(1276,8486340030308973068315),(1279,972861642219094079),(1280,1053965469784858720),(1281,72846340763301508094984358),(1282,131957301846188),(1283,85770228736031),(1284,4464503913093844484121),(1285,562984042040131613),(1287,517946946456313882),(1289,517946396499173414),(1290,120409073901718),(1293,136351858475181),(1294,8892393616199057277072),(1295,120407194837134),(1296,819742001720664094),(1297,846779546565034131),(1298,118761685803158),(1299,118210050646163),(1300,15235211379),(1303,544999333096251417),(1305,8043744273329510309966),(1306,8486322008206566809616),(1308,129207784038539),(1309,87421711728787),(1310,65289669010057027776749704),(1311,508950193568473105),(1312,130307833036972),(1313,1085496168560328873),(1315,1040428282691068039),(1316,102816753819802),(1317,824254949747802247),(1318,1116979576859156510),(1319,16710811702),(1320,8633918497494601515146),(1322,8080516178032161185927),(1323,136352528539703),(1324,100615985512595),(1325,120408805466259),(1326,563003285104230429),(1327,55616786497414924738887814),(1328,128655142355050),(1329,1117021357562339383),(1331,136347294523470),(1337,828762947891413043),(1339,123152752181295),(1340,126453904359487),(1341,1080950781652107297),(1344,8265127720761850642528),(1345,562982392370028573),(1349,277330306866150144393750110242),(1350,72846488431799445792161824),(1351,806210860665462831),(1352,136349642858551),(1353,990912328102027403),(1354,463901001343385614),(1355,544999333096513592),(1356,7969700589106730524808),(1358,990912328639144095),(1359,463901001410535438),(1360,15704973435),(1361,116009148301459),(1362,4464391319254533922841),(1363,517946396499173398),(1364,6457076578413041164321),(1365,990912328639144083),(1366,842269349196808334),(1367,96218677321870),(1368,123709555384477),(1369,8633913992245169840270),(1370,7157994304219489812526),(1371,16712024187),(1372,968376734893449369),(1373,1085497268072218825),(1374,120407194837127),(1375,8043618165941666365563),(1376,986391134678106271),(1377,14698438810),(1379,517946396431851546),(1380,123709488234649),(1381,355825057190502431),(1382,684613669787197518),(1383,103915392934044),(1384,8855288433028480860304),(1385,68009751991583457846370444),(1386,508950193299922958),(1387,131951059410991),(1388,1022419930287661190),(1389,563012083009585200),(1390,1080947483117223969),(1391,1058469622188753101),(1393,9150670557827942711496),(1394,123709555384531),(1395,463919145969770518),(1396,8412728726839155589314),(1398,4612235524110098907218),(1399,8412728725739174199490),(1400,968361341193633816),(1401,120410617782426),(1403,7896026202252887867535),(1404,8412728729038447247554),(1405,6899911046515867771027),(1406,4280162589091381600311),(1407,544997684567400496),(1408,252231819058208790),(1410,8855446061762875080751),(1412,8412728728488221622417),(1413,7158178969948368552070),(1414,8892357587952331268290),(1416,87421510361227),(1417,58639802135330033620893830),(1419,1035914782559182865),(1420,1117016417008984216),(1422,8855473083357954695207),(1423,252231818252902422),(1425,15101296841),(1426,8892344072202022518817),(1427,123155771932705),(1428,1080987066341130273),(1429,1117015863494377505),(1430,1008906382692761633),(1431,544983389170819097),(1432,544988887064903712),(1434,1053962171786944566),(1435,4538335941879778246681),(1436,959382729375531144),(1437,711611625836511264),(1438,8634067138824709439682),(1439,544969643799281696),(1440,986391685037965471),(1442,8670992143371883397274),(1443,1080990366084055087),(1444,8412710713539151020189),(1445,8412728726838417309849),(1446,481939042305957930),(1447,481935193411149850),(1448,136355146301551),(1449,4464621029226963206169),(1450,3800466176182080233497),(1451,1080993118353334442),(1453,900821639964467334),(1454,7969961829224621981831),(1455,15704490095),(1457,716158662482206859),(1458,680091928083611711),(1459,4464621029225822289967),(1460,563003283695075360),(1462,1085497267132694729),(1464,3800470679781707800623),(1465,74961665795205130460020768),(1466,1085468127255675049),(1468,8389509179),(1469,65289927305007554123473030),(1470,544988887132012576),(1471,8412557569709665673355),(1472,467997858884264306003884032134),(1476,614090803521236661190160408609),(1479,98416962257043),(1480,436883252742389785),(1481,69521277926219656408457238),(1482,1058470171877130378),(1483,4624926718783162830414067023356047),(1484,14361845782),(1485,15101239504),(1489,4612235524110098858013),(1490,4464391319254533873686),(1491,562999985160208413),(1492,1058449279075721355),(1493,544988885387018265),(1495,4243215057748501389391),(1496,15089999657227509891106),(1498,1085463729074946190),(1500,9150670557278186627245),(1502,8670987630975357657242),(1503,544999334170386520),(1505,66498742214450520209424524),(1506,986403780672577675),(1507,4243165518152532975647),(1509,810743601982406719),(1510,563016481593057309),(1511,842273747041992855),(1512,66498447057536491931697290),(1514,74962256289207962059456542),(1515,6752292044734167334958),(1516,129207784521837),(1519,100063209373750),(1520,16711704662),(1521,7158129430352400441490),(1522,396364601467789337),(1524,69519950030899164897984651),(1527,6752323580377926148246),(1528,8188182590),(1529,7969817691493336531089),(1530,8892389113699881328817),(1531,53332488618016),(1532,1058470171944280203),(1533,63475173277808086433841299),(1535,4169428079254035619857),(1536,391843957598109727),(1537,100617059295367),(1539,797232803033186448),(1541,123157785567328),(1542,1085496717980950733),(1543,508960090113040416),(1544,66498926681891257304948876),(1545,8892357587952800907417),(1546,1053965465556934752),(1547,8670987639222433071242),(1548,1058470170803527855),(1549,8006404891980710797337),(1553,1121523865061097589),(1554,563016481593065532),(1555,119856968982552),(1556,1049465718582927530),(1557,914291202865094726),(1558,716158662482223246),(1560,4243161012903637934105),(1561,1062978719844090065),(1562,4243016880121228550169),(1563,8670987648018593210537),(1564,1040418383730794526),(1565,100615985504398),(1566,1117024661197946937),(1567,8892172917275381571719),(1568,6715308475241841565725),(1570,128655075172406),(1572,58639839069354977142194310),(1573,136351656902713),(1574,1058448728716075162),(1576,100063813263414),(1577,1058448728715944075),(1578,102266796204086),(1579,5756041752418271371295),(1580,563016478035976224),(1581,716157013416091783),(1582,8412728729037172129949),(1584,986403780672577695),(1585,119858982248502),(1587,102816485294234),(1588,8117405160929477476500),(1590,873801694353547418),(1592,16107126831),(1593,1085463728604979342),(1594,1116994972370288697),(1595,103915862720668),(1596,71032878246906568029356166),(1598,873796744135131270),(1601,7158124910807975280774),(1602,8043748777478558138458),(1603,981868288160776225),(1604,981886983951990811),(1605,71032878224385271357874344),(1606,131957301944492),(1607,810742502202212376),(1609,86871284777103),(1610,129204025663563),(1611,508967234186854414),(1612,3837386685927263756335),(1613,1053962167894270027),(1614,7932928700348475007112),(1615,986404327542382734),(1616,824246153117778006),(1617,564565645204083058395279679624),(1618,963870386017198219),(1620,8486511180284925698087),(1621,87421241958547),(1623,8187928623),(1625,6973707030560253272199),(1626,87421711663243),(1627,1008893184392421391),(1628,129207784546474),(1629,711647911263723535),(1630,86871082655759),(1631,118208171581587),(1633,4169459582458443063310),(1634,396364601467789343),(1635,1058469622188712090),(1636,102815008792726),(1637,837756402579128347),(1638,1085491219214647472),(1639,68916852234211894783967389),(1640,1080950779504091151),(1641,788217355763310608),(1645,14429921343),(1646,96217938968711),(1647,96217938993287),(1648,120407194804371),(1649,56523849896095909200216214),(1650,8486484158688973414439),(1651,119857371635742),(1652,4612231017211802509372),(1654,837768498281513083),(1655,136354877866095),(1656,14631493755),(1658,8634062633022300250250),(1659,4280162600086766542898),(1661,810742502202261534),(1662,8375664084311025746090),(1663,1080990361923018823),(1664,1085496168627437740),(1667,100615985512601),(1668,72844938756707060769087634),(1672,792729753027223687),(1673,8670996655217579475082),(1674,102816753819818),(1675,4464621029226292305958),(1678,1053962723422060682),(1679,7969898747490334834823),(1680,6862977020473640075402),(1681,4464621029226963460151),(1683,3579064714900315496473),(1684,123155772473377),(1685,4464621029226963460152),(1686,8264857502583775559738),(1688,986391685037899935),(1689,102264782938136),(1690,480374841093338395980164317318),(1691,846779545893945483),(1693,37887480772766443021092091777892057224),(1697,13087752315),(1698,8412728724089973784721),(1699,1013429777423040668),(1700,8855274878243026100282),(1701,3800466176182080364561),(1702,1116979579207491614),(1704,96768768532615),(1708,8670987648018593210506),(1709,819754099772031039),(1711,123709823754381),(1713,1058466873409249419),(1716,102264246067216),(1717,8188207151),(1718,7969898747490334834833),(1719,102265051373596),(1720,72846193360509896266252482),(1721,1053941280395296874),(1722,16711630971),(1723,8892357580805304238225),(1724,990912328639144093),(1725,9150301219222755262584),(1726,102262836715598),(1727,102265185591326),(1729,9150422813659485626426),(1730,783709904019308590),(1731,9150548930945954291766),(1732,74959009283906837427200087),(1733,1117015863091470423),(1734,1117015867252736089),(1735,36574175502955780592230438),(1736,4868323061665927315697924033347724),(1737,436899197137412125),(1738,8412728727937257791645),(1739,963853889651286094),(1740,86871888371745),(1743,941344690761965702),(1744,824245599737683998),(1746,127004197142558),(1747,136904298914000),(1748,62126165450784),(1749,8486511163792654278743),(1750,83019034189894),(1751,8670951602178875580575),(1752,846779546430816403),(1753,3800466176732373311510),(1754,100066228953142),(1756,1080963972637270070),(1757,644075225155715142),(1758,8412728727937257545882),(1760,7969822201690302128264),(1761,819741997224288271),(1762,68917073748282960992985282),(1764,68723436552224),(1765,517963990832963606),(1766,87421443252359),(1767,563017031415988284),(1768,4501523517975896342554),(1769,495422350444281870),(1771,4169428079254035488785),(1772,1062978719844090060),(1773,1008892086759727135),(1782,4612231017210392829981),(1783,119860794843274),(1784,16175112368),(1785,126452159406151),(1788,100615985537171),(1789,8302030249096155398316),(1791,1035914782559707169),(1792,96217939026059),(1794,96217938968721),(1797,5829828728713110102049),(1805,8043492070650799120522),(1807,711653962940539014),(1808,103366643605651),(1809,1026919682631098536),(1811,68917073748281861346967709),(1813,837748703783444496),(1814,100616991866926),(1815,4464630029828477083673),(1817,124806650757288),(1818,8412557571359201657000),(1824,98967590600782),(1826,1080983769819603056),(1828,8670843516337842946223),(1830,990912328102273181),(1831,4243142982560129671199),(1832,1058466323049701515),(1833,37783433386475137605541914),(1834,8670811983992216232071),(1836,126458467934310),(1840,128658296397871),(1841,8670866033785418596487),(1842,4464630029828476837910),(1843,544983387358937119),(1845,85767141728287),(1846,128655343706227),(1854,74961665921321318558793817),(1855,47153494062834282639663137),(1856,702645114417979425),(1857,963870386016215063),(1858,810742502202146832),(1860,1035926881885814886),(1861,4464630029828476887065),(1862,9150620988537844391975),(1864,3800421135787424604191),(1865,544965794635972625),(1866,549472143847866394),(1869,33249260460538089729024031),(1870,36573806464468972835561497),(1873,355810761995763743),(1875,13282160193960348950568),(1876,1294399),(1877,15704383535),(1878,1080965627274182828),(1880,1035914785915191329),(1881,1085463728873529489),(1882,463918595744325646),(1883,122408351372412926619615298),(1884,15705260155),(1886,8412728728487013326993),(1888,873801694353547421),(1892,132506252443793),(1896,8301958157414907936913),(1898,87421711753363),(1899,126457864577158),(1900,96217939001489),(1901,1058442681200550027),(1903,87421711687819),(1906,68723436617760),(1907,8412728721890614984857),(1909,7674638264415126954119),(1913,1085491218274975889),(1915,8412728726287990104209),(1916,8412728714190879137937),(1917,563016477834666016),(1918,8892357587951122882713),(1924,68917073743777711762456721),(1925,9187564041576979857602),(1927,544999334170386488),(1928,563012079788089376),(1932,4538444011226526048294),(1933,68917073743773313179074713),(1938,9187505493132220842129),(1939,495439392874512401),(1942,75264524628598619060584605),(1943,7969817698090674757768),(1944,1116992773615460380),(1945,544997680473178137),(1948,120407194837142),(1949,1117012562409168989),(1950,98414411309094),(1952,65893172346843405939556384),(1954,680106771759169623),(1956,842272098311438490),(1957,37783433413509929778208818),(1964,8670811983992618975386),(1968,15435948079),(1974,2914864813214439653390),(1975,128653061906456),(1976,1085496717980688557),(1978,95667712679960),(1981,544983387359035423),(1982,8892357563211104788625),(1984,16107036719),(1985,1116992772810154000),(1991,8855419025868774957083),(1995,86869069840414),(1998,53330072436767),(2001,4612231007314721300512),(2002,770176012641493006),(2003,2535548817784198423396314847182882),(2005,131953878589552),(2007,8080633257327412322444),(2008,614087779435331775747003375647),(2010,977344347165614102),(2011,69519064343934264601337886),(2013,85771571437601),(2015,136351925100664),(2016,131957099815024),(2017,544992736026746935),(2020,131956026073200),(2024,136351656296505),(2025,9150404814659709632569),(2026,810742502202245148),(2028,1080962878159519856),(2030,1085496168627544240),(2036,1117021365079072888),(2037,15704998011),(2040,128653464657950),(2045,119856432111632),(2047,8670956114573656211590),(2048,1080947480969617441),(2050,86871619936289),(2051,981886985562972214),(2056,9150422813660022513722),(2058,1116978477548707933),(2062,963853891463290969),(2064,1058470170803527819),(2066,72541305124040277894774815),(2070,810742502201974899),(2072,117655999504470),(2073,7158160953350030549130),(2075,120407194738827),(2077,87421711728779),(2078,563016481660272696),(2083,837753101829955608),(2085,9150598488137800417432),(2086,9150548933144977547322),(2087,4612231017210325721117),(2088,8043618171438351753274),(2093,8634040080387332194393),(2095,7158178974346951868550),(2096,16108011631),(2100,4464630033127280664598),(2106,126458870489184),(2108,557138306461838821665126088838),(2109,1008923972597653593),(2113,131949650665584),(2115,136347697217651),(2119,15436054639),(2121,1080990366889271354),(2122,1080990369439408224),(2123,1035930177131929702),(2124,1080966173405634672),(2125,9150666047630171045977),(2126,1116994970424639603),(2128,9150593984536695742522),(2129,1117024664419237999)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576342 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24b601383ff1259 0x55a4a0cedf0afd 0x401c5f8494b9b9a 0x25b61fe882c929f) (w 0x19dc23b4971858e 0x1a16342882292ff 0x209c40d85ed07f9 0x9cc1c24981902e)) (q (w 0x45420c8d3b130f 0xb1c26a810f0226 0xbfc40a88211d7a 0xbfc1638986822b) (w 0x261e3ba882d06ba 0x1cc04a80411621 0x351c75e847b0afe 0x208440a8605022a))) (q (q (w 0x20b41ae81990ea2 0x67439681890f2e 0x261c3ba81a1103a 0x38142aa87f08083) (w 0x11244138041021a 0xb1c17f81150a96 0x6643a8882d06ba 0x67439681890f2e)) (q (w 0x1063ba81a1103a 0x4361d784830e01 0x25fc4118b671055 0x19dc3f8827b07fe) (w 0x310402685ed04da 0x24c045857f104e 0x2e6c086842b0892 0x205c40d8ebd058e)))) (q (q (q (w 0x6243cb88150c0a 0x10441081a1103a 0x1d440ce872d0062 0x351a049c7750332) (w 0x1a04163809311ce 0x68440e86051036 0x20840ce872d102a 0x20b43ba81990ea2)) (q (w 0x264c65581168127 0x1d4403980770afe 0x1e5c0ce872d0332 0x24c02087750312) (w 0x13540448d44822b 0x22420c80968113 0x3af40208093022a 0x67440e87510e5a))) (q (q (w 0x20843ba81a10332 0x252c0bf4041902a 0x20544108ef9165a 0x1dc4c940898082) (w 0x7c4c9409380e6 0x2cb47688b4a822b 0x20842bf89930166 0x7c0908041102a)) (q (w 0x8e220cc089022e 0x2c0398101126e 0x48408b801f0832 0x3be459644198112) (w 0x10440a88210aab 0x22420c80c30126 0x35dc75640898082 0x92a20cc095012e))))) (q (q (q (q (w 0x5ec0b38b9705ae 0x44c0878cc9025a 0x10440a88210aaa 0xb5c24b424b8112) (w 0x27c0b888e78406 0xe046a285191436 0xebc02088151042 0x135412380909297)) (q (w 0x24c04a80970832 0x92c4a58b2d1c0a 0x10440a8821075e 0x2460448113021e) (w 0x2cb46648c5517e1 0x208404881139696 0x7ac02082c7102a 0x44a048c089021e))) (q (q (w 0x2054410809100be 0x43c0f58041058e 0x316c4c940918112 0x15fc08c80c302b2) (w 0x43e02080550122 0x44e06581611e11 0x2054410810f0aa9 0x45404a410f8082)) (q (w 0x125c1b282030272 0x5a40b880b305ae 0x20841c085171436 0x2cb208ac041102a) (w 0x43c02081151282 0x27a08ac0890212 0x35140b38a1b11ce 0x264c59680b30702)))) (q (q (q (w 0x10440a88210afe 0x22408781150212 0xd2c27c85b282b3 0x59c0b483810472) (w 0x1cc0238b2d0202 0x208400f81590016 0x424020882d102a 0x10620acc089021e)) (q (w 0x55c7008167048e 0x3514596857f01ca 0x4540ac8095012e 0x10440a88210212) (w 0x2cb2084c10f0112 0x208404b8d450302 0x464065810f102a 0x45602080910212))) (q (q (w 0x35141908203013d 0x4540498b2d0702 0x43c04488151042 0x46406180cb05b2) (w 0x22602080910212 0x269a048cc250471 0x104596809302ae 0x208477c8089005a)) (q (w 0x3be2049c041102a 0x4264108041102a 0x317402f808f1e35 0x55c0bf410f8066) (w 0x2240168041165a 0x24b2044c1090126 0x163434240938856 0x20ac56d8565104a)))))) (q (q (q (q (q (w 0x10ac40b82870826 0x2d2c265891b09a6 0x151c2a48827126e 0x20840d4881d1dfa) (w 0x1cb4020882d102a 0x173c3fb41098112 0x20441a58ba8822b 0x454412871d070a)) (q (w 0x205c090857f05fe 0xf8414381190856 0x317441384d112b2 0x13940d4881d1dfa) (w 0x20b416388151042 0x424044872d0082 0x24dc26080928213 0x6a440e85470a92))) (q (q (w 0x1bc2bf817d02ba 0x2243968cdf0fe2 0x4240618993102e 0x1734322406f8082) (w 0x2094024804b0b8e 0x152c413842b022a 0x6a413c881d1dfa 0x1cb441688151042)) (q (w 0x38043f885fb0112 0x5fc084817d0216 0x205c0378041025e 0x462037c08909ca) (w 0x22602f8b4b0226 0x24e40a88211251 0x31543408d951035 0x20b440a882111f2)))) (q (q (q (w 0x1a0447c41098082 0x3bdc0d1872c8217 0x1d4402088151042 0x151a020c10900de) (w 0x17bc5f841098d0e 0x45662a893c8227 0x1d4402081a71039 0x4cc6de404180de)) (q (w 0x35e44b6881a80df 0x11d426a81eb058e 0x208440a8ef71a8a 0xffc163892082af) (w 0x55c40b893718aa 0x55e41088151dee 0x42e40d810b1059 0x3bdc0ab85490a22))) (q (q (w 0x9a0abc821102a 0xeec5ef4159841e 0x24dc24e802702b2 0x2ba41f787a682b3) (w 0x24dc40a882102b2 0x35e43468bf082b3 0x24dc28881eb08c2 0xea42278b3c82bb)) (q (w 0x57401384d9165e 0x1d4440a81590f26 0x24dc28888171056 0x42c23f82c70f2e) (w 0x2602085c8151042 0x20b42888517161a 0x205441085470a96 0x4c44a74159858e))))) (q (q (q (q (w 0x24c20a806f1822 0x42c5a584d10a32 0x2054410815903d6 0x56623b8093858e) (w 0x209c4118bff0fe1 0x293c329819b102e 0x56449b85471e5a 0x20840ab872d0126)) (q (w 0x167c40b4093902a 0x56616388230596 0x24dc2a3415d8cbe 0x206c6c38c3082e3) (w 0x9c0b885110ca6 0x208477e875102ba 0x17b44138159102a 0x24c3cb8541102e))) (q (q (w 0x19c20aec47702b3 0x20440ac82c70d06 0x25b20b8c82d102e 0x206c163854703d6) (w 0x5c441088151b2a 0x208440a8efc83d7 0x10941f58582841f 0x9c75a8823120a)) (q (w 0x1b411c85ed086e 0x14641078827102e 0x1cb4049879703d6 0x20546ca881b02ae) (w 0x1b60ac81711042 0xb1c40b85ed12d9 0x208440a8d951036 0x422049c82702e2)))) (q (q (q (w 0x1b4049815d0216 0x3932036c8151042 0x162c31a409387de 0x1ddc0d088368213) (w 0x1de40cc87548217 0x5763f2877a82af 0x5c60e382190d85 0x18da094c129141d)) (q (w 0x2d6c23d41eb860e 0xb92107c4830236 0x215200cc2e70032 0x92e004800f1c16) (w 0x226a163c0131945 0x3f52165c3e7034e 0x8fa172ce85033a 0x1a2408944158a12))) (q (q (w 0x1d140ce878c8227 0x1fc554897a8833 0xb4415e447580fa 0x125e2f688408907) (w 0x19ca1bbc377119d 0x276445344d18c82 0x134e06c8dcb1152 0x1d5c3b589510ed1)) (q (w 0x2204533867289b3 0x2bf2269c4d30bf6 0x7a468444e58c82 0x14260028009000e) (w 0x150600a81a912f5 0x15564208d930f11 0x159645084a516a1 0x21ca1fdc07f07f5))))))) (q (q (q (q (q (q (w 0x223439c457f9b2e 0x16ce421890c8b07 0x173e0c981bb1ab1 0x4fc48e82670f29) (w 0x17a62f48bf08c8b 0x3902338c3070709 0x214446945a58b4a 0x1c6c1f689ea8d0b)) (q (w 0x48c09f89af1ba2 0x1afc3e843ed90a2 0x1a1e03f871b13d6 0x156c1b580d10d09) (w 0x347435f889c8d0b 0xf147118e411ae6 0x22947a587d08d1b 0x1afe1f6885112d2))) (q (q (w 0x1afc15886850d19 0xdac1f683430546 0x9c329819b058a 0x1fc13582250cc2) (w 0x2f344b4468580fa 0xb14346c9af1396 0x1fc3298345123a 0x20a2342c68504c6)) (q (w 0x1a3235fc349171e 0x194c16286bf027e 0x1a1a346c07f0cc2 0x89419d807d114a) (w 0xccc324468786d6 0x8ac56e81ed1be2 0x4c0be89a90156 0x1a1c33883890512)))) (q (q (q (w 0x194c0cd82c506d6 0x894131833b0cc2 0x1f4342834b0d1a 0x2947ac40ab80f6) (w 0x1cd44ca823b1be2 0x35cc67487ee814b 0xfb46808c671fb2 0xfb2052c34b014a)) (q (w 0x29469883451ab2 0x194c2c28581058a 0x78403d807d00fe 0x79c013826504ce) (w 0xdac0cd40a58156 0x320c39a83ec8157 0x4fc0a1833b07f6 0x10320f0c02702fe))) (q (q (w 0x2d0435c40ab8156 0x18a431382a308aa 0x2d7c32085ab10a2 0x1904428863d16a2) (w 0x159211dcb5116be 0x1904319849d0a8e 0x298c61284f916a2 0x2d445af823b104a)) (q (w 0xfec0da423b8156 0x1cd448f87590c8a 0x8ec0134265844a 0x2aa11dc1e104ca) (w 0x17cc4f240ab84ca 0x994055844b13ba 0x1f1406885a48157 0x784055823a84cb))))) (q (q (q (q (w 0x198432980ab814a 0x8fc330890a83c3 0x5143df41e183c2 0x167c744423b8282) (w 0x73c0e581d10ca6 0x37643ec88bc8677 0x15ac1d8856710ee 0x17dc43b4389913a)) (q (w 0x7440e581cf1d12 0x21da2c0cbf107f7 0x74423b902d0676 0x208219dc1cf0396) (w 0x195c19d85a586d6 0x189e8168bf08b57 0x19160e881cf0396 0x2b8c6f88449180d))) (q (q (w 0x16ac2b581cb075a 0x19244a488c08c93 0x8fc43b81d90776 0x19fc45e85c512d6) (w 0x3a244108bf119da 0x159c32283ff0c12 0x1fbc2d588c90ad6 0x19c60e881cf0396)) (q (w 0x16ac46483071e1d 0x1cec10687a88d0b 0xd743e4883b0f06 0x73c0e5829906a6) (w 0x2b8c6f8844904e6 0x1b3c61286851182 0x197c11c88211d12 0xeb4338888b0cc6)))) (q (q (q (w 0x1fbc2d588c90ad6 0x13e40e881cf0396 0x1a162f688768ce3 0x393c67d46879182) (w 0x98c275883b02fe 0x9142e28c3312d6 0x37c4224829904ca 0x15ac2b485670c22)) (q (w 0x197c013882107fe 0x72c2d581d11fa6 0x1a1c0e783fb0cc2 0x1a1432242458ce2) (w 0x8fc64c88768c8b 0x33b433f88bd12d6 0x3a24013858d17e2 0xb8c32283ff0472))) (q (q (w 0x16ac464856b0ace 0x7440e781cb0fde 0xb2478746458d0a 0x267c5df84a10952) (w 0x198c81686cf1d12 0x191441086090cc2 0x215c3eb855d0d0a 0x72c3f785ab1192)) (q (w 0x1a6a164c1d1039e 0xfec1c483bb1856 0x74430486611d12 0x9141d981cf0396) (w 0x15ac2b486110856 0x121c16488c110ee 0x17144b58648848b 0x19f433f83ff117a)))))) (q (q (q (q (q (w 0x1fbc2b5856719da 0x23040e881cf0396 0x1c7441d43898592 0xa6445e8fd312d6) (w 0x159c1228bf10be6 0x73c0e587ef0b56 0x15a4308844903a2 0x21dc6f882730ad6)) (q (w 0x9161c482c91182 0x914445865f0b01 0x37ec62442458712 0x2f2c4b58a550d22) (w 0x22740a386090cc6 0x9a475485a51076 0x7443f7824506d2 0xec40e781cb0ace))) (q (q (w 0x91642c856b0766 0x9cc4b58b691075 0x17e445e8df1047e 0x15ac2b385f120c2) (w 0x3a243f782451156 0xb260e881cb039e 0x22ac460843310ed 0xe2621586d1048a)) (q (w 0x267a250c62707fd 0x40b4355455d9662 0x22ac11c855c8acf 0x72c19d88c9048a) (w 0x22ac2b381cf03a2 0x72c19d88c9048a 0xe261c481cf03a2 0x73c0e88e7d16f9)))) (q (q (q (w 0x1a1c308842b0396 0x22ac464856b0ad2 0xb241c4455d848a 0xb2432f855c8593) (w 0x157a164c33b0712 0x2346e68edf135a 0x6a43c1875f1d0a 0x37c41b88405034e)) (q (w 0x15a43438e7d0c22 0x1fbc12288ab0ad6 0xb240e881cf0396 0x2361fd86530cbe) (w 0x7440e781cb0941 0x37c08d433b811a 0x49c2af83210186 0x1d7c7428edf1b9a))) (q (q (w 0x6840d381a90f06 0x72c0e884d706e2 0xb2412288ab039e 0x262a19dc33b1192) (w 0x3a145b18cbf1b9a 0x6840d480e90f06 0x72c1d681d106e2 0x21641d983b1039e)) (q (w 0x28bc3af82451156 0x22ac46486631042 0x74411c86cf048a 0xb2419d81cb039e) (w 0xb2431384768593 0x2340e781cb03a2 0x227473e8bae811b 0x23244cf812714aa))))) (q (q (q (q (w 0x198432b86631d12 0x356c5e58ea90c12 0x2341b4818f1076 0x72c0e882451156) (w 0xd2c674408d839e 0x73e2888d788397 0x74618384a50c01 0x5360a685111321)) (q (w 0x22b2122ce0b12f5 0x152c44242c9982a 0xdc633f8bf08677 0x235a1c4d07b11d5) (w 0x227c46a88ad1f46 0xec64ba8bf0875b 0x2fc20fec08d03f9 0x303442143b38e9e))) (q (q (w 0x3d0441643fb90a2 0x13642698041103a 0xfbc34d437786ee 0x1eb47f543af875e) (w 0xed604683b48943 0x241a269c08d1235 0x23457444d7811a 0x15760468b0c89b3)) (q (w 0x422afc08d1695 0x2340064011811a 0x1e0468006801b 0x1352195c08d0655) (w 0x2345a444d5811a 0x133604684cc8acf 0x35122b4c08d1285 0x2346b8456b811a)))) (q (q (q (w 0x16960468d128b03 0x38d22d5c08d0de5 0x23475e4611811a 0xdce04683728c4f) (w 0x388a322c08d1df1 0x2342904649811a 0x10e04680428a43 0x2be2338c08d1ef9)) (q (w 0x234713467f811a 0x1a1e0468c5c8d0b 0x34ea346c08d1aed 0x2340e94691811a) (w 0x1a6e0468ef683a7 0x2dfa35fc08d1611 0x23466746cf811a 0x1bce0468efc8da3))) (q (q (w 0x1b3238ec08d15dd 0x23438046cd811a 0x67e046819e8e03 0x20623afc08d13a5) (w 0x2344e04783811a 0xe9604683a48f27 0x1f321c0c08d0701 0x23449447a7811a)) (q (w 0x1eb60468c128f53 0x3c923b9c08d0ee5 0x23478547cd811a 0x1f6604689f08faf) (w 0x5d2302c08d0c09 0x2341994175811a 0x1fc60468f2c8667 0xa6a3fbc08d1dcd)))))))) (q (q (q (q (q (q (q (w 0x23449f429b811a 0x11fe046847e9033 0x43a086c08d0219 0x234044410f811a) (w 0x1be046806e8113 0x3712163c08d058d 0x2342844821811a 0x14264cc87de811b)) (q (w 0x2e6241dc5f91f2d 0x2bb2426c84d01b6 0x5aa1cac395072e 0xe521cbc567026e) (w 0xe56433886b0cfa 0xdc242bc3ff0ca6 0x36ec0c048598be2 0x34c1c885f70726))) (q (q (w 0x2124426879b1732 0xe4611c885710b6 0x21ac33e859f1091 0xdac42b839110b6) (w 0xe4430488128723 0xe4c32b83948727 0x6d21c8c3911026 0x2fe439a82e10292)) (q (w 0x363c23741b583ca 0x35d46be8663213a 0x199435781d5036a 0x1d2170c8430ade) (w 0x173448f865715fe 0x9cc2b7866512d6 0xb843a7822504d6 0xb861b08db080eb)))) (q (q (q (w 0x25e21c9c23908dd 0x4d419389730d02 0x4f42bb43958272 0x1e6e0d288408aef) (w 0x1e6a153c2a70681 0x425c344885100ea 0x1acc30e863680eb 0x204e288854c8c3b)) (q (w 0xfac27683b70935 0x1c412f82110b96 0xa473143b783b2 0x2f8c27682910936) (w 0x376a014c2251832 0x20a2276c86d0ee6 0x1ed23b9c851044a 0x19c43a38d351226))) (q (q (w 0x185c76b849a8ce3 0x265419787a70f76 0x118c32f86650b8a 0x319c05a800511fe) (w 0x21b43a78c4d0ee6 0x214442186630cfa 0x19c43dd83d88ee7 0xf1400288ff0cbe)) (q (w 0xd246338829016a 0x19f4331886d0e9e 0x8fc428884307ea 0x2d5a1ecc6b30ee6) (w 0x21441a583d90ab2 0x135c07683b687b3 0x21b40ec86ad0ed6 0xcc21dbc88307de))))) (q (q (q (q (w 0x94139802909ae 0x13b41db823f0b6e 0x195446b8b57210e 0x25e43da865f0ab2) (w 0xf6409e8149028e 0x21b43a786af0d66 0xfd41f78663105a 0xf6633e88511086)) (q (w 0x135c0768029047d 0x179c552876b076e 0x171484381cd0546 0x195438c834111ae) (w 0x1abc359865f0ab2 0xfbc331882d10da 0x25e41ec8d310f6a 0x210c1fa874f0292))) (q (q (w 0xf641a2867d10a2 0xa642889110e9e 0x84435788ed1105 0x8fc32f88d703b2) (w 0x21443a78029044a 0x19f4331882d0d66 0xf6607b8178876f 0x1d3c1db8a150f69)) (q (w 0x25e21f7c8430cfa 0xfbc276c0f701e6 0xa411483b70f6a 0xa633e88510e9e) (w 0x7ec5568c6703a5 0x7f422641fb844a 0x22141f7c5b9076f 0x31e22d80c68ce3)))) (q (q (q (w 0x1d52356c1c71915 0x92a359c79d031a 0x6a439847738026 0x37cc22047bb90aa) (w 0x1d040d487c89093 0x2762426c8e3104e 0x215e45985fd0f8a 0x3ae442b85e911b9)) (q (w 0x17a446f48579166 0x17a645988571d72 0x23ac6788849112d 0x22dc03787b49093) (w 0x6640d3818d0f1e 0xa411c485790da 0xffc23b884890b7 0x2d1a424c8571086))) (q (q (w 0x1e6c404485784a6 0x190431e479b86d2 0x219e08288449013 0x18c61b583690c61) (w 0x8ea435c455169d 0x204475482f71806 0x21de49c836b06d2 0x1344e78ae71079)) (q (w 0x34c07880f50f7e 0x11bc61d8181209a 0xdac40882f70cc6 0x13675483691272) (w 0x198c24e89ff2099 0x1efc056817302ee 0xbdc026807f00fa 0xda449c836b1022)))))) (q (q (q (q (q (w 0x2ebc304404d9d52 0x63c330883d009a 0xdac408866308de 0x18c41b48877106a) (w 0x3aa43c589aa809b 0x26ac7544177809a 0x2d943fd42f7809a 0x5dc345436986da)) (q (w 0xdb43fd83bb06d2 0x50c6838d85031e 0x198c026836b1d52 0xdb43048661100a) (w 0x28541b686b682ef 0xdb47548bd7009a 0x9a44bc417782ee 0x2bec03f817d135e))) (q (q (w 0x1340bb8ea9136a 0x2e4a134cea90302 0x88c6508d890fc6 0x19840c78c4d179e) (w 0x1340bb8afb0cc6 0x3aa407380f501a6 0x9a417d86570c12 0x1bf46c48bae85f7)) (q (w 0x50c4d78ca106d3 0x39c304865705f6 0x5dc57d826901ea 0x134754818f0cc2) (w 0x1340a183ec82ef 0x416c53042699d52 0x14a40bb82f519b6 0x35641dd812310d6)))) (q (q (q (w 0x51c0a1856f0cca 0xbee0c7804d1d52 0x3aa403f827304dd 0xd7445443ed83ca) (w 0x5dc17f83ed071a 0x9a417d877f0b2a 0x5dc17a86651ab2 0x13409881470286)) (q (w 0x9a6304856f1d52 0x3dd41b684ab1c59 0x18245d7817705ea 0xdb40c782690ffa) (w 0x9a6754804d028e 0x3aa407a866114f1 0x50c33086fc85f7 0xbec754804d027e))) (q (q (w 0x328466e426984d2 0x4fc13487fb12c6 0x336c026836d0286 0x3aa2134c1771d52) (w 0x60a17dc2691496 0x2c4a1c6cea904d2 0x1341c680f105de 0x1fec17d884f04d2)) (q (w 0x3aa40bb8cdb06da 0x29246648f4885df 0x1f4427905f1942 0x1fec17d826905de) (w 0x5dc66d804d06da 0x2d343e842ef9d52 0x1bf41ce85511a3a 0x9a40c781b70e36))))) (q (q (q (q (w 0x2d340c7438d8422 0x14a656a818e87db 0x1cfa318ca030099 0x18c43cd852909be) (w 0x1a4177818f0776 0x82c32b80b900f6 0x1347548a490022 0x3c453c817704d2)) (q (w 0xdb413180a5071a 0xbec754817719b6 0x13411282230432 0x292402640b98c12) (w 0x2e4290826902ee 0x1bea05cc177009a 0xdb4177860905ee 0x198440283bb1b5a))) (q (q (w 0x3dd4177818f0956 0x2e41b6817705ea 0xc6418a800c831f 0xdb410f818f101a) (w 0x63e05c8177009a 0xdb40c78bd70305 0x63e05c82691d52 0xc644068105101d)) (q (w 0x3dd417f82211796 0x134304817705ea 0x1ff2105c2ef06da 0x90c1f68a23114a) (w 0x336c403822d0aa2 0x124304821102ee 0x13405c836d031e 0xdb4402820b04d2)))) (q (q (q (w 0x1343308a490172 0x9a4178826902ee 0x13205cc177009a 0x338c754418f8692) (w 0x5dc05c82f305da 0x1e4a105c269009a 0x63c35b8b410486 0x9a405c82ed0416)) (q (w 0x1341b68ea902ee 0x136754836b1b6a 0x1342cf40b98cde 0x63e0268bf082ef) (w 0x1341fe420b9aea 0x102421a8582843f 0x2cc2121c04d1016 0x134444426992c2))) (q (q (w 0xbbe026837085db 0x7c2173c04d05cd 0x46a166c275059a 0x30c26088bb0412) (w 0xd8c110871885e3 0xbd632988e285e7 0x210415487af154a 0x128c3d742f7809a)) (q (w 0x210415482fb8f12 0x209c0a08149026e 0xc662fc818e862b 0xdae026909917e1) (w 0x2fc21b6d0991189 0xdc602681491f56 0x61c45886050e81 0x1e243d781850316))))))) (q (q (q (q (q (q (w 0x62e8308370830b 0x198418a437187fe 0x63a0c5c3710316 0xffc8304315802e) (w 0x1347d58bf106e3 0x18545a282ac871b 0x13dc1c68013000a 0xfb6005818b08ca)) (q (w 0xfb415683ff0e3d 0xe3400980050c2a 0xe36005818b08ca 0x2fc21f6c70d0b2d) (w 0x22c44488765094e 0x13446243fd809a 0x19848308b788947 0x4182253c84111ca))) (q (q (w 0x1452f44df8cc2 0xcc1cb90248a43 0x31f405782a3022e 0x1ebc002800b0026) (w 0x2bc2908e0511ca 0x14005801318fa 0xb3c0e484831082 0x129c20a838d057a)) (q (w 0xaf6026838d2132 0x41843298ba511c5 0x1343b29099031e 0xe3415188270876) (w 0x2fc215ec2bd1122 0xe3484c82cf89be 0x1d0a15ec04d057a 0x197c8304397809a)))) (q (q (q (w 0xaf4253cbf10907 0xaf6026838d2132 0x1d92290cc3d070d 0x73c4584529831a) (w 0x5f43d78185032a 0x215c3d1823e830b 0x6141839083009a 0x197c68e88270026)) (q (w 0x1954471838d0016 0x140098c7d0316 0xaf405e800b056a 0x160e0268414830b) (w 0x13e43c48ba305e9 0x1eba2cfc66511ca 0x33f4052870107fa 0x19942cf81cf05e6))) (q (q (w 0x2bcc12981fb132a 0x2aac057838d082a 0x347443e82b50562 0x31f405e82bd030a) (w 0x4c0c580050016 0x89420a40a5809a 0x2f40058d1d014a 0x420c02682bd0316)) (q (w 0x420c1c640a5871a 0xae42fd8416815f 0x1b2c4714185809a 0xae61828c34856b) (w 0x63a15ec65511c5 0x6145f842f39262 0x2bc026818b10fa 0xe341b580a5814a))))) (q (q (q (q (w 0xe34052836c815f 0x2221b5c661009a 0x357c5e84089821e 0x30c28881690112) (w 0x14444d1800b0026 0x294420818b05f6 0x2fc417b90608113 0x209c15480890eca)) (q (w 0x29484c884106d6 0xed2044c04d071a 0x159c27983af08be 0x194c84d410f8026) (w 0x36c36c42f7a0c2 0x22443d7887d05ee 0x22605780891162 0x426404482cf104d))) (q (q (w 0x226026838d014a 0x2260448483015d 0x10ec167c65f1121 0x2a9a17bc0af20c2) (w 0xe343b282f70612 0x238c41380a51082 0x2bc830836b0ca6 0x2260c58089134e)) (q (w 0x19da052c3ff11e9 0x228c304866120c2 0x2392057c04d0112 0x1e2404488a309fe) (w 0x228a0c5c9a7025a 0x41841ff82cf138a 0x142998e450246 0x62e0c589a70112)))) (q (q (q (w 0x259c5bd83db0935 0x62c5f842cf8982 0x22400285331c8a 0x63a0c5c04d134e) (w 0x134447242f78906 0x418417a87651122 0xdc40968a59104e 0x3e0411f42f58316)) (q (w 0xdae0268ed905f7 0xdac0598e0505f5 0xc143f242fb809a 0x209c1b5c741032e) (w 0x2d40c2887c86db 0x137c1b6884102fa 0x1d9417a878905f6 0x137c41340b58316))) (q (q (w 0x2d4299884106d6 0x1417a878905f6 0x2d6241818b0eca 0x3a7217ac65f11e9) (w 0x3f240c742fb809a 0x2247e48bf086d7 0xdaa1b6c04d016a 0x134144436b8112)) (q (w 0xdae1b8836a8513 0x1eba1b8c0130c89 0x2bc413836d0dea 0x224451836b08aa) (w 0xe362608891015f 0x17ec64981fb047d 0x1341b680890aae 0x4d41d7c87d17e2)))))) (q (q (q (q (q (w 0xdc41b580891086 0x115428143db809a 0xf6c42088a306d6 0x151c044836d0f5e) (w 0xf8438e43db871a 0x22ec17880370752 0xe341ed889101c6 0xdc6009800506e2)) (q (w 0xdac0448843094d 0x48c1d7438d809a 0x13e424a84e11082 0x11541b687af1086) (w 0x228c1b5838d1122 0x151a1d4c04d0112 0xe3444883a91836 0x1d941b580891146))) (q (q (w 0xdae1b687af06e2 0xdac00980af0d35 0x2bc0fe8890815f 0x2392057c01306d6) (w 0x210c3c488a31ca6 0x1ebc04480af1f1e 0x26ec46c436b86da 0xdc61f585cd0b5a)) (q (w 0xdc431d86cb0579 0x13fc33a84e31082 0x2fc43c488a311ca 0x2240578f8f1086) (w 0xdac448836d0f5e 0xdac44882f5009a 0x134044884317e2 0x2be02685208113)))) (q (q (q (w 0xe2a12fc04d04bd 0x13436442bd809a 0xdae026838485eb 0xe1a174c04d05d1) (w 0x1341754371809a 0xe160268b3e85d7 0x27621c3c04d1415 0x134546438b809a)) (q (w 0xea61c887dc871b 0x1be2000c3910001 0x13433b43af8722 0xff60268baa87b7) (w 0x316211fc04d047d 0x1345c84415809a 0x120e0268a08882f 0x3db224ac3911d6d))) (q (q (w 0x134355449b809a 0xdbe026836e894f 0x1aa226fc04d0c01 0x13419844e3809a) (w 0x12be1c884ae8663 0x1c92281c04d0fa9 0x1343fc4521809a 0x167e02687a28aaf)) (q (w 0x21fa2d6c04d10f5 0x1341e846018722 0x7e61c881f887a3 0x1eda318c04d0d89) (w 0x13412a466f809a 0xe461c88fa684ab 0x180a206c04d0819 0x1340e84603809a))))) (q (q (q (q (w 0xece02683b283a3 0x44a00cc04d0031 0x13442c4113809a 0x13602683b08ceb) (w 0xb9a1d8c7c5031d 0x2ae43d746778546 0x22c45949001032a 0xabe29a82ae8d17)) (q (w 0x10020fcc56103f1 0x11ac23343c98792 0x119e3f887d68803 0x115a235c5eb1265) (w 0x834055426584ca 0x24d439d84508157 0x17ae13982f48ac3 0x63a354c56d03b5))) (q (q (w 0x17d447b46ab9cda 0x1b1660788828d6f 0x14fc21581090c2d 0xf8454c84008213) (w 0x1e3c2a387f70a22 0x21b41da855f030e 0x185c3e787468c2f 0x2b94436855f076a)) (q (w 0x185e436855f0f6a 0x17b434f80630099 0x193419087ef12f2 0xb6c104802d1106) (w 0x239408d81190a9a 0xe040658517090a 0x1ed44368a070de6 0x13630b886d0abe)))) (q (q (q (w 0x1d1c0c38ab10f1d 0x21b42af87b5009a 0x1ed40c88746809b 0x18e43683b50816) (w 0x21b42af869b140d 0x83c2a341878f6a 0x13400181870413 0x21b42af80630756)) (q (w 0x18e2f6818e809b 0x1ed4026818d0ed5 0x61e847818e809b 0x36444b901d1b65) (w 0x326a107c8970ed6 0x37c4bc8227028a 0x8fc66f818102fe 0x3ad421180691a96))) (q (q (w 0xeec2fb856f086a 0x83e10782e3112e 0x225c10788cd0f69 0x2cc432b88ea841f) (w 0x83c4168435112e 0x18cc31082e6841f 0x9cc15e42db860e 0x1216194818e8847)) (q (w 0x356228bc07918e5 0x128a30bc0030e52 0xe12326c8430cc2 0xbb41948cef0b62) (w 0xb0417f8317089a 0x202218bc6570392 0x423c1948cef0b62 0x27d42e682ed1086))))))))) (q (q (q (q (q (q (q (q (w 0x1694131864d062e 0x79400280030cae 0x185c330807f00f2 0x63a131c609003e) (w 0x1824330906100ea 0x27e42fb8cca862f 0x3a5417f8a728b4b 0x16944eb861786e2)) (q (w 0xb5c65945a58652 0x11a423c816f06ca 0x16c430b812309e6 0xca42b085a50a22) (w 0x16ec032818f13a2 0xc13186650efa 0x19840f28663062e 0x1fc3048005003e))) (q (q (w 0x98e304874f00f2 0x2dd43c182a7000d 0x2652153c1e5187e 0x7c15386091452) (w 0x74a131c263044a 0xa9e13782c10406 0x794131891f062d 0xf941eb802a8583)) (q (w 0x423a16bc54b2096 0xb5a18bc3291b92 0x9bc330866517ea 0xb0430486570cc6) (w 0xca21b2c1e504c6 0x11444eb818f0ca2 0x241b286f30302 0x9bc421851704e6)))) (q (q (q (w 0xb0448f86090cc2 0x2b8a1b2c26303ca 0x151449785bf16da 0xac3d6803a87af) (w 0x241eb84430786 0x198428b81c904e2 0xa9c1b286630cae 0x247c00280031a42)) (q (w 0xb0430481e504c6 0xbf4169802e8057 0x79400483130abe 0xac0cf867f05ae) (w 0x195c33183650d3a 0x1415382c10c12 0xc48f8d210012 0x219a015c1e504c6))) (q (q (w 0x1d4c423865718ea 0x108c137402f88de 0x23aa01dc1e504c6 0x195c6e4876b0622) (w 0x3ec075802f0076 0x247c13782730056 0x14a2017c1e504c6 0x63c1e589a10bda)) (q (w 0x1d3c017844d18e6 0x247c01580eb01ea 0xae30481e504c6 0xbe10a803d1d29) (w 0x63445886450ec9 0x218430f8a7b032a 0x197c237403b8f5e 0x3d8207dc7df007b))))) (q (q (q (q (w 0x17b4382419f87fe 0xa9e76a826393d6 0x380466f8ed50029 0x1cca160cd29126a) (w 0xf9c160823f0bf6 0xb060d48535034e 0x1dea16bc0df1c09 0xb5c11f85fb1476)) (q (w 0x48c76c436581be 0x205441783ff066a 0x320c108822503ce 0x8fc03d8eb318e6) (w 0x79e35789eb0bf6 0x8fc2fd8edf0ef5 0xd940f3800f128a 0xf9c0d08dcd07ce))) (q (q (w 0x79e1608535034e 0xcd659485ed164d 0xcd466f8e0104c5 0x79c7c0823f05ae) (w 0x14d40d383e70582 0xcd60ca87ae83cf 0xd962c486530b4d 0x382a1e1c0791305)) (q (w 0x17b419a82931db6 0x13a42fd823f0582 0xa4c52381e70a6a 0x17ec2f6823f066a) (w 0x79c29a82c109d2 0xf5e0ca87988583 0x4821f2c1950f69 0x382a090c31f099a)))) (q (q (q (w 0x401404d8eeb00aa 0x14d449a83c31b32 0x14d449a824b0d1a 0xf0e33e8176863f) (w 0x34c06d81830f39 0x8440ea82eb0fce 0x170a211c1b70552 0x1624117826f0c1a)) (q (w 0xe6c1cc83a306ca 0x6dc44781bb0846 0x8be3df899307fe 0x25e43208a572079) (w 0x1624329858b10d2 0xe640dd822f04ce 0x8c2117c2e3036e 0x8bc01e4231982e))) (q (q (w 0x6dc1cd81bb0462 0xf43308814807b 0x97a01ec3ff036e 0x32bc4f5422f8bba) (w 0xd962f9884a84cf 0x18ec2e689170e36 0x21a433e8641031e 0x264427c865307fe)) (q (w 0x41a21ccc1b712f2 0xffc4b1886901b6 0x6dc4bd865f0ca6 0xe643e886611326) (w 0x115434084e08747 0xafc169811a8847 0x373c1a583430d82 0x190434084230246)))))) (q (q (q (q (q (w 0x36c26887551f6a 0x194c4b1810110d2 0x25e401e81b70cbe 0x264c0b983990fa2) (w 0x3ed42a341018cc2 0x13e432f896301b6 0xe643e883a30202 0x406330899307fe)) (q (w 0x13fc3838f451991 0xe8e24e865f12c6 0x16bc31d8bd910bd 0xe8c211c6810736) (w 0x194c43486410376 0xe8e32f896308aa 0xe8c2a384f90845 0x194c43486410376))) (q (q (w 0x197c4b187d108aa 0x13ec21143a392f2 0x115432083a312f6 0x197c329896310d2) (w 0x1e744bc87d10376 0x6dc1cc83ff0202 0x19f40c7403d807a 0xe6633e8cae8203)) (q (w 0xe8e11f89eb12f2 0x264c0ec85f9045d 0x87c4bc422f847e 0x8441178c610fa2) (w 0x8c430485f9073a 0xe8c0dd81b70736 0x8be11f803d0dfa 0x1bf40bb884b036d)))) (q (q (q (w 0x1cd436d403d807a 0x6dc117803d157e 0x5360a68ac28463 0xe8e0db8d430079) (w 0xf400b833d1585 0x8bc0db83a30e6a 0xad2117c231007b 0x209a118ca670bda)) (q (w 0x4c11742b593c2 0x108e4d0818e8747 0x110e43885ed1145 0x11a647285ed1105) (w 0xe12270cfd10579 0x84c3a944ff86a6 0x18da109c8452022 0xd7a28bc2bd03e2))) (q (q (w 0xb416c435f852e 0x3094595452981da 0xc7e149831e8b13 0xba22c5c029031d) (w 0xc9c1d945a583b2 0x16be613818e8b4f 0x25ea2d8ccbf1185 0xc9c5138d2d1622)) (q (w 0xe2c42343278d32 0x169c11c45cd908a 0x12dc3428bc28bbb 0x18361d982388bf3) (w 0x185e3a381970f1d 0x65e3c681970e89 0x121e2438be110d1 0x180a31dc457031d))))) (q (q (q (q (w 0x18c43c4464d8052 0x3b468f46318f1e 0x32bc29544c5898a 0x1cf40d488ac8a57) (w 0x1fc326823e8d33 0x8e407b81810cbe 0x1c1df8a3c81ef 0x2402f805d076a)) (q (w 0x80c3318320877f 0x14a408f809f0caa 0x24d2326c0ed005a 0xcec07b864d0a96) (w 0x3dc19d464d81ee 0x1a1c0b084c48677 0xefa0b0c0090a9a 0x14a408f81190196))) (q (q (w 0x3b40b08935005a 0x58607b864d0676 0x3dc0b0854b10f1 0xcee6ff88ac82c3) (w 0x1021dfc3d7106d 0x197c331833b153e 0x1a403c8273047e 0xb402f8097013e)) (q (w 0x130426b8879126a 0x19c40b080f70012 0x151a0b0c0f70012 0x24d422884c10d0e) (w 0xf8407b8009089a 0x7f42dc43d782c2 0x241eb802d110a 0x241f743d781ee)))) (q (q (q (w 0x10045ae43e181ee 0x32c2a385110d0e 0x3b408c8009000a 0x10061eb83e10982) (w 0x46420080530a8d 0xf8407684c105b2 0x8fa029c3d7000a 0xc841018d111712)) (q (w 0x14a421586630caa 0x32c346865f023e 0x22141eb80ed0232 0x3dc029893510f2) (w 0x17a2076c1610012 0x8e42ac84ef0b86 0x134c26384d50cc6 0x1a3401d84d70826))) (q (q (w 0x24d444280ed0976 0x3dc0b0800900a6 0x1a3a029c0ed0926 0x197c19d40ed8742) (w 0x163c0e5816c81ef 0x21e402a8d630276 0x4dc2784119926a 0x2a4c122416188c6)) (q (w 0x58643c805302c2 0x16741de868d07d1 0x2de42f690751162 0x24d44428033077e) (w 0xc7c11f416d89d2 0x63c2f685fb066a 0x13a449a824b02da 0x159c28a84d70a26))))))) (q (q (q (q (q (q (w 0x21e40b088850496 0x159c26b8d6c82db 0x4c0e5c0e30186 0x22140b0851502da) (w 0x22da0b0c93510f2 0x5860b0816d87ca 0x1a341398adb0075 0xcc04b80950856)) (q (w 0xfc47d7858f076a 0x221402a83f50096 0xee1cd893510f2 0x31a204ac5150395) (w 0x2fc04a816b05a2 0xec12280c308c6 0x24d443c888500a6 0x4dc122403b8736))) (q (q (w 0x5840b6803b0276 0x55201dc05310f2 0x6341aa80958982 0xea05fc0530dee) (w 0x2fc00783b7012a 0x3c30240958076 0x1bda05fc5b908a2 0x14c04a80bf18ae)) (q (w 0x181422840958076 0x4de00980bf8b72 0x7f42a384c10899 0x25400981370a22) (w 0x11fc2a3403b8076 0x25628884f10736 0x195430b8c25032d 0x13e428682390ad6)))) (q (q (q (w 0x55c1aa85470a96 0x208435f822a826f 0x2540ab8137096e 0x275c0be80e901f2) (w 0x5f407480f9012a 0x1045638238812b 0x4cc331823b0e0e 0x14c04a8123028a)) (q (w 0x2b1c0204095937e 0x4cc331823b0e0e 0x26fc0298123028a 0x5f209bc09508c2) (w 0x14c383819915e2 0x40dc115413b937e 0x1ea209dc13b12ba 0x25742888b231032))) (q (q (w 0xe7422c81370276 0x99c11f4095812a 0x69c00a8af11c0a 0x26fc029897b0352) (w 0x14aa09bc03b012a 0x380411f80e916c6 0x169c0d38a768277 0x8e4700823f07ce)) (q (w 0x25409b813b1276 0xf7c4bd41378076 0x34a4074817b00e6 0x26fc02981370596) (w 0x2a0209bc03b012a 0x4dc0a2813307be 0x14c01d89bf012a 0x2c9c2fd88f68077))))) (q (q (q (q (w 0x34a4702823f0216 0x16c404ac2cb01d2 0x11d435b871a8217 0x5f40c08cbf12fa) (w 0x321209bc09500a6 0x2e5209dc0e9055e 0x2dec22d81bb045e 0x5561d580530976)) (q (w 0x4dc0aa82af190d 0x3b7c085803b0276 0x81401c410b812a 0x33a01cc0970136) (w 0x104401c40cf825e 0x154067851b0d26 0x14c074813b00e6 0x8fc0298266819f))) (q (q (w 0x33c5b18cbf1c0a 0x16c404a803b0216 0x32fc2a040cf812a 0x7b4074903b00a6) (w 0x1cba04ac095019e 0xd4c04840cf8346 0x13e40d187450e8e 0x16c2fc4091819e)) (q (w 0xa741f184c1025e 0x146465f854d0982 0x1304115405b80a6 0x16c38e40cf8a96) (w 0xd4c1ee405b819e 0x214c43688e90472 0x16c0078487105e 0x16e02980cf197e)))) (q (q (q (w 0xd5457884c11449 0x33e00787310346 0x25744ad808b13cd 0x68c1aa8af10982) (w 0x14c00a81c50382 0x3642045ccbf019e 0x242085c95d0656 0xfc1aa810b0caa)) (q (w 0x22c0978cb512ba 0xb3a01fc0cf00b6 0x11c0a880bb015a 0x8ac074895b02fa) (w 0x25401d8053007e 0x198c0e28320807f 0x2ce422d811b0062 0x11142b58b7b08f2))) (q (q (w 0x1304512865500a6 0x11e260854b01d2 0x98c02dceb3047d 0x22e4f5822f0bf6) (w 0x275c0cc82a10f19 0x4c2a484f90d0a 0xe2c4bc4091897e 0x8e404887150116)) (q (w 0xd54029854b097e 0x1a6c7ea4091808e 0x7140e181c10332 0x1aea05dc4b300a6) (w 0x35ca079c0f308b6 0x9ec5028adb0b92 0x70c0e089790e0a 0x3cc0dd822f038a)))))) (q (q (q (q (q (w 0x15ac05d807b047e 0x1114224842b00a6 0x4c045860c8177 0x2ee1aa80530176) (w 0x12dc4cd80630dc1 0x10fc2228def0176 0xec02380910892 0x2fa2048c03f012a)) (q (w 0x1cc7028ed90cbe 0x112404885830cc6 0xe205dc095007e 0x152c25e84d900b2) (w 0x1cc00780531592 0x25401f80910176 0xfe00781fc8073 0x1e6202cca070f69))) (q (q (w 0x39aa039c7770312 0x1ca048c9a10bda 0x275c33180410252 0xe401d803f0046) (w 0xfe19288ea8077 0x23c2039c0890e09 0x8e4039818f0cbe 0xee02984490076)) (q (w 0x38c45d82f11b3d 0x52044c4c100a6 0x1cba04ac6f70322 0x29ec2f681910bba) (w 0x22404a800f0de6 0x2004226845100a6 0x1ed205dc0390076 0x17b405d879916f2)))) (q (q (q (w 0x25400786f314f6 0x113422880530112 0xee01c803b1002 0xeca05dc5ed07b5) (w 0x17dc07b40f38bda 0x183401c803b09d2 0x3de35983ee8077 0x2b22085c039110a)) (q (w 0xcea01dc10b0076 0xe4085c4e902ee 0x2a7c11f40398076 0x25c139829b00d2) (w 0x1540648107013e 0x25e19f823e8077 0x47a083c293047d 0x27e018809f0406))) (q (q (w 0x8e201cc65f0071 0xe601c811f8e9e 0x326064836102cd 0x15c12281391a6d) (w 0xe4029805d06c6 0x17649a8879110a 0x100a094c3450071 0x6141c54137852e)) (q (w 0x198c15f813709d2 0x1dcc26384d71656 0xc409c800b0472 0x24d4442805d001a) (w 0x4ee43c803902da 0x33a42c7890907e5 0x195459541558c82 0x1a2c11c815502af))))) (q (q (q (q (w 0x344428031026e 0xe443c893500ba 0x3be0778bf2826f 0x8e4014813702d9) (w 0x48427c8588826f 0x2214018877312ae 0xec19d4121926a 0x1041ea83bd013e)) (q (w 0x3bc09080cb076a 0xd2c09d813702da 0x8e402e800d0252 0x21e409c80c9126a) (w 0xee3b98039110a 0x158c32f84fb12a9 0x199c3208119184a 0x55c01c868b0472))) (q (q (w 0x27241da803b006a 0x3bc09b81210196 0x4a41a5816d0276 0x2c11c8773126a) (w 0x21e409c80c9001a 0x3602e8039110a 0x8fc2c7885104a9 0xe400682230452)) (q (w 0x80c348400d8472 0x5a40088031193a 0x4d407180c30192 0xe4029800d048a) (w 0x1dcc49a8879110a 0xac4063400d80ba 0x35b401883b50022 0xb1c09a80e30186)))) (q (q (q (w 0x15402f824509ae 0x24d43b9805d001a 0xe4029888510f2 0x1304047854a801b) (w 0x37041178470806b 0x17c01a82c71e5e 0xd8400684c100a6 0x244431d40358072)) (q (w 0x8bc0e2839b0cbe 0xd40648057072a 0xd601c805306c2 0x1af201dc59b0f39) (w 0x197c5248547078e 0x46c019803900a6 0x71407180c505b2 0x130402980350076))) (q (q (w 0x57c62b4033801a 0xd611782bf1052 0x4c071810d0ad5 0x152c1908251006a) (w 0x8e432a840b0a8e 0x130401c80530cc6 0x15aa02ac033001a 0xd400980e308f6)) (q (w 0x102c2a3854b04a2 0xcc01c80530472 0x130402a80ef0062 0x2242a54031801a) (w 0x13040188451012a 0x3407b800d00a6 0x187c048818e8063 0x130411c8029164a)))))))) (q (q (q (q (q (q (w 0x34018800f0ce2 0xcc37982f68067 0x3433882390052 0x323a006c031001e) (w 0x7040e181a312b6 0x33c00a8083038a 0xe40068a27041a 0x11c006401580a6)) (q (w 0x3e0442d818e8063 0xe4006820d047e 0x33241c584ec8067 0x369c4a382390e2a) (w 0x542fd84490062 0x8fc513805313d6 0xcc01c800d041a 0x12407c83cc802b))) (q (q (w 0x540a1817f02fa 0x5601c800d144e 0x3a419383c902f9 0x3402982cb1a52) (w 0x16c2018c0150072 0x2ae41f381ed034e 0xe400680150062 0x5f406f87fe801b)) (q (w 0x4bc096871a802b 0x6843c38dcd002a 0x14d42c786430a5a 0xc675c818e802b) (w 0xb9a019cfeb031d 0x19042ed403581b2 0x22a420288988073 0x32a458f40478efe)))) (q (q (q (w 0x156146823e80a7 0x22da02bc219047d 0x2ab411f405d843e 0x2dc427382ea80bf) (w 0x240c40d408983b2 0x13e459b408f902e 0x25634a8a968123 0x27e0c7831107fa)) (q (w 0x1f7a061c1fb047d 0x353408240c59896 0x3261dd8440818f 0x2202065c18d0f69) (w 0x33e45388dd0172 0x8fa071c2db0919 0x75417440e98b3e 0x29c38183ae81df))) (q (q (w 0x14fc3878501085e 0x155c43840a78222 0x210c04780d91b96 0x3de5da823e811f) (w 0x191a07cc37f0469 0xaa401380db0db2 0x43606d80e2820b 0x228a071c0e308d9)) (q (w 0x4d4170411983a2 0x48683a818e8237 0x4c1cd822f0b95 0x271c26f87ae8253) (w 0x88c0a5804e825b 0xb240c7404f8e2a 0x4de1468170825f 0x4ee6e480f91dc9))))) (q (q (q (q (w 0x2e641280b91035 0x5560d781ad04bd 0x413c507806d0ee9 0x4284470415786a6) (w 0x58614586ac82bf 0x12e20b3c5f71045 0x63c0b4ccef0512 0x5c61a986f082d7)) (q (w 0x29e40b881f014d 0x1ed200cc6df0031 0x9b411f417182e2 0x6161c18c0082f7) (w 0x22da0cbc1911ff5 0x6be40e81ad9df6 0x72e415857b11d5 0x3540fdc86d0de5))) (q (q (w 0x634379875a8407 0x81642981730b6a 0x107210cc2ed07fd 0x8d635788b50a5e) (w 0xd641ad84b10a2d 0x190427d8dcf0bb6 0x1ef44228201108e 0x1abc2fe856f106e)) (q (w 0x284c0f980188497 0x283c1a7834d057a 0x232c41682a9060e 0x1abc20e84fb0fda) (w 0x2072128c12b0bf6 0x4ac12888b70af6 0x1984125812b046a 0x108211ac2190ade)))) (q (q (q (w 0x4ac330804101b6 0x3424483bf08aa 0x8643578173046a 0x18cc3848ea6846b) (w 0x9fc14186d70c6e 0x1cbc377865d054a 0x1d4c339846f03fa 0x20e441785fd0de6)) (q (w 0x41445d141fd8f7a 0x211c32081fd0eee 0x15bc42288110402 0x198411a82190d5e) (w 0x72e09581ca83fb 0x4ac18381571059 0x92e4eb837082af 0x283c17383530405))) (q (q (w 0x55c125806d0552 0x19840fe81cb0256 0x2f1c4174157846a 0xa4c2a48ccd09f2) (w 0x3424485610892 0x8fc0b9823502ae 0x55e1ff82190bf6 0x198440d8efb1151)) (q (w 0x158a0e5c8a7106a 0x55c0e58173040a 0x205c77d888282af 0x205a0e5c8311102) (w 0x220c1a98661141e 0x7f60b988311912 0x7f2101c2a91ef5 0x3ea0abc3ff02ae)))))) (q (q (q (q (q (w 0x1bcc73541fd860e 0x5cc1e5884b09d2 0x20c405d8840840b 0x30f415a80fa8433) (w 0x110c0c740fb904e 0x55c33080fa846b 0x15ec44140bb8176 0x86409580bb102e)) (q (w 0x55c11a81570cc2 0x197c85040bb9086 0x80426f88368257 0x1044cc8e4e82af) (w 0x12240b983bf0cc2 0xffa10cc00d032a 0x14145fb40bb8176 0x12bc3004235885a))) (q (q (w 0x8d418586d50497 0x95633c888284a3 0x18f432d8415053d 0x12c41c88bf684bf) (w 0x125438542678bb6 0x99c0f58dcf0b2e 0x176c258865d0506 0x15bc3a788470c82)) (q (w 0x204442287bd1072 0x20dc41884350402 0x7ae33085fd0e5e 0x23ac4a9868901f1) (w 0x7f2133c8c71056 0x97a0fec82d0552 0x1cb412fc27f0506 0x19842fe85a90f72)))) (q (q (q (w 0x19040f583530d12 0x164413381fd0992 0x7f62d4866103d6 0x32ba0d7c1af1169) (w 0x95439942678d12 0x7ac0d781fd04ce 0x7dc31b41eb8cc2 0x20e404285fd0dd6)) (q (w 0x211c1ad83590f7a 0xc6c2e683850bf6 0x204410088470c82 0x7ac3308831108a) (w 0x1a242d4813a83ef 0x168441588eb118e 0x18f209dc6891102 0x3b940fa86eb047a))) (q (q (w 0xd4c32084151b92 0x1a2440f87b9105a 0x1bac0f98a1283eb 0x2142fe834f069a) (w 0xa2446587ed060e 0x7d418389530f92 0x2140fb813b04ce 0x72c2fe866103d6)) (q (w 0x19840fb81af0cc2 0x21040798830810b 0x238a0d7c0850277 0x3ea0f5c68900c6) (w 0x1a24042866100c6 0xd3400c40fb835e 0xaf41448281050a 0x198440b8fd10552))))) (q (q (w 0x21d43e388810226 0x2142b780fb10fa 0x16aa00cc3ff035e 0x14442ce89d70bd6) (w 0x1e32042c67f0a1a 0xae454187690de6 0x211441582a911d6 0xa2207dc173029a)) (q (w 0x360c086411393ae 0x5cc0a681130de6 0x197c07d846f1022 0x6be05d80190cc2) (w 0x7ce3ba8f311c9d 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1823976541990764550),(3,98967590600839),(6,1761313),(8,98967590600851),(10,128649974784033),(11,15704932475),(12,74962071826276324028448799),(17,86871888511009),(18,1058448728514551943),(19,14362787926),(20,14429413491),(21,1058469619772547207),(23,549472143847866379),(24,15705260142),(25,15704997998),(26,391843957598208025),(28,4612231017210728611896),(29,107212988186657),(30,986382336437338246),(31,1117021362931564657),(32,12214255649),(33,72845861093901949281116299),(34,6899870500373311791134),(35,1008926173768138840),(38,8301953654364767748129),(39,614087780800692631159679533176),(41,4665508860987150867430621143359510),(42,132503030833198),(43,102815948431406),(44,86871888592929),(45,1085460979356147758),(46,123152685072475),(47,842268248410013742),(48,711635818246692894),(49,8188207183),(53,74957865446140135911047224),(54,123707273224246),(55,1013430325702025373),(57,8855450541172038983792),(58,72544035516921804626026611),(66,596756922703666286432708149280),(67,1013431425616298014),(68,616525272614081764629946949654),(69,5866722220709088641135),(70,72846303838287613058605191),(71,69521278227975674916429849),(72,8154014876665941065753),(73,8670960626971792859293),(74,37783470306988181324013624),(75,1085460978416574510),(79,4612231014461949534233),(80,131953543487662),(82,131953073209455),(83,247746334618344411656555984138734460649504),(84,20439334824658866588895419905951989782),(85,5030609566527761580877169369702446),(87,9150666024533581332512),(88,74961887300266249642098785),(90,1080951331609247855),(92,1053962171786584118),(93,1117019715812147231),(95,8302021228150924738593),(96,129207784521771),(97,1058448727105191982),(98,74960116115544814916091935),(99,5030428816701821821678905138069529),(100,4464575984433388511257),(101,86869740363801),(102,66498779238556251163148428),(103,136355147104376),(104,8892371099301103132841),(106,83566574952471),(113,74961444114485487694438422),(116,1058448720527736864),(118,8265123232005831483425),(119,91812979466262),(121,102262299828303),(123,1085462629361762350),(124,2474738729894763263530924283142190),(125,5030634336814707683428189860683807),(126,9150666050926625734753),(128,8389550190),(130,337595668526247973932998912738943041986591),(131,132503030603822),(132,72844274430684240670031904),(133,1035951070201724961),(134,4464630028179209642015),(135,581898015048859899945064489075),(136,53332488683552),(137,837755300718501920),(138,102266796097590),(140,4868318083610231374757871583944736),(141,102816485187731),(143,14429929595),(144,126458870579296),(147,1035928528602734689),(148,1058470170333364358),(149,9150625515231645474874),(150,5030631847936425760756276324991006),(151,1053968771675275360),(155,8892366574258851537069),(157,131953878523962),(166,1013430325769355422),(167,981871590655615111),(170,60476293931022),(171,5030592235064979891926442879434784),(172,1013409982253522998),(174,702604426783162400),(175,74962256262186366174445600),(176,8671005642625088069777),(177,1035930177131700295),(178,66800826230520022209536136),(179,1035927977303072822),(180,9150620988537240518688),(181,9150620988537978716192),(182,123155906527265),(184,9150404802557497311262),(186,8892344040315849678878),(187,8188125263),(188,716157013214765191),(189,96768432914478),(194,3209981193745552646175),(195,15436054650),(197,1080951332012187760),(199,999534),(201,8671010148973494280327),(203,981863891858628639),(205,100067303481398),(207,7651319855),(210,1080966727188471920),(213,12483256398),(214,8264686333357308960800),(215,5030634339837464954285694025728031),(218,71032730817071915745009831),(219,873792345753075846),(220,873796743799586950),(221,124804368777350),(222,131951596789784),(223,14905419600110310195234),(224,873791246241448070),(225,873793445264703622),(226,873797843311214726),(229,1116994974383718432),(231,1013430326775996573),(232,36876702119272117585764384),(233,810744151738220686),(237,128655075270710),(238,788217356300263559),(240,69823362131476081516896302),(241,824256599686324359),(243,8671010133576036130849),(245,9150665990448922353723),(246,123155504037921),(247,1035919732711039073),(248,277330306866150144393750085666),(249,614073271366243194764657942556),(252,4132543599405718667321),(253,1085491215791759484),(256,1116994974383554617),(257,4464630027627574779935),(258,132496385908767),(259,128653464649758),(260,557138307531894093128490156166),(261,16711630958),(262,118210050777247),(263,64682106605837034050551825),(265,74960263689513350329745463),(266,549472143847866410),(267,737849139562564882072722587692),(268,74961924220777641474793503),(269,1085463729074856075),(270,1085496718316134573),(271,8389509211),(275,8671005642625087955083),(277,85772108693537),(278,1053937981860438154),(279,94018043199622),(280,1117024656835895407),(281,837755302798901281),(282,563003285037490208),(284,1761394),(285,8080511661237051899962),(287,1425454),(288,542281209871246917803211751438),(289,304928560774480385230218173966993934901280),(290,8264852994036614610977),(292,129206173704365),(293,1010196854678518968820970029081),(295,131953543487632),(296,20771215915283921690592547077647237145),(300,126454038650904),(301,4058499894839557218318),(302,72846082378269090373705758),(303,1393962652810147844837091559854868352974716945),(304,8486150840086859743246),(305,1080944184179867759),(306,70730499339646411486888047),(308,72543813966807645666598944),(324,66524480462880),(330,8892312527214696603738),(339,72541415948642453518598255),(341,126458467835994),(342,68312389427989571186147442),(345,102816485367922),(347,8634112174265387573287),(348,517946396431867929),(349,102816350888050),(350,3758489632),(351,819754100241612915),(352,8671010126429210550305),(354,1116995523670302840),(357,123155772538913),(358,2373319253934111589751169952899106),(362,1103481976277581939),(363,788217356233105553),(367,123159933321309),(370,6641602578040793202721),(371,30790016974870),(372,30790016876566),(373,30239925518358),(374,14630674542),(375,8389509227),(377,131957100691578),(378,4026925088),(380,71031291804385585078034547),(381,4464575984431777832985),(394,15704932462),(395,1035930176326074400),(396,8188125231),(398,72846488553457116522037415),(401,123709689503900),(404,126456320352314),(405,1085491220020125890),(407,72846525437937515333279914),(408,1116992773346951200),(409,8892344074953217671325),(413,1035951070201561121),(419,72846525401902672409665691),(427,128657893843040),(431,1085494517749325969),(434,13087137899),(436,41210733199919134771291974192627114063),(437,4026990640),(438,131952066846832),(439,8188158031),(440,4026990624),(441,1121520016233611421),(442,4612235507613666000927),(443,5030592244736386583952564610064431),(444,842266599142613106),(445,4058499894839557218321),(446,4612235521360111566877),(448,1121520015293784209),(450,66524480471072),(451,68723235094557),(452,1117015867252506713),(454,8892393607397393236000),(455,126454307086364),(457,12483182678),(459,1117024656701653102),(460,68727194902575),(465,107213860454534),(466,72846451646454874437771458),(467,9150566928851252551712),(468,14942407690241203429452),(470,74961887327307085369761824),(472,16108044410),(473,12483190894),(474,116561924391106),(476,436896997912944662),(479,1008908581716049953),(480,8560329705973458714759),(481,68727195099215),(482,950359589014364275),(485,86871619780641),(487,36574175471421786570547247),(488,8188207207),(492,968361341395017863),(499,123155503128600),(502,15053047625036465766440),(507,1080992565912526906),(508,1103502317779632242),(509,1085491768768553075),(511,1892466),(514,68725987016733),(516,702640713217277984),(517,123708548259985),(518,15704416366),(519,8486204914619946229791),(522,68727597342752),(523,53330340937753),(524,1116978479159509025),(527,7158106903557298151558),(529,131951999533086),(530,495439944778072078),(531,128653062004760),(532,48060594305462168882036760),(536,15704481870),(540,1085494515534741673),(541,8855256894083166822423),(544,544983388365709337),(545,131956025974874),(549,102815008792718),(550,86871620321313),(552,86871888756769),(553,1085496168560730313),(555,15705358447),(558,120410819158130),(562,120410684416114),(563,1121528813467484317),(564,16107143279),(565,4464621029225151258671),(567,14362820694),(569,131953610055734),(570,8264929562377642434593),(571,2039922),(574,12483747926),(576,563016477834477593),(577,544983387358937113),(578,126456320442426),(580,14362001441),(581,8486322015905900060754),(582,48384350765078),(583,48384350666774),(584,47834259308566),(587,1080966172600033338),(588,129207784169611),(589,355810761995796494),(592,15704957051),(593,16108011642),(595,67078330368097),(598,7896026175310087708686),(604,126456051916854),(609,10671570967),(614,1121515617918664857),(616,4612231017210057252889),(622,1117019165787865203),(624,1116992768380895264),(625,8188272750),(626,37783396492986990186684471),(628,123155906150433),(638,1053968765031506022),(639,563016477834674208),(641,8264979100320919912480),(643,120408268595339),(644,614085966046494271810700722207),(647,3800421137437027655711),(654,66194370657973198062354454),(655,16711893115),(656,68727664918625),(657,9150287701273154871328),(658,136354072584312),(659,67077592064031),(664,544988887400505376),(665,8855279415932480438384),(667,65893393987035604224016527),(668,788217356501565579),(669,15704481843),(670,1053968764896993351),(671,53332220182560),(673,1035907085977788447),(681,194621209395299),(682,72542412068296291466829906),(685,15705333875),(686,1085491219483205826),(687,1013429226861772953),(688,1085454381278830623),(690,9150639026025494421591),(692,98968060395688),(693,1013426478418247825),(694,391858252256043039),(696,136355146326136),(698,1053962719663906930),(699,842273746169585787),(700,508960090381475872),(701,563013179299782682),(702,30239724167190),(703,1008923974476439630),(704,8892344074404938547394),(707,1040428282691272873),(709,14429347950),(713,67077591719967),(714,981870490875019297),(716,563016480385064989),(720,67075511279647),(721,8892393607402762928297),(722,463901551636111382),(723,7718420539),(726,36574175502948083540688913),(727,119856968876056),(729,119854485848111),(731,66195846802871445708161179),(732,86871888822305),(733,1085496714558021798),(734,1058449279075868826),(736,9003069574291767058546),(742,1116994969887686714),(743,581901641973834159522176966794),(744,1080943082922696719),(745,1035914781552861214),(748,277331515939561726010775109666),(749,544999333096521784),(752,100615985438855),(753,4612231017210728382493),(754,74962256289177171707748382),(755,131957301805228),(762,11677851755),(767,1085496717511073962),(769,15436038191),(770,1013430325701976209),(771,508967238280806448),(772,1499250),(773,6936818046562150465651),(776,842273747646120104),(777,1099002567986659442),(778,7158178972145177116786),(781,74961887327249360606584849),(782,37178933583186820344504342),(786,124808731189362),(787,1013430875457790097),(789,15235440754),(790,65890958719550058559889458),(791,15235178610),(792,1117024659453141020),(793,66528238829624),(794,66527433523256),(795,66528238960696),(796,14161436786),(797,15705358458),(798,563017031416119356),(802,1013416579323601041),(804,98967590625448),(805,128655343607866),(807,136355885252797),(808,32989308649504),(812,436899746758787103),(813,563013732813996092),(814,30789547065375),(818,15436898419),(820,36876702128283715625492562),(821,986394983640031391),(822,4612208499212188868637),(823,66524480274457),(825,544999332425162777),(826,8389484647),(827,98410049232918),(831,1013431426891710658),(834,8302030247998388715677),(835,1013431425616593053),(838,1085484072456175761),(844,1035951069262037025),(846,8670983144970533838963),(848,30239791251481),(849,6899902034917157068915),(850,32438814482449),(851,8080637785666051260531),(852,70728875616289225422979103),(853,128655343640686),(854,8671005642625155195053),(856,8264798946442770391065),(858,5313220800061794500655),(860,128657491091546),(865,8486322025807343861928),(866,558508482711191584),(867,32989107322927),(870,123709756252314),(871,842272098110136459),(872,8080516178031825715357),(873,1053922586415644795),(878,13097638680887109738530),(881,544999332425170969),(882,74957828498603295002517535),(883,262473513392659557448776220682),(886,1117015862554853409),(888,9150404802557564420126),(889,1085491218274820249),(894,1035908187906162790),(895,32988503203857),(898,1080944184179867760),(899,702641815480746012),(904,32988570443808),(905,1085494517279613073),(906,1116972981198831736),(907,67705675614545858427027486),(908,6936818044912748806259),(909,1053922586415644778),(911,15705358563),(912,2040035),(916,1859767),(917,74962256289192566078259256),(934,684627416971264024),(935,12483256435),(940,1058449279075737739),(943,72846082621489861283414185),(947,117657073311859),(952,508960089509019662),(961,72844680538322124993282214),(965,8080637777418975797363),(968,837756400364838942),(970,6936818032266620067982),(979,1085466478256726191),(982,1085491219952844953),(984,579414578187675272741955616882),(989,123158389719073),(991,837749804301860922),(992,1013427577660858483),(993,396364600662482975),(994,16108044399),(996,66524144861216),(997,842273747041992818),(998,1121520017038917777),(999,123709555286161),(1000,981864992377716826),(1004,58639802126322833762140283),(1005,58639839069354975732777094),(1007,391843957598208031),(1009,70730241085215083955568755),(1010,32439351377949),(1012,9150404794860983148576),(1013,309521886523477860438885892200),(1017,4243142982560129671193),(1018,4464630027627574779929),(1024,86871082909729),(1025,1008893185667891247),(1033,1013430327178821789),(1044,6899902032168378056819),(1049,8265105217604838694970),(1053,711631420736790558),(1055,9150593986729276547159),(1057,14630740083),(1060,558513977450307609),(1062,74962256072996693952176176),(1064,15704481907),(1067,131956831371311),(1073,83571139043352),(1074,837769594504372278),(1084,123155906789409),(1090,123155906756641),(1097,581890458266250536891381235826),(1098,648586523646181407),(1104,128657893744736),(1133,563017030812000335),(1136,8855446063957603205152),(1143,914292853273387078),(1145,132506252288153),(1146,131956831797359),(1147,8188182587),(1149,4058747620858488348719),(1150,9150621011627119288416),(1151,990912328974688403),(1152,8855495607955443761286),(1158,8188182575),(1159,837769593967460406),(1162,66524144877606),(1164,129207784136843),(1167,1058448728514674830),(1169,544997681010171936),(1170,1080949679992578107),(1171,131949717233711),(1173,1085463728873414798),(1175,8117553800061971415155),(1176,131957100691567),(1178,123155906691105),(1179,119309226369078),(1186,8892204438073652748433),(1190,968370137823649937),(1198,118208171557017),(1199,981863889644036125),(1200,131956428898385),(1202,15704473647),(1205,1062978719843836079),(1207,132506252411081),(1208,100062940848182),(1210,14631256187),(1211,136905037275306),(1212,80273610948732),(1213,1008886590141939808),(1214,6862904954082770862138),(1218,126456320450662),(1226,1080993118353318063),(1227,9150593984536427307062),(1228,1117015865104793657),(1232,131951999442974),(1234,96217939001483),(1235,87421510426771),(1236,102815008759955),(1237,986391133402873998),(1239,842260551895662682),(1242,842269348257251467),(1243,66195846811884692344004763),(1245,1062978718233223343),(1246,128657558593683),(1251,1116992773749678110),(1256,126454441304094),(1258,128653464559646),(1259,12483526717),(1262,128653330300989),(1263,963870386419859479),(1266,10469621821),(1268,4464630027628849856537),(1269,80273610948686),(1271,116560246309013),(1273,4058499894839288782862),(1280,1053965469784858720),(1287,517946946456313882),(1293,136351858475181),(1294,8892393616199057277072),(1295,120407194837134),(1296,819742001720664094),(1299,118210050646163),(1305,8043744273329510309966),(1306,8486322008206566809616),(1308,129207784038539),(1311,508950193568473105),(1312,130307833036972),(1313,1085496168560328873),(1315,1040428282691068039),(1318,1116979576859156510),(1320,8633918497494601515146),(1322,8080516178032161185927),(1323,136352528539703),(1324,100615985512595),(1325,120408805466259),(1326,563003285104230429),(1341,1080950781652107297),(1349,277330306866150144393750110242),(1351,806210860665462831),(1352,136349642858551),(1354,463901001343385614),(1355,544999333096513592),(1358,990912328639144095),(1359,463901001410535438),(1360,15704973435),(1361,116009148301459),(1363,517946396499173398),(1365,990912328639144083),(1367,96218677321870),(1369,8633913992245169840270),(1370,7157994304219489812526),(1371,16712024187),(1373,1085497268072218825),(1374,120407194837127),(1376,986391134678106271),(1381,355825057190502431),(1382,684613669787197518),(1383,103915392934044),(1384,8855288433028480860304),(1385,68009751991583457846370444),(1386,508950193299922958),(1387,131951059410991),(1388,1022419930287661190),(1391,1058469622188753101),(1403,7896026202252887867535),(1408,252231819058208790),(1410,8855446061762875080751),(1413,7158178969948368552070),(1416,87421510361227),(1419,1035914782559182865),(1420,1117016417008984216),(1422,8855473083357954695207),(1423,252231818252902422),(1427,123155771932705),(1429,1117015863494377505),(1432,544988887064903712),(1434,1053962171786944566),(1435,4538335941879778246681),(1437,711611625836511264),(1440,986391685037965471),(1448,136355146301551),(1449,4464621029226963206169),(1450,3800466176182080233497),(1455,15704490095),(1457,716158662482206859),(1464,3800470679781707800623),(1465,74961665795205130460020768),(1466,1085468127255675049),(1468,8389509179),(1472,467997858884264306003884032134),(1479,98416962257043),(1482,1058470171877130378),(1491,562999985160208413),(1495,4243215057748501389391),(1496,15089999657227509891106),(1500,9150670557278186627245),(1502,8670987630975357657242),(1503,544999334170386520),(1506,986403780672577675),(1510,563016481593057309),(1511,842273747041992855),(1514,74962256289207962059456542),(1521,7158129430352400441490),(1522,396364601467789337),(1527,6752323580377926148246),(1531,53332488618016),(1532,1058470171944280203),(1533,63475173277808086433841299),(1535,4169428079254035619857),(1536,391843957598109727),(1541,123157785567328),(1542,1085496717980950733),(1543,508960090113040416),(1553,1121523865061097589),(1554,563016481593065532),(1555,119856968982552),(1556,1049465718582927530),(1558,716158662482223246),(1563,8670987648018593210537),(1564,1040418383730794526),(1565,100615985504398),(1566,1117024661197946937),(1570,128655075172406),(1573,136351656902713),(1574,1058448728716075162),(1576,100063813263414),(1577,1058448728715944075),(1581,716157013416091783),(1584,986403780672577695),(1585,119858982248502),(1587,102816485294234),(1590,873801694353547418),(1592,16107126831),(1593,1085463728604979342),(1595,103915862720668),(1596,71032878246906568029356166),(1598,873796744135131270),(1606,131957301944492),(1609,86871284777103),(1610,129204025663563),(1611,508967234186854414),(1612,3837386685927263756335),(1615,986404327542382734),(1618,963870386017198219),(1620,8486511180284925698087),(1623,8187928623),(1627,1008893184392421391),(1628,129207784546474),(1629,711647911263723535),(1630,86871082655759),(1633,4169459582458443063310),(1634,396364601467789343),(1635,1058469622188712090),(1636,102815008792726),(1638,1085491219214647472),(1640,1080950779504091151),(1641,788217355763310608),(1646,96217938968711),(1647,96217938993287),(1648,120407194804371),(1650,8486484158688973414439),(1651,119857371635742),(1655,136354877866095),(1658,8634062633022300250250),(1659,4280162600086766542898),(1662,8375664084311025746090),(1663,1080990361923018823),(1667,100615985512601),(1674,102816753819818),(1675,4464621029226292305958),(1678,1053962723422060682),(1681,4464621029226963460151),(1683,3579064714900315496473),(1684,123155772473377),(1685,4464621029226963460152),(1688,986391685037899935),(1689,102264782938136),(1697,13087752315),(1700,8855274878243026100282),(1704,96768768532615),(1708,8670987648018593210506),(1716,102264246067216),(1717,8188207151),(1719,102265051373596),(1722,16711630971),(1725,9150301219222755262584),(1727,102265185591326),(1729,9150422813659485626426),(1733,1117015863091470423),(1734,1117015867252736089),(1744,824245599737683998),(1746,127004197142558),(1748,62126165450784),(1749,8486511163792654278743),(1751,8670951602178875580575),(1756,1080963972637270070),(1761,819741997224288271),(1764,68723436552224),(1766,87421443252359),(1769,495422350444281870),(1771,4169428079254035488785),(1782,4612231017210392829981),(1785,126452159406151),(1788,100615985537171),(1792,96217939026059),(1794,96217938968721),(1805,8043492070650799120522),(1807,711653962940539014),(1808,103366643605651),(1813,837748703783444496),(1815,4464630029828477083673),(1817,124806650757288),(1828,8670843516337842946223),(1831,4243142982560129671199),(1832,1058466323049701515),(1834,8670811983992216232071),(1836,126458467934310),(1840,128658296397871),(1842,4464630029828476837910),(1843,544983387358937119),(1855,47153494062834282639663137),(1856,702645114417979425),(1857,963870386016215063),(1861,4464630029828476887065),(1862,9150620988537844391975),(1864,3800421135787424604191),(1865,544965794635972625),(1869,33249260460538089729024031),(1873,355810761995763743),(1877,15704383535),(1880,1035914785915191329),(1882,463918595744325646),(1884,15705260155),(1888,873801694353547421),(1892,132506252443793),(1898,87421711753363),(1900,96217939001489),(1901,1058442681200550027),(1903,87421711687819),(1906,68723436617760),(1913,1085491218274975889),(1917,563016477834666016),(1928,563012079788089376),(1932,4538444011226526048294),(1939,495439392874512401),(1945,544997680473178137),(1948,120407194837142),(1949,1117012562409168989),(1950,98414411309094),(1956,842272098311438490),(1964,8670811983992618975386),(1968,15435948079),(1975,128653061906456),(1976,1085496717980688557),(1981,544983387359035423),(1984,16107036719),(1985,1116992772810154000),(1998,53330072436767),(2002,770176012641493006),(2005,131953878589552),(2008,614087779435331775747003375647),(2011,69519064343934264601337886),(2013,85771571437601),(2015,136351925100664),(2016,131957099815024),(2017,544992736026746935),(2020,131956026073200),(2024,136351656296505),(2030,1085496168627544240),(2036,1117021365079072888),(2037,15704998011),(2040,128653464657950),(2045,119856432111632),(2047,8670956114573656211590),(2056,9150422813660022513722),(2058,1116978477548707933),(2062,963853891463290969),(2064,1058470170803527819),(2072,117655999504470),(2073,7158160953350030549130),(2075,120407194738827),(2083,837753101829955608),(2085,9150598488137800417432),(2087,4612231017210325721117),(2095,7158178974346951868550),(2096,16108011631),(2106,126458870489184),(2108,557138306461838821665126088838),(2109,1008923972597653593),(2113,131949650665584),(2115,136347697217651),(2119,15436054639),(2121,1080990366889271354),(2122,1080990369439408224),(2125,9150666047630171045977),(2128,9150593984536695742522),(2129,1117024664419237999)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576342 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1124396825f0d49 0x24dc41685450c82 0x7cc0928a0f0f72 0x49634485fd13ae) (w 0x1bcc0ac8c4b1c9d 0x3ec04281af024a 0x5342d4865f08de 0x19840b980bb0032)) (q (w 0x22040f588448033 0x1a240318826810b 0x11bc09d820300c7 0x198400c80850cbe) (w 0x205c7e88e4e810b 0x197c237813b010a 0x661ff86610032 0x1582042c3ff0432))) (q (q (w 0x29ea07dc1731d92 0x1d92092c80101e6 0x144431340f381e6 0x6bc07983ca835f) (w 0x144407d818d024a 0x640b9814d017e 0x661ff80850176 0x12940824085881a)) (q (w 0x311432f817308de 0x2d44450864b0cc2 0x2fe1ff8019010a 0x114c288803b0cfd) (w 0x217a01dc17301f6 0x114c33f884b06de 0x6442880bf0176 0x2d441448c4481e7)))) (q (q (q (w 0x198400c89d7010a 0x63c553864a810b 0x5643798c4b01aa 0x6442880bf010a) (w 0x48c2bd40858cc2 0x20bc40a886d09e2 0x3cc042839d0736 0x21441d886610176)) (q (w 0x1732042c3ff0032 0xc1c01f40d587ee 0x21441d8403f987a 0xfc55380d481e7) (w 0x104006848901b6 0x2fc042803b0cc2 0xee1ff80bb0032 0x103201fc8510c75))) (q (q (w 0x83c3a340859262 0xd4c6128cee8177 0x63a05fc329211e 0x1d3c31d40d5a146) (w 0x1e14379876081f7 0x4762af811c820b 0x412092c03b030d 0x1d3c092410590ba)) (q (w 0x33ba0d7c101024b 0xca20f5c1af0076 0x7d60d781f38076 0x17640d881b30c51) (w 0x18f432d8407047a 0x16a42fe867d1b92 0x4940fa83530c82 0x6c60f5830f061a))))) (q (q (q (q (w 0x4140d9c5f71095 0x54e08181530de6 0x7ac0fa81b109fd 0x115c0d74125824a) (w 0x11f2092c03b024a 0x17542eb81bf0752 0x1fac20a8201061e 0x21045df858d0c6e)) (q (w 0x20e43de883d2126 0x6ba0d8c6410cfa 0x49601d812520c2 0x49430441af8472) (w 0xdc419682e6837f 0x7ac06d839283d7 0x211c475882d060e 0x7ae092818f037e))) (q (q (w 0xa2203cc079047d 0x63c0fac5db0d2a 0x7de42288372142 0x2a439586f31b05) (w 0x275c1ad869503ae 0x1f7c0c78371163e 0x6bc23781f701b6 0x211441e88110402)) (q (w 0xec0df81eb105e 0x7cc054c1eb16f2 0xc1c0b38fd0835f 0xec84780a882cf) (w 0x18240b38ee4837f 0x2a4092803b19de 0x412054c1af037e 0x62483082050bee)))) (q (q (q (w 0x3b40c74125831a 0xec83a80a902e6 0x1daa076c0a9032a 0x4940c7416783f6) (w 0x2a401d80ed12ea 0x63c0ca8c0a81db 0x191469941af8152 0x5343a780231ad2)) (q (w 0x63c0b980ed035e 0x3b60548191031a 0x654076812520e9 0x82c01dc0a90076) (w 0x20d410f88468153 0x4966a4883081db 0x5362a387cf0cfd 0x5ce43985ed1161))) (q (q (w 0x1b8a0c6cacd1101 0x36c2468b010c42 0x125c41841918612 0x6fe2d385cc835f) (w 0x5343e684cf0cfd 0x238c2f6888083af 0x17d400a8a0083d7 0x7de2fd883083e7)) (q (w 0x205a00ac015115d 0x4a20bbc82302ee 0x4a61cf8009001e 0x1e120d9c1b3031d) (w 0x7ee44f883d174e 0xeca0feced50df9 0x3d841d94203a0c2 0x8f680888e08433)))))) (q (q (q (q (q (w 0x1a9a12ac7910845 0x97e005814507ea 0x1eaa133c0170761 0x15fa030c79f00c2) (w 0x23aa121c4090486 0x23ea136c76b0fea 0x337c480428199fe 0x128a141c50719c2)) (q (w 0x35fc03042859aea 0x1a144b7868680c3 0x350c0d9428b8656 0x89411f41b390ba) (w 0x7960f2823e844b 0x8fa0f4c1e9047d 0x1fc11f41df83be 0x20e129808280ff))) (q (q (w 0x8fa135c26b047d 0xa4411f426f84de 0x8b6129822c851b 0x8fa148c2530531) (w 0x88c11f427184e2 0xa4e12988f48447 0x8fa03ec07d047d 0xa3c11f407b80f6)) (q (w 0xa66559823e851f 0x8fa14dcaaf047d 0x30a411f429d9376 0xa86351823e853f) (w 0x8fa157c587047d 0x2f8c11f42b599be 0xb266ac823e858f 0x8fa167c91f047d)))) (q (q (q (w 0x24ac11f42d199a6 0xb6e6a8823e85b3 0x8fa170ce05047d 0x16dc11f42e799fa) (w 0xbde72a823e85e3 0x8fa184cb75047d 0x94c5c0430b934a 0xc6e5fc823e861b)) (q (w 0x8fa18fcbb9047d 0x3b6c11f40438086 0xc964da823e8643 0x1ec2193c25314a1) (w 0x291c11f432b84a6 0xcd6389823e865b 0x8fa19fced9047d 0x74c11f434d9b5e))) (q (q (w 0xd3e2de823e83a7 0x8fa1aacc4d047d 0x1b3c11f4359977a 0x86e10d823e86ff) (w 0x8fa0cdc19b047d 0x25ac11f41a5834a 0x346068823e8707 0x8fa1c5ce49047d)) (q (w 0x94c05043918d86 0xe4e4a6823e8143 0x8fa1cac439047d 0x26dc11f439b94aa) (w 0xe7e3c1823e873b 0x8fa0eec1dd047d 0x30dc11f4045808a 0xea63d3823e8743))))) (q (q (q (q (w 0x8fa10ec21d047d 0x31cc11f43af928a 0xede449823e8763 0x8fa1dece01047d) (w 0x3d6411f43c7932a 0xf2e3ec823e8793 0x8fa012c025047d 0x64c11f432f865e)) (q (w 0xb16162823e8327 0x8fa1e6c5bb047d 0x99411f43d59616 0x4de09b823e84cb) (w 0x8fa1ebc5cf047d 0x23411f4227844e 0x836106823e811b 0x8fa055c0ab047d))) (q (q (w 0x11d411f43db8a72 0x6d60da823e87bb 0x8fa03ac075047d 0x1ab411f43df98f2) (w 0x29612980a487c3 0x8fa1f1ccdd047d 0x13c11f402b8056 0xb5e16b823e809f)) (q (w 0x8fa0f9c25303e5 0x141c11f416182c2 0x8fe141823e84a7 0xa0e004800f0745) (w 0x13da1d1c00d0911 0xfd40a284990c56 0x3a0415a8e7e828b 0xfa66b587ae87cb)))) (q (q (q (w 0x5fa1f7c1f3031d 0xfc6006817d15ee 0x18218ec5df0639 0xb6c0c040618076) (w 0x1cba16dc2bd04e6 0xf7455a43938726 0xfd63f2878c87e7 0xfca1fbc9250511)) (q (w 0xebc15a8fbb1daa 0x34ca1fec1a707ce 0x25d46d48b53047e 0x302c7d58d43130a) (w 0x100603083070946 0x302c7d58d231309 0x100620083a30946 0x3562008fbf01a9))) (q (q (w 0x100618387e50f1d 0x211c11c883303e9 0x61a201c74f060e 0x100c203c4851df6) (w 0xec40f7809c8807 0x35a4215810700f6 0x47c1c4820f0a7e 0x27634189850356)) (q (w 0x2740ec8f190511 0x18420389850806 0x6b441b409d81aa 0x16c3dd409d813a) (w 0x89c08fc3fd0506 0x35404e8603035b 0x2fea0f7c2e300c2 0x2d8c4bc820f88ca))))))) (q (q (q (q (q (q (w 0x245417482a301a6 0x1efa141c133060e 0x34c3418b63041e 0x245417482830546) (w 0x35a40ec813318b6 0x1d3c4c289751ade 0x69c1f381ad03de 0xb8c18381a10352)) (q (w 0x27604e80d500c2 0x25ec06aced51a51 0x68642a82b5075e 0x27604e8c0b0241) (w 0x63a090cee511d5 0x2747df81a999de 0x5c61718170813b 0x44a0f7c7e50f11))) (q (q (w 0x101c4ba8d4300de 0x6aa107c061013a 0x25d411f8d330192 0xe8c2518d43130a) (w 0x26a0d5c061041e 0x19c224810700f6 0x1eb458c806f0456 0x26e18f8227001a)) (q (w 0xa0e3bd819d0e65 0xcca18fc153075e 0x1dec199cec9020e 0x1d5c0d181990e66) (w 0xc7e0c785f7063e 0xebc082819d0e79 0xccc3c243b18206 0x1d840d181990e7a)))) (q (q (q (w 0x83c0d5831f0762 0xc7e094809d00c2 0xc7c6a1809b12e9 0x18404e82e30356) (w 0x6ae42b809b841e 0x26147d5816308d5 0x26c10783a30356 0x3334224873c82c7)) (q (w 0x6ae42e827304f2 0x35ba04dc6030135 0x1eb40378d330332 0x58c04d8d4312ea) (w 0x26e04e8061041e 0x26e04d8fbf0352 0xc143f9409d8416 0x83e14088d082c7))) (q (q (w 0x308a140c2850135 0x8dc2e2863d065e 0x1e6419480a8846f 0x84411b86e6850b) (w 0x13342d4802f042a 0x303417188750eae 0xd4c15481290cca 0x2a9c180830305fe)) (q (w 0x22e407c8dc8842b 0xae42d482150bee 0x195401380db154e 0x63c4e882e3211e) (w 0xa0404d8d75050a 0x3e604d8d750216 0x27441558375211d 0x35d414282a9031e))))) (q (q (q (q (w 0x121207cc0f90136 0x85a085c09b1aea 0x4374831704fe 0xbc10a80a301ba) (w 0x195401385a9141e 0xaa4847835305c6 0x40c3e3809b1aea 0xa0409483af0e66)) (q (w 0x26c6ba80f9031e 0x42c0b187570216 0xb8c04d8655004e 0x297479c87848003) (w 0x48c0ee86fd01be 0x10d41718227141e 0x17dc3b083af0e7a 0x423c1a981630002))) (q (q (w 0x9c085818f20ea 0x35d417186550252 0x607c82810136 0xbe000832901d9) (w 0x1dec15a8ed513d5 0xc1477240a3974e 0xaa4051875701bb 0x3b615a81fc8147)) (q (w 0x7ec07680dd0ec1 0xaac84780a30bee 0x401782a9031e 0x3e4113809b1aea) (w 0x6b483a400185c6 0xb8c07c8001031e 0x11dc140809b1aea 0x127c0fc40018136)))) (q (q (q (w 0x35d43018000805f 0x1bcc3ab40018136 0x28e08285f70ef6 0x37612c81290f59) (w 0xaac5d387790145 0x58c12c815301ba 0xaa48478655004e 0x26c171809d0652)) (q (w 0xdc2000c0010502 0x423b409d860a 0x129409640018136 0x229a04dc7b30f4a) (w 0xe4a051c8990232 0x55c11e815f0b5a 0x20dc0928841108a 0x24427940dd835e))) (q (q (w 0x197c64f9047004e 0xcb455a823b05ae 0xa1c715807b0642 0x37442182bd04e6) (w 0x20dc10088410f32 0x2048c019105e 0x169c04840dd8cbe 0x7aa076c00105c6)) (q (w 0x258407681731662 0x1a2404d8133067e 0x400c82e30122 0xc1c0e881ee81f3) (w 0x3e4076817303d6 0xb8c0488689004e 0xb6c04540f98002 0x7ac183807b1dbe)))))) (q (q (q (q (q (w 0x7ac0e8826906da 0x9c04d80ed02e6 0x400c80910d12 0x7442aa408b85c6) (w 0x22c076817303d6 0x9c07c80a308aa 0xb8c00080910d12 0x6412a408b81ba)) (q (w 0xc1c0ae40918002 0x26c2f683f68137 0xa9a04dc06f03d6 0x1d5a051c3bd056a) (w 0x3992076c18d17ca 0x3b42f687650876 0x7ac22184550146 0x1002076c5a705c6))) (q (q (w 0x3b607683f51dca 0x26c076830703d5 0x22c048813b0b4e 0x22e17180dd004e) (w 0x4c41782630b4d 0x22e0458009001e 0x6f204dc5a70275 0x7ac05182310ce6)) (q (w 0x8fc0cc81bc8147 0x2cc0a840dd8c62 0x8ac170833f194a 0x19b431840b3801a) (w 0x374221823108d2 0x24409d809b0146 0x22e094808b0746 0x1294048ca4d0c65)))) (q (q (q (w 0x28843d281710746 0x412a04dc2e30f66 0x342268449066a 0x28c379825c8147) (w 0x643cc809b02e2 0x25f200cc08b0002 0x20dc109895d056a 0x26c54b80268137)) (q (w 0xb8c1008845106e 0x275c1be87768137 0x211c320809b0e9e 0x25e204dc837108a) (w 0x9b41de82b51daa 0x197c013830709fe 0x26c000811305c6 0x269c38a40a38032))) (q (q (w 0x2a441de82b51af6 0x10d444040dd8242 0x2a441d7874517ee 0x37447590151dca) (w 0x22c04d80a3116a 0xcb420f409b8032 0x7b4083805b067e 0x28e1de811f0342)) (q (w 0x37669483af0595 0x22c000809b0146 0x1344013409b8032 0x1bcc14588470ea6) (w 0x211404d808b05c6 0x28c4eb83848147 0x3b617188450402 0x3e60b38e2f1151))))) (q (q (q (q (w 0x15ec55381230985 0x58c3b440f981f2 0x312c037802701f2 0x3e617186f30516) (w 0x6404d80ed0226 0x3e41fa41058116 0x6404d80ed020a 0x2e9c453410b8116)) (q (w 0x23ac0858a910f5a 0xaa407c81050f1a 0x26c00c808b01da 0xebc0ce872e81db) (w 0x22c05182330eee 0x10a2051c0ed0032 0x34c06c817d07c6 0x1bcc6258aa7077a))) (q (q (w 0x6743a340f985c6 0x257c3bf41058f1e 0xcd428683b48217 0x8ac0598b191d92) (w 0x139408540b3801a 0x1eb41d78419020a 0xe8c05180f90166 0xb8c00c809b01da)) (q (w 0x66094808b0002 0x2102045cad71099 0x169a04dc0191ad6 0x643a7809b1f02) (w 0x4ac01c88468137 0xe64228201106e 0x28e2fd82e30395 0x2ce00c81f7037d)))) (q (q (q (w 0x28e0df80a30031 0xefc41b81e70765 0x13a40f3887281db 0x6407685a70bf6) (w 0x2ca076c0010146 0x27a43ab40f98b4e 0x21c2089c3070f5a 0x44c441864119ee)) (q (w 0x22042fd82a90746 0x3b405980f90bf6 0x4a400c809b0146 0x4329800107fe) (w 0x7b200cc6ab0003 0x26e03d83dd01aa 0x6600087c50031 0x28e06980ef0531))) (q (q (w 0x5fa059c9c71a55 0x404d81810146 0x3fac1ff82f28137 0x217a00cc0010032) (w 0x6743c340a386ca 0x401940d58e7e 0x3b600084570067 0x2a4452b83af0dd9)) (q (w 0x333204dc09b060e 0x1142077c449020e 0x26c00c40f98de6 0x44e5d883ec8137) (w 0xe607682e30071 0x466772830716a1 0xe4019800116be 0x7cc04d89d48073)))))))) (q (q (q (q (q (q (q (w 0xec01980010072 0xe41ff80ec8073 0x432580328073 0xcc0008b5e8137) (w 0x4019809b0232 0x3542f982828137 0x1cfc0d187628233 0x1ccc0d18756823f)) (q (w 0x464379811f0be6 0xe4051801901de 0x3aac04d80010066 0x3b432980330002) (w 0x6622e84f28003 0xec00086610f2d 0xe6000819a8067 0x1984020403b8cc2))) (q (q (w 0x209c788882c8137 0xb82051c0011022 0xc4431a40ed81ce 0x1ce40768d8b0eba) (w 0x3b645a861b11fa 0x44088063102d 0x418403a818e80c7 0x6c4423406380c6)) (q (w 0x1e5a03ac5a7108a 0x418430480010152 0x21c31340a980c6 0xe2043c79d0816) (w 0x18e03180a90c12 0x18a054c0f507c5 0x418403a40638146 0x13d4025808280eb)))) (q (q (q (w 0x14440998a1f157a 0x18c03a86088233 0xcc031d0610416 0xe4330806280eb) (w 0x28c031865300ea 0x1c9a031c0630cc2 0x1d63cf8cbd15aa 0x18c02082030c11)) (q (w 0x18c02086610002 0xcc03040638002 0x18600084b88067 0x82c01940a38cae) (w 0x92a08fc0330146 0x194c08f4121846a 0x12d408440338066 0x20744158c4b0ea2))) (q (q (w 0x2dca084c0630002 0x210c16f80bf11ee 0x8bc61681830282 0x79402d83212066) (w 0x1ec13783af0212 0x3ec03181070066 0x4030890e80b7 0x9fc2ec863c817f)) (q (w 0x142c3208415061e 0x140c39c86511bda 0x1f4c45a8781116e 0x18c2fe8523106e) (w 0x25ea084c9d70e9e 0x37e46bd811f824e 0x39c1ed8d07056a 0x48c084847c8247))))) (q (q (q (q (w 0x130c28e4109817e 0x12043ae41238266 0x49641b88b5116e 0x33bc847848104b1) (w 0x48c121412b8652 0x11bc6c681250256 0x4243a780bf0cc6 0xe9c09240bf8b52)) (q (w 0x16c2d48109017e 0x16e10c80fb0066 0xee02d803b0065 0x440b8865195d) (w 0x198402d403b8076 0x4cc366403b8076 0x205c2fd819a80b7 0xd4433740bf8002))) (q (q (w 0x1eb4194838f04b2 0xcc01d805b00c6 0xcc05f86610766 0x1984677405b8766) (w 0xecc05f805b01f7 0xda44f5405b8066 0x2a41de846f0fa2 0x18c379828b1bf2)) (q (w 0x2fe02d803b0066 0x33342ae84cb0411 0xbb2084c0e711e6 0x198405f412380b6) (w 0xee01d800102b2 0xaac1c7904f211d 0x16c01c86610652 0xe601d81230066)))) (q (q (q (w 0x401c80fb1055 0x198440b40398246 0x48c01c8f610bf6 0x68c3a640398002) (w 0x2ad41f982d10de6 0x2a40318df9077a 0xee01980010082 0x1c1c55a819d05a1)) (q (w 0x16e054825314b6 0xec01980dd00c5 0x2b41898116817f 0xa340a882e5006e) (w 0x30ec084807d00aa 0x8ac0738d0711e6 0xec02d80bf01de 0x10401980630152))) (q (q (w 0x1ac2019c0010072 0x7b41f385e11dbe 0x404d8038806f 0x82c019c0330432) (w 0xce01986530146 0x29a01cc9711035 0x45201dc82d0776 0x182202dc00100c2)) (q (w 0xffa02dc05b0066 0x1472019c05b0066 0x2ec46b405b9b1a 0x19840d9803280c3) (w 0x60008033102a 0xce0008665078d 0x18e0008c3d01d1 0x4f4139887905e9)))))) (q (q (q (q (q (w 0xd041a4834b073a 0x89401983c70c5e 0x26e042807d8002 0xd2415083c51a39) (w 0x2051c00118ce 0xacc00040a78562 0x2b61b080008153 0x205dc2210001)) (q (w 0x89400040bf8452 0x39e30a800081bb 0x207dc14b0001 0x4f400041098292) (w 0x48e0a38000822b 0x2092c1430001 0xce4000412b867a 0x4ce09c8000825b))) (q (q (w 0x2098c1310001 0x4d40004139827e 0x4ee1a08000826b 0x209ec3450001) (w 0xd24000413f8686 0x15e02b80008283 0x20a1c2230001 0xcdc00041478576)) (q (w 0x52e1b180008293 0x20a8c9a90001 0xa740004153935e 0x566225800082af) (w 0x20aec9ab0001 0xde4000415f9556 0x59e5e2800082c7 0x20b8c2a10001)))) (q (q (q (w 0x31b4000418d9a62 0x68616480008337 0x20d6c2cf0001 0x289c000405f80be) (w 0x6c668a8000835f 0x20d9c6110001 0x388400041bd9ca2 0x72e1738000837f)) (q (w 0x20e8c2f10001 0x1e2c00041e785ee 0x7b6186800083d7 0x20f7c3250001) (w 0x2b6400041f78fb6 0x7ee760800083f3 0x20fecf490001 0xc9c00042018a66))) (q (q (w 0x82619580008407 0x2105c34d0001 0x1f2c0004213a042 0x85e3058000842b) (w 0x210cc7190001 0x314c0004221869e 0x8961aa80008447 0x2114ca9d0001)) (q (w 0xdfc000422b86b2 0x8ce5e78000845f 0x211ac6d10001 0x69400042378cd6) (w 0x8ee1fc8000834b 0x211ec3830001 0xbe4000423f8716 0x92e3ac80008487))))) (q (q (q (q (w 0x2129c8ff0001 0xe6c000425598c2 0x9761ce800084b3 0x2131c39f0001) (w 0x20a400042698f2a 0x9be7b8800084db 0x213fcb410001 0x1140004281855a)) (q (w 0xa0e1d08000808b 0x2074c0e90001 0x170400042858a6e 0xa2e1db8000850f) (w 0x214cc3c70001 0xf2c000429d8792 0x9601280008543 0x20c9c1930001))) (q (q (w 0xb1400042a798ce 0xaae56080008553 0x2156c3d50001 0xf5c0004137826e) (w 0x73e0e780008563 0x2106c20d0001 0x78400040ab8156 0x24e049800083c3)) (q (w 0x2159ccc90001 0x417c00041b5836a 0x46e08d8000856b 0x215cc5770001) (w 0x30c00042bb87be 0x602780008187 0x13e02f829b03a5 0xa0202fc07d05e5)))) (q (q (q (w 0x74e15680e708ca 0x8e2140c6e511a9 0x2cc3d9409b8136 0x13ba059c7af0f56) (w 0x196422784f911de 0x3fc429e84330ada 0x76c7e083570862 0x1f404d802700be)) (q (w 0x24c4177816c80bf 0x17e02f807d002a 0x1f402f8aa105e5 0x129414087b280bf) (w 0x1f6013848b132e 0x37400b80dd0c75 0xa0600b863a8137 0x37422b80dd0819))) (q (q (w 0x22b428788728537 0x9c03e881d0f4a 0xa6c68e8239089e 0x3740a1809b0256) (w 0x1374014816a8137 0xd9a0b5c13b0696 0x144c14e416582ca 0x9ac0ff81650d1a)) (q (w 0x2f41d4801102be 0x88413682a71926 0xd740b440bd8186 0xa40c7908f071e) (w 0x5ac05e811509ba 0x57e04d805f026e 0x9c291899901d1 0x45412e81070472))))))) (q (q (q (q (q (q (w 0x84a0b2c13b0282 0xa2c7ff81bd0c56 0x15a413582c703be 0x59405481470752) (w 0x26c02f813702be 0x59a0b2c03f02bf 0x77c0e0804b0c72 0xea42b4826b02f6)) (q (w 0x59414080a9028e 0x17c09b809b02be 0x89405e828a8137 0x45402182d900f2) (w 0x3744428879126a 0x13720a3c05f026e 0x1e4150415f801a 0x3474232818f048a))) (q (q (w 0x10c08385f102be 0x21e449a833b022a 0x26c0a38015110a 0x2f4112401580be) (w 0xd2c17a404381ba 0x22dc03088828137 0x41d4202838e80c3 0x1274030867d031e)) (q (w 0x85c09d82d50cf6 0x74413981070136 0xcbc02181150212 0x4dc06e8977028e) (w 0x5402f84770caa 0x51e1ae82f4817b 0x115c00a840d08ed 0x19940da4015817a)))) (q (q (q (w 0x374112821504c6 0x940f282fc817b 0x4ec1b381b1038a 0x4240e880550366) (w 0xc2411a80bd01f6 0x2a840c740bd81ba 0x2f40b2c45702bf 0x5600a805f02cf)) (q (w 0xbb202fc11f0e29 0x199414c80151262 0x5a675c82f2823f 0x3a20b5c62f0531) (w 0xcc04241b3860e 0x21648c81a08067 0x1e5a0dacf3b0af1 0xc1c0da41c18f92))) (q (q (w 0x3f2401c80e91fa2 0xc483080150946 0x11201cd061002a 0x24d425283bb0f86) (w 0xe8c595833b09d2 0x17201cc0390082 0x5401c8899212a 0x940d881168073)) (q (w 0x5c40d0405d81ba 0x940fc40e9810a 0x47c23b41b59c36 0x199407440398072) (w 0x5dc0d981a881d3 0x20b40d988ea823f 0x206c0d988a682ef 0x5408f81770d02))))) (q (q (q (q (w 0x22dc83a821e823f 0x11dc08f41779132 0xa2a08fc01501d2 0xb640d0807903f2) (w 0x47c43c8935012e 0xe400a80dd01d2 0x1e622b80308073 0xe422b80150061)) (q (w 0x21451c80c28073 0x182400a86650342 0x5601c81650072 0x137201cc45705d9) (w 0x47e00a8097841a 0x89c145807f0185 0x36340ee800082cb 0x6091820d094a))) (q (q (w 0x128431c822f1a39 0xaaa0d4c123002e 0x7bc31c807f007a 0x13e406984f302ba) (w 0x15d400081110a3a 0x59410680270246 0x600a811f0246 0x5408f8165025d)) (q (w 0x48c0b280010352 0xf72000c015023e 0x594000817f137a 0x608f80150246) (w 0x63c6778599071d 0x14c4292403d830e 0x266415e403d807a 0xb1c13982df007a)))) (q (q (q (w 0x3740b281310272 0x47c00a820d004e 0x3ae431d803d8002 0xaa201ec03d0002) (w 0x5fc75c8457094e 0x54000811f02ca 0x47e01282ba8223 0x4940a988db13d5)) (q (w 0x47c03c412f8272 0x4e41f2807b0302 0x40888131024a 0x40bb8015007a) (w 0x83407688868003 0x59c0d280fd10e6 0xf6000801504b2 0x2c407a807f0305))) (q (q (w 0x18240d6803880f7 0x4e402f807f03ca 0x15ca03dc07b024a 0x154422a8baf0cd2) (w 0x226455088af0c12 0x82c44388ad0776 0x1ec45a907510e6 0x400a820d007a)) (q (w 0xde01b82ca8003 0x5941128b8f04d9 0x54091803d81ba 0x455b863b002b) (w 0x3a423b4015802a 0x147c31d80150002 0xe200ac0150002 0x40cc0c1403981d2)))))) (q (q (q (q (q (w 0x432b801480f7 0x37467a82ac8003 0x3234147875e802b 0x94c00880810a1a) (w 0x30c65c823d0456 0x54051826d054e 0x199400084dd02e2 0x1414d826c802b)) (q (w 0x143400c4015802a 0x6f4315831a8033 0xa6431281ce8147 0x9ac12383a9053a) (w 0xa9c051828b0042 0x37406182250442 0x50c0e940a38002 0x13e153804e8163))) (q (q (w 0x3b67f8853d0d51 0x8e4013844f031e 0x3f600a80a308ae 0x3f427b804b009d) (w 0x2c40b181410372 0x13e00a80a30e3e 0x347422780ed0c75 0x9c051804f0006)) (q (w 0xe400ac0150472 0x1dd40a3882c809f 0x7043d940b180da 0x5406e807881db) (w 0x1e40b5814080f3 0x3f600a8169009e 0x18bc14182650061 0x4dc1d483910472)))) (q (q (q (w 0x1e4153814101fa 0x151200ac015009e 0xcbc30784dd074a 0x8f40e884eb0532) (w 0xfc33280010b96 0x13e01c80150536 0xdc203cc12d0629 0x7402e80fd9896)) (q (w 0xd9c12782dd03ce 0x15a202ec34b048e 0x3e0a088c161051e 0xaf408fcfd1147e) (w 0x4b62f3815707d6 0xfac058811f0fbd 0x2b7c088812d0492 0x4ec15180a90c4a))) (q (q (w 0xa6413980dd00ba 0x179411c802700c6 0x24042a78239004e 0x3ec08481d10532) (w 0x13c00a8001022a 0x13c11c405d81ba 0xe4409a8ace823f 0x3741f0823f058e)) (q (w 0x3fec6eb8fd0825b 0xa8c05481110fbe 0x396417a834b0276 0x9c83080dd031e) (w 0x2c4076827300c6 0x17408f812d04e6 0x17602780150002 0x7442e583470479))))) (q (q (q (q (w 0x740d6406381ba 0x47407e401b8036 0x9416e834b0036 0x18bc0dd8e330276) (w 0x17fc14680630396 0x5407d810903a2 0x402e813701ba 0x387c15d401d809e)) (q (w 0xa3471980ad029e 0x18bc096813b020e 0x17409b801d010a 0x76027801501ba) (w 0x28843da83870ed9 0x4ac18a405d8f66 0x3f600a801d08ae 0x63c2b88f7b03b5))) (q (q (w 0x115c03c813b0546 0x7411c80fd004e 0xf4203cc015009e 0x1e43d587af1fe2) (w 0x2a41d44079803a 0x1e407e828103a2 0xc400e804f002a 0x8a00ec01d08ae)) (q (w 0x3426e80a3022a 0x3a60748079803a 0x8943178a390341 0x3f607480790186) (w 0x38cc08b828f0899 0x2b40ad814b0396 0x17940cb818e822f 0x2142a783a320c2)))) (q (q (q (w 0x4ec05481110752 0x9400d82c7022e 0x21401181f9026a 0x37403c80e901fa) (w 0x3e42264079803a 0x45401840a981de 0x115c02780150046 0x10a00ac01d00f2)) (q (w 0x76019803f026e 0x740198063007d 0x11dc01c86650002 0x7604b8015802a) (w 0x7409180a30c75 0x7405181a9002a 0x602019c0150246 0x4e40dd807f004a))) (q (q (w 0x5411381650342 0xc200ec033003a 0x7600e84570066 0x1fc63e82250501) (w 0x54185817d02fe 0xe601e80148067 0x1c8401c81230109 0x18ea01cc01d002a)) (q (w 0xe401981230a3e 0x20b200ac015003a 0x206c412881711b6 0xad43328a38803b) (w 0xac0618225042a 0xce06e80150002 0xe608480fb1201 0xcc00a80010056))))))))) (q (q (q (q (q (q (q (q (w 0x21433286088003 0x601980150002 0x405e87290109 0x52000c0150066) (w 0x6000845702be 0x41ff80dd01e5 0xae284881c802b 0x9aa019c67f09e5)) (q (w 0xfe123803d8b0a 0x9b415382210022 0x10e00080150532 0x204021828f055d) (w 0x30c0b8826d000a 0xffc07980150002 0x178c40e40158002 0x10e415882d0eea))) (q (q (w 0x290a023c83f008d 0x197c3f1404f851a 0x18e06e81430002 0x22d44758b510a41) (w 0xd2c02188510512 0x3740278649015a 0x331449b404380ae 0x114c33f8581093a)) (q (w 0x117c23180270086 0x468e844f00c6 0xd2c3788143002a 0x2e440b404381ba) (w 0x1e414480ce80f3 0x37409f834b0086 0x220446d88a68087 0x22da03fc8eb11ba)))) (q (q (q (w 0x21443da8b5f0a4e 0x157403280cc812f 0x312c764838d087a 0x2792032c6f30d0e) (w 0x7414489dd06de 0x2e62ce83c08147 0x21440c78cf70d71 0x290205ec0970c82)) (q (w 0x1a1c032816f0836 0x5241518143017a 0x33c0f480b905a6 0x18c156865f004e) (w 0x156c0278649014e 0x10c02b8001002a 0x18c06780a301ba 0x10c0278649014e))) (q (q (w 0x214402b80150002 0x46c324404381ba 0x41c19680d1055a 0x340548879126a) (w 0x37402b855b0086 0xf32021c0150002 0xa9c2b483a9063a 0x400a8395044a)) (q (w 0x10c0a0404f8086 0xea414f8fdc80c7 0x54031813d054e 0xffc02780430002) (w 0x4ac13340158002 0x7c2021c0dd002a 0xaf425486370ede 0xa24320835b070e))))) (q (q (q (q (w 0x2d445af8307021a 0x174027c18f188a 0x9c06886490586 0x42b781150cbe) (w 0x54095801700ae 0x10c2fe80dd0ab6 0x18e32f800080bb 0x36c0c7856501c5)) (q (w 0x271c38b406580f2 0x33c04b864100ca 0x1ae47458f6e80cb 0x9c3798207031e) (w 0x9c06780650146 0x4ac00b805d00c6 0x17602180dd002a 0x4d4083832d0559))) (q (q (w 0x1740548879126a 0xffc00a80010086 0x4cc48040438002 0xe400a405d826a) (w 0x1961238ad08073 0x5cc03cc101116d 0x8c431440978a46 0x225484140a3831e)) (q (w 0x63a051c0a30cfa 0x2684053c7b51872 0x179c2e383eb0146 0x73415180970d3a) (w 0x9c03282190276 0x64c14c854f0cbe 0x408a81d10072 0x28ca01cc043002a)))) (q (q (q (w 0x18c057818f0bda 0x17401c88430696 0x16140d64065802a 0x1740328285012f) (w 0xe404280430002 0xa242394065802a 0x33da051c34b031e 0x210c0c784430462)) (q (w 0x9c051813b0546 0x7a413882a90cbe 0x401c884300ca 0x412a01cc0f30086) (w 0x20455a40658646 0x2c408e80c48103 0x4ec15182d30056 0xae0d885230136))) (q (q (w 0x1db44e3835d0709 0x197c013802b0f6a 0x6c00382710552 0x15404081e9004a) (w 0x17fc0e88273020e 0x5408a810901f6 0x40218039072a 0x9401e8084804b)) (q (w 0xae00080150086 0xac0838e1f012d 0x400a8025010a 0x210c316402b8072) (w 0x9c056813b0546 0xf34154865f1c66 0xac0f4814f04e2 0x5401280850a9e)))))) (q (q (q (q (q (w 0x40218039072a 0x9c02780ec804b 0x204003865f0586 0x744139810700aa) (w 0x15bc08a810901f6 0xe41ca85fd002a 0x9442880010086 0x9c7338206800f)) (q (w 0x754154801d00c6 0x2144021826b02f6 0x1fa015c007004a 0x9cc428801d0f92) (w 0x1e01280070056 0x6c12781170431 0x21416382b1036a 0x45409a813300ba))) (q (q (w 0x624318401b8002 0x5400d8451008a 0x6e07980070086 0xb1a00ec0a91269) (w 0x7443c8107026a 0x54003801b0152 0x198400083ff0086 0x1e00086530002)) (q (w 0xffa00ac6530001 0x402b801b8156 0xfc10c401d800e 0x3cc10681e10532) (w 0xffc0008007003a 0x73400d401d8002 0x6e0038001003a 0x6a00ec42510e5)))) (q (q (q (w 0x78200dc0010ca6 0x3dba012c20d043a 0x2d7c320867302a2 0x9c012840d188a) (w 0x78402b80f70552 0x5404681c3041a 0x7840e681c70436 0x6c003820d0002)) (q (w 0x4330800107fe 0x22dc25286c48003 0x421c818867d2106 0x3a347518880800f) (w 0x6e3018000802b 0x18dc31983d30225 0x1eaa012c3070512 0xc64000402b8632))) (q (q (w 0x16437988628073 0xf633e884902da 0x36c2b6862305d5 0xfe4168df303b2) (w 0x1242012c6410049 0xfc3da40438112 0x19f4014903111ae 0x194c01fc0010036)) (q (w 0x47c0858a808b 0x200c1c48c0e809f 0x84464a40559106 0x10dc1bd84250c0e) (w 0x6443b5405784fa 0x1d1c0a68605093a 0x421c441805500ae 0x9c0c7867d2106))))) (q (q (q (q (w 0x194c0008f81009e 0x47c082ed007e 0xfc0008f81014e 0x12a41528a8a809f) (w 0x4343ef865d0c3a 0x63c2be9087060e 0x42c5802701b6 0x15632985fd0ade)) (q (w 0x21d459d82770049 0x220c7e888810f8e 0x432980550bf6 0x13c2fe803f0ade) (w 0x17ec053803e804b 0x9600080250f3e 0x1ed43cf8c39195d 0x1c40808882809f))) (q (q (w 0x138202ac001004a 0x1c4022805504ae 0x40278001004a 0x25940004025807e) (w 0x96012804590a2 0x20b2027c3e90001 0x9400088170732 0x9202ac661004b)) (q (w 0x195c01240578cc6 0x164003818e80b3 0x1e02b80011f02 0xfac215892f0a89) (w 0x218a02ece911d6a 0x2b5479987470c0a 0x40c44418df300e2 0x19f44219083210e)))) (q (q (q (w 0x1c02c818f0002 0x1540008f8100ae 0x1e7c6d08c0e800f 0x15e00380250f5e) (w 0x174c3a5808700e9 0x1ecc33187a11e66 0x943d780550cae 0x1c02b87a50002)) (q (w 0x9445d88370800f 0x15e090827504ee 0x3a42031cf610201 0x845f7407587d6) (w 0x78c21580990c92 0xae4095853f00ce 0x1400186a70b96 0x1d401680eb1086))) (q (q (w 0x30412d402184e6 0x84016cacb07d6 0x1841dd8b5510c6 0x235c014903120f6) (w 0x19941378f6107f6 0x23ac093800100e2 0x8645b80010b42 0x19fc3a3840b10c5)) (q (w 0x123c02e8f270956 0x3a6c1f585cb0422 0x225c1dd800100e2 0x9e4016405d9086) (w 0x35c43186050e8e 0x4038884300ba 0x198c2d088970776 0x199447588d70042))))))) (q (q (q (q (q (q (w 0x9444180011ec2 0x103402a8059000e 0x40402a80011ec2 0x1e00080551ec2) (w 0x1c010c67d0f69 0x43cf85fb031e 0x7b40fe4007800e 0x1da43028744804b)) (q (w 0x9b4108849a805b 0x73c038804d016e 0x5b444189270d3a 0x1c00680010cfa) (w 0x43188c71022a 0xbb400381890ca6 0x3e0420680011f02 0xf40c740558002))) (q (q (w 0x1c10285fb0082 0xf601f800100aa 0x13407580e112f1 0x19f43b388630f82) (w 0x198401e403f801a 0x13a41e1816c809b 0x32c01f40558676 0x1c02a818f0cfa)) (q (w 0x40268f61007a 0xfe14b8618807b 0x13c010c03d0041 0x271c048404d807a) (w 0xe8c32987b3094a 0x198401e87a5000e 0x84000803d0056 0x16e404384508043)))) (q (q (q (w 0x1ecc063874a8057 0xac23386f30f6a 0x1c1d18021009a 0x6dc1364007807a) (w 0x5f400f80828043 0x194c301402b82fe 0x1360348dd2807b 0xbb2027cfa50555)) (q (w 0x73411640558246 0x166101826d057e 0x37cc416901d1a4d 0x19f443188b700bb) (w 0x162c6b58075804e 0x63a03fc36d02a2 0x846e683d900ea 0x1c000824300fe))) (q (q (w 0x18203ac40d0ca6 0x1d4329858b00c6 0x195c00380550002 0x18c329829280c7) (w 0xc1436340638002 0xdb40a883e704f6 0x7ac11b80210696 0x104006800105da)) (q (w 0x1c0be817f003e 0x1c02a865700c6 0xa4c16088b080eb 0x1fe2f781f3016a) (w 0x1c000806300ea 0x84121840c80c7 0x9ec1984075800e 0x5441b680630103))))) (q (q (q (q (w 0x21603a8001000e 0x204072804d0305 0x844031800104f6 0x1c042800504da) (w 0x41ec808a809b 0x22c40038063010a 0x10ec28e4081809a 0x2b5c2e8849a810f)) (q (w 0x9c84d80871b9a 0x13443e88b10102 0x14000826d0422 0xbb40038063010a) (w 0x1ea026c00700aa 0xad402782ab00d2 0x1c000802904be 0x433e892710a2))) (q (q (w 0xa6176804d031e 0x14fc44084a510dd 0x1a9c1f5801d084a 0x1a400288430cc6) (w 0x25840c780f50306 0x1c01480f502f2 0x17a00ec04d00c6 0x15400e40298cc2)) (q (w 0x760008f81000e 0x1dc445a8c25116d 0x8a41f584f9160a 0x840a880b704aa) (w 0x411b81eb0696 0x7c034800d00c6 0x7402a817d02fe 0x18c1cb82ed000e)))) (q (q (q (w 0x29646838036809b 0x740038055009a 0x1c000801d00fe 0x218c04e882c803b) (w 0x5f433e81bf0696 0x1d40c7800702a2 0x1c1218020806f 0x19f402e88628043)) (q (w 0x1954329818f004e 0x72415f81fc809b 0x39479c8a1d0522 0x30342df804d1b9a) (w 0x9b405d80010d4e 0x1c8432a8037000a 0x1361768007003a 0x5e46e680d300b5))) (q (q (w 0x40435a404f804e 0x1a9c1f5804f00b7 0x1c000858b000a 0xdda026c04d006e) (w 0xbb2027c0271b1a 0xc0008059009a 0xde03c8037000a 0x37e4012404d8cc6)) (q (w 0xa415a81f701e2 0x16a012c6570002 0x3d40bc86a707d6 0x13412f8025000a) (w 0xbb401b80070002 0x94331825e800b 0x1403c4025800e 0x87c39b4005881a)))))) (q (q (q (q (q (w 0xeec02140298e8e 0x1c02a8004806f 0x10e1a587e8800b 0x194c4408fd100d5) (w 0x197c43784a50cc2 0x21cc7b086531102 0x1600080050bf6 0x13600381af0041)) (q (w 0x111c2ce803f0c91 0x2ec2df810f0236 0x2dc15582cb04aa 0x840158c7d02a2) (w 0x74000802504be 0x5f40bf801f001a 0x13a012c007000a 0x34000802102a2))) (q (q (w 0x140be817f003e 0x198401280070ca6 0x16fc22385a2804b 0xfe14b8255021e) (w 0xfc0478a951b55 0xb2c1f3811b0c92 0x6dc0208151016e 0x31f40a082112066)) (q (w 0x199413784990056 0x3400e8001004a 0x5fc00f80690746 0x76003800502fa) (w 0xfba012c04904d9 0x14000801d10a2 0x1542fd8b26803b 0x1c000801d0262)))) (q (q (q (w 0x1dc0bf4005800a 0x960128058803b 0x2b4a01fc6630099 0x13740e48abb0142) (w 0x2ec2df8067009b 0x5f463e814103fa 0xeac66381d70ad6 0x8455182550066)) (q (w 0x4002803f04be 0x97c000802b000e 0x5f2027c007007e 0x15615a81412066) (w 0x1c01f825f009e 0x11243298064809f 0x41768f811ec2 0xfe027803f000a))) (q (q (w 0x194c7e883851101 0xd2c17685fb1ec2 0x90c01f808304d2 0x13c00380010042) (w 0x1c5888054807f 0x1560db8140809f 0x8cc0c14059856a 0x31dc12685c70096)) (q (w 0x16405f82230496 0x20c0c1404b800e 0x13c025800b01e2 0x2e0038001007e) (w 0x3e047b0844906bd 0x1bc0418843031e 0x401082430022 0x7ec056814b02b2))))) (q (q (q (q (w 0xfe0058005000e 0x164025c0bf0465 0x2c159803f1bf2 0x2005c045000e) (w 0x2c00e80030056 0x840124003800e 0x5fc0a8817d01ca 0x2e00080071a0e)) (q (w 0x6643c240038006 0xe043298a950ec2 0x10400580690002 0x31f40a08211009e) (w 0x5fc00f80051622 0x86003800302fa 0xd9c2df84450099 0x1bc27b803300ce))) (q (q (w 0x66c0068001198e 0x2c4463e81410176 0x841f880b7000a 0x5f40bf801f009e) (w 0x9600580070006 0xce7c08c9700e5 0xa5c008811b00c9 0x940198449199a)) (q (w 0xfc410880bb0042 0x34000804f0282 0x2c4463e800b00d2 0x5f40bf801f000a) (w 0x2592001c0070006 0xe000800310a2 0x4041804b0485 0xc0be817f003e)))) (q (q (q (w 0x2001c045000e 0xc0918843007a 0x6dc5ca4005800e 0x21c2005c1250376) (w 0x1dec4408883179a 0x1c6c09789788023 0x16cc2fd8010803f 0x48c0988001000a)) (q (w 0x7a001c0070006 0x2a002c139024a 0xc23b40078246 0x4600186088017) (w 0xffa00fc0030471 0xc1440b40218006 0xc143cb40258eae 0x15c46b40338e96))) (q (q (w 0x32a40ec87611172 0x20b201ec65d163e 0x207c40e875100ae 0x1c432e8155007a) (w 0xdc434b8b36807b 0x21cc3ab8883121a 0xf60008f61007a 0xf43cb85a50f55)) (q (w 0xdc3b0403d8002 0x208a01bc001060a 0xdc40e875116aa 0xf401280331896) (w 0x221400f802713be 0xe1c3ba40258042 0x6aa019c82d00da 0xcc58f8b1d03b2)))))))) (q (q (q (q (q (q (w 0x3a0a01bcda90cba 0xc00080370472 0x277a01bc021004a 0x1eac0ec82e90472) (w 0x400180370f2e 0x2c62540378042 0x16947584037806e 0x11344ef83811896)) (q (w 0xdc00680230082 0xc0008021004a 0x3e92012c0030c12 0x40c1814100d2) (w 0xf60d383e6806f 0xfe67f844111c5 0x105c1a5867704fd 0x7d43b4404581b2))) (q (q (w 0x22b2022c0450ed6 0x43ae88b505f6 0x12c01e80448097 0x846c680271896) (w 0xf6012800b003e 0x2074415809f1059 0x9c01e80458ea2 0x2c00f80211ec2)) (q (w 0x364174403d8002 0x312c0008ce5184e 0x2c00f8021004e 0x3d840138045007a) (w 0x4005801f0042 0x40108f61031e 0x1163278286807b 0x7600e80ff02f9)))) (q (q (q (w 0x9e43a28a350905 0x1b1a025c3310002 0x1d24391835d04f2 0xa1c00e804b0ed6) (w 0x9c010806f0476 0xc00081230472 0x2c625803d004a 0x46d4803e803b)) (q (w 0xfc6d48764807f 0x3bcc7fd403f8002 0x4350827304f2 0x9c01f85af031e) (w 0x741ff8f61003e 0x312c01e80030002 0x1141f8401d8016 0xc09182370032))) (q (q (w 0x21c406488a6807f 0xe8c4248e590d02 0x1160008f61031e 0x1da43b283cf0ec1) (w 0x41d180450eae 0x7ec0568294808b 0x1a042248595199a 0x63c0d188491ff6)) (q (w 0x47b08025007a 0xffc7b085af008a 0xc000801d007e 0x76005803d004a) (w 0x312c00e80410065 0x109a00ec03d0016 0x14ec755818f006a 0x9c0058c4b12ca))))) (q (q (q (q (w 0x2592012c001003a 0x400e802503b6 0x7600880030472 0xc000883b031d) (w 0xce27e88d6804b 0x22c201ac2a305d5 0x1e946548cb71986 0xa4c107403d8526)) (q (w 0x154c18086dc807f 0x22fc01f8c0113e6 0x1ebc66887e1163a 0xfe00082930006) (w 0x3ec2022c5150125 0x9ec7ce8fd1060e 0x1e9201ec001007a 0x9c01f803d0166))) (q (q (w 0x2c01085a9003e 0x370c6dc84ac807b 0x207411c88171046 0x840018001007a) (w 0x12e4cc8c00807b 0x3f0c7ce82cd0c65 0x235418384a50512 0x13606d857d0772)) (q (w 0x326458f802f091d 0x10b402681d90776 0x1c403e844f0482 0x9c06d80011ec2) (w 0x123c34a8df2805f 0x22041b884a50c66 0x6c2fe802f1fa2 0xf400f802701b6)))) (q (q (q (w 0x14a017c0210016 0x406d802f1332 0x84005801f004e 0x63c04a86f0805f) (w 0x271c3d287b30f6a 0x9c0008f61005e 0xbe010800b003e 0x265c40b803b1045)) (q (w 0x7c013802f103a 0x136c00180011ec2 0xc304800b0042 0xee4918524805f) (w 0x5613d89230029 0x33942928e6718c5 0xe41d6403d8002 0x8400f8027007a))) (q (q (w 0x9201cc00b005e 0x44017803919ce 0x400a803e804b 0x27cc13c802c802b) (w 0x32f420781d91cce 0x40c00a86f30c0a 0x560008f61003a 0xd7430286ff0e59)) (q (w 0x54416806d0eea 0x7c013801d0002 0x2c01285a90042 0x33947338524802b) (w 0x400f80270036 0x2c001801507fe 0x205c6288cae8037 0x54000801b1036)))))) (q (q (q (q (q (w 0xd74379876c802b 0x1e7c5ff87110f5e 0x43938279003a 0x6c0ba8bd48037) (w 0x1ed4005801f004e 0x1eac0ec8025003a 0x543cb80031b4a 0x5600186090002)) (q (w 0x84654800b0095 0xe8c0208001032a 0x153c309401b802a 0x122c5b8863f089e) (w 0xa8c00180010c66 0x1eac0ec84e9122a 0x402080031b4a 0x2c59584a5138e))) (q (q (w 0x6c3d280150746 0x98475a8b168037 0xdcc4008cbb0856 0xe8c00080210702) (w 0x5401180110036 0x3ad42a140258006 0x15ac1ff88011976 0x642af88130856)) (q (w 0xe8c0008115008a 0x8c00e80110036 0x164a016c003002a 0xffc00080a51cb2) (w 0x6c00e86f3005a 0xc01180110082 0x61454f402d802a 0xbe0ec83a300e2)))) (q (q (q (w 0xb401786451001 0x10400d801d0002 0x5400180230022 0x1eac0ec8bd4805b) (w 0x1bcc012802d1b4a 0x8c00880410036 0xc0008015001a 0xc1c2b8400d803a)) (q (w 0x243406d80170cee 0x208a008c0011cc2 0x44412882d0cea 0x340018239004e) (w 0x3eda008c00b0042 0x400b82a30042 0x20ec00684e30f2e 0x443d980030002))) (q (q (w 0x3600186090016 0x37341008b110e09 0x2c4410440118316 0x37c0db4005800a) (w 0x39c00e80370282 0x3cf459a40158006 0x6e00b8fe9056e 0x52008c0110039)) (q (w 0x746e68123206e 0x2c440738054802b 0x5446e68003000e 0x40dc1044023803a) (w 0x373400180010246 0x3ae40024025803a 0xc0008023004a 0x34002c01d1b9a))))) (q (q (q (q (w 0xb67498524804b 0x409181450055 0xbe012800d0006 0xde7b0821f008d) (w 0x88a016c02d1ff5 0x4c401584990c5e 0x9c030802f006e 0x340018477003e)) (q (w 0x7e0108001004a 0x95402880430319 0xc09186391a3a 0x4012800b001a) (w 0x7c00d801f002e 0x63c00080210016 0x6e01080011ec2 0x34c02480350281))) (q (q (w 0x7640be802b02fe 0x1a6469480410262 0x401080250036 0x2ffc440401b801a) (w 0x1a00fc8d511c6 0x5440c0817f01ca 0xec0584007803a 0x4008827b002a)) (q (w 0x41e2008c00d0036 0x31dc4f781c71436 0xac2af80e50446 0x8dc08c801902fa) (w 0xc0008123198e 0x56006801b003a 0x2b5c00a802d0161 0x47b088570022)))) (q (q (q (w 0x4600d80210016 0x2c43e48a9f11a9 0x1c034802904f2 0x2c00887ad0046) (w 0x6c00080211ec2 0x15c2008c01d001a 0xcc00b81db151e 0xc000847710ae)) (q (w 0xc200ac0210022 0x4475580150f5a 0x4600e801b0002 0x20c125834b06d5) (w 0x345c39e40158002 0x5e3a08a350e66 0x1e243c28bff0ef5 0x5e00b83a3033a))) (q (w 0x46408282ef01a9 0x5c20c40198002 0xc1c00f40178746 0xacc07280151f06) (w 0xe8c003800b002e 0x2b5c010801d0082 0x40068011000a 0xf))))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,1589294),(1,1589363),(2,13020422289),(3,131957167505590),(6,1589406),(8,13020610592),(12,579423948543458981577199829025),(13,15033974966),(14,1589400),(24,15705260142),(130,85771571658785),(133,981870490338148385),(148,1925315),(199,999534),(207,7651319855),(271,8389509211),(772,1499250),(873,1053922586415644795),(889,1085491218274820249),(982,1085491219952844953),(1984,16107036719)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2576342 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (w 0x3e0400380190061 0x6c00880050002 0x87c0854007801a 0x1eb40088005020a) (w 0x1c0cf801d0de6 0xc000800d0036 0x24000c0030c12 0x1600780008007)) (q (w 0x2003c0130001 0xc36980098252 0x17cc0c78005000e 0x4425800910be) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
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
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  intro h32 h80 h95 h96 h103 h123 h125 h126 h128 h143
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2576342 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4026,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1000 82),(R u34 Z1916 34),Z2869⟩,⟨⟨(R Z348 u103 103),(R Z4112 u103 103),(R Z348 u103 103),(R Z348 u103 103)⟩,(R u32 Z1197 32),(R u98 Z2160 98),(R u63 Z3127 63)⟩,⟨Z564,(R u32 Z1395 32),Z2341,Z3641⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u32 Z1620 32),(R u123 Z2629 123),Z3952⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4043,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1058,Z1970,Z2922⟩,⟨⟨Z406,Z4128,Z406,Z406⟩,(R Z1234 u96 96),Z2226,(R Z3200 u190 190)⟩,⟨(R Z617 u80 80),(R Z1442 u96 96),(R u63 Z2385 63),Z3868⟩,⟨(R u32 Z793 32),(R u34 (R Z1729 u2 2) 34),Z2691,Z3970⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4061,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1103 82),Z2053,Z2966⟩,⟨⟨Z459,Z4146,Z459,Z459⟩,Z1286,Z2256,(R u63 Z3267 63)⟩,⟨Z657,(R (R Z1495 u95 95) u125 125),(R Z2460 u176 176),Z3914⟩,⟨(R u82 Z901 82),Z1782,Z2745,Z3990⟩⟩,⟨⟨⟨Z289,Z4096,Z289,Z289⟩,Z1156,Z2102,(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z541,Z4162,Z541,Z541⟩,Z1337,(R Z2299 u173 173),Z3496⟩,⟨Z715,Z1532,(R u34 (R u18 Z2557 18) 34),Z3934⟩,⟨Z950,(R u98 Z1838 98),(R Z2800 u126 126),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4030,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1010 82),(R u98 Z1932 98),(R Z2884 u184 184)⟩,⟨⟨Z383,Z4116,Z383,Z383⟩,Z1205,Z2183,(R u63 Z3137 63)⟩,⟨Z594,Z1404,Z2345,Z3794⟩,⟨(R u32 Z780 32),(R (R u32 Z1630 32) u160 160),(R Z2643 u119 119),Z3957⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4047,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1069,(R Z1984 u167 167),(R (R Z2934 u59 59) u185 185)⟩,⟨⟨(R u1 Z426 1),(R Z4132 u126 126),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1248,Z2231,(R u63 Z3234 63)⟩,⟨Z628,Z1452,(R u63 Z2394 63),Z3899⟩,⟨(R u32 Z797 32),(R u98 Z1735 98),Z2700,Z3974⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4079 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1115 82),Z2057,Z2989⟩,⟨⟨Z497,Z4150,Z497,Z497⟩,(R u18 Z1299 18),Z2261,(R u63 (R u32 Z3271 32) 63)⟩,⟨Z663,(R (R Z1499 u95 95) u125 125),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3918⟩,⟨(R u82 Z907 82),Z1799,(R Z2751 u125 125),(R Z3994 u103 103)⟩⟩,⟨⟨⟨Z300,Z4100,Z300,Z300⟩,(R Z1176 u95 95),Z2114,Z3085⟩,⟨⟨Z545,(R Z4166 u126 126),Z545,Z545⟩,(R (R Z1366 u59 59) u155 155),Z2309,Z3524⟩,⟨(R Z719 u80 80),(R u63 (R u32 Z1557 32) 63),(R u98 (R u82 Z2583 82) 98),Z3938⟩,⟨Z962,Z1850,(R u63 Z2808 63),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4034,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1023,(R u98 Z1942 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z395,Z4120,Z395,Z395⟩,Z1215,(R (R Z2196 u59 59) u171 171),Z3149⟩,⟨Z606,(R u32 Z1413 32),Z2359,Z3816⟩,⟨(R u32 Z785 32),(R u34 (R u1 Z1663 1) 34),Z2656,Z3961⟩⟩,⟨⟨⟨Z184,(R Z4053 u103 103),Z184,Z184⟩,Z1075,Z2017,(R u123 Z2941 123)⟩,⟨⟨(R u65 Z441 65),Z4137,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1267,Z2240,(R u63 Z3239 63)⟩,⟨Z647,(R Z1470 u157 157),(R u63 Z2401 63),Z3905⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1740 98),Z2708,Z3978⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4083,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1126,Z2067,(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨(R Z510 u66 66),Z4154,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1319 82),Z2267,Z3324⟩,⟨Z669,(R u32 Z1503 32),Z2499,Z3923⟩,⟨(R u82 Z914 82),(R u34 Z1811 34),Z2761,Z3998⟩⟩,⟨⟨⟨Z320,(R Z4104 u103 103),Z320,Z320⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2131 34),(R (R Z3092 u59 59) u188 188)⟩,⟨Z550,(R u123 Z1371 123),(R Z2324 u111 111),Z3559⟩,⟨(R Z723 u80 80),(R u63 Z1566 63),Z2604,Z3942⟩,⟨Z970,Z1887,(R u63 Z2817 63),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4039,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1051,(R u98 Z1949 98),(R Z2911 u128 128)⟩,⟨⟨Z402,Z4124,Z402,Z402⟩,(R Z1229 u96 96),(R u123 Z2212 123),Z3194⟩,⟨(R Z613 u80 80),Z1429,Z2370,Z3848⟩,⟨(R u32 Z789 32),(R u98 (R u65 Z1689 65) 98),Z2673,Z3965⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4057,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1087 18),Z2025,(R u123 Z2954 123)⟩,⟨⟨(R u65 Z449 65),Z4141,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1277,Z2252,(R u63 Z3246 63)⟩,⟨Z652,Z1479,Z2453,Z3909⟩,⟨(R u82 (R u65 Z864 65) 82),Z1751,(R Z2724 u181 181),Z3983⟩⟩,⟨⟨⟨Z277,Z4090,Z277,Z277⟩,(R Z1151 u151 151),Z2091,(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z522,Z4158,Z522,Z522⟩,(R u82 Z1328 82),Z2273,Z3489⟩,⟨Z702,(R u32 Z1513 32),Z2538,Z3929⟩,⟨Z935,(R u98 Z1828 98),Z2776,Z4004⟩⟩,⟨⟨⟨Z332,(R Z4108 u103 103),Z332,Z332⟩,(R u32 Z1190 32),(R u98 Z2152 98),(R u123 Z3105 123)⟩,⟨Z557,(R u123 Z1382 123),Z2329,Z3632⟩,⟨(R (R Z771 u80 80) u95 95),(R u63 Z1572 63),(R (R Z2620 u59 59) u179 179),Z3948⟩,⟨(R u18 Z985 18),(R Z1900 u103 103),(R u63 Z2824 63),(R Z4022 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4027,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1007 82),(R u34 Z1917 34),(R Z2880 u184 184)⟩,⟨⟨(R Z349 u103 103),(R (R Z4113 u103 103) u126 126),(R Z349 u103 103),(R Z349 u103 103)⟩,(R u32 Z1199 32),(R u98 Z2161 98),(R u63 Z3128 63)⟩,⟨Z565,(R u32 Z1399 32),Z2342,Z3697⟩,⟨(R (R Z776 u95 95) u111 111),(R u32 Z1623 32),(R u123 Z2634 123),Z3954⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4044,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1063,(R Z1979 u167 167),Z2931⟩,⟨⟨(R u1 Z417 1),Z4129,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1235,Z2228,(R Z3201 u190 190)⟩,⟨Z618,(R Z1443 u96 96),(R u63 Z2388 63),Z3895⟩,⟨(R u32 Z794 32),(R u98 Z1730 98),Z2692,Z3971⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4062,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1107 82),Z2054,Z2969⟩,⟨⟨Z486,Z4147,Z486,Z486⟩,Z1288,Z2257,(R u63 (R u32 Z3268 32) 63)⟩,⟨Z658,(R (R Z1496 u95 95) u125 125),Z2472,Z3915⟩,⟨(R u82 Z902 82),(R Z1793 u103 103),(R (R Z2747 u119 119) u125 125),Z3991⟩⟩,⟨⟨⟨Z293,Z4097,Z293,Z293⟩,Z1158,Z2103,(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z542,Z4163,Z542,Z542⟩,Z1341,(R Z2300 u173 173),Z3498⟩,⟨Z716,Z1534,(R u34 (R u18 Z2560 18) 34),Z3935⟩,⟨Z951,(R u98 Z1839 98),(R Z2801 u126 126),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4031,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1011 82),(R u98 Z1936 98),Z2897⟩,⟨⟨Z386,Z4117,Z386,Z386⟩,Z1211,(R (R Z2191 u59 59) u171 171),(R u63 Z3138 63)⟩,⟨Z595,(R u32 Z1406 32),Z2349,Z3799⟩,⟨Z781,(R (R u32 Z1631 32) u160 160),Z2647,Z3958⟩⟩,⟨⟨⟨Z139,Z4048,Z139,Z139⟩,Z1070,Z2011,(R (R Z2935 u59 59) u185 185)⟩,⟨⟨(R u65 Z434 65),Z4134,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1256,Z2233,(R u63 Z3235 63)⟩,⟨Z634,Z1453,(R u63 Z2396 63),Z3900⟩,⟨Z830,(R u98 Z1736 98),Z2701,Z3975⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4080 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1119 82),(R Z2059 u103 103),Z2990⟩,⟨⟨Z498,(R Z4151 u126 126),Z498,Z498⟩,(R u18 Z1302 18),Z2262,(R u63 Z3272 63)⟩,⟨Z664,Z1500,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3919⟩,⟨(R u82 Z909 82),(R u34 Z1800 34),(R (R Z2752 u119 119) u125 125),Z3995⟩⟩,⟨⟨⟨Z308,(R Z4101 u126 126),Z308,Z308⟩,(R (R Z1177 u95 95) u119 119),Z2115,Z3086⟩,⟨⟨Z546,(R Z4167 u126 126),Z546,Z546⟩,(R (R Z1367 u59 59) u155 155),Z2311,Z3546⟩,⟨(R Z720 u80 80),(R u63 (R u32 Z1560 32) 63),(R u98 (R u82 Z2586 82) 98),(R Z3939 u126 126)⟩,⟨Z964,Z1852,(R u63 Z2811 63),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4036,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1032,(R u98 Z1943 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z398,Z4121,Z398,Z398⟩,Z1218,(R u123 Z2199 123),Z3183⟩,⟨Z607,Z1423,Z2362,Z3817⟩,⟨Z786,(R u34 (R u1 Z1666 1) 34),Z2664,Z3962⟩⟩,⟨⟨⟨Z185,Z4054,Z185,Z185⟩,Z1076,Z2019,(R u123 Z2942 123)⟩,⟨⟨(R u65 Z443 65),Z4138,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1268,Z2241,(R u63 Z3240 63)⟩,⟨Z648,(R Z1471 u157 157),(R u63 Z2402 63),(R Z3906 u103 103)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1742 98),Z2713,Z3979⟩⟩,⟨⟨⟨Z244,Z4084,Z244,Z244⟩,Z1129,Z2070,(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨Z512,Z4155,Z512,Z512⟩,(R u82 Z1322 82),Z2268,Z3325⟩,⟨Z671,(R u32 Z1504 32),Z2513,Z3924⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1813 34),Z2762,Z3999⟩⟩,⟨⟨⟨Z328,(R Z4105 u103 103),Z328,Z328⟩,Z1182,(R u34 Z2132 34),(R (R Z3093 u59 59) u188 188)⟩,⟨Z551,Z1375,(R (R Z2325 u111 111) u125 125),Z3561⟩,⟨Z724,(R u63 Z1568 63),(R (R Z2615 u59 59) u179 179),Z3943⟩,⟨(R u18 Z971 18),Z1888,(R u63 Z2820 63),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4040,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1052,(R u98 Z1950 98),Z2912⟩,⟨⟨(R Z403 u80 80),Z4125,(R Z403 u80 80),(R Z403 u80 80)⟩,(R Z1230 u96 96),(R Z2218 u111 111),Z3197⟩,⟨(R Z614 u80 80),Z1430,(R Z2376 u126 126),Z3854⟩,⟨Z790,(R u98 (R u65 Z1692 65) 98),Z2678,Z3967⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4058,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u18 Z1088 18),Z2031,Z2958⟩,⟨⟨(R u65 Z450 65),Z4142,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1280,Z2253,(R (R u63 (R Z3247 u59 59) 63) u191 191)⟩,⟨Z653,Z1481,(R Z2456 u176 176),Z3911⟩,⟨(R u82 (R u65 Z866 65) 82),Z1763,(R Z2726 u181 181),Z3984⟩⟩,⟨⟨⟨Z282,Z4091,Z282,Z282⟩,(R Z1153 u151 151),Z2094,(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z531,Z4159,Z531,Z531⟩,(R u82 Z1329 82),Z2276,Z3491⟩,⟨Z703,(R u32 Z1515 32),Z2539,Z3930⟩,⟨Z940,(R u98 Z1829 98),Z2779,Z4005⟩⟩,⟨⟨⟨Z334,(R Z4109 u103 103),Z334,Z334⟩,(R u32 Z1191 32),(R u98 Z2154 98),(R Z3123 u128 128)⟩,⟨Z558,(R u123 Z1383 123),Z2332,Z3633⟩,⟨(R (R Z772 u80 80) u111 111),(R u63 Z1573 63),Z2623,(R Z3949 u103 103)⟩,⟨(R u82 Z997 82),(R Z1901 u103 103),(R u63 Z2826 63),Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4028,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1008 82),(R u34 Z1918 34),(R Z2881 u184 184)⟩,⟨⟨Z353,Z4114,Z353,Z353⟩,(R u32 Z1200 32),Z2166,(R u63 Z3135 63)⟩,⟨(R Z588 u140 140),(R u32 Z1400 32),Z2343,Z3756⟩,⟨Z778,(R (R u32 Z1628 32) u160 160),(R u123 Z2635 123),Z3955⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4045,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1064,(R Z1982 u167 167),Z2932⟩,⟨⟨(R u1 Z420 1),Z4130,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1239,Z2229,(R Z3203 u190 190)⟩,⟨Z621,(R Z1445 u96 96),(R u63 Z2390 63),Z3896⟩,⟨Z795,(R u98 Z1731 98),Z2697,Z3972⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4063,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1109 82),Z2055,Z2977⟩,⟨⟨Z488,Z4148,Z488,Z488⟩,(R u18 Z1293 18),Z2258,(R u63 Z3269 63)⟩,⟨Z659,(R (R Z1497 u95 95) u125 125),(R (R Z2482 u111 111) u128 128),Z3916⟩,⟨(R u82 Z903 82),(R Z1794 u103 103),(R (R Z2748 u119 119) u125 125),Z3992⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4098,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1161,Z2109,(R u123 Z3068 123)⟩,⟨⟨Z543,(R Z4164 u126 126),Z543,Z543⟩,(R (R Z1363 u59 59) u155 155),(R Z2302 u173 173),Z3500⟩,⟨Z717,(R (R Z1548 u96 96) u126 126),(R u34 (R u18 Z2561 18) 34),Z3936⟩,⟨Z960,(R u98 Z1840 98),(R Z2804 u126 126),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4032,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1012 82),(R u98 Z1937 98),Z2898⟩,⟨⟨Z389,Z4118,Z389,Z389⟩,Z1212,(R (R Z2193 u59 59) u171 171),(R u63 Z3139 63)⟩,⟨Z599,(R u32 Z1407 32),Z2356,Z3800⟩,⟨(R u32 Z783 32),(R (R u32 Z1632 32) u160 160),Z2652,Z3959⟩⟩,⟨⟨⟨Z172,(R Z4049 u126 126),Z172,Z172⟩,Z1072,Z2013,(R (R Z2938 u59 59) u185 185)⟩,⟨⟨(R u65 Z437 65),Z4135,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1260,Z2235,(R u63 Z3236 63)⟩,⟨Z645,Z1454,(R u63 Z2398 63),Z3901⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1737 98),Z2703,Z3976⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4081,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1120 82),(R Z2060 u103 103),(R Z3013 u126 126)⟩,⟨⟨Z504,(R Z4152 u126 126),Z504,Z504⟩,(R u18 Z1306 18),Z2265,(R u63 (R u32 Z3273 32) 63)⟩,⟨Z665,(R u32 Z1501 32),(R (R Z2487 u80 80) u128 128),Z3921⟩,⟨(R u82 Z910 82),(R u34 Z1801 34),Z2753,Z3996⟩⟩,⟨⟨⟨Z309,(R Z4102 u126 126),Z309,Z309⟩,(R (R Z1179 u95 95) u119 119),Z2117,Z3087⟩,⟨Z547,Z1369,Z2320,Z3547⟩,⟨(R Z721 u80 80),(R u63 (R u32 Z1562 32) 63),(R u98 (R u82 Z2587 82) 98),Z3940⟩,⟨Z966,Z1866,(R u63 Z2814 63),(R Z4015 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4037,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1038,(R u98 Z1944 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R Z400 u80 80),Z4122,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1224,Z2200,Z3184⟩,⟨Z611,Z1424,Z2364,Z3823⟩,⟨(R u32 Z787 32),(R u34 (R u1 Z1668 1) 34),Z2665,Z3963⟩⟩,⟨⟨⟨Z186,Z4055,Z186,Z186⟩,(R u18 Z1077 18),Z2020,(R u123 Z2952 123)⟩,⟨⟨(R u65 Z446 65),Z4139,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1273,Z2242,(R u63 Z3244 63)⟩,⟨Z650,(R Z1473 u157 157),Z2435,Z3907⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 (R Z1745 u66 66) 98),(R Z2721 u181 181),(R Z3980 u126 126)⟩⟩,⟨⟨⟨Z275,Z4086,Z275,Z275⟩,Z1136,Z2076,(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z518,Z4156,Z518,Z518⟩,(R u82 Z1323 82),Z2269,Z3328⟩,⟨(R Z694 u142 142),Z1510,Z2525,Z3927⟩,⟨Z917,(R u98 Z1826 98),Z2767,Z4000⟩⟩,⟨⟨⟨Z329,(R Z4106 u103 103),Z329,Z329⟩,(R u32 Z1184 32),(R u98 Z2145 98),(R (R Z3094 u59 59) u188 188)⟩,⟨Z555,(R u123 Z1376 123),(R (R Z2326 u111 111) u125 125),Z3602⟩,⟨Z726,(R u63 Z1569 63),(R (R Z2616 u59 59) u179 179),Z3944⟩,⟨(R u18 Z981 18),Z1898,(R u63 Z2821 63),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4041,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1053,Z1961,Z2919⟩,⟨⟨(R Z404 u80 80),Z4126,(R Z404 u80 80),(R Z404 u80 80)⟩,(R Z1232 u96 96),Z2223,(R Z3198 u190 190)⟩,⟨Z615,Z1436,(R Z2380 u126 126),Z3865⟩,⟨(R u32 Z791 32),(R u98 (R u65 Z1694 65) 98),Z2679,Z3968⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4059,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1089 18),Z2051,(R Z2963 u125 125)⟩,⟨⟨(R u65 Z452 65),Z4144,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1283,Z2254,(R u63 Z3265 63)⟩,⟨Z654,Z1490,(R Z2458 u176 176),Z3912⟩,⟨(R u18 Z894 18),Z1780,Z2732,Z3985⟩⟩,⟨⟨⟨Z287,Z4092,Z287,Z287⟩,(R Z1154 u151 151),Z2096,(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z532,Z4160,Z532,Z532⟩,(R u82 Z1331 82),Z2283,Z3493⟩,⟨Z704,(R u32 Z1516 32),Z2541,Z3931⟩,⟨Z948,(R u98 Z1836 98),Z2782,Z4006⟩⟩,⟨⟨⟨Z340,(R Z4110 u103 103),Z340,Z340⟩,Z1192,(R u98 Z2157 98),(R u63 Z3125 63)⟩,⟨Z560,(R Z1388 u95 95),Z2333,Z3635⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u32 Z1607 32),Z2624,Z3950⟩,⟨(R u82 Z998 82),(R Z1904 u103 103),Z2859,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4029,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1009 82),(R u34 Z1922 34),(R Z2883 u184 184)⟩,⟨⟨Z380,Z4115,Z380,Z380⟩,(R u32 Z1202 32),Z2170,(R u63 Z3136 63)⟩,⟨Z593,(R u32 Z1401 32),Z2344,Z3765⟩,⟨Z779,(R (R u32 Z1629 32) u160 160),(R u123 Z2640 123),Z3956⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4046,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1065,(R Z1983 u167 167),(R (R Z2933 u59 59) u185 185)⟩,⟨⟨(R u1 Z421 1),Z4131,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1242,Z2230,(R u63 Z3232 63)⟩,⟨Z622,Z1447,(R u63 Z2392 63),Z3897⟩,⟨(R u32 Z796 32),(R u98 Z1732 98),Z2699,Z3973⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4064 u126 126),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1113 82),Z2056,Z2978⟩,⟨⟨Z489,Z4149,Z489,Z489⟩,(R u18 Z1297 18),Z2259,(R u63 Z3270 63)⟩,⟨Z660,(R Z1498 u125 125),(R (R (R Z2484 u80 80) u111 111) u128 128),(R Z3917 u126 126)⟩,⟨(R u82 Z906 82),(R Z1795 u103 103),(R (R Z2750 u119 119) u125 125),(R Z3993 u103 103)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4099,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1167,Z2112,Z3071⟩,⟨⟨Z544,Z4165,Z544,Z544⟩,(R (R Z1364 u59 59) u155 155),Z2307,Z3521⟩,⟨(R Z718 u80 80),(R (R Z1552 u96 96) u126 126),(R u98 (R u82 Z2577 82) 98),Z3937⟩,⟨Z961,(R u98 Z1841 98),(R Z2805 u126 126),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4033 u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1021,(R u98 Z1938 98),Z2901⟩,⟨⟨Z392,Z4119,Z392,Z392⟩,Z1214,(R (R Z2195 u59 59) u171 171),(R u63 Z3140 63)⟩,⟨Z601,(R u32 Z1412 32),Z2357,Z3813⟩,⟨Z784,Z1659,Z2655,(R Z3960 u126 126)⟩⟩,⟨⟨⟨Z176,Z4052,Z176,Z176⟩,Z1074,Z2016,(R u123 Z2940 123)⟩,⟨⟨(R u65 Z440 65),Z4136,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1262,Z2236,(R u63 Z3238 63)⟩,⟨Z646,(R Z1469 u157 157),(R u63 Z2399 63),Z3902⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1739 98),Z2706,Z3977⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4082,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1121 82),Z2064,(R Z3017 u126 126)⟩,⟨⟨(R Z509 u66 66),Z4153,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1316 82),Z2266,(R u63 (R u32 Z3274 32) 63)⟩,⟨Z666,(R u32 Z1502 32),Z2488,Z3922⟩,⟨(R u82 Z912 82),(R u34 Z1810 34),Z2755,Z3997⟩⟩,⟨⟨⟨Z310,(R Z4103 u103 103),Z310,Z310⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2128 34),Z3091⟩,⟨Z548,Z1370,(R (R Z2323 u111 111) u125 125),Z3553⟩,⟨Z722,(R u63 (R u32 Z1563 32) 63),Z2594,Z3941⟩,⟨Z967,Z1886,(R u63 Z2815 63),(R Z4016 u126 126)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4038 u103 103),Z88,Z88⟩,Z1046,(R u98 Z1948 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R Z401 u80 80),(R Z4123 u126 126),(R Z401 u80 80),(R Z401 u80 80)⟩,Z1227,(R u123 Z2206 123),Z3187⟩,⟨(R Z612 u80 80),Z1428,Z2368,Z3847⟩,⟨Z788,(R u34 (R u1 Z1669 1) 34),Z2670,Z3964⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4056,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1083 18),Z2021,(R u123 Z2953 123)⟩,⟨⟨(R u65 Z447 65),(R Z4140 u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1274,Z2250,(R u63 Z3245 63)⟩,⟨Z651,Z1478,Z2448,Z3908⟩,⟨(R u82 (R u65 Z862 65) 82),Z1746,(R Z2722 u181 181),Z3982⟩⟩,⟨⟨⟨Z276,Z4088,Z276,Z276⟩,Z1139,Z2089,(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z519,(R Z4157 u126 126),Z519,Z519⟩,(R u82 Z1325 82),Z2270,Z3488⟩,⟨(R Z695 u142 142),(R u32 Z1512 32),Z2537,(R Z3928 u103 103)⟩,⟨Z926,(R u98 Z1827 98),Z2768,Z4002⟩⟩,⟨⟨⟨Z331,(R Z4107 u103 103),Z331,Z331⟩,(R u32 Z1187 32),(R u98 Z2148 98),(R (R Z3096 u59 59) u188 188)⟩,⟨Z556,Z1381,(R (R Z2328 u111 111) u125 125),Z3613⟩,⟨Z761,(R u63 Z1571 63),(R (R Z2619 u59 59) u179 179),Z3945⟩,⟨(R u18 Z983 18),(R Z1899 u103 103),(R u63 Z2823 63),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4042,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1057,Z1964,Z2920⟩,⟨⟨(R Z405 u80 80),Z4127,(R Z405 u80 80),(R Z405 u80 80)⟩,(R Z1233 u96 96),Z2224,(R Z3199 u190 190)⟩,⟨(R Z616 u80 80),Z1440,(R Z2381 u126 126),Z3866⟩,⟨Z792,(R u98 (R u65 Z1695 65) 98),Z2680,(R Z3969 u103 103)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4060,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1094 18),Z2052,Z2965⟩,⟨⟨Z455,Z4145,Z455,Z455⟩,Z1285,Z2255,(R u63 Z3266 63)⟩,⟨Z656,(R Z1494 u95 95),(R Z2459 u176 176),Z3913⟩,⟨(R u18 (R Z900 u2 2) 18),Z1781,Z2736,Z3986⟩⟩,⟨⟨⟨Z288,Z4094,Z288,Z288⟩,(R Z1155 u151 151),Z2097,(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z539,(R Z4161 u126 126),Z539,Z539⟩,(R u82 Z1332 82),(R Z2297 u173 173),Z3495⟩,⟨Z707,Z1525,(R u34 (R u18 Z2551 18) 34),Z3933⟩,⟨Z949,(R u98 Z1837 98),Z2783,Z4008⟩⟩,⟨⟨⟨Z343,(R Z4111 u103 103),Z343,Z343⟩,(R u32 Z1196 32),(R u98 Z2158 98),(R u63 Z3126 63)⟩,⟨Z562,Z1394,Z2339,Z3639⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u32 Z1617 32),(R u123 Z2628 123),Z3951⟩,⟨(R u82 Z999 82),(R u34 Z1910 34),Z2863,Z4025⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
