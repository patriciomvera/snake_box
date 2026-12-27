import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2573325 : Store4 := (node (node (node (node (node (lf 17314234378) (lf 14832738507) (lf 17314234378) (lf 17314234378)) (node (lf 10805813401) (lf 121510733389981) (lf 10805813401) (lf 10805813401)) (node (lf 62126769446929) (lf 549502383035138098) (lf 62126769446929) (lf 62126769446929)) (node (lf 103366643826858) (lf 131951865233436) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 11745239183) (lf 132505178595529) (lf 11745239183) (lf 11745239183)) (node (lf 127005338443943) (lf 1908841) (lf 127005338443943) (lf 127005338443943)) (node (lf 133603213631667) (lf 16711884985) (lf 133603213631667) (lf 133603213631667)) (node (lf 4362592303) (lf 126456051843126) (lf 4362592303) (lf 4362592303))) (node (node (lf 14429659287) (lf 14295916693) (lf 14429659287) (lf 14429659287)) (node (lf 15637749897) (lf 129758144512202) (lf 15637749897) (lf 15637749897)) (node (lf 101717107957927) (lf 2040049) (lf 101717107957927) (lf 101717107957927)) (node (lf 869298094524989600) (lf 128655746220096) (lf 869298094524989600) (lf 869298094524989600))) (node (node (lf 14698127515) (lf 136903762043081) (lf 14698127515) (lf 14698127515)) (node (lf 15906250925) (lf 7449960495) (lf 15906250925) (lf 15906250925)) (node (lf 136901614297269) (lf 131951059927056) (lf 136901614297269) (lf 136901614297269)) (node (lf 14027399367) (lf 133055537627226) (lf 14027399367) (lf 14027399367)))) (node (node (node (lf 1368207) (lf 15906611405) (lf 1368207) (lf 1368207)) (node (lf 12953329817) (lf 1859683) (lf 12953329817) (lf 12953329817)) (node (lf 97318524493969) (lf 134156727763122) (lf 97318524493969) (lf 97318524493969)) (node (lf 1548349) (lf 113261375242286) (lf 1548349) (lf 1548349))) (node (node (lf 1695887) (lf 63228026216531) (lf 1695887) (lf 1695887)) (node (lf 12282355879) (lf 132506789404841) (lf 12282355879) (lf 12282355879)) (node (lf 12416622771) (lf 1007675) (lf 12416622771) (lf 12416622771)) (node (lf 292768064666533920) (lf 105565599039546) (lf 292768064666533920) (lf 292768064666533920))) (node (node (lf 1761431) (lf 1761367) (lf 1761431) (lf 1761431)) (node (lf 58827831894059) (lf 129207784521898) (lf 58827831894059) (lf 58827831894059)) (node (lf 101167352135830) (lf 3162371) (lf 101167352135830) (lf 101167352135830)) (node (lf 14228750536) (lf 1687630) (lf 14228750536) (lf 14228750536))) (node (node (lf 10805797007) (lf 1794139) (lf 10805797007) (lf 10805797007)) (node (lf 4058562945784431853582) (lf 1974385) (lf 4058562945784431853582) (lf 4058562945784431853582)) (node (lf 136901614297257) (lf 113259898847256) (lf 136901614297257) (lf 136901614297257)) (node (lf 15638077641) (lf 1966192) (lf 15638077641) (lf 15638077641)))) (node (node (node (lf 1630375) (lf 114363102478534) (lf 1630375) (lf 1630375)) (node (lf 1417385) (lf 16242229475) (lf 1417385) (lf 1417385)) (node (lf 132503030849681) (lf 136355885252788) (lf 132503030849681) (lf 132503030849681)) (node (lf 4362575901) (lf 126455514972206) (lf 4362575901) (lf 4362575901))) (node (node (lf 114910844559497) (lf 133605361377491) (lf 114910844559497) (lf 114910844559497)) (node (lf 7046832169) (lf 1117024664621465768) (lf 7046832169) (lf 7046832169)) (node (lf 16443187381) (lf 67077457805372) (lf 16443187381) (lf 16443187381)) (node (lf 12953559225) (lf 126456320278586) (lf 12953559225) (lf 12953559225))) (node (node (lf 6789122479188201341064) (lf 118761685926086) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 129205167055019) (lf 130307900154029) (lf 129205167055019) (lf 129205167055019)) (node (lf 35737953558581) (lf 3309861) (lf 35737953558581) (lf 35737953558581)) (node (lf 13893181639) (lf 133054732320846) (lf 13893181639) (lf 13893181639))) (node (node (lf 10738679950) (lf 4501428942383386017818) (lf 10738679950) (lf 10738679950)) (node (lf 96768768688294) (lf 508967238012370992) (lf 96768768688294) (lf 96768768688294)) (node (lf 1531963) (lf 128653061865496) (lf 1531963) (lf 1531963)) (node (lf 58829979639883) (lf 131956831289446) (lf 58829979639883) (lf 58829979639883)))) (node (node (node (lf 900812294652559497) (lf 113813011087502) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1368103) (lf 127558852821190) (lf 1368103) (lf 1368103)) (node (lf 63225878470707) (lf 66527433523256) (lf 63225878470707) (lf 63225878470707)) (node (lf 106115557187757) (lf 102266795671606) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 1237015) (lf 133055538446547) (lf 1237015) (lf 1237015)) (node (lf 12416589993) (lf 1925227) (lf 12416589993) (lf 12416589993)) (node (lf 279253966913945638) (lf 909407) (lf 279253966913945638) (lf 279253966913945638)) (node (lf 106115288670369) (lf 136351925076026) (lf 106115288670369) (lf 106115288670369))) (node (node (lf 50031738724379) (lf 1777753) (lf 50031738724379) (lf 50031738724379)) (node (lf 11879686315) (lf 7584211023) (lf 11879686315) (lf 11879686315)) (node (lf 66524279136281) (lf 105562780467216) (lf 66524279136281) (lf 66524279136281)) (node (lf 127008023109831) (lf 1785946) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 18143888220177) (lf 120960977551514) (lf 18143888220177) (lf 18143888220177)) (node (lf 1450033) (lf 16174948529) (lf 1450033) (lf 1450033)) (node (lf 4501284809600976371738) (lf 100066027552796) (lf 4501284809600976371738) (lf 4501284809600976371738)) (node (lf 119860593524939) (lf 133056611369066) (lf 119860593524939) (lf 119860593524939))))) (node (node (node (node (lf 1171593) (lf 15906480331) (lf 1171593) (lf 1171593)) (node (lf 10805813393) (lf 6376087639) (lf 10805813393) (lf 10805813393)) (node (lf 106114751783085) (lf 133605898215603) (lf 106114751783085) (lf 106114751783085)) (node (lf 103366643826842) (lf 100067235512366) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 13892722831) (lf 132505178595473) (lf 13892722831) (lf 13892722831)) (node (lf 12282306727) (lf 66528037642343) (lf 12282306727) (lf 12282306727)) (node (lf 102266796671155) (lf 1007731) (lf 102266796671155) (lf 102266796671155)) (node (lf 4228341815) (lf 128655075131446) (lf 4228341815) (lf 4228341815))) (node (node (lf 12282175639) (lf 14832836821) (lf 12282175639) (lf 12282175639)) (node (lf 8560118009301034123400) (lf 129758144512170) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 101717107957911) (lf 2040001) (lf 101717107957911) (lf 101717107957911)) (node (lf 1679561) (lf 131954281152576) (lf 1679561) (lf 1679561))) (node (node (lf 14698373275) (lf 119311441666201) (lf 14698373275) (lf 14698373275)) (node (lf 15906349229) (lf 7449927759) (lf 15906349229) (lf 15906349229)) (node (lf 106115288719529) (lf 100065759117336) (lf 106115288719529) (lf 106115288719529)) (node (lf 14564270279) (lf 136354072559706) (lf 14564270279) (lf 14564270279)))) (node (node (node (lf 1630351) (lf 1695823) (lf 1630351) (lf 1630351)) (node (lf 12953329809) (lf 63229100089443) (lf 12953329809) (lf 12953329809)) (node (lf 132503030849705) (lf 133605831098546) (lf 132503030849705) (lf 132503030849705)) (node (lf 35738222026781) (lf 117659421818926) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 13892968591) (lf 120410953392339) (lf 13892968591) (lf 13892968591)) (node (lf 127005875364007) (lf 136904835915977) (lf 127005875364007) (lf 127005875364007)) (node (lf 12685058227) (lf 8255332411) (lf 12685058227) (lf 12685058227)) (node (lf 292768064666468384) (lf 113262180548666) (lf 292768064666468384) (lf 292768064666468384))) (node (node (lf 14429905047) (lf 52232641470487) (lf 14429905047) (lf 14429905047)) (node (lf 102816082665643) (lf 7584194667) (lf 102816082665643) (lf 102816082665643)) (node (lf 101167352037526) (lf 3187075) (lf 101167352037526) (lf 101167352037526)) (node (lf 1630279) (lf 126457662455886) (lf 1630279) (lf 1630279))) (node (node (lf 10805764239) (lf 4501428942933745877066) (lf 10805764239) (lf 10805764239)) (node (lf 4058562945784431820814) (lf 508967238281003088) (lf 4058562945784431820814) (lf 4058562945784431820814)) (node (lf 106115288703129) (lf 119856968712216) (lf 106115288703129) (lf 106115288703129)) (node (lf 15638143177) (lf 1982578) (lf 15638143177) (lf 15638143177)))) (node (node (node (lf 891803995751956616) (lf 936862535504150670) (lf 891803995751956616) (lf 891803995751956616)) (node (lf 1482921) (lf 16242262243) (lf 1482921) (lf 1482921)) (node (lf 8855234388183685070992) (lf 66528238960728) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 4094074909) (lf 128654538260526) (lf 4094074909) (lf 4094074909))) (node (node (lf 114910844690577) (lf 119861130461395) (lf 114910844690577) (lf 114910844690577)) (node (lf 11879653543) (lf 1080992019110232232) (lf 11879653543) (lf 11879653543)) (node (lf 12685058197) (lf 1007727) (lf 12685058197) (lf 12685058197)) (node (lf 106115557105825) (lf 128655343566906) (lf 106115557105825) (lf 106115557105825))) (node (node (lf 7969822190145161576596) (lf 118761685926038) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 102266259734699) (lf 131957301805228) (lf 102266259734699) (lf 102266259734699)) (node (lf 35737953558569) (lf 3318163) (lf 35737953558569) (lf 35737953558569)) (node (lf 127008023060679) (lf 136353267253326) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 10738647182) (lf 120410684874907) (lf 10738647182) (lf 10738647182)) (node (lf 96768768688270) (lf 16175177905) (lf 96768768688270) (lf 96768768688270)) (node (lf 4501284810151336230954) (lf 131951596797976) (lf 4501284810151336230954) (lf 4501284810151336230954)) (node (lf 120410416455883) (lf 133056342933606) (lf 120410416455883) (lf 120410416455883)))) (node (node (node (lf 1171471) (lf 1712209) (lf 1171471) (lf 1171471)) (node (lf 56628540203047) (lf 127558852821158) (lf 56628540203047) (lf 56628540203047)) (node (lf 102816619602099) (lf 16712114361) (lf 102816619602099) (lf 102816619602099)) (node (lf 103916399599773) (lf 105565330604086) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 47832447000599) (lf 14564368595) (lf 47832447000599) (lf 47832447000599)) (node (lf 15637815465) (lf 4501501009324950700074) (lf 15637815465) (lf 15637815465)) (node (lf 279253966913945622) (lf 909375) (lf 279253966913945622) (lf 279253966913945622)) (node (lf 12953526449) (lf 113262583201856) (lf 12953526449) (lf 12953526449))) (node (node (lf 50031738707987) (lf 66526426882073) (lf 50031738707987) (lf 50031738707987)) (node (lf 12684992683) (lf 7584210991) (lf 12684992683) (lf 12684992683)) (node (lf 66524816023577) (lf 1179664) (lf 66524816023577) (lf 66524816023577)) (node (lf 14430101703) (lf 126458467762266) (lf 14430101703) (lf 14430101703))) (node (node (lf 35736342732825) (lf 120410617757850) (lf 35736342732825) (lf 35736342732825)) (node (lf 35737416622097) (lf 1990771) (lf 35737416622097) (lf 35737416622097)) (node (lf 103916399648939) (lf 102265050841116) (lf 103916399648939) (lf 103916399648939)) (node (lf 128656686547147) (lf 136355146301546) (lf 128656686547147) (lf 128656686547147))))) (node (node (node (node (lf 1237129) (lf 14832771277) (lf 1237129) (lf 1237129)) (node (lf 12953329821) (lf 6376087631) (lf 12953329821) (lf 12953329821)) (node (lf 97318524526737) (lf 134156727894226) (lf 97318524526737) (lf 97318524526737)) (node (lf 103366643761306) (lf 102266258800686) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 11745239183) (lf 1080978823225868432) (lf 11745239183) (lf 11745239183)) (node (lf 127005875314855) (lf 136905372803303) (lf 127005875314855) (lf 127005875314855)) (node (lf 133053122248883) (lf 1007723) (lf 133053122248883) (lf 133053122248883)) (node (lf 4228341807) (lf 131953610063926) (lf 4228341807) (lf 4228341807))) (node (node (lf 14429659287) (lf 16443449557) (lf 14429659287) (lf 14429659287)) (node (lf 1400875) (lf 129758144315562) (lf 1400875) (lf 1400875)) (node (lf 828762948696850582) (lf 1974465) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1745097) (lf 136352327729216) (lf 1745097) (lf 1745097))) (node (node (lf 119859250954395) (lf 1117012018962530504) (lf 119859250954395) (lf 119859250954395)) (node (lf 1433647) (lf 7449927727) (lf 1433647) (lf 1433647)) (node (lf 106115288719513) (lf 102264782405656) (lf 106115288719513) (lf 106115288719513)) (node (lf 15638012103) (lf 1884262) (lf 15638012103) (lf 15638012103)))) (node (node (node (lf 1368215) (lf 52232104501263) (lf 1368215) (lf 1368215)) (node (lf 864779649611399312) (lf 133606435250403) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 106114751783057) (lf 8121131123) (lf 106114751783057) (lf 106114751783057)) (node (lf 4362575931) (lf 119858445107246) (lf 4362575931) (lf 4362575931))) (node (node (lf 13892968591) (lf 133605092925651) (lf 13892968591) (lf 13892968591)) (node (lf 15503581351) (lf 136904835915945) (lf 15503581351) (lf 15503581351)) (node (lf 16443154611) (lf 8255266907) (lf 16443154611) (lf 16443154611)) (node (lf 292768064398032928) (lf 119859250413626) (lf 292768064398032928) (lf 292768064398032928))) (node (node (lf 14429905047) (lf 423386749323591750) (lf 14429905047) (lf 14429905047)) (node (lf 129204361732267) (lf 132507057873101) (lf 129204361732267) (lf 129204361732267)) (node (lf 100617260679318) (lf 3293443) (lf 100617260679318) (lf 100617260679318)) (node (lf 56630687948871) (lf 128656685744206) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 10403111055) (lf 4501428942933745877018) (lf 10403111055) (lf 10403111055)) (node (lf 4058562945234340462606) (lf 508967238281003056) (lf 4058562945234340462606) (lf 4058562945234340462606)) (node (lf 106115288604825) (lf 1245208) (lf 106115288604825) (lf 106115288604825)) (node (lf 15638012041) (lf 2031736) (lf 15638012041) (lf 15638012041)))) (node (node (node (lf 10268844169) (lf 114363102478478) (lf 10268844169) (lf 10268844169)) (node (lf 1482925) (lf 495453140528414758) (lf 1482925) (lf 1482925)) (node (lf 8855301943827363070096) (lf 66528238960696) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 4094009373) (lf 131953073193006) (lf 4094009373) (lf 4094009373))) (node (node (lf 5570256915) (lf 133055269994707) (lf 5570256915) (lf 5570256915)) (node (lf 12416524455) (lf 1117020816129196200) (lf 12416524455) (lf 12416524455)) (node (lf 16443220149) (lf 1007711) (lf 16443220149) (lf 16443220149)) (node (lf 12953559217) (lf 131953878499386) (lf 12953559217) (lf 12953559217))) (node (node (lf 1269787) (lf 118761685827734) (lf 1269787) (lf 1269787)) (node (lf 128654538801323) (lf 7584211051) (lf 128654538801323) (lf 128654538801323)) (node (lf 35737953558553) (lf 95667175669776) (lf 35737953558553) (lf 35737953558553)) (node (lf 14430052551) (lf 1753174) (lf 14430052551) (lf 14430052551))) (node (node (lf 10335993998) (lf 120960977617098) (lf 10335993998) (lf 10335993998)) (node (lf 96768768655502) (lf 16175145169) (lf 96768768655502) (lf 96768768655502)) (node (lf 4501284810151336230938) (lf 136349643374616) (lf 4501284810151336230938) (lf 4501284810151336230938)) (node (lf 129207314784459) (lf 136354877866086) (lf 129207314784459) (lf 129207314784459)))) (node (node (node (lf 43433863553039) (lf 62127843434513) (lf 43433863553039) (lf 43433863553039)) (node (lf 100617059377319) (lf 127558852591782) (lf 100617059377319) (lf 100617059377319)) (node (lf 133602945179827) (lf 16712016089) (lf 133602945179827) (lf 133602945179827)) (node (lf 4362592315) (lf 119858981978166) (lf 4362592315) (lf 4362592315))) (node (node (lf 1253527) (lf 14832804051) (lf 1253527) (lf 1253527)) (node (lf 12416524425) (lf 4501501009324950503466) (lf 12416524425) (lf 12416524425)) (node (lf 279253966913847318) (lf 778303) (lf 279253966913847318) (lf 279253966913847318)) (node (lf 12953526433) (lf 119859653066816) (lf 12953526433) (lf 12953526433))) (node (node (lf 50031738707979) (lf 136903762043093) (lf 50031738707979) (lf 50031738707979)) (node (lf 15906218155) (lf 7449960551) (lf 15906218155) (lf 15906218155)) (node (lf 106115288719541) (lf 126453501706256) (lf 106115288719541) (lf 106115288719541)) (node (lf 15503843527) (lf 128657491050586) (lf 15503843527) (lf 15503843527))) (node (node (lf 35736342732817) (lf 6241869853) (lf 35736342732817) (lf 35736342732817)) (node (lf 62126769446959) (lf 549502933931933746) (lf 62126769446959) (lf 62126769446959)) (node (lf 103916399583387) (lf 105563585773596) (lf 103916399583387) (lf 103916399583387)) (node (lf 128657491853515) (lf 133057014022256) (lf 128657491853515) (lf 128657491853515))))) (node (node (node (node (lf 1237135) (lf 15906513101) (lf 1237135) (lf 1237135)) (node (lf 10805780625) (lf 6376054863) (lf 10805780625) (lf 10805780625)) (node (lf 106114751783081) (lf 134156727894194) (lf 106114751783081) (lf 106114751783081)) (node (lf 102816283967642) (lf 105564793733166) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 1433743) (lf 1728595) (lf 1433743) (lf 1433743)) (node (lf 15503532199) (lf 132506789404873) (lf 15503532199) (lf 15503532199)) (node (lf 133053390684339) (lf 1007707) (lf 133053390684339) (lf 133053390684339)) (node (lf 4228309039) (lf 136351656640566) (lf 4228309039) (lf 4228309039))) (node (node (lf 1499287) (lf 16443482325) (lf 1499287) (lf 1499287)) (node (lf 32438747504683) (lf 1062978719843958954) (lf 32438747504683) (lf 32438747504683)) (node (lf 101167352135846) (lf 16644964544) (lf 101167352135846) (lf 101167352135846)) (node (lf 1745101) (lf 119860592590926) (lf 1745101) (lf 1745101))) (node (node (lf 10805797015) (lf 1117012018828214424) (lf 10805797015) (lf 10805797015)) (node (lf 61026184060967) (lf 7449731119) (lf 61026184060967) (lf 61026184060967)) (node (lf 101717107875993) (lf 105563317338136) (lf 101717107875993) (lf 101717107875993)) (node (lf 14564335817) (lf 1917034) (lf 14564335817) (lf 14564335817)))) (node (node (node (lf 1630359) (lf 4058707078566841466894) (lf 1630359) (lf 1630359)) (node (lf 160532187676712) (lf 15705358563) (lf 160532187676712) (lf 160532187676712)) (node (lf 132504104607919) (lf 136905641320629) (lf 132504104607919) (lf 132504104607919)) (node (lf 4094124061) (lf 1425454) (lf 4094124061) (lf 4094124061))) (node (node (lf 97317584773257) (lf 133605361361107) (lf 97317584773257) (lf 97317584773257)) (node (lf 15503646887) (lf 1117024664621465800) (lf 15503646887) (lf 15503646887)) (node (lf 12685090997) (lf 8255135803) (lf 12685090997) (lf 12685090997)) (node (lf 292766964886405152) (lf 1523770) (lf 292766964886405152) (lf 292766964886405152))) (node (node (lf 119307817394313) (lf 423386749323591702) (lf 119307817394313) (lf 119307817394313)) (node (lf 129205167038635) (lf 132507057873069) (lf 129205167038635) (lf 129205167038635)) (node (lf 1515577) (lf 3178789) (lf 1515577) (lf 1515577)) (node (lf 127007486189767) (lf 131955220676686) (lf 127007486189767) (lf 127007486189767))) (node (node (lf 10738679958) (lf 4501428942933745811482) (lf 10738679958) (lf 10738679958)) (node (lf 97318524510375) (lf 508967238280806448) (lf 97318524510375) (lf 97318524510375)) (node (lf 9150449853405299277976) (lf 126454038577176) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1663051) (lf 128658296356966) (lf 1663051) (lf 1663051)))) (node (node (node (lf 11342651529) (lf 114363102445710) (lf 11342651529) (lf 11342651529)) (node (lf 12081004712) (lf 495452590436827174) (lf 12081004712) (lf 12081004712)) (node (lf 1466419) (lf 66528238829624) (lf 1466419) (lf 1466419)) (node (lf 106115557187765) (lf 133052584837166) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 116560313417877) (lf 133055538430163) (lf 116560313417877) (lf 116560313417877)) (node (lf 15637749927) (lf 1117024664621220008) (lf 15637749927) (lf 15637749927)) (node (lf 1499191) (lf 1007679) (lf 1499191) (lf 1499191)) (node (lf 12953559201) (lf 133053390143546) (lf 12953559201) (lf 12953559201))) (node (node (lf 50029725442059) (lf 118211594469526) (lf 50029725442059) (lf 50029725442059)) (node (lf 128655344107691) (lf 7584211047) (lf 128655344107691) (lf 128655344107691)) (node (lf 66524816023607) (lf 102264245534736) (lf 66524816023607) (lf 66524816023607)) (node (lf 15503794375) (lf 126458199326806) (lf 15503794375) (lf 15503794375))) (node (node (lf 1318945) (lf 120960977617050) (lf 1318945) (lf 1318945)) (node (lf 96218677297294) (lf 16175145137) (lf 96218677297294) (lf 96218677297294)) (node (lf 4501284810151336165402) (lf 95667980976156) (lf 4501284810151336165402) (lf 4501284810151336165402)) (node (lf 129207314800843) (lf 131957099724906) (lf 129207314800843) (lf 129207314800843)))) (node (node (node (lf 1187983) (lf 132505178595533) (lf 1187983) (lf 1187983)) (node (lf 11745435815) (lf 127008761233574) (lf 11745435815) (lf 11745435815)) (node (lf 133603213615283) (lf 16712016057) (lf 133603213615283) (lf 133603213615283)) (node (lf 4362592311) (lf 1490998) (lf 4362592311) (lf 4362592311))) (node (node (lf 12282175639) (lf 16443416787) (lf 12282175639) (lf 12282175639)) (node (lf 15637881001) (lf 129207851638955) (lf 15637881001) (lf 15637881001)) (node (lf 279253416822489110) (lf 67077592039486) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 12953460897) (lf 1572928) (lf 12953460897) (lf 12953460897))) (node (node (lf 12550643867) (lf 119311441764505) (lf 12550643867) (lf 12550643867)) (node (lf 12685025453) (lf 7449960527) (lf 12685025453) (lf 12685025453)) (node (lf 101717107974297) (lf 128652524994576) (lf 101717107974297) (lf 101717107974297)) (node (lf 15503909063) (lf 131956025983066) (lf 15503909063) (lf 15503909063))) (node (node (lf 35736342700049) (lf 121510733455517) (lf 35736342700049) (lf 35736342700049)) (node (lf 62125695688721) (lf 549502933931802674) (lf 62125695688721) (lf 62125695688721)) (node (lf 102816351084699) (lf 1277980) (lf 102816351084699) (lf 102816351084699)) (node (lf 14027432139) (lf 136355548954736) (lf 14027432139) (lf 14027432139))))))
set_option maxRecDepth 65536 in
private def p2573325 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10061ad80ff071d 0x3fe07f8101070d 0x3fc1aa80fd06b1 0xb5c16c83ca81ff) (w 0xe1e0f381c886ab 0x100e10c81e10429 0xe42202c04504a9 0xe521c8c3f105b6)) (q (w 0xe461c882d705ca 0xfb2203c0fb0359 0xa62204c3e50546 0x98c0e4440b851a) (w 0x1036151831284c7 0x85c1c3c1ff070d 0x104606880f6881f 0x3f40d644138152))) (q (q (w 0x105e1508312882b 0x106616a82dd07e1 0x106e1ea828307b1 0x51a207c40f0431) (w 0x1076052829d017e 0xe1220fc0c901d1 0xa72210c1a1033a 0x12c03a4423815a)) (q (w 0x4c60988310884b 0x48a18cc2a30631 0x6f403944278252 0xe1e11d83868853) (w 0x1ca215c16b012d 0xb4038442d8082 0x10c60ce81aa885f 0x842219c3270759)))) (q (q (q (w 0x5b4215443583b2 0x98e12f826282db 0xfb2215c28707a9 0xe7c1df843782ae) (w 0x10ee08180968873 0xeea21ec02d01e5 0x1d221fc3c305b2 0x67c1cf444180c6)) (q (w 0x1d2222c3bf0887 0xaa414e4447805a 0xc8c19f44498142 0xb7416b83f68897) (w 0x65c08d8180889b 0x11460ff8224889f 0x79e10b821903ce 0x114e1fb82e10729))) (q (q (w 0x114c16d82d50725 0x114e17083e68727 0x11561bf827d07b1 0x89222bc20705a5) (w 0xc5a22cc1c5038e 0x77410b445b861a 0x117e0c881a888bb 0xdfc0c780c902ed)) (q (w 0x1540318061075e 0xc5a0bbc33d066a 0x4640ba446184b6 0xaee16582ba88c7) (w 0x104232c08100dd 0x4a4097818288cf 0x11ae06280ec88d3 0xcf419c80c901d9))))) (q (q (q (q (w 0xf2414283d888db 0xbfc125813a88df 0xf02125c33d066a 0x2238c3fb02ae) (w 0x85a1a4c34b0692 0xc3417f434b801e 0x11d60ac813c88e7 0x35a23bc1550279)) (q (w 0x26409e447981b2 0x5540ab837488f7 0x11f6031827686eb 0x72218bc159062d) (w 0x4640bc447f8442 0x3b20bcc33d066a 0xa403940ed8136 0x564044836c8903))) (q (q (w 0x120e1f681370872 0x92a242c1f70431 0x7dc1e4424b861a 0x6b2243c42b0836) (w 0x26c09c448982ae 0x62c0d4448b871e 0x3ca247c33d091b 0x46409c449181a2)) (q (w 0x5e606281788927 0x3b2215c42b0791 0x3ca076c33d0672 0x3ca06fc0db01be) (w 0x88410b44958166 0xcf419c80e88443 0x1266014846e892f 0x3f41ca80fb06c1)))) (q (q (q (w 0xa410c439581ca 0x12760ac83c48937 0xa424fc00d00e9 0xbbe16582ee8943) (w 0xdf2251c1d90431 0x4412b44a5831e 0x90c0e444a7801a 0x12ae01682148953)) (q (w 0x95208ac0950229 0x76c12b4387870e 0x12be19e8474895b 0x852100c20104ed) (w 0xc3418a44b18016 0xbb615182ec8967 0xbaa257c09b095d 0xce420f42eb8596))) (q (q (w 0xb410c44b5867a 0x12e6090814c896f 0x6b225dc121030d 0xcf409f44bd867a) (w 0x98c202413f8136 0x9dc123830484c7 0x62c2184247845e 0x806100827a880b)) (q (w 0xa72136c22904d9 0x60a25fc1e903c2 0x76412b44c180c6 0x125624a80f68987) (w 0xc1a258c4b10421 0x59c0a544c58242 0xca419f44c78146 0xa64008829a8993)))))) (q (q (q (q (q (w 0x1336193833e8997 0x1660c7805902e9 0x192267c07700e5 0x13460398075010a) (w 0x1d2269c25b062d 0x3c0a544d5801e 0x340a444d78022 0x6340b944d9828e)) (q (w 0x2e40a544db833a 0x137e007814c89bb 0xc42270c1dd053d 0x138e182830b025a) (w 0x124272c01f00e5 0x1bc003807089cf 0x1ca275c05f09d3 0x13be01484ed808e))) (q (q (w 0x942278c03d0901 0x5540d6425183b2 0x131e02184c689e7 0x23a000c34d0001) (w 0xd44047434d869e 0x61a98000811f 0xcfa1a7c0090299 0x36c06a4351865a)) (q (w 0x13d60c3818306a7 0xc2a27bc18d0861 0xd4211fc307047e 0x7f4108435185be) (w 0x13ee0ee821889f3 0x6aa27ec00f00e5 0xa403844ff8322 0x140e06e82d28a03)))) (q (q (q (w 0x862282c2c10592 0xb5419f4507801e 0x142e195833e8a13 0xa4286c04900e5) (w 0x14160fb85048a1f 0x95a0d5c18b0355 0xa3416045118016 0x145607c84308a27)) (q (w 0xb3616681f50581 0x2bc0ebc1d7053d 0x14660ef82548a2f 0x61c0c2812b0249) (w 0xb0406782d28a37 0x7ec13c451d8592 0x148609081468a3f 0x9fe140827f0391))) (q (q (w 0xb0416482090a05 0x140e02485188503 0x49a291c04904a9 0x14960a6814b0252) (w 0x722293c047015e 0x34a12ec26104ba 0x98616082c905a2 0x9d214cc2ab0531)) (q (w 0xa342654275846a 0xb4606781808557 0x60a102c2050391 0x47c18445298242) (w 0x48426c452b861e 0x14be114824c8a5b 0x85a06ec0dd01a5 0xa403a45318046))))) (q (q (q (q (w 0x14d60ed82548a67 0x99210fc21f08fd 0x1412132c1c3038e 0x2bc270426184c2) (w 0x14de0ee829c88ff 0xa410b4539815e 0x8ec11b453b83ba 0x73e0e782988a7b)) (q (w 0x93a14cc2070391 0xc3418b453f8452 0x150601f8072862f 0xa3a14ac2890529) (w 0x150e06880f5015a 0xe9a2a2c04900e9 0x3407a43a782b6 0x152614682c88a8f))) (q (q (w 0x103a2a5c10d01e9 0x12b40ed82550476 0xbbe16a82ee8a9b 0x61a2a7c3290731) (w 0xc122a8c1850256 0x3d2122c2450476 0xa3412245538042 0x3d423c80f68aab)) (q (w 0x155e08880f488f3 0x6022acc1ff03f9 0x80c0fc455b823e 0x157616481f98586) (w 0x155426581eb0391 0xc3c183455f851a 0x2c12a430f823e 0x3cc00480f08ac3)))) (q (q (q (w 0x15960f8826e8ac7 0xc8c1d7812107d5 0xc8412a45678652 0x90c13b43218296) (w 0x3412a42438392 0x11ee23d829e8ad3 0xc0611383350601 0x3e427b81bf077d)) (q (w 0x18c1d784a701ea 0x11bc024807300ee 0xefa2b5c0270856 0x15b607c81bf080a) (w 0x15b22b7c07701ea 0x5e4079456d80ee 0x2a41cf81798ada 0x15ac11883eb0ade))) (q (q (w 0xebc1bf804900e6 0x10ac02a806300c2 0x6a22b5c02708de 0x15122b6c33d02aa) (w 0x15ae013842b0ad6 0x4ea0c5c18b0ad9 0x15b41df457182aa 0x1d401e836d00ee)) (q (w 0x15ce01383af00c6 0x1d42b98047073d 0x15ce1d7802700c6 0x1041cf856d06d9) (w 0x106c2a680770096 0xefc2b580270ae6 0x15d6024854c8ae7 0x15e62b58577804e))))))) (q (q (q (q (q (q (w 0xdb40238571073d 0x60c01c803d022e 0x15e420d806300ea 0x9c19e85730312) (w 0x9522b9c3bf075e 0x12420d45798a7a 0x1cc03880630af7 0x15ec2a6457d875e)) (q (w 0x15ee2b580270836 0x18c0df84a101e9 0xebc2be85730af6 0x8122b9c56b004e) (w 0x81613d8279047a 0x121c23c41e183c2 0x124007800d096e 0x5c42b580270af7))) (q (q (w 0x4b4091457d8ae6 0x4b61f5830b060a 0x7dc139828f02f2 0x2a4008839f096e) (w 0x1841bf856f015a 0x15f403a807300aa 0x15cc0b8856b004e 0xc162ac821682f3)) (q (w 0xe1c10b4559896e 0x76c25684b7070f 0x106c2b5856f804e 0x15cc0b8857b02f2) (w 0x10aa0bcc0270ad6 0x123c1df450d8a1a 0x15c619e85708ad7 0xefa121c2010485)))) (q (q (q (w 0x6140c4856d036e 0x15ce055814a8adb 0x1ca2bdc04700e9 0x126620d80490932) (w 0x10120c5c07b0315 0x952202c0fb00fa 0x8ee0ed84ad0476 0x12f2029c24100a5)) (q (w 0x9060aa80fb00fe 0x1cc01e818b06d9 0x1841d7837f0052 0x13bc1cf849900c6) (w 0x5341cf418b8a02 0xd6a25ec1170232 0xebc1bf801f080a 0x5e41c7806300c2))) (q (q (w 0x1406024806e880b 0x62c215850d080a 0xd141f4418b8932 0x15f6280842a880b) (w 0x5340a5815d024d 0xb2406e82c0824f 0x4640c7817481bb 0x8c41f58127073e)) (q (w 0xdfc004800b04ae 0x18c030806d075e 0x10ac286857d00aa 0xefc24c8335067a) (w 0x49e014806d8316 0x7dc093850700e5 0x1c2093c06d0932 0x5e41c7849902ee))))) (q (q (q (q (w 0x1b4014812707ce 0x49e0ec829e80db 0x70c0f982050421 0x18c24683ae82ef) (w 0x78410a418b867a 0x22c1df41e18432 0xe3c036840101fa 0x10c41df420582f2)) (q (w 0x1b4033854c8423 0x123620484b28803 0xd6a24cc4af07d9 0x3f427942418482) (w 0x10062008544895f 0x130a259c0770ad9 0xe1e0ec84a3070e 0x7960f581e504a9))) (q (q (w 0x1b403b833d0355 0x1841bf8063075e 0x30400c41ab88de 0x1464009829d03d6) (w 0x26404d83e503be 0x7419c833d01d6 0x10041c783c906b6 0xefc044808b02f2)) (q (w 0x1d403682050356 0xd142b540eb8802 0x3ac1f483410906 0x18c1d7806d00ee) (w 0x11bc03a806106fe 0x21c1b640eb8802 0x6ae07d815b06b6 0x11b4145820d052d)))) (q (q (q (w 0x264253823107d6 0x5e41c7846f0672 0x123c0de83be841b 0x1b403b814b029e) (w 0xa440bc80dc852f 0xa5c05784a70462 0xf9a236c46f075e 0xf94139846d041a)) (q (w 0xe7c14b80af094e 0xebc1e4837f01d6 0x11bc03a806100c6 0xaf2075c0490802) (w 0x2141bf420d8596 0x1b40c6818f077e 0xcd419e8172831f 0x63c0bc838f0192))) (q (q (w 0x9cc00484bc84e7 0x9ce03680eb00d6 0x1442076c0ed073d 0x3ac036806b0602) (w 0xa2e1f583e50516 0xebc145811709e9 0x1a40bc83eb04e6 0x9ce15c806d01d6)) (q (w 0x24145c14d01d9 0x6c08b8187018a 0xf940bc838f00d2 0xa5e075806d00d6) (w 0x5e41c7801b0515 0x1ac00480c507ca 0x3b2145c06d01d6 0xf940bc838f0036)))))) (q (q (q (q (q (w 0x116c1f640ed81d6 0x46c0a7809702d2 0x96414580ed0296 0x33c004800b04aa) (w 0x9cc1f383eb018a 0x1b403585110462 0x11ca076c46f01d6 0xa5c1f58227066a)) (q (w 0x11bc03585110462 0xb1a145c06d01d6 0xa5e0fa82790412 0xb0c071c0e305a5) (w 0xa2c1f68341052e 0xa4403480ed030a 0x1444118827307ce 0x11bc075806d00d6))) (q (q (w 0xa5c12e856081db 0x8c4148827307ce 0x1ac237851100d2 0x4e2139c06d01d6) (w 0xcf404d81190906 0x4e60bc838f00da 0x9ca145c0090a49 0xe7c04d813908d6)) (q (w 0xcf407683af0516 0x5e41c7801b0672 0x144411883eb07ca 0x11bc075806d00d6) (w 0x24005829e81db 0x94c0e982428273 0x96420b41d384ae 0x240058519053a)))) (q (q (q (w 0x74c11883eb061a 0xfb4076806b00d2 0x1b4075846f0682 0x99c04483468487) (w 0x90c14e81e5063a 0x146400580090456 0x3b4237806903a6 0xa403680eb00d6)) (q (w 0x5e41c7406981d6 0x3ae007829e80d7 0x3b6215848703c1 0x11740bb84bf0449) (w 0x1d4007800d0856 0x5de034841b00c6 0x106a0e9c1b70305 0x10aa076c06901da))) (q (q (w 0x12d20f2c06909f6 0x81403581e50036 0x7940f782bc83cb 0x324165849907ca) (w 0xec03583350672 0x92a0f2c06907aa 0xc641f242258232 0x1b424183ed051a)) (q (w 0x121c11283eb04c2 0x120c12d81e507ce 0x2241b6834307da 0x106c215806d02f2) (w 0x5c403483d505d2 0x81403680770422 0x10c20b8c39f031e 0x63c0368077040a))))) (q (q (q (q (w 0x1a4014842a831f 0x100c22c829883cb 0xba4034842b042a 0xf9c24382c503ca) (w 0x1ac03480c50192 0x1b40c783bf0116 0x81424b806a8193 0x440a542118192)) (q (w 0x78410c81bd00ce 0x1a420d842b00da 0x6c0c783bf02e2 0xce410641718422) (w 0xf9c0f780c9066a 0x10ac20d817103ee 0x11c0a540c980d2 0x18c21584a102e3))) (q (q (w 0x1a420d80c9075e 0x83611e8234831f 0x18c21581430a65 0x3520a1c0690836) (w 0x36c074801b01da 0x50c0c18187018a 0x5e419c833d031e 0xebc031820500d6)) (q (w 0x6e034841b0192 0x3a60318353030d 0x5ec01e84b306d9 0xe7c036817901d2) (w 0x79403a80ed0036 0x106c06483af00c6 0x15c41df40e980d2 0xf40bb836d0116)))) (q (q (q (w 0x60c08b813f07ca 0x79403a803901d2 0xebc031801b073e 0x106c03682e90192) (w 0x6e1f4806b00d2 0x1aa064c09b07c9 0x3a61b683bf0482 0x3a4041845f06fd)) (q (w 0xefc0368077067a 0xd041a28439073e 0x1d401e80470036 0x3a6034842b0052) (w 0x1dc0c581ab09ed 0x18c1d7806b00da 0x1a420d806106fe 0xd141df83ed01d2))) (q (q (w 0x88200dc01b0682 0xa9414d406983a2 0x1b601d847480d7 0x3a607b817f0299) (w 0x3b616182030591 0xdfa064c0c9073d 0xb3c161413f8322 0xb0c07181848287)) (q (w 0x41c21d40e381da 0xf4013807282ef 0xcf419b826e82f3 0x62e0bc838e82f7) (w 0x5940de839f034e 0x6ae11482fe831f 0x25a0f2c21d05dd 0x8fc09842058196)))))))) (q (q (q (q (q (q (q (w 0x9c07a4131860e 0x63e0c783be8423 0x4a10ac02700e9 0xa3414f422183ba) (w 0x4be0978180844b 0x3da120c08709c9 0x33423c4243804e 0x37c0c2424b81ee)) (q (w 0x6841c740df8196 0x4ba133c18f04c3 0x110c0c7412f8252 0x9bc05480f684df) (w 0x982133c267004e 0x59c13380970196 0x9860c7826f02be 0x1084108c0a90421))) (q (q (w 0x59c04b80d904c2 0x99c0c7826f02be 0x59e004842882bf 0x15e20c7c24b012d) (w 0x3a2130c4a70022 0x8040fd42678152 0x12410a41fb84f6 0xf040cf83a284df)) (q (w 0xa2e054814c84e7 0xe3c14bc1a1077d 0xe3c0d3839e8533 0xaf618683d0854b) (w 0xc5a163c1a7071d 0x9c03842c984b6 0xbfe152805f059f 0x1572180c2cf0549)))) (q (q (q (w 0x67c1be431781a2 0x1540bd431986f2 0x15641dd827d03e2 0xef415c8073001e) (w 0xa941cf819f00c6 0xc76006807282f7 0x5ec13983358822 0xbfc15280270632)) (q (w 0x9c19a417b8602 0xd6a139c2a507ce 0x15641e483e903ca 0xc040318073001e) (w 0x3e401382730572 0x5ec152810f021a 0x3421481c0821b 0x4342b180f502fa))) (q (q (w 0xa94013817b0602 0x5ee05680f4821b 0x1c2a3417d8272 0xae616d82f084e7) (w 0xe7a178c1e9056d 0x96c1b641a38346 0xc061ea82ff87da 0xc6603980090295)) (q (w 0x3d219ac089007e 0x107a19cc0bb016e 0xa0c29f433d85c2 0x90601e824086a7) (w 0x12ba02cc32700b1 0x1c2884379833e 0xef6141827086fb 0x10521e8c19f09e5))))) (q (q (q (q (w 0xa0c29744018342 0xd4614283508507 0xc1a201c02d0ab1 0x782183c23f0622) (w 0x2a407a41e183ee 0xa6c0eb82b68623 0x106e003814a882f 0x1ba20fc2110345)) (q (w 0x107c1c74421807e 0xa4034441f834a 0x6960d2838e8853 0x6e4215c0a902e1) (w 0xefc013804700e6 0x69420f81a3033a 0xd6c10e83c8833b 0x69611483bc8347))) (q (q (w 0xb4a0dcc02b0695 0x51210ec2c301da 0xf520a2c0a9008e 0x8a61f583d906a6) (w 0xd2e04a80d5089d 0xa3a1dec1210261 0x4842908307014a 0x10c608d8096883f)) (q (w 0x3d221cc30d07f9 0xac27d443b8056 0x113e06885628887 0x116e06881bf0ac5) (w 0x602010c02101ed 0x10c40a4445f8242 0x3da235c00d0146 0x78c254446d8056)))) (q (q (q (w 0xd4a0f1c25304ae 0x2420d425b84b6 0x84e0e882128837 0x38610e80e10585) (w 0x5240a580a50861 0x5840b48096814b 0x11ce0b1809688df 0x11d617282e107dd)) (q (w 0xe6219ec19d0679 0x118a243c19d034e 0x46409d44638656 0x124e0ce8492891f) (w 0x9da24bc01b067d 0x78e118820103c6 0x5d2100c19d0991 0x2cc04b4175833a))) (q (q (w 0x4ac07980f701be 0x1312095c187030a 0x117a13bc3bd0636 0x6c40ae8473019e) (w 0xef603184688637 0x25c0678063030d 0x11c0a680a3077a 0x159c19383d90a5a)) (q (w 0xc8c1f5832507ce 0x1b21dec329075e 0x34424544738136 0x18c013812a8917) (w 0x11dc1b6412b81a2 0xdfa23bc039007a 0x13a403b808109fe 0x12641e8836c8933)))))) (q (q (q (q (q (w 0x1d224cc4e900ee 0x3ec1ad801f08ee 0xe3c04d80630932 0xebc19b83bf0256) (w 0xf9c19383d90652 0x4ae1de839f064a 0x60c0c281170915 0x18c27481b70906)) (q (w 0xf6419483af066e 0xe7c19283e7064e 0x4ae0958343077a 0x6de16182f301c1) (w 0x11c0a481670299 0xb0e235814a82cf 0x3fe1ca80ff0785 0xbce17382e10799))) (q (q (w 0x3c60c0814101e1 0x5060e682e3041d 0x136204fc09f01e9 0xc02098c1210262) (w 0xc54206814f066a 0xb5c24b420f8546 0xc5605684e08547 0x105a19ac2730ae5)) (q (w 0x14221cac29b0672 0x5c21dec01b064a 0xb6c24b440d863e 0x11de0568552882f) (w 0x141416082070961 0xac188448b83ee 0x128e20d83108933 0x14b2254c0470971)))) (q (q (q (w 0x6740d444af8636 0x67419f44b3831a 0xc2c11f8232896b 0x12fe0ab84b2897b) (w 0x13da231c19d08c5 0x39c24944c381fa 0x5ce0ce817281cf 0xfba249c19d0a15)) (q (w 0xf72226c419089a 0xf821eec325064e 0x3ec24443e18646 0x1316015817a81f7) (w 0xfe21f0c32707c1 0x821fcc3250646 0xb541e7402181a2 0xb941e544c985be))) (q (q (w 0xc941f344d985ce 0x13ce156829c89c3 0x13ee065810501e5 0xd8e1ba83a706c5) (w 0xdd61ba849d06cd 0x276084809d01e9 0xf9a053c0a703ad 0xb6c1e7410986a2)) (q (w 0x6441c041d785ce 0x6ae19981aa86a3 0x10c01180af0441 0x10541a84043802a) (w 0x68419f42218352 0xd46057828e8667 0x60a1d3c32507ed 0xc9c1ef4415823e))))) (q (q (q (q (w 0x16c02e8000893b 0x16e06c80968003 0x44a02ec3290765 0xe3a06cc093012a) (w 0xca42194113890e 0xca419183b68867 0x121e19383da876f 0x84a196c32d0ac9)) (q (w 0xc9402e421383fa 0x3760fb80dc80bb 0x153227fc28d0261 0x2bc25c45078046) (w 0xbc410b4509809a 0x14360ec82548a17 0x5c2207c1d9081d 0x11c2724511815e))) (q (q (w 0x1496118837c89cb 0x16207fc0e501fd 0xa1c0a04059833a 0xa1e0d084068283) (w 0x122207dc1a101f5 0x24c20f41a1833e 0x107e0ce848e880f 0xcb2176c2d705d9)) (q (w 0x19c0e94285850a 0x19e0de81210292 0x8d411e81c70a3d 0x18c27441d383f6) (w 0x8f620d8424846b 0x8f4025806304c1 0x8f60de804b0296 0xc4a130c04b0631)))) (q (q (q (w 0x52c05783ed0812 0xfac1868047037a 0xfb404483d505fe 0x8041d7431387d2) (w 0xb6c18980670633 0xeba033c34507d2 0xb6c2024313896a 0x109609583e4865b)) (q (w 0x11821afc32506bd 0xcac1ab4461829e 0x50600e814086af 0xbb2033c34300cd) (w 0xc3410742ed8596 0x83e1f483ed07d6 0xc341b684610a21 0x1442230c3d507da))) (q (q (w 0xf941f5846102ca 0x5961a18345041e 0xaea107c1bb0a59 0xc6c14483e7064a) (w 0x31410781c104ee 0xcb418c832d08be 0xd140b2806707d2 0x65c203809680cf)) (q (w 0xc9418981b10332 0x102414a420f87ce 0x13fc098809907ca 0x83c18c832d0a42) (w 0x19c0d883e9065a 0xf3a033c34502ca 0x4c61aa83f105c6 0xecc1da82ed0761))))))) (q (q (q (q (q (q (w 0xf9417183c882cb 0xfa424683ec841f 0xd2c183429587d6 0x59215dc121051e) (w 0x14f428c4165833a 0x1bc039806306fa 0xb7c1e542ed8096 0xfa416b83e48627)) (q (w 0x19e033838e8633 0x6f60de852d047a 0xd14130814f0529 0xbb211ec067037a) (w 0x6f611e8067037a 0x14240de84af0575 0x802033c1bd00ce 0xebc1a283e905b6))) (q (q (w 0x602033c067071e 0x3c20c0c14701de 0x6ec0b181b1040a 0x6d425140f182ba) (w 0x41c218818082bb 0x3c40ae84a30206 0x5941dc40f180ce 0x874226833f033a)) (q (w 0x3e41a2814b01de 0x3c41db80670206 0x25a0aec0470522 0x5140838103023a) (w 0x19c251806702ba 0x47407885268207 0x2ac0a3833502ee 0x842078c10300ce)))) (q (q (q (w 0x19e07880670376 0xf7a078c15b0801 0x1082081c3b5065e 0xc4c1f7415b8102) (w 0xb7417183cc82bb 0x48420e415d82ba 0x3dc05c820482c7 0x8dc256416581ea)) (q (w 0x80c13a41818476 0x1fc1b941b1838e 0xd8c0d641b586c2 0x6f601d841e8377) (w 0x1ba100c0490a65 0xdd41cd4203807a 0x132416c83f68423 0x8ee00d84b4846f))) (q (q (w 0x133211ec15908f5 0x5e2130c01b033a 0x1fc1ad40818102 0x1dc274407f86da) (w 0x98613083d884eb 0xa561e4828507cd 0xaee26482370799 0x98a040c081071d)) (q (w 0xb7c1f341d583aa 0x1fc1df42df8792 0x7960f2835885db 0x6140c1811f0409) (w 0x61608884768307 0xd6a102c01b0665 0x6c1354287850e 0xc4e02f846684d7))))) (q (q (q (q (w 0x108a18dc2bb092d 0x284279432d83be 0x77c056829e865f 0xfc404d83a48667) (w 0x42608483d88137 0x93215ec2bd07a5 0x6c127424d8036 0x9c600d8270849f)) (q (w 0x124a19ac01b0895 0x6c266433f8036 0x9b600d826c8697 0x93200dc01b00cd) (w 0x7cc21a4067844e 0x936026853483e7 0x125a1aac2e7092d 0xb5424b435985b2))) (q (q (w 0xece044806e8763 0x8621e5c2db0409 0x2ac14f4305860a 0x9c60f88270853f) (w 0xe6a1f8c27300e9 0x8421cdc3670076 0xb741f3421186c6 0xaec146813085bb)) (q (w 0x101e056846c86c7 0xc94204c2e1092d 0x107e1728496883b 0xfda171c2e3092d) (w 0x6541a6433d867a 0x113424b41938326 0x6e1a1801a832b 0xd361dc81570751)))) (q (q (q (w 0x10421f9c41f07e5 0x108606880f30166 0x125a21ac3e1092d 0x107c1c7444b8722) (w 0x119e14b849688c3 0x4fc1df447b87c2 0x68e0d183e8827f 0x882244c2db07d1)) (q (w 0x4241e4422180ee 0x2d423480968213 0x11a60df80f4816b 0x6fc139448d8022) (w 0x67c1df8137021a 0x67c24683be891f 0xc12246c137021a 0x1d4031848d08b6))) (q (q (w 0xefc09b810d091e 0xeba246c02d033e 0xf24246848f833a 0xa42bd42c7858e) (w 0x4840b38298891b 0x604136838a82cf 0x59c1cb827d066e 0xe34023805f06ee)) (q (w 0xe141c1805500c6 0x11c1c14167833a 0xb1c1c481670a66 0x60600d829682cf) (w 0x60413ec2c7073d 0x11c13e416782ce 0x2e409480968303 0x2a407a824b029a)))))) (q (q (q (q (q (w 0x512125c02d0856 0x2a4236815f02fe 0x1cc125805f011a 0xb413e8181088e) (w 0x51613e801b02ce 0x19606b81f700c9 0x3dc032817f0515 0x12ac01684470152)) (q (w 0x1cc04181050066 0x5141888047005a 0xce13e8167005a 0x9f40ce82670755) (w 0x9c03a803302ce 0xce13e804702ce 0x7fc10b4065892e 0xbd422e40838432))) (q (q (w 0x77425c829d000e 0x1dc27240d7815e 0x51603b84ee820b 0x57e008800f0971) (w 0x12a41f280a908c1 0xf2406b83e50256 0xa3c13b40d78066 0x8841df412b8a5a)) (q (w 0x4bc04b819b0902 0x14b40a782bf08be 0x534054838f0146 0x86409582770242) (w 0x11c0a68009015e 0xf240af852d0242 0x35e06b80330036 0x14a425d80db0169)))) (q (q (q (w 0x2d60908149029a 0x486026822b0959 0x28e051816902e1 0x11c05a806307b9) (w 0x25a095c05d07f2 0x1dc11a412f820e 0x8da0a4c05d07ba 0x33c0a1415f8416)) (q (w 0x59e10481b08287 0xe8a0b4c1c303a9 0xac04f4181864a 0x66e01e8214813f) (w 0x6c602e83dd00c6 0x1741ee806309ea 0xdc41e883c083ab 0xd0c13980f9064a))) (q (q (w 0x174031802700ea 0x6040ea80d507ba 0x130406d81490256 0x1741ee8063030e) (w 0xc940d483c083ab 0xfea0ffc33706ea 0x18c27a4215864a 0xfc2110c05d07ba)) (q (w 0x7fc0138197025e 0x36c0ea82210362 0x18c26081870312 0x4ac02e83dd0302) (w 0x18423240db8292 0x2ec015850a825f 0x5260ee8423098a 0x4e40ec840f0ad1))))) (q (q (q (q (w 0x741b04127824e 0x61e13083ae803b 0x3ca0c4c329075d 0x9c41f340f381c2) (w 0x13720d8c3d90792 0xd341cc41d58166 0x7fe19383d883b3 0x6460c6819106f5)) (q (w 0x83613c820d04f5 0xdfc1df807d06b5 0x19610580648443 0x8ae1fc811f01b5) (w 0x8b6116825f04a5 0xc1203dc07b06fd 0xb407b82358022 0x92e015838e846f))) (q (q (w 0x156a129c1970829 0x4640d54197832e 0x6c1df41ab861a 0x986015841284bf) (w 0x1232133c20b01ad 0x46c0b7427180c6 0x5340a58015017a 0x96a00ac01b0026)) (q (w 0xff41ef83ff0072 0x131c15c80a506e6 0xbc407f8091017e 0xa8400d821b05ea) (w 0xf5429d80af081a 0x11fc1498261071e 0x9c410580d70a72 0x13e40a18430814b)))) (q (q (q (w 0x1a40e88007069e 0xac415a82f50386 0x82c06b8291063e 0x1a60528271017e) (w 0x2f60e181e90425 0x28e15780a30565 0x28a05fc41f07ad 0x135c10b81e905ea)) (q (w 0x1a605280690836 0x35c1f080330895 0x20c0fe82610416 0x106c26b821904e2) (w 0x30c21840a3814a 0xb0c2358005028e 0x7f405182f90286 0x135c04182170432))) (q (q (w 0x29414882710836 0x16034820b01ae 0x594182811b09bd 0x1a601580a904c2) (w 0x1a41c78145050d 0x9c412f8005029e 0xfb4078836c800b 0x97c111814507d2)) (q (w 0x14c2034c38f000a 0xcc1f982830396 0x107c1ed40838416 0x20c05f40a387c2) (w 0x82c01983010146 0x1a413883e1000a 0x12034c267071e 0x8a2034c0690482))))))))) (q (q (q (q (q (q (q (q (w 0x88c178830102c6 0xe4021853904e2 0x77401180af002a 0x1a422e800500d2) (w 0xada00ac0050046 0x14e40ca4043817a 0x2742ab812b0086 0xcc00a80a90042)) (q (w 0x1401182710416 0xe4406b847a802b 0xe3c138801b0682 0x14e2010c0150416) (w 0x84021c0af081a 0x11bc0b84021802a 0x5401080a909f6 0x63c002c0050046))) (q (q (w 0x10aa00ac02b0152 0x2a407a80150172 0x58421540158056 0x130c1f44015802a) (w 0x6240324021875e 0x1342834023800a 0x4c018821680d3 0x93402681db03ce)) (q (w 0xac05480f5002a 0xd040f340158682 0x1a6034824d03b6 0x76c03480090641) (w 0x541c88023009a 0x17200ac0430682 0x8e10583f901ae 0x87c09080050311)))) (q (q (q (w 0x10ca021c1f70962 0x82c02183e101ae 0x6c1a340238046 0xdaa011c023002a) (w 0x24c08a4043864e 0x3d417b829a809b 0x3aa034c0ad0272 0x2b41ca4083801a)) (q (w 0x30415b409d8272 0x3a403a40a383da 0x11c052c0270152 0x2fe02483d4817b) (w 0x149a060c0410765 0x30e14f800f014a 0x5340ea812900b5 0x2f41cf40e98856))) (q (q (w 0x3a2075c3bf033e 0x3ac1d740e981de 0xa92075c299033a 0x3c607580ef8036) (w 0xa4208ac04909a1 0x43c0bb80f3032e 0x2b4079c0d10922 0x6741d780270822)) (q (w 0xf9a078c0f101d6 0xba40d180f105de 0x434019820b0116 0x46e075801b091e) (w 0xd402b83490325 0x68c19d82ea806b 0xcc105808b05d2 0x3ac00d848f021a))))) (q (q (q (q (w 0x2c401a405787ce 0x46c142826b0662 0xc9c0f882cb06fe 0x43404284550066) (w 0x9a4075801b091e 0x3c402b80f107ce 0xd420280ea806b 0xdb403683ec806b)) (q (w 0x3842274057873e 0x2b4121406d81a2 0x452058c0d10117 0x3c24240e18052) (w 0x46e01e853281e3 0x48600680070821 0x2ce05d80b30539 0xdca05dc0e501a9))) (q (q (w 0x29206ac36905b2 0x8941f5404b8096 0xd6c0a083c8814b 0x4a60d1838f07ca) (w 0xe9202bc0c900ad 0xfaa064c3730076 0xc941b8412b8616 0x51619283cc8283)) (q (w 0x5140e6832507dd 0x51e0c68462828b 0xfaa00ec01d079d 0x4741f5414b8462) (w 0x47e08f83ea823b 0xfaa0b0c30907d5 0xbec1494163851a 0x5be18183ea82cb)))) (q (q (q (w 0xfaa092c2fb0249 0xbec11c4171845e 0x63e17d829082ef 0xfaa0c9c24707d5) (w 0x102c1f5419589c6 0x68e11f83ea832f 0x149a0e1c51307d5 0x9141f541cb85f6)) (q (w 0x7462aa83ea839b 0xfaa0eac30f07d5 0xc1c1f541e78abe 0x7b615583ea83d3) (w 0xfaa0f8c2fb0871 0x78c1f542138a56 0x85e25e83ea83c7 0xeda10dc54907d5))) (q (q (w 0xbec0b3422585f6 0x60e0c183ea82cf 0x74a114c2fb0579 0x35c1f541d385f6) (w 0x2d605a83ea81af 0x14f2117c2fb0a35 0xbec1f0423185f6 0x8fe17d83f88473)) (q (w 0x10d2106c2fb0419 0x94c1f5424385f6 0x30e17d80c2848b 0xfaa116c22d07d5) (w 0xd8c1f542478a4a 0x8601083be849b 0x6c2129c577041d 0x6c603183dd00aa)))))) (q (q (q (q (q (w 0x125a12dc03507b1 0x67c1df425f884a 0xe7c129825f033f 0x100a129c0ad0096) (w 0xbdc19641db83b6 0x76c24b82bb02ba 0x94c07a841107ba 0x9bc031839f033e)) (q (w 0x129a025c04b004e 0x4403185230462 0x4ac11381b0833f 0xa3c2b1817f033e) (w 0x9bc03181db015a 0x124039804b037e 0x1cc0258469004e 0x12c22d80270092))) (q (q (w 0x12e013804900e6 0x7ea01ac0350739 0xbc00c412b8296 0xa740f580b3009e) (w 0x140c03980f50026 0x12401380ad03be 0xbe170838e8033 0xefa027c16300d9)) (q (w 0x25a036c36d00f6 0xb641da407b8672 0x42612d8108833f 0xfb201ac1a70069) (w 0xd641da41a78592 0x3440b241b18756 0x7ae208816483b7 0xf2200bc01700a1)))) (q (q (q (w 0x76c18a41fb86aa 0x43c18d41db880e 0x18c11c801b021a 0x6fc039812100e2) (w 0x436013817b03b6 0xb7c11f8445092d 0x2c608680b103b6 0x2c405581eb0185)) (q (w 0x1292055c38f004e 0x8c03240c38322 0x19616e83e48047 0x30e06181910751) (w 0x4361ef82d707b5 0xbb2087c2a307d1 0xbfc127417b8446 0xec20c8c2270072))) (q (q (w 0xfa20edc20b0066 0x13841f381db0682 0xd0408741db83ee 0xc9c0fe80a507ca) (w 0x5dc11983d9038e 0x34007819103b6 0x2fc10580330492 0x2fe007849b007a)) (q (w 0x172087c225092d 0x17424b41778456 0xb540c8c3af033a 0x71e1f3834507d2) (w 0xa54240800f0805 0x17c03183d908aa 0x76e16781c700aa 0xfa410580330779))))) (q (q (q (q (w 0x422019c34507ce 0x7ae019849f00c6 0x42403181d30305 0x7ac07a81070366) (w 0x71c01981db0096 0x2fc2864033804e 0x6ce12e810984a2 0xac26282f908b9)) (q (w 0x4240e6812683a7 0x4842b7412782c6 0x76e0b18314839b 0x1472085c10b01e9) (w 0x70e0b181c3040e 0x1512050c0a10215 0x28c009410b80c6 0x37c2a880968147))) (q (q (w 0x7fa0f5c0d10842 0x7f60ef82570296 0x7f41c7803503f5 0x29412b80af0296) (w 0x4e419981d1081e 0xd60b1851903be 0x52e07283910409 0x6741d7804b01dd)) (q (w 0xd0c16483b881df 0xe6407783d506ca 0x5e2077c01b033a 0x6c08980ef0112) (w 0xcc01381ea81df 0x6c15280ef00c6 0x13c01940ef84b6 0x3ca077c34501de)))) (q (q (q (w 0xa940778033004e 0xce075848f0036 0xcc24b40eb85c6 0xd2a089c15d01df) (w 0xcc121419d8066 0x4ee019813a83a3 0xd400681df0149 0x12740af849683f7)) (q (w 0x3ba0afc03303f6 0xf3c1c3802b005e 0x7ec1fb804902be 0x734098402b893a) (w 0xb94077402f8722 0x7360f883fe82bf 0x11ca0f8c44d01dd 0x127407741fd8066))) (q (q (w 0x8ae019844a844f 0x4f20d6c0330359 0xcc0d4413d8066 0x90e01983348353) (w 0x8f20ddc0330375 0xcc20e423d8066 0x93e01984168493 0xd62128c0330811)) (q (w 0xcc1aa42538066 0x15e019805684b7 0x43a0d8c0330361 0xaec07740338066) (w 0x97608b813a821f 0x7c2085c2470215 0x3ba12fc10b093a 0x42c24e8035005e))))))) (q (q (q (q (q (q (w 0x42c015825e805f 0x484182402f805e 0x3c003802b0456 0x1e017810b093a) (w 0xae098804f0575 0xac017c10b044d 0xb9c0174035800e 0x1c1e78035071e)) (q (w 0xbe23a80ee800f 0x6a201ac18901dd 0xbcc077410b829e 0x6a612d838e829f) (w 0x732096c1630259 0x6720e6c22905b2 0xb641ef422985ce 0x5241c7422b878e))) (q (q (w 0x45401381a884b7 0xf2402f80610866 0x1dc28080770a1e 0x1e4273835a822b) (w 0xdb403b811506fe 0x4560eb80ee80f3 0x3ba0d4c19d07b1 0xf74077425f89c2)) (q (w 0x99e08a838e84c3 0x25a134c42501dd 0x5e022816d002e 0x61a022c24f07d1) (w 0x91c00b80370626 0x1204013838f03ae 0x10b4020822d068a 0x10cc0cc82d0802f)))) (q (q (q (w 0xde0f4828f04ce 0x5bc0bf80ed04c1 0xadc14e80370246 0xe3c0eb80170122) (w 0x91c0b4826306fa 0x9c24080090016 0x10b400d83450686 0x1e403b80410182)) (q (w 0x14409981c08013 0x139c013800301b2 0x10b4004816b068a 0xe03c804100ee) (w 0x104013848104cd 0x1dc1a28323085a 0x119a001c00300f2 0xb9c09783130866))) (q (q (w 0x12400183c90442 0x7c03b8179071e 0x8c412b40098052 0x24039401784aa) (w 0xbb2004c04900ee 0x2400184cf003e 0x11e41c740038092 0x3dc05c805a8013)) (q (w 0x4441c7401f81ea 0x1060aa813c806f 0x14601680bf00e5 0xe4a02dc25d01b5) (w 0x56402d4079868a 0x246065838e80b7 0xe3a05cc0df071d 0x2741c740c1865e))))) (q (q (q (q (w 0x32e0f5838e813b 0x4f2027c04f071d 0x83c07740998132 0x19603280ee81b3) (w 0x11fa034c16300d1 0x94c1f440df82c6 0x8ac07740ed8792 0x4ce12983ba8223)) (q (w 0xb340c985170391 0x1a41c7413d82c6 0x5660fb844280d3 0x4b20b4c443071d) (w 0x4cc1e1416b82e2 0x5b60c2838e8267 0xeb20b7c499071d 0xa0413c4171833a))) (q (q (w 0xf2416c83e882f3 0x6660cf83aa830b 0xe3a0cfc26503cd 0x7060b182db062a) (w 0xf4a0f3c0bf0259 0x7220f4c3ff05b2 0x5ae0b1816b059a 0x7ae016831d08f1)) (q (w 0x3c6240802901e1 0x1e2115c43300ba 0x3bc078807983d6 0x6940ca40f18456) (w 0x3dc0f78459057e 0x341ea84b70a96 0x1cc07081b9001e 0x10bc028802d00aa)))) (q (q (q (w 0xd141a18391021a 0x524244838e801b 0x3c411580ef001a 0x3bc03c83450686) (w 0x6c1cf400d8456 0x6600c838e805b 0x34028c22501d9 0x4e40394079868a)) (q (w 0x3b60b180e18106 0x382078c07904d2 0x3c40068131049a 0x43a03cc34500f2) (w 0xd1403c805d001a 0x141410384aa801b 0x1e60fb80dd0582 0x38612c810907c9))) (q (q (w 0x5641c782db0485 0x1e61f48079031e 0x46403c805907b1 0x3404283af06fe) (w 0xe4c18a8418801b 0x8fc1f380ef02ca 0xe3a006c051001a 0x7040c2407983b6)) (q (w 0x341f480350632 0xec02d400d838e 0x16e07083008077 0xe3a006c3450019) (w 0x3441c74085819a 0x2a6054838e819b 0xe3a056c0ad071d 0x3d41c74027804e)))))) (q (q (q (q (q (w 0x34e07280d281a3 0xe3a070c0e50721 0x941c740f1820e 0x3d60728392804b) (w 0xe3a07bc495071d 0x150c1c741078892 0x436201838e8213 0xe3a087c563071d)) (q (w 0x111c1c74149862e 0x596215838e82b3 0xe3a0d2c273071d 0x39406e41b988da) (w 0x60e0c1838e81bb 0xe3a0e0c0e509e9 0x10f41c741c788ee 0x66e0cd838e83b7))) (q (q (w 0xe3a04fc09f071d 0x8dc1c7417d82fa 0x3a6074838e83d7 0xe3a079c0f3071d) (w 0x10ec1c740bd817a 0x486090838e83df 0xe3a072c0e50251 0x22c1c7407b80f6)) (q (w 0x12e025838e8117 0xe3a058c0b1071d 0x2841c7412983a6 0xae015838e8143) (w 0xf5200fc01f071d 0x3401641d38006 0x6000808e801b 0xefa047c00d068d)))) (q (q (q (w 0x12fc1d74207801a 0x1dc0c5422b840e 0x88c0088530845b 0xdc01283c901a2) (w 0xefc116807f01d6 0xf940c4815f07ca 0xfb4047800d0456 0x960aa81bc8023)) (q (w 0xd201bc02700e1 0x4600883410632 0x4203fc1f702d1 0x71c1ab408f84b6) (w 0x6c40d680f90202 0x341d481d9076a 0x440478137067e 0x662047c08f030a))) (q (q (w 0x89400880ef04b6 0x134c06a40d1867e 0x3440f4818b039a 0x74c03b801104b6) (w 0x8ac1f6408f811e 0x8b40b682ec81a3 0x23c008800d01a2 0x6b4073823a811f)) (q (w 0x39e04781570656 0x3ae03081f70419 0x14c2080c28901b9 0x39c1f641558446) (w 0xf62073c207075e 0xc340d582fd0202 0xcac08c81d30792 0x23c1d7833f05ce))))) (q (q (q (q (w 0x7b2047c3ed01ce 0x48c0e28093056e 0x37409682170466 0x3760fd816303ae) (w 0x272073c1f90435 0x84034c16300d2 0x4060068011011e 0x58c0b582a70995)) (q (w 0x55e10f853a8247 0x5cc0ba80c70001 0x45c259815302a2 0xb9c1e981570346) (w 0xee41e2818d01de 0x48c219822b07c6 0x3403481630202 0x609b8011011e))) (q (q (w 0x23c03480dd0069 0x14a063c1370022 0x58c0d1812d084e 0x14c0bd853a80a7) (w 0xb9c1e4815703ce 0x34034807701de 0x10cc0008003033e 0x4404780c70246)) (q (w 0x30c0b94001826e 0x640084053801a 0x6240d98115011f 0xb12063c0110002) (w 0x42069c1f701a6 0x314045407f80fe 0x9406a808100a6 0x1fc0cc843f0232)))) (q (q (q (w 0xf540088189001a 0x14c06981d680a7 0xb4c0638053806a 0x14a03fc0010682) (w 0x51c21f4053811e 0x9e402a80350332 0x59c22b820903e6 0x7d4008800d00a6)) (q (w 0x75c01a405380fe 0x452047c05301a6 0x23c0b3845703e6 0x1fc0c4801100a6) (w 0xefa029c0010682 0x3410e80c509b6 0x1fe1d781190312 0x4403f82bf0115))) (q (q (w 0x5c203fc01102d2 0x2041bf408f8332 0x3bc012805901aa 0x641ea83bf0222) (w 0x44006808f0232 0x66029807f0312 0x64012c1890089 0x22a00cc0010682)) (q (w 0x6600c8011010a 0x400c83410049 0x3401080788033 0xd2010c0190022) (w 0x5f2012c0210332 0x94099818d0a2a 0x440b18189001a 0x8408a80210032)))))))) (q (q (q (q (q (q (q (w 0x3b400840218312 0xd0401080770032 0x3d407740018002 0xe404c80088023) (w 0x1dc000802700e6 0x402e81f08033 0x9600081908043 0xaec12580ad0011)) (q (w 0x260108001004a 0x400480f50321 0x1dc0c581b48013 0x11607c81ba8043) (w 0x114c1df84370031 0x34012800101a2 0x6605685368003 0x600483410001))) (q (q (w 0x2a40b780e90371 0x26000839f008e 0x13b2012c001073d 0x57c1d04053804e) (w 0x153a02cc0090002 0x8e01180590002 0x2401182e507c9 0x92011c0df0013)) (q (w 0x8c00480598396 0xbd429d4023804a 0xa405140798a72 0x11c1a8853903ba) (w 0x24011802508fe 0x26004802500f2 0x2600480150049 0x14200ac0290ae9)))) (q (q (q (w 0x47400f40238012 0x11c0138165029a 0x146012801f8152 0x13dc1d740238046) (w 0xefc1f4802301fa 0x40c0774023801a 0x8c082839e80f3 0x1840c3407f8002)) (q (w 0x88417682d902b6 0xe7c004800d0792 0x20603f80010046 0x1f41c0812f00f1) (w 0x1fc0da8361007e 0x3400483c30262 0x1e60008023073e 0x2bc00580a50679))) (q (q (w 0x7407f85410396 0x1e40828021036a 0x3404083c3076a 0x8c1cf80770012) (w 0x83c019401d8002 0xe7a010c0590012 0x603b800100a6 0x9401a84d9003d)) (q (w 0x14200fc0090042 0x4f400e40238042 0x8400f802500c2 0xce0118009029e) (w 0x184019813d00b9 0x8400f8025003a 0x30c0858510803b 0x7c00e8207001a))))) (q (q (q (q (w 0xb9c1e4401f804a 0x2600480ef0043 0x7e00f84330046 0x74110824100d9) (w 0x22006c01f001a 0x7c000800d0866 0x2004c22f0003 0x33c000400d823e)) (q (w 0x7e0668000803b 0x2011c0630001 0x17c000402582fe 0xd604880008067) (w 0x2028c1090001 0x754000405381c6 0x1760a4800080b3 0x202fc0b90001))) (q (q (w 0x60c00040618426 0x1e6275800080c7 0x203ec1c10001 0x35c000407f88fa) (w 0x21605a80008103 0x2047c1430001 0x3cc0004091848a 0x28e05e80008133)) (q (w 0x2002c0050001 0x154400040a98242 0x12e0258000815f 0x2058c0b10001) (w 0x13c00040ab8156 0x2d60e18000809f 0x205cc4410001 0x1c00040bd8196)))) (q (q (q (w 0x60158000800f 0xae02f80f7012d 0x24404b80f1013d 0x8d40f7405f806a) (w 0x92c01540918496 0xc64134402b815e 0x1760c7805c813f 0x2be1ec820f0339)) (q (w 0x22061c15d03a1 0x192062c023003e 0x76a032c0c5047e 0x63c00f805d036e) (w 0xfb40d083be80bb 0x3e4039839f037e 0x92c0868091001e 0x8e4089806500ba))) (q (q (w 0x432048c06500ba 0x30c062c24b09fa 0x194048805d00ee 0x19601380bc80bb) (w 0xefc0d2819b0089 0x8c015815900be 0x66c180402b80ba 0x44a022c0230096)) (q (w 0x17e01180650056 0x1140ca814500cd 0x12c1ea819300be 0x1740118065051e) (w 0x1dc01b402b8056 0xefa015c0230056 0x120c04c813f035e 0xe7c12580a90902)))))) (q (q (q (q (q (w 0x19408780f90066 0xc9c1f1401f803e 0xac00f80ae806f 0xa3c0128216803f) (w 0x434025800f02b2 0x174015801f03d6 0x5740158260808b 0x31200fc01f008a)) (q (w 0x36412580730152 0x7c03b83d9064e 0x27a00fc0a30056 0x11c200fc01f0682) (w 0x7941dd402b864a 0x41a022c3c10786 0x2e04b80a10016 0x3ba025c2df01dd))) (q (q (w 0x115413640018002 0x202ec23907b2 0xc4026405f81b6 0x7bc22e80bf0026) (w 0x405681dd0496 0x14400780b28027 0x25c013809d00ea 0x7c045801f006a)) (q (w 0x405f81588063 0x5dc09a8161009b 0x2c4027800d00c6 0xc600f80310126) (w 0x14600f80350115 0x22c12d802500bd 0x7c01880b1009e 0x17e055801e8063)))) (q (q (q (w 0x25c060802709a9 0x18e01a801f0062 0x18c03081770099 0x7c02f804f0062) (w 0x2026c01f0116 0xf74028807b0032 0x7c02f8023009e 0x182000c04d004e)) (q (w 0xf741a180010026 0x13402f8023009e 0x2a000c01f0062 0x22c000801f006a) (w 0x4a4025400b803e 0xd04034800b02ee 0x28c00f800100be 0x2e12883e68003))) (q (q (w 0x8c0ef8049002d 0x49404a80ba8027 0x90a00bc07d0012 0x90a00cc0010912) (w 0xf6200fc0010042 0x1284035805b06a6 0xf410083d50072 0x3ac15f83e50a66)) (q (w 0x86404680170012 0x1c401e800f02aa 0xa42998201000a 0x412182e50032) (w 0x1741ea4005803e 0xcc01180550026 0x417283e5000a 0x5400f40058486))))) (q (q (q (q (w 0x4e00580008013 0x69a00bc08909e1 0xf541cf836d0686 0x7c00480170036) (w 0xaa40f64005800a 0x10040034009812e 0x6e0a080ee8033 0x7ea003c24f000d)) (q (w 0x1240f1401f800a 0xcc13a40218046 0x2018c06d004f 0x212019c3c10492) (w 0xd60028023008e 0xf600081d70351 0x25a023c0050042 0x7d400e81c9014e))) (q (q (w 0x5e402980590326 0xe7a024c00502c6 0x9d4025c36d06f2 0x1360118001077e) (w 0xdcc020c09b0081 0x401c804d074a 0x12c000404d877e 0x12e011806f00ee)) (q (w 0xe941b980c90081 0xefc000804d0096 0x11c011804907aa 0x25c15681ec8083) (w 0x39c0b18059003a 0x10401e401d82c6 0x1400180188083 0x1041088001077e)))) (q (q (q (w 0x85c01280e68007 0x4e404180b900ea 0x15c00cc00502c6 0xc1ea80410002) (w 0x96011812a8007 0x40eb800304bd 0xf62020c3410007 0x401083c90452)) (q (w 0x941ee4047800a 0x72415381ec804b 0x58c0118193059a 0x34004404b800a) (w 0x58c047804b042e 0x7f41f24009800a 0x12e1b683ed001b 0x241ea804d8002))) (q (q (w 0xe7c0018041008e 0x85401d81408007 0x1041ea80ef0013 0x11c001800105e6) (w 0xde40214003873e 0xd40d4403b893a 0x14000808105ce 0x58c24540038006)) (q (w 0xde41d38204806b 0x6e00d800101ea 0xf02020c3790001 0x13e0778047864a) (w 0xfa40208043049d 0x141a08001006a 0xe7c1a083bf0036 0x14001820b0102))))))) (q (q (q (q (q (w 0x6e00083410912 0x8f200ac0150005 0x49c1ea839b03ba 0x82c040839f02c6) (w 0xf141b380050006 0xbc201ac01b009e 0x65c05282f5016e 0x106002853b03ba)) (q (w 0x12841d382f50539 0x8c1bc853b03ba 0xd400083dd0282 0x20400d839f0082) (w 0x3bc00280030416 0x400d804108a6 0xa40f0401b8006 0xec00040358046))) (q (q (w 0x141058081073e 0x3840778003006a 0xd041df801b0002 0xe9a019c0330077) (w 0x13e0c0814106f2 0x11d4105808101de 0xcc00283410002 0xce001801b0076)) (q (w 0xee1ee80230401 0x121c02181fd006d 0x400a83d5006a 0xde001801b0066) (w 0x10e000815f07e9 0x541ea800d0001 0x6c01980370086 0x340af836e801b)))) (q (q (q (w 0xe7c00d8001006e 0x14001820b0102 0x10a413f808c801b 0x3c027807f02aa) (w 0xa42998071017e 0x20400083dd0046 0xefc00280030416 0x340174003801a)) (q (w 0xc4000801b0006 0x7fa006c3430007 0x58c09c80830172 0x840ff400f800a) (w 0x3c0264015800a 0x3e006801507aa 0x92004c00907a9 0x3400780090076))) (q (q (w 0xd140034009800a 0x2400280010006 0xd140208114800f 0x3400180090002) (w 0x3400383d50096 0x2400940078002 0xe001802d000e 0x122003c00501d9)) (q (w 0x7fc004c3410046 0x3e011811a801b 0x62006c00d09c1 0xd7a009c041003e) (w 0xe4037808701f6 0x85401580230276 0x45c0c083dd008e 0x4006801301b6))))) (q (q (q (q (w 0x114405a400d8006 0x7404381cf0a76 0x140b18009000e 0x90400140078006) (w 0x400380108013 0x340774007801a 0x4003801301ea 0x3e0078002800f)) (q (w 0x1c1a080130015 0x882003c001001a 0x1c03b80790482 0x840d440078006) (w 0x4003800501c2 0x2c07283d48017 0x2e00380090002 0xefc00081ff0795))) (q (q (w 0xd4113800b006a 0x1c00080e10016 0x1c07082608017 0x52a006c0010016) (w 0x34007804509c2 0x4005800901fe 0x1364134400b800e 0x7fa006c0070002)) (q (w 0x46077800d006a 0xe841fa80fb06b9 0xd041df801105ca 0x2400580070002) (w 0x11d400782608017 0x1c000800d0016 0x1c0138220800f 0x8c0d440078012)))) (q (w 0xfc040808505ce 0xc0028001000e 0x22401182028003 0xd1401e80030002) (w 0x400180170002 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2573325 : (runProg 5 (evenMask 217) (s2573325,get4 s2573325 0) p2573325).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h48 h59 h67 h79 h95 h112 h126 h128 h136
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u62 := (R (R (R Z4140 u48 48) u112 112) u126 126)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2573325 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33),(R u98 Z1936 98),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33)⟩,⟨(R u79 Z804 79),Z2364,(R u79 Z804 79),(R u79 Z804 79)⟩,⟨Z1202,(R (R Z2938 u59 59) u185 185),Z1202,Z1202⟩,⟨(R (R Z1495 u95 95) u125 125),Z3957,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u67 Z332 67),Z2043,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨Z950,Z2647,Z950,Z950⟩,⟨Z1274,(R u128 Z3116 128),Z1274,Z1274⟩,⟨(R u63 Z1562 63),Z4044,(R u63 Z1562 63),(R u63 Z1562 63)⟩⟩,⟨⟨(R u79 Z545 79),(R u98 Z2152 98),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u82 Z1012 82),(R (R Z2747 u119 119) u125 125),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1369,(R u128 (R u127 Z3295 127) 128),Z1369,Z1369⟩,⟨(R Z1653 u95 95),Z4074,(R Z1653 u95 95),(R Z1653 u95 95)⟩⟩,⟨⟨(R u79 Z648 79),Z2257,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u82 Z1115 82),(R u63 Z2821 63),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1424,Z3914,Z1424,Z1424⟩,⟨(R u98 Z1826 98),Z4130,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R u98 Z1948 98),(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨(R u79 Z809 79),Z2488,(R u79 Z809 79),(R u79 Z809 79)⟩,⟨Z1214,(R (R Z2961 u123 123) u125 125),Z1214,Z1214⟩,⟨Z1500,Z4022,Z1500,Z1500⟩⟩,⟨⟨(R u79 (R u67 Z344 67) 79),Z2076,(R u79 (R u67 Z344 67) 79),(R u79 (R u67 Z344 67) 79)⟩,⟨(R u67 Z960 67),Z2680,(R u67 Z960 67),(R u67 Z960 67)⟩,⟨(R u82 Z1316 82),(R u63 (R u62 Z3128 62) 63),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R (R Z1629 u64 64) u160 160),Z4050,(R (R Z1629 u64 64) u160 160),(R (R Z1629 u64 64) u160 160)⟩⟩,⟨⟨(R u79 (R u67 Z556 67) 79),Z2170,(R u79 (R u67 Z556 67) 79),(R u79 (R u67 Z556 67) 79)⟩,⟨Z1038,(R (R Z2752 u119 119) u125 125),Z1038,Z1038⟩,⟨(R (R Z1390 u95 95) u123 123),Z3317,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z4105 u48 48) u112 112),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨(R u79 Z752 79),Z2276,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1153 u151 151),Z2859,(R Z1153 u151 151),(R Z1153 u151 151)⟩,⟨Z1429,Z3928,Z1429,Z1429⟩,⟨(R u98 Z1837 98),(R (R Z4137 u48 48) u112 112),(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R (R Z2005 u111 111) u119 119),(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨(R u82 Z906 82),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1218,(R (R Z3017 u114 114) u126 126),Z1218,Z1218⟩,⟨(R u62 Z1516 62),Z4028,(R u62 Z1516 62),(R u62 Z1516 62)⟩⟩,⟨⟨Z398,Z2102,Z398,Z398⟩,⟨(R u18 Z983 18),(R Z2695 u114 114),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R u82 Z1329 82),(R (R (R u62 Z3201 62) u64 64) u190 190),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u128 Z1645 128),Z4059,(R u128 Z1645 128),(R u128 Z1645 128)⟩⟩,⟨⟨Z612,(R (R Z2217 u111 111) u123 123),Z612,Z612⟩,⟨Z1064,Z2789,Z1064,Z1064⟩,⟨Z1395,Z3495,Z1395,Z1395⟩,⟨(R u67 Z1779 67),Z4111,(R u67 Z1779 67),(R u67 Z1779 67)⟩⟩,⟨⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R Z2302 u173 173),(R (R (R u79 Z774 79) u95 95) u111 111),(R (R (R u79 Z774 79) u95 95) u111 111)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2884 u64 64) u184 184),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1447,Z3935,Z1447,Z1447⟩,⟨Z1866,Z4154,Z1866,Z1866⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),(R (R Z2010 u111 111) u119 119),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z917,(R (R Z2641 u119 119) u123 123),Z917,Z917⟩,⟨Z1248,(R (R (R Z3096 u59 59) u64 64) u188 188),Z1248,Z1248⟩,⟨Z1528,Z4034,Z1528,Z1528⟩⟩,⟨⟨Z512,(R (R Z2116 u73 73) u97 97),Z512,Z512⟩,⟨(R u82 Z1007 82),Z2700,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R (R Z1363 u59 59) u155 155),(R u63 Z3244 63),(R (R Z1363 u59 59) u155 155),(R (R Z1363 u59 59) u155 155)⟩,⟨Z1649,Z4063,Z1649,Z1649⟩⟩,⟨⟨Z628,Z2223,Z628,Z628⟩,⟨(R u82 Z1103 82),(R u63 Z2814 63),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1404,Z3903,Z1404,Z1404⟩,⟨Z1789,(R (R Z4124 u48 48) u112 112),Z1789,Z1789⟩⟩,⟨⟨Z788,(R (R Z2326 u111 111) u125 125),Z788,Z788⟩,⟨Z1182,(R u128 Z2905 128),Z1182,Z1182⟩,⟨(R Z1473 u157 157),Z3944,(R Z1473 u157 157),(R Z1473 u157 157)⟩,⟨(R (R Z1900 u69 69) u97 97),Z4159,(R (R Z1900 u69 69) u97 97),(R (R Z1900 u69 69) u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R u98 Z1937 98),(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨(R u79 Z805 79),(R u63 Z2394 63),(R u79 Z805 79),(R u79 Z805 79)⟩,⟨Z1210,Z2958,Z1210,Z1210⟩,⟨(R (R Z1496 u95 95) u125 125),Z4017,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u67 Z333 67),Z2047,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R u67 Z951 67),Z2652,(R u67 Z951 67),(R u67 Z951 67)⟩,⟨(R (R Z1282 u73 73) u81 81),(R u63 (R u62 Z3125 62) 63),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨(R u63 Z1566 63),Z4045,(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨(R u67 Z546 67),(R u98 Z2154 98),(R u67 Z546 67),(R u67 Z546 67)⟩,⟨Z1021,(R (R Z2748 u119 119) u125 125),Z1021,Z1021⟩,⟨Z1370,(R u128 (R u127 Z3297 127) 128),Z1370,Z1370⟩,⟨(R u98 Z1735 98),Z4075,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u79 Z660 79),Z2258,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u82 Z1120 82),(R u63 Z2823 63),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1425,Z3923,Z1425,Z1425⟩,⟨(R u98 Z1827 98),Z4131,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z1958,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨(R u79 Z811 79),Z2499,(R u79 Z811 79),(R u79 Z811 79)⟩,⟨Z1215,(R (R Z2964 u123 123) u125 125),Z1215,Z1215⟩,⟨Z1503,Z4023,Z1503,Z1503⟩⟩,⟨⟨(R u67 Z345 67),Z2091,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨Z961,Z2681,Z961,Z961⟩,⟨(R u82 Z1319 82),(R u63 Z3137 63),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R (R Z1630 u64 64) u160 160),Z4053,(R (R Z1630 u64 64) u160 160),(R (R Z1630 u64 64) u160 160)⟩⟩,⟨⟨(R u79 Z557 79),Z2183,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1051,(R u62 Z2755 62),Z1051,Z1051⟩,⟨(R (R Z1392 u95 95) u123 123),Z3318,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z1746,Z4108,Z1746,Z1746⟩⟩,⟨⟨(R u79 Z755 79),(R Z2297 u173 173),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1154 u151 151),(R (R Z2880 u64 64) u184 184),(R Z1154 u151 151),(R Z1154 u151 151)⟩,⟨Z1432,Z3930,Z1432,Z1432⟩,⟨(R u98 Z1839 98),(R (R Z4138 u48 48) u112 112),(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R Z2006 u111 111),(R u67 Z139 67),(R u67 Z139 67)⟩,⟨(R u82 Z907 82),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1231,(R (R (R Z3092 u59 59) u64 64) u188 188),Z1231,Z1231⟩,⟨(R u62 Z1519 62),Z4029,(R u62 Z1519 62),(R u62 Z1519 62)⟩⟩,⟨⟨Z399,(R (R Z2112 u73 73) u97 97),Z399,Z399⟩,⟨(R u82 Z997 82),(R Z2696 u114 114),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u82 Z1331 82),(R u63 Z3238 63),(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨Z1646,Z4060,Z1646,Z1646⟩⟩,⟨⟨Z614,(R (R Z2219 u111 111) u123 123),Z614,Z614⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R Z2805 u114 114) u126 126),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨Z1399,Z3756,Z1399,Z1399⟩,⟨Z1780,Z4112,Z1780,Z1780⟩⟩,⟨⟨(R (R (R u79 Z775 79) u95 95) u111 111),Z2320,(R (R (R u79 Z775 79) u95 95) u111 111),(R (R (R u79 Z775 79) u95 95) u111 111)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u128 Z2900 128),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R Z1469 u157 157),Z3936,(R Z1469 u157 157),(R Z1469 u157 157)⟩,⟨Z1880,Z4155,Z1880,Z1880⟩⟩⟩,⟨⟨⟨Z300,Z2011,Z300,Z300⟩,⟨Z935,(R (R Z2642 u119 119) u123 123),Z935,Z935⟩,⟨Z1262,(R u128 Z3110 128),Z1262,Z1262⟩,⟨Z1534,Z4035,Z1534,Z1534⟩⟩,⟨⟨Z522,(R u98 Z2145 98),Z522,Z522⟩,⟨(R u82 Z1009 82),(R Z2722 u181 181),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R (R Z1364 u59 59) u155 155),(R u63 Z3245 63),(R (R Z1364 u59 59) u155 155),(R (R Z1364 u59 59) u155 155)⟩,⟨(R u128 Z1650 128),Z4067,(R u128 Z1650 128),(R u128 Z1650 128)⟩⟩,⟨⟨Z637,Z2233,Z637,Z637⟩,⟨(R u82 Z1107 82),(R u63 Z2815 63),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1413,(R (R Z3909 u48 48) u112 112),Z1413,Z1413⟩,⟨(R u67 Z1790 67),Z4127,(R u67 Z1790 67),(R u67 Z1790 67)⟩⟩,⟨⟨Z789,(R (R Z2328 u111 111) u125 125),Z789,Z789⟩,⟨Z1190,Z2912,Z1190,Z1190⟩,⟨Z1478,Z3945,Z1478,Z1478⟩,⟨(R (R Z1901 u69 69) u97 97),Z4160,(R (R Z1901 u69 69) u97 97),(R (R Z1901 u69 69) u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R u98 Z1942 98),(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨(R u79 Z806 79),(R u63 Z2396 63),(R u79 Z806 79),(R u79 Z806 79)⟩,⟨Z1211,(R (R Z2959 u123 123) u125 125),Z1211,Z1211⟩,⟨(R (R Z1497 u95 95) u125 125),Z4018,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u79 Z334 79),(R Z2063 u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z952,Z2678,Z952,Z952⟩,⟨(R (R Z1285 u73 73) u81 81),(R u63 (R u62 Z3126 62) 63),(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩,⟨(R u63 Z1568 63),Z4046,(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩,⟨⟨(R u67 Z547 67),(R u98 Z2157 98),(R u67 Z547 67),(R u67 Z547 67)⟩,⟨Z1023,(R (R Z2750 u119 119) u125 125),Z1023,Z1023⟩,⟨(R Z1388 u95 95),(R u128 (R u127 Z3299 127) 128),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u98 Z1736 98),Z4077,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R Z2270 u112 112),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1129,(R u63 Z2824 63),Z1129,Z1129⟩,⟨Z1426,Z3924,Z1426,Z1426⟩,⟨(R u98 Z1828 98),(R (R Z4135 u48 48) u112 112),(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z1976,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨(R Z829 u112 112),Z2525,(R Z829 u112 112),(R Z829 u112 112)⟩,⟨Z1216,(R u62 Z2966 62),Z1216,Z1216⟩,⟨(R u62 Z1504 62),Z4024,(R u62 Z1504 62),(R u62 Z1504 62)⟩⟩,⟨⟨(R u79 Z346 79),Z2093,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u67 Z962 67),Z2682,(R u67 Z962 67),(R u67 Z962 67)⟩,⟨(R u82 Z1323 82),(R u63 Z3138 63),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R (R Z1631 u64 64) u160 160),Z4055,(R (R Z1631 u64 64) u160 160),(R (R Z1631 u64 64) u160 160)⟩⟩,⟨⟨(R u67 Z558 67),(R (R Z2191 u59 59) u171 171),(R u67 Z558 67),(R u67 Z558 67)⟩,⟨Z1053,Z2782,Z1053,Z1053⟩,⟨(R (R Z1393 u95 95) u123 123),Z3325,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z1763,Z4109,Z1763,Z1763⟩⟩,⟨⟨(R u79 Z761 79),(R Z2299 u173 173),(R u79 Z761 79),(R u79 Z761 79)⟩,⟨(R Z1155 u151 151),(R (R Z2881 u64 64) u184 184),(R Z1155 u151 151),(R Z1155 u151 151)⟩,⟨Z1437,(R (R Z3931 u48 48) u112 112),Z1437,Z1437⟩,⟨(R u98 Z1841 98),(R (R Z4139 u48 48) u112 112),(R u98 Z1841 98),(R u98 Z1841 98)⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),(R (R Z2008 u111 111) u119 119),(R u67 Z172 67),(R u67 Z172 67)⟩,⟨(R u82 Z910 82),(R (R Z2616 u59 59) u179 179),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1234,(R (R (R Z3093 u59 59) u64 64) u188 188),Z1234,Z1234⟩,⟨(R u62 Z1520 62),Z4030,(R u62 Z1520 62),(R u62 Z1520 62)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z2114 u73 73) u97 97),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u82 Z998 82),(R Z2697 u114 114),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u82 Z1332 82),(R u63 Z3239 63),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u128 Z1647 128),Z4061,(R u128 Z1647 128),(R u128 Z1647 128)⟩⟩,⟨⟨Z618,(R (R Z2221 u111 111) u123 123),Z618,Z618⟩,⟨(R (R Z1072 u69 69) u81 81),(R u63 Z2808 63),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨Z1400,Z3900,Z1400,Z1400⟩,⟨(R u67 Z1781 67),(R (R Z4115 u48 48) u112 112),(R u67 Z1781 67),(R u67 Z1781 67)⟩⟩,⟨⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R (R Z2323 u111 111) u125 125),(R (R (R u79 Z776 79) u95 95) u111 111),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u128 Z2902 128),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R Z1470 u157 157),Z3938,(R Z1470 u157 157),(R Z1470 u157 157)⟩,⟨Z1886,Z4156,Z1886,Z1886⟩⟩⟩,⟨⟨⟨Z310,Z2021,Z310,Z310⟩,⟨Z948,(R (R Z2645 u119 119) u123 123),Z948,Z948⟩,⟨Z1265,(R u128 Z3114 128),Z1265,Z1265⟩,⟨(R u63 Z1557 63),Z4040,(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩,⟨⟨(R u79 (R u67 Z543 67) 79),(R u98 Z2148 98),(R u79 (R u67 Z543 67) 79),(R u79 (R u67 Z543 67) 79)⟩,⟨(R u82 Z1010 82),(R Z2724 u181 181),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R (R Z1366 u59 59) u155 155),(R u63 Z3246 63),(R (R Z1366 u59 59) u155 155),(R (R Z1366 u59 59) u155 155)⟩,⟨(R u128 Z1651 128),Z4069,(R u128 Z1651 128),(R u128 Z1651 128)⟩⟩,⟨⟨Z638,Z2252,Z638,Z638⟩,⟨(R u82 Z1109 82),(R u63 Z2817 63),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1421,Z3912,Z1421,Z1421⟩,⟨(R u67 Z1791 67),Z4128,(R u67 Z1791 67),(R u67 Z1791 67)⟩⟩,⟨⟨Z791,(R u62 Z2339 62),Z791,Z791⟩,⟨Z1191,(R (R Z2934 u59 59) u185 185),Z1191,Z1191⟩,⟨Z1481,Z3946,Z1481,Z1481⟩,⟨(R (R Z1903 u69 69) u97 97),Z4162,(R (R Z1903 u69 69) u97 97),(R (R Z1903 u69 69) u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R u98 Z1943 98),(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨(R u79 Z808 79),(R u63 Z2399 63),(R u79 Z808 79),(R u79 Z808 79)⟩,⟨Z1213,(R (R Z2960 u123 123) u125 125),Z1213,Z1213⟩,⟨(R (R Z1499 u95 95) u125 125),Z4019,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u79 (R u67 Z343 67) 79),Z2064,(R u79 (R u67 Z343 67) 79),(R u79 (R u67 Z343 67) 79)⟩,⟨(R u67 Z953 67),Z2679,(R u67 Z953 67),(R u67 Z953 67)⟩,⟨(R (R Z1286 u73 73) u81 81),(R u63 (R u62 Z3127 62) 63),(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩,⟨(R u63 Z1571 63),Z4048,(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨(R u79 (R u67 Z555 67) 79),(R u98 Z2160 98),(R u79 (R u67 Z555 67) 79),(R u79 (R u67 Z555 67) 79)⟩,⟨Z1025,(R Z2751 u125 125),Z1025,Z1025⟩,⟨(R (R Z1389 u95 95) u123 123),(R u128 (R (R Z3316 u112 112) u126 126) 128),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u98 Z1739 98),Z4104,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u79 Z751 79),(R Z2275 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1136,(R u63 Z2826 63),Z1136,Z1136⟩,⟨Z1428,Z3925,Z1428,Z1428⟩,⟨(R u98 Z1836 98),(R (R Z4136 u48 48) u112 112),(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R Z1983 u167 167),(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1217,Z2995,Z1217,Z1217⟩,⟨(R u62 Z1510 62),(R (R Z4025 u48 48) u112 112),(R u62 Z1510 62),(R u62 Z1510 62)⟩⟩,⟨⟨Z396,Z2096,Z396,Z396⟩,⟨(R u67 Z963 67),(R Z2694 u114 114),(R u67 Z963 67),(R u67 Z963 67)⟩,⟨(R u82 Z1325 82),(R u63 Z3140 63),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R (R Z1632 u64 64) u160 160),(R (R Z4056 u48 48) u112 112),(R (R Z1632 u64 64) u160 160),(R (R Z1632 u64 64) u160 160)⟩⟩,⟨⟨Z609,(R (R Z2193 u59 59) u171 171),Z609,Z609⟩,⟨Z1058,Z2783,Z1058,Z1058⟩,⟨Z1394,Z3488,Z1394,Z1394⟩,⟨Z1778,Z4110,Z1778,Z1778⟩⟩,⟨⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R Z2300 u173 173),(R (R (R u79 Z773 79) u95 95) u111 111),(R (R (R u79 Z773 79) u95 95) u111 111)⟩,⟨Z1156,(R (R Z2883 u64 64) u184 184),Z1156,Z1156⟩,⟨Z1446,Z3934,Z1446,Z1446⟩,⟨Z1852,Z4153,Z1852,Z1852⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),(R (R Z2009 u111 111) u119 119),(R u67 Z175 67),(R u67 Z175 67)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2620 u59 59) u179 179),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1235,(R (R (R Z3094 u59 59) u64 64) u188 188),Z1235,Z1235⟩,⟨Z1527,Z4031,Z1527,Z1527⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R (R Z2115 u73 73) u97 97),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u82 Z1000 82),(R Z2699 u114 114),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1341,(R u63 Z3240 63),Z1341,Z1341⟩,⟨(R u128 Z1648 128),Z4062,(R u128 Z1648 128),(R u128 Z1648 128)⟩⟩,⟨⟨Z627,(R (R Z2222 u111 111) u123 123),Z627,Z627⟩,⟨(R (R Z1074 u69 69) u81 81),(R u63 Z2811 63),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨Z1401,Z3902,Z1401,Z1401⟩,⟨(R u67 Z1782 67),Z4118,(R u67 Z1782 67),(R u67 Z1782 67)⟩⟩,⟨⟨Z777,(R (R Z2325 u111 111) u125 125),Z777,Z777⟩,⟨(R (R Z1181 u95 95) u119 119),(R u128 Z2903 128),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R Z1471 u157 157),Z3943,(R Z1471 u157 157),(R Z1471 u157 157)⟩,⟨Z1892,Z4158,Z1892,Z1892⟩⟩⟩,⟨⟨⟨(R u79 (R u67 Z331 67) 79),Z2040,(R u79 (R u67 Z331 67) 79),(R u79 (R u67 Z331 67) 79)⟩,⟨(R u67 Z949 67),(R (R Z2646 u119 119) u123 123),(R u67 Z949 67),(R u67 Z949 67)⟩,⟨Z1268,(R u128 Z3115 128),Z1268,Z1268⟩,⟨(R u63 Z1560 63),(R (R Z4041 u48 48) u112 112),(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩,⟨⟨(R u79 Z544 79),(R u98 Z2151 98),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u82 Z1011 82),Z2745,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R (R Z1367 u59 59) u155 155),(R (R (R u63 (R Z3247 u59 59) 63) u64 64) u191 191),(R (R Z1367 u59 59) u155 155),(R (R Z1367 u59 59) u155 155)⟩,⟨(R u128 Z1652 128),(R (R Z4070 u48 48) u112 112),(R u128 Z1652 128),(R u128 Z1652 128)⟩⟩,⟨⟨(R u79 Z647 79),Z2253,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u82 Z1113 82),(R u63 Z2820 63),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1423,Z3913,Z1423,Z1423⟩,⟨(R u67 Z1792 67),Z4129,(R u67 Z1792 67),(R u67 Z1792 67)⟩⟩,⟨⟨Z794,Z2362,Z794,Z794⟩,⟨Z1192,(R (R Z2935 u59 59) u185 185),Z1192,Z1192⟩,⟨Z1490,(R (R Z3952 u48 48) u112 112),Z1490,Z1490⟩,⟨(R u98 Z1932 98),Z4163,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2573325 ok2573325)
