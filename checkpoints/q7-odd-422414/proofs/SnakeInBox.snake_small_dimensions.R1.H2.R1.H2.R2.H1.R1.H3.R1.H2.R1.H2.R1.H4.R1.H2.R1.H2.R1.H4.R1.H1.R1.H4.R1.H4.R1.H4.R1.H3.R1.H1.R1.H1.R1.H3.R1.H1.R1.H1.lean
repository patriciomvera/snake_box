import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2574681 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 86871082516496) (lf 155655) (lf 155655)) (lf 10773348927599370633250) (lf 1745101) (lf 127008828350631)) (node (node (lf 95117487743115) (lf 105563719991326) (lf 95117487743115) (lf 95117487743115)) (lf 11879686315) (lf 122609573945487) (lf 7852679219)) (node (node (lf 954862087250813074) (lf 12214640694) (lf 954862087250813074) (lf 954862087250813074)) (lf 133603213615283) (lf 14832804051) (lf 3195139)) (node (node (lf 51131384569883) (lf 136353267253326) (lf 51131384569883) (lf 51131384569883)) (lf 9150449853405433495704) (lf 6107586587) (lf 3522881))) (node (node (node (lf 2617368583) (lf 131951059927056) (lf 2617368583) (lf 2617368583)) (lf 88859811120682653817520134) (lf 127008023044231) (lf 136904835915977)) (node (node (lf 87420906365067) (lf 12214255651) (lf 87420906365067) (lf 87420906365067)) (lf 1360112928808026126) (lf 62127843434513) (lf 136905641320629)) (node (node (lf 100615985504407) (lf 12483117114) (lf 100615985504407) (lf 100615985504407)) (lf 12685058227) (lf 119311441748167) (lf 3457297)) (node (node (lf 157232243359766) (lf 868442) (lf 157232243359766) (lf 157232243359766)) (lf 1548349) (lf 139103322218653) (lf 3359063))) (node (node (node (lf 9740205152083120300038) (lf 15369175064) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 3288670247) (lf 14564335817) (lf 110016824868412175078228012)) (node (node (lf 7600842271574581174410) (lf 15436374118) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 35737416622097) (lf 123709085556881) (lf 136905641238745)) (node (node (lf 7896026205551489900678) (lf 133053792796736) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 101167352135846) (lf 53332287348809) (lf 3178789)) (node (node (lf 12953313437) (lf 16242221170) (lf 12953313437) (lf 12953313437)) (lf 139101174472885) (lf 193520556769360) (lf 3539297))) (node (node (node (lf 2885902347) (lf 113260167282716) (lf 2885902347) (lf 2885902347)) (lf 8560118009301034123400) (lf 6241755149) (lf 62129454063665)) (node (node (lf 5570224147) (lf 11677679662) (lf 5570224147) (lf 5570224147)) (lf 132503030849681) (lf 133605092925651) (lf 876603)) (node (node (lf 17044376608779) (lf 16107044931) (lf 17044376608779) (lf 17044376608779)) (lf 106115288719529) (lf 123709622509721) (lf 3277107)) (node (node (lf 15101075601) (lf 138554572243056) (lf 15101075601) (lf 15101075601)) (lf 581699) (lf 1876195) (lf 3277173)))) (node (node (node (node (lf 1335431) (lf 100065222246416) (lf 1335431) (lf 1335431)) (lf 1417385) (lf 1630279) (lf 1071984270166769830)) (node (node (lf 1171471) (lf 10603937822) (lf 1171471) (lf 1171471)) (lf 12685025453) (lf 8191291231262545068174) (lf 133605898215603)) (node (node (lf 17044108140551) (lf 131953610063926) (lf 17044108140551) (lf 17044108140551)) (lf 133603213598867) (lf 16443449557) (lf 3326211)) (node (node (lf 10537361557) (lf 14362124374) (lf 10537361557) (lf 10537361557)) (lf 4094124059) (lf 53332555817045) (lf 3227973))) (node (node (node (lf 10134560903) (lf 85772107743256) (lf 10134560903) (lf 10134560903)) (lf 100616656707719) (lf 8486466154191170060422) (lf 136905372803241)) (node (node (lf 96216999387271) (lf 1597603) (lf 96216999387271) (lf 96216999387271)) (lf 97318524477583) (lf 53331750363153) (lf 139104933028021)) (node (node (lf 118209782161559) (lf 138550948364346) (lf 118209782161559) (lf 118209782161559)) (lf 16443187381) (lf 122609976631495) (lf 3424537)) (node (node (lf 10671579287) (lf 16912449626) (lf 10671579287) (lf 10671579287)) (lf 68723839311917) (lf 1135028616360984732) (lf 3539287))) (node (node (node (lf 110511187370119) (lf 133051108442136) (lf 110511187370119) (lf 110511187370119)) (lf 7046832169) (lf 8560262142083443769480) (lf 139104127393965)) (node (node (lf 10035389090457605750796) (lf 16107462768) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 35737416572945) (lf 132505178546321) (lf 136905574121688)) (node (node (lf 10330573028832560988180) (lf 13826023502) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 1515577) (lf 66526426882073) (lf 3309861)) (node (node (lf 12953313425) (lf 16913309820) (lf 12953313425) (lf 12953313425)) (lf 139100905906333) (lf 123709890961617) (lf 3457383))) (node (node (node (lf 11476770955) (lf 10469810204) (lf 11476770955) (lf 11476770955)) (lf 58827831894059) (lf 14832771277) (lf 1657386792259289136)) (node (node (lf 12013707411) (lf 11677810734) (lf 12013707411) (lf 12013707411)) (lf 106114751733905) (lf 1744981) (lf 139104664527069)) (node (node (lf 50031738724379) (lf 16644595832) (lf 50031738724379) (lf 50031738724379)) (lf 136901614297257) (lf 136904298930389) (lf 3424567)) (node (lf 1008911880251703440) (lf 1630403) (lf 1892455) (lf 3375481)))) (node (node (node (node (lf 1597579) (lf 13087408144) (lf 1597579) (lf 1597579)) (lf 1876141) (lf 56630151012359) (lf 66527500755017)) (node (node (lf 43433863553039) (lf 126454441230366) (lf 43433863553039) (lf 43433863553039)) (lf 8707709976289488486540) (lf 8781650092016033906830) (lf 1099011914909499570)) (node (node (lf 30238650327059) (lf 105565599039546) (lf 30238650327059) (lf 30238650327059)) (lf 1482805) (lf 9003002018649834406036) (lf 3514795)) (node (node (lf 12684861589) (lf 131955757547606) (lf 12684861589) (lf 12684861589)) (lf 103916399648923) (lf 51133398229021) (lf 3162439))) (node (node (node (lf 11208351879) (lf 100065759117336) (lf 11208351879) (lf 11208351879)) (lf 127005875364007) (lf 4899528713) (lf 8855486620552901755048)) (node (node (lf 113810124955787) (lf 14362632278) (lf 113810124955787) (lf 113810124955787)) (lf 792729753094504590) (lf 114912858316945) (lf 9298276040562678857908)) (node (node (lf 100615985488007) (lf 117660629778496) (lf 100615985488007) (lf 100615985488007)) (lf 1396146674501828646) (lf 999917878962176198) (lf 3391773)) (node (node (lf 14966579351) (lf 131956428636256) (lf 14966579351) (lf 14966579351)) (lf 106115557187757) (lf 14967038159) (lf 3539291))) (node (node (node (lf 110512261177481) (lf 10469269532) (lf 110512261177481) (lf 110512261177481)) (lf 11342766217) (lf 58829979639883) (lf 16175194343)) (node (node (lf 11879456905) (lf 16912449571) (lf 11879456905) (lf 11879456905)) (lf 106114751783085) (lf 8855446076609906966672) (lf 1024115)) (node (node (lf 14563877015) (lf 1597530) (lf 14563877015) (lf 14563877015)) (lf 66524816023607) (lf 66526963769369) (lf 3309863)) (node (node (lf 12953297049) (lf 136354877866086) (lf 12953297049) (lf 12953297049)) (lf 1441187618913452080) (lf 1859683) (lf 3285391))) (node (node (node (lf 11476885643) (lf 133051376877596) (lf 11476885643) (lf 11476885643)) (lf 102816082649227) (lf 15906480269) (lf 132506789224625)) (node (node (lf 12013756563) (lf 102266795671606) (lf 12013756563) (lf 12013756563)) (lf 7084346957107568115856) (lf 5704933397) (lf 139104597409980)) (node (node (lf 85232590957988797898440714) (lf 13825163342) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 136901614280857) (lf 136903761928345) (lf 3391803)) (node (lf 417827) (lf 696393) (lf 1612345848116068390) (lf 3506553)))) (node (node (node (node (lf 1105927) (lf 123154966773776) (lf 1105927) (lf 1105927)) (lf 56628540153895) (lf 118210990497927) (lf 108807456308923179341512744)) (node (node (lf 25840603750407) (lf 136350046027806) (lf 25840603750407) (lf 25840603750407)) (lf 11142049619144025096206) (lf 53331750412361) (lf 66528306159669)) (node (node (lf 87421443301523) (lf 12482986042) (lf 87421443301523) (lf 87421443301523)) (lf 4094107701) (lf 1540279456911474710) (lf 3211529)) (node (node (lf 1302559) (lf 15033172058) (lf 1302559) (lf 1302559)) (lf 103366643826842) (lf 68725987057693) (lf 3457359))) (node (node (node (lf 13356032135) (lf 113259898847256) (lf 13356032135) (lf 13356032135)) (lf 8486322024707362447522) (lf 14027399367) (lf 7315742763)) (node (node (lf 113811198697607) (lf 15033720928) (lf 113811198697607) (lf 113811198697607)) (lf 1071952929991475342) (lf 132506252353743) (lf 1693419988130267192)) (node (node (lf 6715326495144419672198) (lf 15369502784) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101717107957927) (lf 999917328870719638) (lf 3440927)) (node (node (lf 122606218076303) (lf 15436914790) (lf 122606218076303) (lf 122606218076303)) (lf 139100906021045) (lf 1843297) (lf 3440993))) (node (node (node (lf 1138699) (lf 102265050841116) (lf 1138699) (lf 1138699)) (lf 15637815465) (lf 1679437) (lf 16040911023)) (node (node (lf 3422724115) (lf 11677491246) (lf 3422724115) (lf 3422724115)) (lf 97318524493969) (lf 63227757764691) (lf 942187)) (node (node (lf 14564139161) (lf 1876163) (lf 14564139161) (lf 14564139161)) (lf 66524816023577) (lf 136903762043093) (lf 3506479)) (node (node (lf 15101075613) (lf 16643981418) (lf 15101075613) (lf 15101075613)) (lf 106115557171377) (lf 827491) (lf 3482023))) (node (node (node (lf 15944059559947) (lf 10940039198) (lf 15944059559947) (lf 15944059559947)) (lf 4094009387) (lf 1504246261309063238) (lf 1085498367650955440)) (node (node (lf 15944596496403) (lf 113261912113206) (lf 15944596496403) (lf 15944596496403)) (lf 92487031319405306755432466) (lf 7852499029) (lf 1958111)) (node (node (lf 102815008776339) (lf 126457662455886) (lf 102815008776339) (lf 102815008776339)) (lf 136901614182553) (lf 9150593986187708924056) (lf 3408193)) (node (lf 1466531) (lf 1745091) (lf 131407277777063) (lf 3416479))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 9663963152) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1384611) (lf 1876173) (lf 1071984270166999238)) (node (node (lf 95118293082253) (lf 13087522846) (lf 95118293082253) (lf 95118293082253)) (lf 12684992683) (lf 122609439662223) (lf 134706483716307)) (node (node (lf 954862087519248530) (lf 15369420854) (lf 954862087519248530) (lf 954862087519248530)) (lf 102816619585683) (lf 16443416787) (lf 3227907)) (node (node (lf 51131384569877) (lf 138552290541646) (lf 51131384569877) (lf 51131384569877)) (lf 9150449853405299277976) (lf 6107521051) (lf 3547567))) (node (node (node (lf 2617434119) (lf 133050571571216) (lf 2617434119) (lf 2617434119)) (lf 100617059377319) (lf 8486466157489772093634) (lf 136904835915945)) (node (node (lf 96216999387275) (lf 12215148598) (lf 96216999387275) (lf 96216999387275)) (lf 97318524510375) (lf 62128917192781) (lf 139104664576213)) (node (node (lf 118208171548823) (lf 131953878499386) (lf 118208171548823) (lf 118208171548823)) (lf 12148170901) (lf 119311441748119) (lf 3522833)) (node (node (lf 157232243359758) (lf 16107044954) (lf 157232243359758) (lf 157232243359758)) (lf 35738221977629) (lf 139103053717661) (lf 3424599))) (node (node (node (lf 9740205152083657170950) (lf 126454038577176) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 3825541159) (lf 15638077641) (lf 139104396091597)) (node (node (lf 7600842271574581174406) (lf 868387) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 62126769446959) (lf 132505178579089) (lf 136905641238713)) (node (node (lf 7896026205551422750854) (lf 136352327729216) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 101167352135830) (lf 66526963769431) (lf 3195173)) (node (node (lf 10671562897) (lf 16643981413) (lf 10671562897) (lf 10671562897)) (lf 139101174472877) (lf 1585320401323098192) (lf 3260771))) (node (node (node (lf 5033385995) (lf 117658213859356) (lf 5033385995) (lf 5033385995)) (lf 1400875) (lf 14027432139) (lf 1657386792527921232)) (node (node (lf 3422773267) (lf 123156980039726) (lf 3422773267) (lf 3422773267)) (lf 106114751766673) (lf 133605092909203) (lf 745531)) (node (node (lf 32437673631771) (lf 16107724912) (lf 32437673631771) (lf 32437673631771)) (lf 106115288719513) (lf 136903762043081) (lf 3309875)) (node (node (lf 1008893188419813520) (lf 136355683172466) (lf 1008893188419813520) (lf 1008893188419813520)) (lf 614467) (lf 1908965) (lf 3309941)))) (node (node (node (node (lf 1597575) (lf 102264245534736) (lf 1597575) (lf 1597575)) (lf 1482921) (lf 47834058006599) (lf 1071983720075411622)) (node (node (lf 43431850270727) (lf 123155906297886) (lf 43431850270727) (lf 43431850270727)) (lf 15906250925) (lf 8781587041621250719886) (lf 134156727894226)) (node (node (lf 30238650343447) (lf 133053121708086) (lf 30238650343447) (lf 30238650343447)) (lf 6863008549520194945170) (lf 16443482325) (lf 3350935)) (node (node (lf 12684861595) (lf 15369683030) (lf 12684861595) (lf 12684861595)) (lf 3959775259) (lf 53332555817037) (lf 3260741))) (node (node (node (lf 11208302727) (lf 86871619387416) (lf 11208302727) (lf 11208302727)) (lf 127005875314855) (lf 1646665) (lf 132506789159081)) (node (node (lf 96217938927759) (lf 13825064995) (lf 96217938927759) (lf 96217938927759)) (lf 96218744414351) (lf 62128917192721) (lf 9298276040563618513076)) (node (node (lf 100615985488019) (lf 12885450816) (lf 100615985488019) (lf 100615985488019)) (lf 16443220149) (lf 122609976631447) (lf 3490073)) (node (node (lf 10671579279) (lf 15369764960) (lf 10671579279) (lf 10671579279)) (lf 68723839311901) (lf 15101321431) (lf 3211609))) (node (node (node (lf 110512261111943) (lf 136349643374616) (lf 110512261111943) (lf 110512261111943)) (lf 3825541129) (lf 1663051) (lf 1135039063399366860)) (node (node (lf 10035389090457605750792) (lf 16241680498) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 62126769446953) (lf 132506252353681) (lf 136905574121656)) (node (node (lf 10330573028832560988168) (lf 14362001475) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 35737953558581) (lf 66526963769429) (lf 3326245)) (node (node (lf 15100797073) (lf 15435907174) (lf 15100797073) (lf 15100797073)) (lf 7084401006900703232156) (lf 15101305049) (lf 3211625))) (node (node (node (lf 10403045515) (lf 126454307012636) (lf 10403045515) (lf 10403045515)) (lf 58827026554891) (lf 15906513101) (lf 132507192107185)) (node (node (lf 10403111059) (lf 131953073193006) (lf 10403111059) (lf 10403111059)) (lf 132504104607913) (lf 5973385299) (lf 139104664527037)) (node (node (lf 50029859659795) (lf 16912449603) (lf 50029859659795) (lf 50029859659795)) (lf 136901614297241) (lf 136903762026649) (lf 3473719)) (node (lf 1008911880117485712) (lf 1663171) (lf 57731273252903) (lf 3424633)))) (node (node (node (node (lf 1335443) (lf 113259361976336) (lf 1335443) (lf 1335443)) (lf 1876149) (lf 98531217785703672605851654) (lf 66527500754985)) (node (node (lf 25840603750411) (lf 10604068894) (lf 25840603750411) (lf 25840603750411)) (lf 1433647) (lf 1712209) (lf 133605831098546)) (node (node (lf 30238650327047) (lf 13087752250) (lf 30238650327047) (lf 30238650327047)) (lf 4094074931) (lf 1761367) (lf 3547567)) (node (node (lf 12684861581) (lf 133055269191766) (lf 12684861581) (lf 12684861581)) (lf 103916399583387) (lf 68725718605853) (lf 3211591))) (node (node (node (lf 13355835527) (lf 102264782405656) (lf 13355835527) (lf 13355835527)) (lf 127005338427527) (lf 5436416009) (lf 9150634525732254580904)) (node (node (lf 113811198697611) (lf 737315) (lf 113811198697611) (lf 113811198697611)) (lf 1071953480082866342) (lf 123709085573321) (lf 2039929)) (node (node (lf 118208171532423) (lf 12885639232) (lf 118208171532423) (lf 118208171532423)) (lf 1396146674501828630) (lf 999917878962176150) (lf 3522845)) (node (node (lf 14966579343) (lf 133055940280416) (lf 14966579343) (lf 14966579343)) (lf 106115557187741) (lf 14967038111) (lf 3244381))) (node (node (node (lf 900812294115631238) (lf 10940022812) (lf 900812294115631238) (lf 900812294115631238)) (lf 15637749927) (lf 50033081278475) (lf 16175194319)) (node (node (lf 14026940553) (lf 16912769148) (lf 14026940553) (lf 14026940553)) (lf 97318524526737) (lf 8855446076609906933904) (lf 1024107)) (node (node (lf 12416393365) (lf 15033172035) (lf 12416393365) (lf 12416393365)) (lf 66524279136281) (lf 66526426767385) (lf 3359023)) (node (node (lf 15100780697) (lf 138553901154406) (lf 15100780697) (lf 15100780697)) (lf 175926223011896) (lf 106994141370980030466244642) (lf 3375473))) (node (node (node (lf 13624369291) (lf 136349911810076) (lf 13624369291) (lf 13624369291)) (lf 783720904639398026) (lf 8707854109071898132620) (lf 1085498367919587536)) (node (node (lf 14161240211) (lf 105565330604086) (lf 14161240211) (lf 14161240211)) (lf 8855301943827497320616) (lf 6241853525) (lf 139104597278908)) (node (node (lf 102815008792731) (lf 123159127523406) (lf 102815008792731) (lf 102815008792731)) (lf 106115288604825) (lf 9150593986187843240136) (lf 3277117)) (node (lf 811043) (lf 11953940565911115726914) (lf 1612345298024710182) (lf 3539321)))) (node (node (node (node (lf 2617319431) (lf 9664503824) (lf 2617319431) (lf 2617319431)) (lf 30239724199943) (lf 127008023109831) (lf 136905372803303)) (node (node (lf 43432789794823) (lf 138549069316126) (lf 43432789794823) (lf 43432789794823)) (lf 1360113478899417126) (lf 62127843434569) (lf 112434676543674628493180980)) (node (node (lf 100615582834835) (lf 123157785346106) (lf 100615582834835) (lf 100615582834835)) (lf 3825639445) (lf 1540279456911376406) (lf 3260681)) (node (node (lf 17044242358287) (lf 827482) (lf 17044242358287) (lf 17044242358287)) (lf 103366643761306) (lf 105181121517887267174711324) (lf 3490127))) (node (node (node (lf 7305658333200028598407) (lf 117657945423896) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8486285992611741450374) (lf 14564270279) (lf 7181262891)) (node (node (lf 113811198828687) (lf 1335397) (lf 113811198828687) (lf 113811198828687)) (lf 1450033) (lf 123709085573265) (lf 1693419988130136120)) (node (node (lf 7895918115861830975622) (lf 126456722931776) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 101717107957911) (lf 1777753) (lf 3473695)) (node (node (lf 999886538786652302) (lf 868453) (lf 999886538786652302) (lf 999886538786652302)) (lf 103916399599773) (lf 1585320401323098192) (lf 3473761))) (node (node (node (lf 1812062219) (lf 105563585773596) (lf 1812062219) (lf 1812062219)) (lf 12416524425) (lf 6241755211) (lf 16040714415)) (node (node (lf 5570207763) (lf 13087653934) (lf 5570207763) (lf 5570207763)) (lf 132503030849705) (lf 63228026216531) (lf 942171)) (node (node (lf 7969822186296669536392) (lf 15436636262) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288719541) (lf 119311441764505) (lf 3522863)) (node (node (lf 12953264273) (lf 16912449642) (lf 12953264273) (lf 12953264273)) (lf 12953559225) (lf 860261) (lf 3506545))) (node (node (node (lf 24740957921293) (lf 95668115193886) (lf 24740957921293) (lf 24740957921293)) (lf 3020251149) (lf 1504246261309063182) (lf 1085497268139327664)) (node (node (lf 29139004497941) (lf 117659958689846) (lf 29139004497941) (lf 29139004497941)) (lf 102816619602099) (lf 6241820693) (lf 1949918)) (node (node (lf 102815008776331) (lf 13825294414) (lf 102815008776331) (lf 102815008776331)) (lf 7084382990303170461848) (lf 6241869907) (lf 3440961)) (node (lf 1859747) (lf 1679561) (lf 128108608413863) (lf 3383707))))) (node (node (node (node (node (lf 1138823) (lf 10939924496) (lf 1138823) (lf 1138823)) (lf 1417379) (lf 1876181) (lf 1071984270166999206)) (node (node (lf 918828892453707914) (lf 113260301500446) (lf 918828892453707914) (lf 918828892453707914)) (lf 11611234445) (lf 131405532684431) (lf 134706483716275)) (node (node (lf 1237015) (lf 126456051843126) (lf 1237015) (lf 1237015)) (lf 133603213631667) (lf 14295916693) (lf 3285391)) (node (node (lf 10478164998020038606868) (lf 14362034262) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 1531963) (lf 12765561280206010400794) (lf 3178821))) (node (node (node (lf 4764917767) (lf 136349106503696) (lf 4764917767) (lf 4764917767)) (lf 96218610196615) (lf 7896134315035445444742) (lf 128108608430249)) (node (node (lf 113809185431691) (lf 12483584058) (lf 113809185431691) (lf 113809185431691)) (lf 97318524510351) (lf 53331750395921) (lf 139104664576181)) (node (node (lf 100615582834823) (lf 133053390143546) (lf 100615582834823) (lf 100615582834823)) (lf 16443154611) (lf 122610110881991) (lf 3178773)) (node (node (lf 157232243326990) (lf 16241279066) (lf 157232243326990) (lf 157232243326990)) (lf 68723839311925) (lf 139103053652125) (lf 3473751))) (node (node (node (lf 84122371432583) (lf 10201415704) (lf 84122371432583) (lf 84122371432583)) (lf 2751782921) (lf 15638143177) (lf 139104396091565)) (node (node (lf 7600842271574514024582) (lf 1335402) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 62125695688721) (lf 132506252353737) (lf 136905641107641)) (node (node (lf 1253401) (lf 138551351017536) (lf 1253401) (lf 1253401)) (lf 101167352037526) (lf 53332287348761) (lf 3227941)) (node (node (lf 12953313433) (lf 16644874360) (lf 12953313433) (lf 12953313433)) (lf 139101174472861) (lf 15101321437) (lf 3359079))) (node (node (node (lf 5033517067) (lf 10469720092) (lf 5033517067) (lf 5033517067)) (lf 32438747504683) (lf 14832738507) (lf 1657386792527921200)) (node (node (lf 5570453523) (lf 11677769774) (lf 5570453523) (lf 5570453523)) (lf 132504104607917) (lf 963886882651390098) (lf 2072701)) (node (node (lf 50029859676187) (lf 16241942642) (lf 50029859676187) (lf 50029859676187)) (lf 136902151184567) (lf 119311441666201) (lf 3326259)) (node (node (lf 1008911880251736216) (lf 138554706460786) (lf 1008911880251736216) (lf 1008911880251736216)) (lf 680003) (lf 1941733) (lf 3342709)))) (node (node (node (node (lf 1204363) (lf 105562780467216) (lf 1204363) (lf 1204363)) (lf 1876137) (lf 56630687948871) (lf 1908841)) (node (node (lf 25840603766799) (lf 10604027934) (lf 25840603766799) (lf 25840603766799)) (lf 15906349229) (lf 8781650092566125297806) (lf 134156727894194)) (node (node (lf 47830836387863) (lf 136351656640566) (lf 47830836387863) (lf 47830836387863)) (lf 8929043885775664726162) (lf 14832803989) (lf 3449251)) (node (node (lf 14832345243) (lf 126458199326806) (lf 14832345243) (lf 14832345243)) (lf 11584825526706189451290) (lf 68725987057755) (lf 3293509))) (node (node (node (lf 13355786375) (lf 10939990040) (lf 13355786375) (lf 13355786375)) (lf 127004935774343) (lf 5436416071) (lf 136904835670185)) (node (node (lf 113811198713999) (lf 13825761358) (lf 113811198713999) (lf 113811198713999)) (lf 131403384971431) (lf 123709085573325) (lf 9150688575524852891828)) (node (node (lf 118208171532435) (lf 13087801408) (lf 118208171532435) (lf 118208171532435)) (lf 1499191) (lf 118211661586583) (lf 3522841)) (node (node (lf 14966579355) (lf 126458870415456) (lf 14966579355) (lf 14966579355)) (lf 95509714816837451367415836) (lf 15101321423) (lf 3277145))) (node (node (node (lf 92919001391241) (lf 138548666662936) (lf 92919001391241) (lf 92919001391241)) (lf 11879653543) (lf 50033081294923) (lf 1080994217999302828)) (node (node (lf 14026940559) (lf 16643981347) (lf 14026940559) (lf 14026940559)) (lf 62126769446929) (lf 8855446076609906966728) (lf 136905573990584)) (node (node (lf 10268893321) (lf 14362894422) (lf 10268893321) (lf 10268893321)) (lf 35737953558569) (lf 66526426865689) (lf 3162407)) (node (node (lf 15101075615) (lf 131956831289446) (lf 15101075615) (lf 15101075615)) (lf 9298023808193998979228) (lf 15101305041) (lf 3342697))) (node (node (node (lf 11476787339) (lf 10469851164) (lf 11476787339) (lf 11476787339)) (lf 102816082665643) (lf 15906611405) (lf 132507057856689)) (node (node (lf 12013723795) (lf 133052584837166) (lf 12013723795) (lf 12013723795)) (lf 132503030800529) (lf 6241820755) (lf 139104664395965)) (node (node (lf 50029859659787) (lf 16913031292) (lf 50029859659787) (lf 50029859659787)) (lf 106115288703129) (lf 136904298930377) (lf 3506487)) (node (lf 319523) (lf 1728707) (lf 1612345848116297798) (lf 3449251)))) (node (node (node (node (lf 1597587) (lf 117657408552976) (lf 1597587) (lf 1597587)) (lf 1026919682631073954) (lf 118211393167559) (lf 66528037642313)) (node (node (lf 43432789794827) (lf 131951999451166) (lf 43432789794827) (lf 43432789794827)) (lf 26941189349415) (lf 53331750412365) (lf 2007157)) (node (node (lf 47832447049751) (lf 113262180548666) (lf 47832447049751) (lf 47832447049751)) (lf 3557187605) (lf 48934106587207) (lf 3383707)) (node (node (lf 14832607389) (lf 136353804124246) (lf 14832607389) (lf 14832607389)) (lf 102816351084699) (lf 53332555767837) (lf 3293511))) (node (node (node (lf 11208417415) (lf 105563317338136) (lf 11208417415) (lf 11208417415)) (lf 127005875298439) (lf 7047159881) (lf 9150666052578913616040)) (node (node (lf 96217938911367) (lf 1335386) (lf 96217938911367) (lf 96217938911367)) (lf 1071953480082866318) (lf 132505178595529) (lf 66527500640313)) (node (node (lf 118209782210711) (lf 123158187999296) (lf 118209782210711) (lf 118209782210711)) (lf 1396146674501730326) (lf 972895731106496662) (lf 3359007)) (node (node (lf 87421577519247) (lf 136354475212896) (lf 87421577519247) (lf 87421577519247)) (lf 139101174472891) (lf 14966972575) (lf 3318163))) (node (node (node (lf 900812294652502150) (lf 95667980976156) (lf 900812294652502150) (lf 900812294652502150)) (lf 12416589993) (lf 113263389532354) (lf 16175194287)) (node (node (lf 7674638247921714299016) (lf 100067235512366) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030849709) (lf 1728595) (lf 1024091)) (node (node (lf 119309428007061) (lf 15033983072) (lf 119309428007061) (lf 119309428007061)) (lf 66524816023605) (lf 103972048106303450790821912) (lf 3440943)) (node (node (lf 12953297041) (lf 16107044970) (lf 12953297041) (lf 12953297041)) (lf 175926223011888) (lf 1035953273856082082) (lf 3441009))) (node (node (node (lf 13624500363) (lf 138548935098396) (lf 13624500363) (lf 13624500363)) (lf 837764100167843978) (lf 1695823) (lf 1085498367919587504)) (node (node (lf 14161436819) (lf 12214362166) (lf 14161436819) (lf 14161436819)) (lf 8855234388183685070992) (lf 7852466261) (lf 139104060407996)) (node (node (lf 102814874558611) (lf 13825253454) (lf 102814874558611) (lf 102814874558611)) (lf 136902151184553) (lf 8265118743802991411352) (lf 3350935)) (node (lf 1368227) (lf 1646787) (lf 131407277777123) (lf 3187075)))) (node (node (node (node (lf 4764803079) (lf 126453501706256) (lf 4764803079) (lf 4764803079)) (lf 56628540203047) (lf 118211393151111) (lf 132506789404873)) (node (node (lf 43433863536647) (lf 11677319203) (lf 43433863536647) (lf 43433863536647)) (lf 1360113478899417102) (lf 62128917192783) (lf 139104933028083)) (node (node (lf 118207768879251) (lf 15369453626) (lf 118207768879251) (lf 118207768879251)) (lf 7852236853) (lf 1540278906820018198) (lf 3326217)) (node (node (lf 1288046537603203086) (lf 1876058) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 846779546229620890) (lf 139103322218709) (lf 3539279))) (node (node (node (lf 1122313) (lf 10201284632) (lf 1122313) (lf 1122313)) (lf 8486322021408760414342) (lf 15638012103) (lf 1941613)) (node (node (lf 7600770206283894702214) (lf 1876131) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 35737416622125) (lf 132505178595473) (lf 13872496542763149099064)) (node (node (lf 7896026205551489900690) (lf 12885770304) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 101717107859607) (lf 53332287348821) (lf 3490079)) (node (node (lf 10671595673) (lf 1876074) (lf 10671595673) (lf 10671595673)) (lf 139100906021037) (lf 193520556802136) (lf 3490145))) (node (node (node (lf 2885804043) (lf 10469531676) (lf 2885804043) (lf 2885804043)) (lf 15637881001) (lf 5167996941) (lf 1080995317645164718)) (node (node (lf 1812127763) (lf 113261375242286) (lf 1812127763) (lf 1812127763)) (lf 106114751783057) (lf 50033618214931) (lf 942139)) (node (node (lf 1269787) (lf 868419) (lf 1269787) (lf 1269787)) (lf 101717107974297) (lf 123709622509769) (lf 3244337)) (node (node (lf 15100747921) (lf 133057014022256) (lf 15100747921) (lf 15100747921)) (lf 12953526449) (lf 893029) (lf 3539313))) (node (node (node (lf 9887797121271134789642) (lf 100066161770526) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 4094042157) (lf 1504246261309030414) (lf 1990771)) (node (node (lf 10182981059645553156114) (lf 12214550582) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 133602945179827) (lf 7852433429) (lf 3162371)) (node (node (lf 711654513434574986) (lf 131955220676686) (lf 711654513434574986) (lf 711654513434574986)) (lf 9150449853405433594008) (lf 6241869899) (lf 3473729)) (node (lf 434217) (lf 1745097) (lf 131407143526599) (lf 83572547584016))))) (node (node (node (node (node (lf 1204359) (lf 95667175669776) (lf 1204359) (lf 1204359)) (lf 1482915) (lf 1026937276964864194) (lf 1044962122311188646)) (node (node (lf 918828892453732493) (lf 117658348077086) (lf 918828892453732493) (lf 918828892453732493)) (lf 15906218155) (lf 8781650092566125297862) (lf 134706483585203)) (node (node (lf 17044108140563) (lf 12214681654) (lf 17044108140563) (lf 17044108140563)) (lf 133602945163411) (lf 14832836821) (lf 3293443)) (node (node (lf 10478164998020038606860) (lf 123159664394326) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 4094124075) (lf 1810525) (lf 3195205))) (node (node (node (lf 4765048839) (lf 138548129792016) (lf 4765048839) (lf 4765048839)) (lf 127005338443943) (lf 8486430125394151096454) (lf 136905372803273)) (node (node (lf 87420906365063) (lf 12886237248) (lf 87420906365063) (lf 87420906365063)) (lf 131403519221931) (lf 62128917192777) (lf 139104933028053)) (node (node (lf 118207768879239) (lf 136351925076026) (lf 118207768879239) (lf 118207768879239)) (lf 12685090997) (lf 122610110881943) (lf 3162391)) (node (node (lf 1288046537603203086) (lf 16643981402) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 35738221912093) (lf 1008927826794610844) (lf 3490135))) (node (node (node (lf 92919001325703) (lf 131951596797976) (lf 92919001325703) (lf 92919001325703)) (lf 3288670217) (lf 15638012041) (lf 132507057627309)) (node (node (lf 1187857) (lf 16107044899) (lf 1187857) (lf 1187857)) (lf 62126769446957) (lf 123709085524113) (lf 136904835801273)) (node (node (lf 10330428896601853558792) (lf 13825065027) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 100617260679318) (lf 66526426882121) (lf 3260709)) (node (node (lf 15100797081) (lf 16912449637) (lf 15100797081) (lf 15100797081)) (lf 139100905971869) (lf 15101321433) (lf 3424615))) (node (node (node (lf 10403029131) (lf 123155772080156) (lf 10403029131) (lf 10403029131)) (lf 58827026571307) (lf 15906480331) (lf 1657386792527724592)) (node (node (lf 10403094675) (lf 15369355310) (lf 10403094675) (lf 10403094675)) (lf 132503030833297) (lf 1089987672217763986) (lf 8389369917)) (node (node (lf 50029725442067) (lf 16643981379) (lf 50029725442067) (lf 50029725442067)) (lf 101717107875993) (lf 136903762043033) (lf 3359031)) (node (node (lf 1008911880251736208) (lf 138555109113976) (lf 1008911880251736208) (lf 1008911880251736208)) (lf 811075) (lf 2007269) (lf 3252619)))) (node (node (node (node (lf 1335435) (lf 9664225296) (lf 1335435) (lf 1335435)) (lf 1482925) (lf 47834057990151) (lf 66528037642343)) (node (node (lf 43432789811215) (lf 15369224222) (lf 43432789811215) (lf 43432789811215)) (lf 15906218125) (lf 8781650092566125265038) (lf 134156727763122)) (node (node (lf 47832447000599) (lf 138550679928886) (lf 47832447000599) (lf 47832447000599)) (lf 8929061900174174208146) (lf 16443416725) (lf 3482023)) (node (node (lf 121506572230805) (lf 14362165334) (lf 121506572230805) (lf 121506572230805)) (lf 103916399648939) (lf 53332555816989) (lf 3342661))) (node (node (node (lf 10134610055) (lf 95667712540696) (lf 10134610055) (lf 10134610055)) (lf 100617059360903) (lf 5973286983) (lf 9150666052579048063176)) (node (node (lf 96217938911371) (lf 14362001443) (lf 96217938911371) (lf 96217938911371)) (lf 131403384971407) (lf 132505178595533) (lf 9298262528114529304756)) (node (node (lf 118209782145171) (lf 113262583201856) (lf 118209782145171) (lf 118209782145171)) (lf 31339772698647) (lf 122609976533143) (lf 3244315)) (node (node (lf 10671546511) (lf 15033253984) (lf 10671546511) (lf 10671546511)) (lf 106115557187765) (lf 15101321375) (lf 3359067))) (node (node (node (lf 110511187435657) (lf 86871887822876) (lf 110511187435657) (lf 110511187435657)) (lf 12416524455) (lf 58829174317131) (lf 1135037413527748780)) (node (node (lf 14026940557) (lf 16644333688) (lf 14026940557) (lf 14026940557)) (lf 91882494582086001678942224) (lf 8265082710607389065360) (lf 136904768684216)) (node (node (lf 12416393367) (lf 737347) (lf 12416393367) (lf 12416393367)) (lf 35737953558553) (lf 66526963769417) (lf 3211559)) (node (node (lf 10537345169) (lf 133056342933606) (lf 10537345169) (lf 10537345169)) (lf 1581121) (lf 1013431976714764496) (lf 3178861))) (node (node (node (lf 13624270987) (lf 131951865233436) (lf 13624270987) (lf 13624270987)) (lf 102815948431499) (lf 14832738445) (lf 132507057660081)) (node (node (lf 14161207443) (lf 136351119769646) (lf 14161207443) (lf 14161207443)) (lf 132504104607889) (lf 7852433491) (lf 139104597410012)) (node (node (lf 50031738740763) (lf 117661569302606) (lf 50031738740763) (lf 50031738740763)) (lf 136902151184565) (lf 136904298930329) (lf 3522871)) (node (lf 352291) (lf 1859779) (lf 1612345848116297766) (lf 3473785)))) (node (node (node (node (lf 873787397950750854) (lf 9664413712) (lf 873787397950750854) (lf 873787397950750854)) (lf 1368103) (lf 127008023060679) (lf 66528037642281)) (node (node (lf 43433863536651) (lf 133051511095326) (lf 43433863536651) (lf 43433863536651)) (lf 26941189316623) (lf 62127843434573) (lf 66528306159701)) (node (node (lf 84023517438318590189256710) (lf 117660227125306) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 7852171315) (lf 1540279456911474758) (lf 3178761)) (node (node (lf 8117414155484147122316) (lf 138552827412566) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 103366643826858) (lf 53332555702301) (lf 3359055))) (node (node (node (lf 13355901063) (lf 13087473688) (lf 13355901063) (lf 13355901063)) (lf 6715398561535624495238) (lf 5973286921) (lf 7315742819)) (node (node (lf 113810124955783) (lf 15033172003) (lf 113810124955783) (lf 113810124955783)) (lf 1071953480082833550) (lf 114912858284177) (lf 1693419988130267224)) (node (node (lf 118209782145159) (lf 12885729344) (lf 118209782145159) (lf 118209782145159)) (lf 1396146124410372118) (lf 999917878962077846) (lf 3408159)) (node (node (lf 122606218076311) (lf 138553498501216) (lf 122606218076311) (lf 122606218076311)) (lf 103916399665309) (lf 1008928926440472734) (lf 3375457))) (node (node (node (lf 900812294652559497) (lf 100066027552796) (lf 900812294652559497) (lf 900812294652559497)) (lf 11879653513) (lf 112163810721930) (lf 16040911055)) (node (node (lf 1204243) (lf 105564793733166) (lf 1204243) (lf 1204243)) (lf 106114751783081) (lf 50033618231379) (lf 1024059)) (node (node (lf 12416393353) (lf 1597541) (lf 12416393353) (lf 12416393353)) (lf 66524816023593) (lf 123709622509781) (lf 3457327)) (node (node (lf 15100780689) (lf 16241279082) (lf 15100780689) (lf 15100780689)) (lf 175926222979120) (lf 1089996469384528034) (lf 3457393))) (node (node (node (lf 7453250302387237781643) (lf 10603487262) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1417261) (lf 44535523106831) (lf 1085498367919390896)) (node (node (lf 1220629) (lf 13087719478) (lf 1220629) (lf 1220629)) (lf 1466419) (lf 5973385237) (lf 1139544861982818492)) (node (node (lf 102814874558603) (lf 15369617486) (lf 102814874558603) (lf 102814874558603)) (lf 136902151184537) (lf 9150562459341049888920) (lf 3375425)) (node (lf 1400995) (lf 1679555) (lf 128108608643271) (lf 3219847)))) (node (node (node (node (lf 1543626759) (lf 9664544784) (lf 1543626759) (lf 1543626759)) (lf 88859811084653856798556166) (lf 127007486173319) (lf 132506789404841)) (node (node (lf 43433863667727) (lf 11678277678) (lf 43433863667727) (lf 43433863667727)) (lf 1360113478899384334) (lf 53331750412305) (lf 136905641320661)) (node (node (lf 87421443301511) (lf 126456320278586) (lf 87421443301511) (lf 87421443301511)) (lf 12416622771) (lf 122610110882003) (lf 3293453)) (node (node (lf 1288046537603203086) (lf 15435874394) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 102816283967642) (lf 139103322218701) (lf 3342675))) (node (node (node (lf 40133852274697) (lf 123155503644696) (lf 40133852274697) (lf 40133852274697)) (lf 1384489) (lf 13490512009) (lf 68727060930667)) (node (node (lf 7600842263877932630150) (lf 15435874339) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 35737416622121) (lf 132506252353741) (lf 1693419987324829752)) (node (node (lf 7896026202252887867526) (lf 131954281152576) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 828762948696850582) (lf 66526426882133) (lf 3522847)) (node (node (lf 10671595665) (lf 16107044965) (lf 10671595665) (lf 10671595665)) (lf 139100906021021) (lf 193520556802128) (lf 3514795))) (node (node (node (lf 5033287691) (lf 13087506460) (lf 5033287691) (lf 5033287691)) (lf 15637749897) (lf 6241787981) (lf 1974385)) (node (node (lf 3422740499) (lf 117659421818926) (lf 3422740499) (lf 3422740499)) (lf 132504104607919) (lf 102158438020455122562727954) (lf 876635)) (node (node (lf 17044376608787) (lf 1597546) (lf 17044376608787) (lf 17044376608787)) (lf 136901614297269) (lf 136904298930391) (lf 3162419)) (node (node (lf 15101075609) (lf 136355548954736) (lf 15101075609) (lf 15101075609)) (lf 106115490054320) (lf 958565) (lf 3178869))) (node (node (node (lf 86321394720907) (lf 102265185058846) (lf 86321394720907) (lf 86321394720907)) (lf 4094009357) (lf 1504245711217672206) (lf 7852679251)) (node (node (lf 117108525703317) (lf 123157516910646) (lf 117108525703317) (lf 117108525703317)) (lf 102816485367955) (lf 14564368595) (lf 3187075)) (node (node (lf 1286173) (lf 133054732320846) (lf 1286173) (lf 1286173)) (lf 9150418326558640242840) (lf 6241869851) (lf 3506497)) (node (lf 434221) (lf 1876169) (lf 131407143526567) (lf 85771570872336))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x27a640c82c511c5 0x235a2eec5dd0c81 0x2032320c2c5059a 0x190632088070586) (w 0x12324f5c441080d 0xa724f6c4910872 0x1fec3e249ef811a 0x27c63fd87348f8b)) (q (w 0x27d60d089f38eee 0x26d24fbc7ed0ea9 0x210a4fcc9ad0c1e 0x27f630789fb8aa2) (w 0x211a4ffc7fb0eed 0x28064ef89b10aa2 0x1fba501c0eb0731 0x28163e486b90e1e))) (q (q (w 0x26b2503c7130f01 0x1dfa4fdc9d113f6 0x282639e83d70e22 0x1faa505c15d0731) (w 0x283e3bd8a0d8fda 0x284e1eb8a118d72 0x1f563f587ed0fa9 0x101a50ac4410af1)) (q (w 0x1fec3a94a178aca 0x286e4f887e89433 0x1fac50ec7ed0f71 0x1aec50fc5c10fd7) (w 0x288e30786b69443 0x694512c9f10f6d 0x249a514c5c1144f 0x21fa515c9a70dc6)))) (q (q (q (w 0x1fa2516c8890dc6 0x1fec3db4a2f8ff6 0x28ce51285c09463 0x28d64d186e31245) (w 0x28de4cf86e3123d 0x28e64e684ab1039 0x28ee44a84ab1001 0x8043c687b50e91)) (q (w 0x1c3c3e44a3d87e6 0xd1c12783428f93 0x290651981a0947f 0x1d9a4ffc9ff0ea5) (w 0x28142f74a2f945e 0x290e1298634940b 0x123c522c46313d5 0x12c425b8406948f))) (q (q (w 0x29260e78844896f 0xa6a525c7130e7d 0x98c1cd4a4d843a 0x68c14e815d149f) (w 0x1cd638a87350ea6 0xe5a528ca190fa5 0xb0c1eb4a53860a 0x268c2c7886e94ab)) (q (w 0x1d5c3ec873a94af 0x296e371891a94b3 0x170252ec57f0345 0x49c29b4a5f8956) (w 0x1b7c370891894c3 0x29960b781a294c7 0xa72523ca470921 0x21ec43f8a6784d2))))) (q (q (q (q (w 0x163c0de886294d3 0x150c2a889851076 0x19a2535c5c10b7e 0x1f4c1eb85c10d6a) (w 0x5a35ac7770f6e 0x1d7a536c1f90612 0x4d40dd475f8fea 0x29c61a8833094df)) (q (w 0x14da539c3290d61 0x8ea53ac4390882 0x68a53bc039082e 0x29ee1508a7994b2) (w 0xf4c0d183a11415 0x1c5438787770e76 0x6923a9c7530eae 0xc7c1854a7d8216))) (q (q (w 0xa0c14386f08617 0x1c3c3ab829e94ff 0x2a0e0d2873b1503 0x1a3a542c5670d9d) (w 0x27cc0d24a878d3a 0x24a2545c3d51513 0x852546c9450766 0xefc4884a8f86da)) (q (w 0x1b22546ca8d078a 0xefc1cc4a918c4e 0x253445880169527 0x2a5e3df87bc952b) (w 0x2a6e2df8a998efe 0x1f643cc4a9d87aa 0x1d643df879a953f 0x1c3638687688f37)))) (q (q (q (w 0x67c550ca250b7d 0x1edc3fd87ae9547 0x246436a89288f5f 0x1dc63fc8770954b) (w 0x2a9e48d83bf136d 0x22d64a888b5002d 0x2aa648c817502ee 0x25b6469896d002d)) (q (w 0x229e49688a7002d 0x22e645c8955002d 0x229648988a5002d 0x101a555c41b090d) (w 0x2a3a556c59f0b3a 0x156c50b4a8f86e6 0x285e54c83d48ab7 0x1df23abc70f0ead))) (q (q (w 0xd2419a4a819502 0x24bc32d88d6955f 0x2ace25684069563 0x1d9a45ec8bd002d) (w 0x283c35d4ab58ff6 0x2ae650383d4956f 0x1db255dcab50eed 0x1cf419a8abd8e22)) (q (w 0x17942f386ee957f 0x2b0e3f687a29583 0x2b1e28d8ac58e72 0x1fa4564c7fb0f41) (w 0x1ce2566c51b1597 0x1c4c3ee4acf8e1a 0xcda3c0c7810cd2 0x1ea2568c73d157a)))))) (q (q (q (q (q (w 0x228c00b4ad38e26 0x1c4c3ad48a391ee 0x23ec1a889948e27 0x8c41a3475b9262) (w 0x23ec2a1890c95ab 0x2b243db4ad791fe 0x2b6e2df851b15b3 0x852388c7110e79)) (q (w 0x234c547473d84a6 0x2b761d883b51392 0x1d8256fcac7033d 0x1c163a382f90e0a) (w 0x22c64c588b10429 0xe5a570c78507e5 0x1bc2571c1f703f2 0x2a3c572c5e50bce))) (q (q (w 0x234c10a4a8f95c6 0xdcc54788d39392 0x1c2c3a54ae386da 0x1ac15c470b8402) (w 0x2b9e3cb847c8e97 0x24fa574c69d0d99 0xa041cb4aeb8cd2 0x1cf2576c3b107be)) (q (w 0x1b3436785e70d42 0x179c346473d83ea 0xe62578c5e115df 0x1c41cb4af3876a) (w 0x1b41cf4af58732 0x2be650c87b695ef 0x22e257dc5bf053e 0xd1a57ec8e304e2)))) (q (q (q (w 0x22d257fc1f503f2 0x6ea580c17b02f2 0x14e2581c17b015e 0x2b9a582c3e907da) (w 0x16fc573c7b70e2a 0x2ec2da81ba960f 0x2c2e16f83de9613 0xf52586c69d0d19)) (q (w 0x16b437d4b0f9502 0x1e5e3fd87969623 0x2b3c0ce4b138f6e 0x2c5e32c86fa962b) (w 0x6763d48a4b0339 0x1cea58cc69d0d91 0x190c33b4b1b953e 0x89c30f8608963b))) (q (q (w 0x1dbc569851a963f 0x1da64fb876895a7 0x10a24fbc65b1621 0x2b1c0d24b2187d2) (w 0x248437189a09647 0x19643044a6394c6 0x8c415c4b258462 0x2ca613882b8964f)) (q (w 0x2cae43683ab13b5 0x2cb61f483ef0c15 0x692597c60f0be1 0x1d2c1cd4b319412) (w 0x5a3a5c6f904e2 0x5a44fc89f11b6 0x40a46dcb0515fe 0x63e073850d031e))))) (q (q (q (q (w 0x14364a488ad002d 0x2662456c3230205 0x1a2a57fc86702ca 0x8ea599c5e10bce) (w 0x110c319423b83ea 0xe5a59ac6770cea 0x1b2a59bc3af05f6 0xd0a59cc5e30bce)) (q (w 0x19e259dc11b0606 0x1f5a59ec441088a 0x150c4774b3f8e1e 0x164c4cc4b4191be) (w 0x123a2c9c867136e 0x82c1be4b43883e 0x83c1bf437d8702 0xb041eb43818412))) (q (q (w 0x2d1e12a82f0968b 0x2d2647e821d133d 0x2d2e13182f7072d 0x193a2e1c7eb0b85) (w 0xc9c1cc464f8bca 0x1da41504b4d863e 0x2d463fa86fc969f 0x2d4e10080030e82)) (q (w 0x205a133c26704d6 0x1aea135cb01014e 0x27fc1ea4b558aa2 0x1bf40014b57853a) (w 0x10e459046fd8dfe 0x1c543b383328dff 0xcd451786be8e2b 0x124437f848c945f)))) (q (q (q (w 0x2d6614082748dff 0x2d6e1a783511095 0x293a11cc1f50471 0x12d42034b5d8742) (w 0x2d7e1a986ba896b 0x170c5aac35316a9 0x110c26745c38aa2 0x29c25b0c6750cee)) (q (w 0xf5a5b1c3d71576 0xb143344b6586a2 0x1c3c3be4b678956 0x2da628585a68e1f) (w 0xf5c387c70f0fad 0x1a541d086f296d7 0x2dbe255866896db 0x2dc6496835112d1))) (q (q (w 0x7925b9c5090d59 0x2aec1994b75876a 0x1bca5bcc3d316ef 0x23440c4b7b864a) (w 0x1bca5bfc88b16fb 0xad25c0c5870d2a 0xad25c1c2830512 0xd841ef4b85849a)) (q (w 0x19be337864c970f 0xe845c4c63d0de9 0x2e3630e86729717 0xcc2528ca510539) (w 0x142c37a4b8f843a 0x2e4e087883e9723 0x1bca5cac4b90b9d 0xaec3334b97876a))))))) (q (q (q (q (q (q (w 0x2e6e33c893e9733 0x2e7647582c11041 0x2e725cfc2930586 0xd4c4a14b9d8c82) (w 0x2e8e31f86669743 0x12423e3c7ed0f8d 0x2aaa5d2c6570836 0xe429c4aab8cae)) (q (w 0x141c2034ba7806a 0xc401c84889753 0x19dc12c86329757 0x15742034bad8ce6) (w 0x107429c4baf8aae 0x2ece3b4829a9763 0xe0a5dac56d080d 0x152435d4bb78412))) (q (q (w 0x2eee18f837a9773 0x1b24366825d0c61 0x12ce2598ab2977b 0x1242559ca510ccd) (w 0x8ea5dfc65b0176 0x2f0e1a18bc1849e 0x20b400b4bc5868e 0x2d443c2482d906e)) (q (w 0x17523c2c3f30006 0xcac3584b518cb2 0xecc2d44bc78dda 0x80c00b4bc9876a) (w 0x131626284068407 0xd1a5e5c5d10d19 0xc141cf4bcd860a 0x2f461d8839a979f)))) (q (q (q (w 0x5a64c2816910c5 0x17525d9cbb3066d 0x14420345d58bc2 0x285c2de4051841a) (w 0x2f4e3df87da942f 0x1a2a530c55b14c1 0x15142de4bd58a16 0x18b42b186c897af)) (q (w 0x1b2412e86cc97b3 0xccc55d83d697b7 0x235404688089577 0x1c16382820097bb) (w 0x268a340c3170d02 0x11bc06a4bdf8dbe 0x2b1428c4be188d2 0x28942de4be38342))) (q (q (w 0x6825f3c1a117cb 0xc143494be9821a 0xccc56781a497d7 0x2fbe1d583d297db) (w 0x2fc619286870d59 0x19d255bcab707a5 0x2b642e04bf385d6 0x135c3c24ad98a36)) (q (w 0x15a45da4bf589ba 0x12fe25f84c48ad3 0x1316192832b072d 0x127c519ca330345) (w 0x58c0d04bb5811e 0x154450f86be97ef 0x106c29c4a1f8c1e 0x2e1415c4bf98b62))))) (q (q (q (q (w 0x12325fdc65b170b 0x1ef2246c07300d6 0xc1434647bd97a6 0x1704589847897a7) (w 0xccc55e87a697fb 0x2ffe17b8332957b 0x16f2600cacf0665 0x14623d1c7a3143a)) (q (w 0x1cfc3d081a10b02 0x1f043db87830ff6 0x146456281a48f43 0x287624e86628ff7) (w 0x2b1608a8ac70341 0xd12563c4990b81 0xfca601c22906ce 0x28c43b3478f8f1e))) (q (q (w 0x2c40dd47678b7a 0x301624985be9463 0x1e9a603c1150349 0x1f5433147a78f7e) (w 0x1f045038bee9813 0x1dbe3c1876e9817 0x14ca606c11516f1 0x16f2607c531006e)) (q (w 0x2ab43794c0b9816 0x303c21385309823 0x305624e85be9827 0x199a60bc53b0a61) (w 0x10a42454c19893a 0x173a214c6f90b62 0xd411d4c1b8abe 0x16fa60ec3410686)))) (q (q (q (w 0x1eec2e04c1f8956 0x1f5e33187d70fb2 0x173a610c1150341 0x1f8a611c46d08d6) (w 0xfcc34d878d0f6a 0x17b630785ec984b 0xd02613c2550689 0x93c3674c2986c2)) (q (w 0xfca615c6230c0a 0x128c2df47898f12 0x180c521860a8947 0x30b634e86ee9487) (w 0x15e2617c2530c61 0x30c629885390252 0x1ac23c6c78d07e5 0x30ce3458693064a))) (q (q (w 0x1e0c082873f0349 0x11ec58985be8e7f 0x11ea61ac49f011e 0x1cec0d14c378afa) (w 0x11f43ccc7990fb2 0x2b9c2e04c39811e 0x30ee2c385be95cf 0x1bba61ec1150665)) (q (w 0x31063518c3f8b3a 0x1bba621c25d07bd 0x16b45ca4c45955a 0x311e20d8530972b) (w 0x68a624c359156d 0x102423e4c4b811e 0x313e1a783d6989b 0x31461a180350681)))))) (q (q (q (q (q (w 0x22b2629c3650d99 0x7ec2ea48ad81d2 0xc3e0fc830e8bab 0x139211bc1f5046d) (w 0x179c35644e587da 0x1abe2f386ae8d5b 0x108a2ebc1fb0bad 0xfa4212442387d2)) (q (w 0xc360fc830c884b 0x9d2273c3ed09cd 0x7dc139427583ee 0x8f60fa823c84e7) (w 0x1aaa213c3e9084d 0x179c53946ab8bce 0x1ac62f386b094e7 0x193222bc3eb08ad))) (q (q (w 0xfac22a464d8bca 0xfae1f58a4488ab 0x18c2317c5e30c5d 0x178c31a46318bc6) (w 0x192e2f2864a8c6b 0xc2a319c5e30c65 0x16c4555430b83f2 0x2aae1e78b9c948b)) (q (w 0x2d625b9c5e716e5 0x16d45df4b5983ee 0x2d460fd8b50973b 0x2f1a5dfc5e717e1) (w 0x16ac60d4bc78a16 0x29de0fa8a7697e3 0x1a6a30cc5db0c31 0x7c417c469b8bbe)))) (q (q (q (w 0x137e1f284de85f3 0x87a110c1ed0441 0xf84209421f83da 0x174e0f985d28827) (w 0x19ba5d8c5b11761 0x494601466f8bca 0x2b7656e8ae29807 0x99a340c5df0d01)) (q (w 0xf945fa426783de 0x1c1e383800295c7 0xa384c7090005 0x1c0c00147018e02) (w 0x1c0e3a082008007 0x8023a0c7430401 0x1d1c10047438e8a 0x8063a482008e8b))) (q (q (w 0xfca3a3c78707e5 0x1fe439843f38f16 0x1ca63f687288e63 0x1caa390c7d90e41) (w 0x1e0c391472b8f7e 0x1cb63c1872c8e47 0x1e42399c7830e65 0x1fd439347498fea)) (q (w 0x1d363fa874c8e4f 0x1d02380c7f70e01 0x1fdc3a347418fee 0xe3f380028e8f) (w 0x1e223a1c7e70e85 0x1f443e147838fce 0x1c6e3e8871a8f0f 0xfca3a2c7d10e89))))) (q (q (q (q (w 0x1ed438f43f38fa2 0x1e263da87948e3f 0x1e32383c7b50e0d 0x1dd438e478b8f6a) (w 0x1d963ba87648e3b 0x5a384c7750e11 0x81c00b41f583ea 0x7ee0fd8016840f)) (q (w 0x5a0fbc1f7002d 0x81400b41f983f2 0x1dd645d8016840b 0x5a3c6c879002d) (w 0x232c00b47919182 0x1ed646480168f2b 0x5a3dfc853002d 0x231400b47c3919e))) (q (q (w 0x5e40280168fa3 0x852004c0090429 0x4c10a400f801e 0x85645482148027) (w 0x174e2ec83e70ba5 0x17522ecc9591179 0x17842eb47d987de 0x1f9e2f08b508baf)) (q (w 0x2f1a3f6c503177d 0xfbc0fd47f58bce 0x1dd64ab877483f7 0x19ba10ac9590429) (w 0x220c3c6466f88d6 0x1e464ad87908f1b 0x1ed23cac9650f29 0x217c3df47b592c6)))) (q (q (q (w 0x1f0e4b487c28f7f 0x5a3e8c95f0fa1 0xed454740179022 0x1a060f886808fef) (w 0x1fe62a3853f0f15 0x201647486df11c1 0x2046007800903f1 0x214e27280f50d19)) (q (w 0x9ca42fc46d0ced 0x3bc5e2487980e2 0x1c40be48a9800e 0x5f41cc48bb8732) (w 0xe641418272917b 0x3cc462c39f1183 0x1c3c33348c9801a 0x1c1c3b148cb87aa))) (q (q (w 0x233e0b28c208ec7 0x2f524abc6431759 0x140c34949598a02 0x1e6423f4a8f8d1a) (w 0x2eb632886fa96a3 0x123c243806f08ad 0x1bcc146864c80df 0xe625e3cc3f177f)) (q (w 0xea43854bd582e6 0x2fd659f86668753 0x9ca60dc0ef09c9 0x283c35f4c3f80da) (w 0xaec3068a0f87ae 0x227a62ac6770ce6 0x315e00780130012 0xe0a62cc4d50d1d)))))))) (q (q (q (q (q (q (q (w 0x316e5e683430456 0x12843ccc79908f5 0xbdc5e54c5d811e 0xc1c09583429797) (w 0x31861da86f498bf 0x230618288c1179d 0x14e2631c10d17c5 0x104423e4c6589c6)) (q (w 0x27cc1e9408b8116 0x2e6631e8b988823 0x1462633c3bf0de5 0xc40fa4c69821e) (w 0x152408687fa98d7 0xf4c5b686ba98db 0x1862638c7e918df 0x2b7a3e5c7410f96))) (q (q (w 0x14a56fc40d011e 0x1bba639c15b0456 0x1e041eb4bbf977e 0x22a607a88a88f03) (w 0x31d63bf8a970b81 0x14ca473c8e718ad 0x101a62bc5b30246 0x139a63bc5a30b4a)) (q (w 0x31e629b853101de 0x105c328861d0c05 0x31f6192839898f7 0x31fe33b84430ce9) (w 0x1a2a640c2ef0cf1 0x1a32641c6a309c2 0x8ac1a24c858d4a 0x17c00f8708990f)))) (q (q (q (w 0x137a00fc47d08f2 0x17e28b851b01c2 0x38426f801f0f3d 0x166a00fc5170a36) (w 0x1702070c7830f66 0x105c298459b893a 0x1ece54c85bc8f07 0x10f43024c8987a6)) (q (w 0xef41394c8b8c16 0xed41cd4c8d873e 0x324604a8784991f 0x14da649c6850de1) (w 0x106429b4c958842 0x326655081a0992f 0x1a325ffc76f17fd 0xe6a64dc6a50602))) (q (q (w 0x9043854c9d82ee 0x32862068516993f 0x31e2464c0f51191 0xd02651c3fd0872) (w 0x2db41e94ca5860a 0x329e0998c9496db 0x8da654c36507bd 0x190c3774cab8072)) (q (w 0x18146558602995b 0xfae27f83ea9957 0x3242657c627080d 0x15642034c91892a) (w 0x4dc64a4cb18ac6 0x15c42b584069967 0x141c23489ea996b 0x32de1bb86ce93d7))))) (q (q (q (q (w 0x32e635483b90de5 0xc3265dc74f043d 0xe5c65ec39b01e2 0x33061818346997f) (w 0xd1428185fb0a69 0xdac09486cf0d9a 0xedc17d83989987 0x331e1b486ce998b)) (q (w 0x124c33c4cc98c46 0x333629286029997 0x682667c4930ced 0xc141cc4cd18216) (w 0x1a84180868e99a7 0x1bc41df85a699ab 0x1bc266bc69d185a 0x214c3454cd98c8a))) (q (q (w 0x336e1d883de90a7 0x18c266ec3051839 0x106c3014cdf84b2 0x4545574ce18cae) (w 0x31a62a28c68955f 0xc94671c32b0731 0x339e3de866699cb 0x1e4a674c7eb0b79)) (q (w 0xff42d347938e8e 0x184c10c85ee99d7 0x33b632b86fa8c27 0x288a677c60d0c11) (w 0xcc2678c69519d2 0x4bc2994cf38692 0x119c3394cf589c6 0x12bc329861b148a)))) (q (q (q (w 0x12be25784b499ef 0x15ca25ac4e30a65 0x1ba2b9c3fb0802 0x187c5f94cf9882a) (w 0x33ee34a868e97e7 0x170267ec309073d 0x13fc2734cff8a86 0x3cc0758bf89a03)) (q (w 0x34161bc86ce9a07 0x10043264d078c46 0xc7618e86b89a13 0x19a2685ca1b16a9) (w 0x12ac52f8d0d8f7a 0x344626d85189a1f 0xe62679c76f19e5 0x136c3fd4d1394da))) (q (q (w 0x1aa436647fb821a 0x345e0858bec9a2b 0x1bc268cc6a50de5 0x14243574d1b8516) (w 0x297a68fc6cb1a3b 0x7d2673c4ab19ce 0x1752690c03501de 0x14da2eac2b70466)) (q (w 0x1b5447e4d23883a 0x243c1df88569a4b 0x241a693c58d0b1e 0x158429b4d298dbe) (w 0x34b6692890e9a57 0x2432605c5991815 0x1f042df4d2f86b2 0x2c1e2048b069a63)))))) (q (q (q (q (q (w 0x34ce3cb8c4d0a6d 0x291a69ac07103ed 0x2ec420e853709fe 0x241c36f88fc948f) (w 0x15441ac8c889a6f 0x34ee4ff829c9a73 0x1c1a69ec54b1479 0x16120b5c16b02da)) (q (w 0x2c723d7c5bf0f5e 0xc841cf4b1d8986 0x3c4514d3f8736 0x20226a0c9030026) (w 0x246a04d43893e 0x142427f868a9a83 0x351e1df839a9a8b 0x18226a4c0a9056d))) (q (q (w 0xb5415a4d4b844e 0x353e05984909a9b 0xae26a8c4ff09c9 0xae26a9cbfb047a) (w 0x2c8a5acc2b716b2 0x89c3024b23821a 0x355e27f8c1a9aab 0xe5a231c46308ad)) (q (w 0x2c4c23d4d598602 0x240e4818d409ab7 0x283a6a0c3090731 0x1bd2507c2c30c1e) (w 0x1a326aec2890516 0xaca6afc3010d42 0x3c41cb4d61844e 0x5940d14d638736)))) (q (q (q (w 0x359e10b829e9acb 0x18f43334d698e26 0x14c469085369ad7 0x82416a8b349adb) (w 0x35be389829c966b 0x29465d1826914a1 0x7e2680cd010a6d 0x118c2474d7181da)) (q (w 0x14da6b9cb9d08c7 0x2e741f5c48f07d6 0x109a5cec41d1762 0x2ec629c85330876) (w 0x2d4a6baca0d0d71 0x7d415c4d7784f2 0x4cc5ce4d7983ee 0x8da5cec65b0176))) (q (q (w 0x35ee301860b04a6 0xb044d184bd102d 0x195c5a14d7d8586 0x35fe20d860a9687) (w 0x169a6c0c70d066d 0x1bcc3788d8388da 0x361e34683911b0b 0xa6a6c4cb391389)) (q (w 0x33844dc4d8b8e26 0x313a4dcc5e10bc6 0xfac5fc4c4f8586 0xa6a1f5c41b174a) (w 0xb9466d49ff93fe 0x111421e853699c3 0x1ddc55a83309b1b 0xc9c1ed837a9b1f))))) (q (q (q (q (w 0x182a6c8c6cd17b6 0x2d5a6c9c0310066 0x29d467c4d958742 0x4ac54a4cf987f6) (w 0x32341cc4d978262 0x14006813e991b 0x366632986fa827f 0xa6a6cdc21d1359)) (q (w 0x47c45a4d9d842e 0x2ad419a4d9f8232 0x368e05b8b429b43 0x8826d2c6490de9) (w 0x2d4a6d3c7010e9e 0x61203cc07900f6 0x2f4a03dc16701f2 0x189c33941678d3a))) (q (q (w 0x248c36b89e09b53 0x36b636b89829b57 0x36be048809f1001 0x36bc442808d1025) (w 0x24cc36a89449b5f 0x26dc36a89989b63 0x260c36a89709b67 0x36de206847c9b6b)) (q (w 0x268a6dcc4a10cd1 0x1f5a6ddc9e10daa 0x1b5449947d7893a 0x366e6cd88fe9b7b) (w 0x356e24e8d5b0b81 0x14626dfc2c31661 0x2e3c4024dc1822a 0x370e36a8982971f)))) (q (q (q (w 0x37164cf86d513a5 0x22226e3c11517d9 0x11ea6e4c89b0daa 0xb0c4974dcb893a) (w 0x198e3318665093a 0x3736497809f1101 0x270400780090f29 0x18f42c38c609b9f)) (q (w 0xb5c16880089ba3 0xb5c16888109ba7 0x3c00488a49bab 0x196411e4dd7923a) (w 0xaca6ecc2b50562 0x3c00481f703ea 0x1ac6354ddb842a 0x1eda635c2b50566))) (q (q (w 0x4c6eb4d339a66 0x37766b18c6a9baf 0xe6a6edc0131bb5 0x377e1368ddd9bba) (w 0x3786441888f1bb6 0x1e326f1c50109cd 0x4c4478009001e 0x142c3564de5911e)) (q (w 0x229a6f3c6f50de2 0x24e4004800f0026 0x8bc09283469bd3 0x1a345478a729bd7) (w 0x19e4235864e94e7 0x33a435d4ded8cea 0x37be645842499d3 0xaca6f8c327072d))))))) (q (q (q (q (q (q (w 0x17026f9c255049e 0xef465f4b139626 0x37de28084e49beb 0x2e443564df98d1e) (w 0x11b432a864c9723 0x29fc37986f104e6 0x193432a82729bf7 0x100428586f5050e)) (q (w 0x195459a4dfd9bf6 0x2e0c1cd4b358c8a 0xc7c6f84dff84da 0x95412782b0863f) (w 0x1aae5c886aa9be3 0x2e4624f84ab12f9 0x38062c6858f10e9 0xd1c01c81591ad9))) (q (q (w 0x1c40bc839503ee 0x380e09085b3160a 0x20a2702c7e70d19 0x20f2703c8730aa2) (w 0x18ca704c9a70aa2 0x12fc33c4e0b9b1a 0x383e2558a1e9c1b 0x2ec2708c6511679)) (q (w 0x114423d4e138cb2 0x2ac05780169c2b 0xe46804e17816a 0x2d40dd4d01974e) (w 0x386e11783469c33 0x38761b783750011 0x2fe6b880bf0375 0x26a270fc26f0735)))) (q (q (q (w 0x380670088650b32 0x1f62710c28718c1 0x1a743784e238ca2 0x1e8e3d18d109c4b) (w 0x114e229844d15c5 0x1bcc378846d0c99 0xfec1fe85a895c7 0x164e70085928b53)) (q (w 0x389e6a080f30d1d 0x4e231fc63f1125 0xada714c533181e 0x8946a44e2b8466) (w 0x38be22888929c5b 0x131c2034e3188f6 0xd415b44c18982 0x38ce37c84c7805e))) (q (q (w 0x31dc2348aad0b4d 0x11146174e358a16 0x1b3a71bc6cb0d9a 0x1abc28483fd185e) (w 0x6c0214c2f9c6e 0xfec269401b886e 0x100426744d189a2 0x1314038839889a7)) (q (w 0xaca71cc3250656 0x38ee37c82870516 0x38f615b806d04e9 0xb0c71fc60f0cc9) (w 0x390e1da83de9c83 0x2cfc1ea8b8b0ccd 0x17043e087bb140e 0x225c36d88889717))))) (q (q (q (q (w 0x10dc00e80429c8b 0x127c06585c108fa 0x34ae2d58d2a8087 0x169a5c6c6511719) (w 0x38d437a4e4788d2 0x194433a4e358de2 0x1b7c4494e498c36 0x18ca726c8891c97)) (q (w 0x18ce33b867b0ca2 0x393e35483b90de1 0x173a728c6d9112d 0xbac7214e53897e) (w 0x394c37c8e0c9cab 0x396622888889caf 0x18d272dc4c9080d 0x1b1e363825d088a))) (q (q (w 0x18d272ec58d1111 0x161c37a4e5f87f6 0x122437c848a9cc3 0x150c36788988913) (w 0x194c33c448b8a76 0x75403480849cc7 0x1a61fd843f01aa 0x238a732c36519b5)) (q (w 0x15244184b419682 0x110c31a4e67921a 0x20b42a487c29cd3 0x39b61b286ce9cd7) (w 0x39be2a18549107d 0x39bc42585451369 0x261c2a8883a9cdf 0x276a737ce6f132a)))) (q (q (q (w 0x15144b74e7188a2 0x236c54a4e739072 0x39de22380d49ceb 0x39e616883c307bd) (w 0xaca73dc5b10df5 0x3b41874e7d80da 0xada73fc3450682 0x29a44494e7d9cfa)) (q (w 0x3a0643d8daf14d3 0x3a0e17582e51bc9 0x12e625c84cb1b5d 0x132e12c8253056d) (w 0x29bc0bd81791ce9 0x115c4f64e85826a 0x4c3e849ed87f6 0xdbc4de8e1d001e))) (q (q (w 0x103456c4e1d86ea 0xe6c1388d709d0f 0x2e243334e898732 0x28ce24e8a329713) (w 0x3a2e1fd84010ae9 0x1f9a2ebc3ef0bad 0xa2c33747e787de 0x34861f68d208cdf)) (q (w 0x378a291c5231aad 0x4d46cb4d5781e6 0x29be2d98a6e9b2f 0x368a5d2c5b11749) (w 0x91400d4da38b6a 0x2fce3288bf28037 0x2c7a623c5b1188d 0x4c4084b1f8ca2)))))) (q (q (q (q (q (w 0x358632c8d609023 0x35fa59ac2111669 0x4dc70d4d7f8cae 0x328e2208ca29bc7) (w 0x384a5cec5b11739 0x2c5304e138df2 0x30ce5998c3294c3 0x33e26a9c65b1aa5)) (q (w 0x16c41f54cf98b62 0x386e59c8e3687d7 0x1752661c5591985 0x16d46b945d58fce) (w 0x291e0058a469ae7 0x30606080050185 0x30e09e80070281 0x384a09ec2151021))) (q (q (w 0xc2471341418cb6 0xfae32b83ea9023 0x1752709c5b31d09 0x2ec6b945d58016) (w 0x291e2d88a469ae7 0x11f2713c2870c99 0x38de206849f0122 0x3a161da83af0d61)) (q (w 0x115a746c38119b5 0x24746eb4e8f80e6 0x2a3c358868c9baf 0x2c9e32c8b268d63) (w 0x23fa748c38107bd 0x7240e688090956 0x260c24f88269d27 0x1ffc24f88609d2b)))) (q (q (q (w 0x39f414382749d2f 0xd6c1ef42758566 0xada74dcddb1d33 0xd6c4734e9d842e) (w 0x10344e94e9f86c2 0x322c31a4ea19306 0x7844004c8b8c0a 0x3a8e24e84a11116)) (q (w 0x214a752c58f102d 0x17fc3464ea792b2 0x206425089729d53 0x2e4059878c9d57) (w 0x3abe0098d789d5b 0xb5c10a8dd3001e 0x4c3e14dd385a2 0x3ac64e28009001e))) (q (q (w 0x2c126f7cdef0c15 0x2c54a8d970b66 0x266468889869b2f 0x1a545104eb39366) (w 0x3ade28185329d6b 0x376a75cc0eb02f9 0x399275dc3b1075e 0x21e41cc4e6585ca)) (q (w 0xebc1078b371d7b 0x2e1e1758b869d7f 0x391a760c1290685 0x1bea723c6770d46) (w 0xc145394ec38b56 0x3b1632286f494e7 0x3b1e358822b0fb1 0x3362764c305194a))))) (q (q (q (q (w 0xe5a765c6450d56 0x9346524ecd850e 0x4c0fd4ecf99ba 0x3b462f08009001e) (w 0x7d2769c2fb0279 0x8540078ed58026 0x3b661688cda9daf 0xebc59b82a307bd)) (q (w 0x1dce3a287729db7 0xdd476ec2d707bd 0xe6c039817c9dbf 0x183c35c4ee19ac6) (w 0x3e407d80789dc7 0x1c2203cc187030a 0xe6a07cc16102be 0x61e1cf8ed30776))) (q (q (w 0x3b9617182e91da5 0xd0c773c0eb073d 0x329401a83429dd3 0x3b4c1a14eeb860a) (w 0x1bca776c0350452 0x2ea2777c7ed1aae 0x14cc29c8b050876 0x3bc62a48d109753)) (q (w 0xfec1948e270de1 0x3bce12e863506fe 0x2b8c6f38d090d59 0x1f9c21086089a13) (w 0xca46844ef58fb2 0x3be60c6817c9def 0x3bee00580110f19 0x110e22184410d9d)))) (q (q (q (w 0x3bf62af856f0275 0x3bfe18282fb0d5d 0xe5c1cf806b1705 0x3ba61818ee89e03) (w 0x3c0e684828b1bcd 0xd0a782c2c51001 0x8c41a04f07825e 0x3c2e1da8dc89e13)) (q (w 0x347e3148d1f1cd9 0x7a786c40d1109 0x3474367401f881a 0x43c5174d1d8d96) (w 0x2c42517c3530a92 0x37cc7684b118cae 0xda47684f0f863e 0x19641394f1186be))) (q (q (w 0xee41cc4f13850e 0x338e6718bd29e2b 0xf4278bc37b0d99 0x4c4164f199502) (w 0x21040048841001e 0x3c6e464868e9083 0x92c21b853d1479 0x17042df846104fe)) (q (w 0x32406583d507ae 0x27c439087770f6e 0x243e8424b8e76 0x9fe4de8013001e) (w 0x10de1b382230689 0x7da230c26d1ac5 0x1ac278ec0130012 0x3c7e1b283611da2))))))))) (q (q (q (q (q (q (q (q (w 0x1432790c5b112e1 0x25dc009800f0012 0x19e432184ce9e47 0x87447c4f258cea) (w 0xbac1ef4f2792f2 0x1bc433686ca9e53 0x3cb60b188649e57 0x2492797c1a314ca)) (q (w 0x3cac1ef4f318db2 0x373c36c827e9e57 0x1a743548f338026 0xb947948f2b0bce) (w 0x1b746eb4f2987be 0x4f45868dcf076a 0x1acc6c480131da2 0x3cae79483c10786))) (q (q (w 0x275a79ac69d0d95 0x248279bc6e10dba 0xed4798cf371e62 0x3cac79486291e6a) (w 0x25cc22889989e53 0x8741a088fc9e57 0x5bc7964f37842e 0x3ce61ed8f289e5b)) (q (w 0x19ea79dc6c30de1 0x3cec37a83dd0b9a 0x395a79ccf291e72 0x1b2435386e907ba) (w 0x8542f286430ad2 0xdbc1ba8f390c8a 0xf6c6084e579e52 0x85472b86c30c4e)))) (q (q (q (w 0xdbc79c85e50c8a 0x3cca608cf2906ea 0x179472bc13d161a 0xdbc1ba86451da2) (w 0xed41cb4f399e52 0x373c36c8e1c9e77 0x3b440fc8e1d961a 0x3ca41b78375042a)) (q (w 0x38761858e1c9e7b 0xdd47688365070a 0x1bc279fcf2906de 0x3cfc48e8f41876a) (w 0xdbc79e80090bce 0x247679c8f2906ea 0x3c2f38f411c39 0x3b441b28f39123a))) (q (q (w 0x2476794836f06ea 0x100c1e285a70ddd 0x4c2f38c11080a 0xdbc1ba8f39123a) (w 0x4c2f386f11e52 0xdd41b78f39123a 0x1b0c66c491d9e52 0xf0c1728f290cea)) (q (w 0x201270ecf39123a 0x23ea70ece1d0caa 0x1fea79ec83b1a2e 0x1fee47f88310a8a) (w 0x242a79fcdc711fa 0xbdc79e8f3f1b8e 0xe646d78e4d1946 0x7540c681c1099e))))) (q (q (q (q (w 0xddc1b283490b4e 0x1a9c70e8e251822 0x11a433a86530df2 0xf0c37886c30cf6) (w 0x3ce448e82e51e52 0xa84048897e9947 0x275c492882304d2 0x1b7436c89209e7b)) (q (w 0xcd43b587571e7a 0x1b744e74f3d843a 0x169a36ecf3d123e 0xb9433d84690382) (w 0x23f43fd88fa9e7b 0x42c41d47fb9216 0x1fec36e8f3f822a 0x133c6d7843918f2))) (q (q (w 0x169a36ec4691c4a 0x3cf472686dd03aa 0x1be4328865308d2 0x1b1435386750cf6) (w 0xd941a486f10d86 0xb946088f2906ee 0x387479c891d0786 0x24741e186f51946)) (q (w 0x163c45a46dd9e72 0x243fdc7bf1172 0x22e248ec00f0026 0x304600780130012) (w 0x20cc43f810d122d 0x20c408688fa98f3 0x42c4214ca39e7e 0x385447c4e1d843a)))) (q (q (q (w 0x29645324e15920e 0x26ac6084f39853a 0x2be657c829c9357 0x11ea608c0131b9d) (w 0x3ce23cdc29d0f36 0x8744e84dcf811a 0x2345324f39921a 0x3cfe25e8e629e7b)) (q (w 0x289e60a809f144d 0x35da7a1c1150669 0x17614f829b00ba 0x39061618b6b1c81) (w 0x29c42f786951795 0x283438687c70d72 0x26bc36f89989797 0x3d1e17b8a709e8b))) (q (q (w 0x283a5b5cb6b1b71 0x1b6c4cc4f4986b2 0xa241594f4b9366 0x3d3e16183d49e9b) (w 0x27c44d88f518eee 0xd4c55f8cd09ea7 0xd3c1e94f558216 0x3d661b283409eaf)) (q (w 0x3d6e08e812703ed 0xcac71c8a0303e9 0xca41a08343006a 0x27c5414f5d864a) (w 0x3d8604f81a49ebf 0x3d8e4db86d11365 0x3d96160808d1661 0x1b223b2c7650fc9)))))) (q (q (q (q (q (w 0x272a7b3c5e70bc6 0x11f423d840d08a2 0x2e7c320893e9ed3 0x2e7e12a82f28c83) (w 0x3dae1cb83390565 0xfbc1f683f91865 0xec41378a529867 0xdc41bc8f229edb)) (q (w 0x3dc6182868e9edf 0x2dde1a78b77189d 0x9ca7b9c0ed0a65 0x83c5db4f758fce) (w 0x3dde3718984976f 0x38ea7bcc23f1479 0x89415b4f7b8462 0x3dfe04688869efb))) (q (q (w 0x265c7c0c6d51309 0xe961d283a89f07 0xea64c986db1309 0x39f415b80a914d9) (w 0x2b1e2a78ac69f0b 0x3e1e11a81250689 0xa6c14e80210441 0x3dde7bb89169f13)) (q (w 0x2bd2780c2711e01 0xad27c5c00f077a 0x364c6f74f8d8166 0x37be2cc88629b27) (w 0x13925acc0b916b1 0x8f27c7c693151e 0x85c19b4f91849a 0x3e5604482b69f27)))) (q (q (q (w 0x3e5e4f887b71829 0x1bf2212c4390849 0x31fc63b4f998226 0x39827cdc6450dea) (w 0x2a5c33385bf0c7a 0x39863be877f167e 0x68a7cec54b0f1d 0x1ddc7ab4f9f93e2)) (q (w 0x1b3a7d0ccd113e2 0xde43218629196a 0x2dee1908b7a9f47 0x1bca7d2c6271c19) (w 0x127450f4fa78d3a 0x3eae3068f3e9f53 0x3cfa7d6c32f0349 0x4447cc4faf85de))) (q (q (w 0x16ee2a785ba9f33 0x101a53dc09f14f5 0x328c4434fb18c86 0x3ed652c829c9f67) (w 0x15526f7c1bd1bdd 0x32ba3a3c7470f56 0x191e33b86790c8e 0x191c3d5c4c31cb5)) (q (w 0x359e6b38344995f 0x22c272dc2fd0685 0x1bc27dbc2ed05ce 0x306a7dcc329064e) (w 0x1a9434783430a02 0x31fc71a4c1b85fa 0x3ef608d8a949f77 0x2ba479a844519bd))))) (q (q (q (q (w 0x3e9c2228c7699bf 0x32127dfcae91e6a 0x4140ad4fc185fa 0x1afc27a869a9f87) (w 0x132433c4fc58d72 0x1aa457144c98c3a 0xc8419383409f8f 0x3f2e04f8a649f93)) (q (w 0xd127e6c62b080d 0x3f3e0d28217020a 0x260c16080910539 0x1b4c4f34fd1928a) (w 0x1b4c4d04fd393b2 0xd441e94fd58daa 0x285a7ebc945121e 0x1b444d24fd98582))) (q (q (w 0x1b6c4f24fdb8daa 0xc144f2cfdb1352 0x1d8e3b182f89fb7 0x2d927eec02b02b5) (w 0x2d7414e4b658582 0x1f04503871307aa 0x1f041d08ab896bb 0xa6255cc5c10736)) (q (w 0xe6c1a28263042e 0x6941d0815d020a 0x1c4c52583d50346 0x9c464e4299940e) (w 0xbc41408186993b 0xbc62048608830f 0x209c7efc6d5102d 0x2b3e5678f429fc3)))) (q (q (q (w 0x2400781f5068d 0x3f8e76982150026 0x26027f2c285032d 0x16f42df8543093e) (w 0x16f40c083d29fcf 0x1c4454b87771842 0x16da7f4c76d156a 0xa0c1e640ad815a)) (q (w 0x5c27f5c399073e 0xa82001c0030e5e 0x3dc20b8c1a514b2 0xa1c1cd472f89aa) (w 0xada7f6c28d14b3 0x2345414fef8172 0x41410b82c11fe3 0x2cec1a1834115fa))) (q (q (w 0xeec4d583671806 0x2bf61cf8399076e 0x14727f9c9f30345 0x20121f2c3e107ca) (w 0x22410b8297056e 0x38c3b14ff58576 0x23440b4ff783e2 0x3fee33289a29ff3)) (q (w 0xb047fecfb5180d 0x38ae05c8e2a9fff 0x40061a682c907ad 0x400e08a8c011841) (w 0xeb27f2cfe50735 0x1e4c20943ad8ee6 0x1e4e2bd8be28ee7 0x276e4d486df13b5))))))) (q (q (q (q (q (q (w 0x3ff6160808d1ff9 0x2fea7eacfd513b5 0x23454550058166 0x56c34f88aca00f) (w 0x1340ad50098d9a 0x40365f28c06a017 0x235a807c2e7195d 0x37a4044808d1bfe)) (q (w 0xd241b883791b8e 0x2e415c48d791e6 0x404e1609006a023 0xe7c15982f71f25) (w 0x5dc09288b89f27 0x2bf659d8afd0686 0x269c7fc85432019 0x150c5f288cea01b))) (q (q (w 0x1ffa80ac9df10de 0x405e4678c07011a 0x23f42de8a251ac9 0x2b5e56b885717ba) (w 0x16f480cc5431049 0x3a5c67f4fe79fce 0x1274410501b90e6 0x2f4280ecb911026)) (q (w 0x3a80fccdb0502 0x5945f34e399c72 0x12ac2a189dea043 0x26aa811c5bf0b7a) (w 0x188c30450258c46 0x40a67fa8c06a04f 0xe62815c4a50f09 0x243a0cac195031a)))) (q (q (q (w 0x38dc4cf502d8da6 0xd3c0878b78a05f 0x40ce36a883ca063 0x1b2c28384450ae9) (w 0xbb433c50358d9a 0xad281bc4bd0c52 0x39da81cc26d05a6 0x43c5bb4e778886)) (q (w 0x40ce819884ca077 0x40f64188dc71055 0x20c281fca9914d5 0x20d2697cb5b1a5e) (w 0xa5adcb5b1742 0x43c41540039166 0x3c725d0c5131946 0xc3278ec215001e))) (q (q (w 0x5d40c68cb91f4e 0x3fe47ff5041877e 0x201444488fd102e 0x29fc34e89d69fff) (w 0x8745558ff0a087 0x273c314890b1046 0xde468386cf15d2 0x1b6c36f9043027a)) (q (w 0xdc43664d07900a 0x400c44a4ff18d52 0x1f045038a551212 0xa2c06a84930b7e) (w 0xd240ab813d19b2 0x2940338bdb0b0e 0x1a747d38ae91c4a 0x2b9418681e702fa))))) (q (q (q (q (w 0x5741c880f12082 0x3f547f882f70b6a 0x341c08a8d28a08b 0x341394d079fe2) (w 0x1bd41868287208f 0x341c72550499f4e 0x2b941cd82631ffe 0x3ffe29d83bf039e)) (q (w 0x412e4d086d91349 0x56a826ca7f0d3a 0x1a9c18688ad01da 0x1341bc8bdb15d2) (w 0x1b7c821504f9fe2 0x414682690438db6 0x414e572839b027a 0x2ba482ac6db1281))) (q (q (w 0x2204499880d11ae 0x1be40e790411ffe 0x235e29d82f70b6a 0x23cc57483492005) (w 0x3c4822830d1102 0x4f41de905302ba 0x201446b81e7209e 0x3f547f882f70b6a)) (q (w 0x361a46bc53b1ece 0x225c34e8f350bee 0x34dc56288890db6 0x12c421484890812) (w 0x1400880a5196a 0x3b842b8856b02b2 0x41140be8ae503ce 0xe541c880f12082)))) (q (q (q (w 0x2967ea85b502ba 0x37042de84ed01c1 0x2b0c3db84a9094a 0xc6439c89f10496) (w 0xb048098c071b8e 0x253c40b8ff9022a 0x92e47e899b1166 0xefc1cd8ae51a0d)) (q (w 0x12c634e88528853 0x31dc1f78015061a 0x9ca683c5b12092 0x83c65c8c770022) (w 0x10a42b8856b1a0e 0x73c572839b0496 0x1b94402817f077e 0x413c09e424b85ee))) (q (q (w 0x360c71244299fe2 0x411c1864d079f4e 0x32e46c18e4e9dc3 0x15ac6838ee19dc2) (w 0x26741cd904d0852 0x411607c878e9fff 0x2e2c4f884a71842 0x16542cb80990eee)) (q (w 0x285c54583d50b0e 0x129e81b89a30586 0xe841de83b9027a 0x267443281151ffe) (w 0x23f44cd88b3129e 0x10a25c5c8050df2 0x3b827ffcae52086 0x3ffc2b58d072086)))))) (q (q (q (q (q (w 0x10a2770cfd50736 0x188c3ec44299ece 0x3cd4823c8531fff 0x41362b585b10d3a) (w 0x1b6c827c2c313b9 0x1b6c4385053942e 0x4134829858f10e3 0x56459c813d206e)) (q (w 0xe841de83b90852 0x92c0f38b8b1dc2 0x235c05286f91faa 0x225a052c5b5100a) (w 0x294726424b8db6 0x161c7d340a58b6a 0x1edc68885bd1282 0x301c39c89f11586))) (q (q (w 0xefc0e7880d011a 0x163c5f24897822a 0x225c42d8b8b919e 0x225e44088f31266) (w 0x16d440288d7014a 0x98c7fe40a59faa 0x73c820839b1032 0x235e47f8fd5077e)) (q (w 0x2ba45f2c6db1365 0x3cd41de90249dc3 0x15ac7598d070602 0x8744d68ee10a76) (w 0xd243868ac3066e 0x2bfc46790030e72 0x23fc08a88d710ce 0x29444589351332)))) (q (q (q (w 0x16d440285b105ee 0xa1c13940a59faa 0xe5c57a88d78dea 0x3b861df81951d67) (w 0x3ff6026837902b5 0x39c7fe90511e39 0xe5c57a817d01d6 0x3d9c7f885b50732)) (q (w 0x1bac33b50258a76 0x35f41a489a30d9a 0xf541e982bb0586 0x268a6bec3a10df2) (w 0x1e3c81b85970946 0x2641cf87091e3a 0x301c0ae816102be 0x1dfc4f88a971842))) (q (q (w 0x253c4328d7d0eee 0x1be447e899b1166 0x3b42251c3bd1ece 0x414e34e8b0d17b6) (w 0x415e009800f02f9 0x275e36d86df13ad 0x40941de84a320a6 0x150429d8ff1100a)) (q (w 0x410c78e44a38a7a 0x5f407580e71ffa 0x3fc41cc839715ea 0x92a29ec8891ece) (w 0x222429e83bd20a6 0x14ec7f885b50946 0xef482990548947 0x3fc42518933204a))))) (q (q (q (q (w 0x410c4d544a38a76 0x5f407580e71ffa 0x3fc41cc839715ea 0x40dc4d8453d9332) (w 0xef41ea89ab0586 0x27c43bb853d0742 0x266447f8867119e 0x1be4251888b126a)) (q (w 0x14ec7f885b5100a 0xe5c82882728947 0x10b4822453d95ea 0x170404c84d90b2e) (w 0x301c6e0851b0b7a 0x27c45648a971842 0x269408a87770efe 0x22cc4a788651afa))) (q (q (w 0x20144eb88fd1336 0x13661dc83bd20a6 0x39322a0c2c3142d 0x16d4402889709b2) (w 0xee41de90531e96 0x3b840f384a30a7a 0x13667ea85b5014a 0x40dc4f88f511345)) (q (w 0x1be40ae90571842 0x129c78e4d7d8b6a 0x219408a8d7d073e 0x23f44cd88b3129e) (w 0xf52253c8050df2 0x2b0c3bb8d11209e 0x454610873913e2 0x242469385409a23)))) (q (q (q (w 0x415c81b904d1a22 0x16d437c839f02ba 0x2ce41dc83bd0742 0x349e7ff8f348a83) (w 0xb0c4844d7d961a 0x163c0b28a171a22 0x3c7481b8d7d10e2 0x201437c84a70a82)) (q (w 0x2ce41dc83bd0742 0x16d440288971c9a 0x40dc7a944a782b2 0x23fc43389ab119e) (w 0x129c44589351332 0xe841de83b909b2 0x79c25188050a7a 0x3f540528ee10b6a))) (q (q (w 0x19147fd40a58df2 0x268a251c6f50c7a 0x61c24984ab0cee 0x161c0c686e90b7e) (w 0xefc37c82090946 0x2dbc4d14187902e 0x1f740c38ed30c52 0x3fe416082990f82)) (q (w 0x2ce44028933102e 0x275c367860d0d9a 0x61e1b58305039e 0x16d4182853b1c8a) (w 0x2941828fd51e96 0x3b4c1268e628947 0x1bd437986450d82 0x297c2c384931346)))))))) (q (q (q (q (q (q (q (w 0xa643e085bd0b82 0x24cc40b8ff90582 0x5441a289d71672 0xefc1b58805030e) (w 0x3d2a0c3c305039e 0x3f542518187060a 0x16d41828e45014a 0x94c10a4187814a)) (q (w 0x1bd40fb86cf050e 0xe5c57a81511972 0xd0c1a08c51032a 0x2cec7ea83bf030e) (w 0x412a0c3c0a506d6 0x128e18289d7060a 0x1e52253c9d72095 0x128c05244d98db6))) (q (q (w 0x3e2c0be8c8c8a7b 0x5447f886cf04a6 0x61c29e83430682 0x2941b58b391676) (w 0x1bd2052cfd50b6a 0x189c63b84070c86 0x61e36686cf0d4e 0x263a29ec6db1325)) (q (w 0x16c42a0c9850dbe 0x73c43240a5814a 0x371c1998ff91fd2 0x24cc2a18351022a) (w 0x1e5644489a711fa 0x400c199857f0ecd 0x21c608a854306a2 0xeb43ab82790539)))) (q (q (q (w 0x301c1a6834b0e76 0xb0404690131b8e 0x21c44e188cd104a 0xe1436f8907022a) (w 0x5fc17b86e5100a 0x12942548772912f 0x170410d821d09ae 0x1edc19b85190a36)) (q (w 0x1ce44f8870d1586 0x150c0468115180e 0x24ac4a1880d11e6 0x201423a8897126e) (w 0x2e042de44a585ee 0x1dfc5068a970d76 0x150c1a88b650ef6 0x220443e88991002))) (q (q (w 0x3f540e783bf094a 0x201405282f70f2a 0x21c44ec44a58b6a 0x4f226bc2f70dbe) (w 0x34a23b9c2e705da 0x150c5c544d789ae 0x21c64a1885b11e6 0x3eac44a44d789ae)) (q (w 0xf5c52a86bf0576 0x1f043dc8a07141a 0x150c1a8858f0b7a 0x220443e8899109e) (w 0x1e5425281e709ae 0xbdc05285b5100a 0xa641a48b44894b 0x278a26bc2c1140e))))) (q (q (q (q (w 0x415449947958db6 0x129625184a4912f 0x205c4d1854319cd 0x31524c9c63d134e) (w 0x163c80a49e3897a 0x278a5b7c86f1212 0x2dbc44a49e38df2 0x344618b8ff69703)) (q (w 0x281c525902907ad 0x10246774d7d8df2 0x1ea43f9851b0d7e 0x85c10e899f1afa) (w 0x150c1a88fe91e86 0x23f44998865022a 0x33be37c8889134e 0x21b26bec6df13b1))) (q (q (w 0x150c5c58dc18dbe 0x3eac5c04d299a52 0xf5c52a86bf0576 0x1f043dc8a07141a) (w 0x213c1a8858f0b7a 0x35f42a18d2910fa 0x2202427c8050b6a 0x79c677884f10e2)) (q (w 0x2942da88051dc2 0x3c72427c4a51faa 0x1a9455482871806 0x1bcc1cc83972096) (w 0xe140ca83bf0dea 0xd747f14871933a 0x300e0a78b8186ce 0x2bd411583b91f15)))) (q (q (q (w 0x31447c788b50fb2 0x26742d88b3b0682 0x34a61de8ecc99df 0x1b644d28c0319dd) (w 0x3f544ce89a11a52 0x98c50c829a9807 0xb0c52a83970eee 0x3f8c4d18217077a)) (q (w 0xd9c1ae89e3068e 0x26946778349029e 0x79c60189a10db2 0x24cc4ce854310e2) (w 0x2942da8805134e 0x21c642784a51faa 0x26961dc8f5d0de1 0x40824f1cb810685))) (q (q (w 0x150c6e08b818b1e 0x278c0828e4b1807 0x33be2da85e51a52 0x1bd434a858719d1) (w 0x1b7c13f4ecd8de2 0xd7476683bd1ea3 0x4141a1834906ce 0x33bc72585431806)) (q (w 0x21c477085b51afa 0x3f5405284a5109e 0x129636f89ae814b 0x26aa427c30517c9) (w 0x1bd4143836706ba 0x213c0ca839715fa 0xe140e78aa71032 0x2947a2484f8dca)))))) (q (q (q (q (q (w 0x152c2a7902a814b 0x68c2de85bf02da 0x44c08889f1152e 0x2d947b287770efe) (w 0x2942a04871811a 0x1d4c15040a58b62 0x2bf68248398954f 0x2f9610782871979)) (q (w 0xc3400682731ac5 0x300e5f28ae30d52 0x1b2a65ecebd072d 0x198c24e860d1ede) (w 0xf543be8b3f0cce 0x27046084cef8586 0x3af605285b69823 0xef452c4ee18a26))) (q (q (w 0x3cd42b5904694b3 0xc0409e837917b6 0xc327a9c5e50d3a 0x440068cb51fe2) (w 0xe6c60182730c86 0x268a601ca590bca 0x3e8c4eec9dd0db6 0x33bc186813d002a)) (q (w 0x17941d083b90dd6 0x1b6c4bf4cef8c7a 0x29646778c029f47 0x29647a98897100a) (w 0x38942534c038a26 0x25ea7a9c3bd19df 0x2f6a7d5c9710dbe 0x4f47eccfd90a76)))) (q (q (q (w 0x9fa7f4c99d102e 0x3fa436f881f1fb2 0x3fa636f893c9fb3 0x161c7ec8ffb9266) (w 0x1a747128c2d0742 0x2be42df4e4f9c9e 0xe6c2c3826315f3 0x362c3e04fd98dea)) (q (w 0x3d4c72784a69b17 0x24fa601c8051806 0x281c59f83d50cce 0x19042e087c10f76) (w 0x14ec3658629203a 0x1bac78e8bdb06f2 0xe8440285e50c7a 0x19041ea8aea9c9f))) (q (q (w 0x18a45038b3f203a 0x1b2c3e087bb0c1a 0x161c29d81590b7a 0x2c3461690531da2) (w 0x2d5a575c8050d3a 0x205c7a9c2c10122 0x1b6c411501592e2 0x40547d18f531047)) (q (w 0x393c5758897100a 0xe7c1d083bd04c6 0x29460183991e2a 0x3b840e181ad1faa) (w 0x3eec3234aeb9e8a 0xe6c66c82810d4e 0x300e37c83bd14b2 0x406a727c3bd1d89))))) (q (q (q (q (w 0x2d927ddcfe70b1e 0x205c2a1849f18ea 0x241a7f3c9a711fa 0x1b7c4ec881f16ca) (w 0x3f9c7dd87c1140e 0x20227ddc8051f56 0xb047f3c82506a2 0x3fea80ac3d507a6)) (q (w 0x6f40e18f451f76 0x2bac28980a50b6e 0x2fd65fa873a95d7 0xb0c24e8e6114a9) (w 0x30661618c189f77 0x3c80dc1f50681 0x362c2e050218012 0x15c4792901d0c82))) (q (q (w 0x93412986cf0a76 0x85c1b588050df2 0x19046c585bea04b 0x169c1fb8c03203a) (w 0x29fc37a86a70b0e 0x98c8128ed314b2 0xdac59c88050736 0x2444064c03842e)) (q (w 0x1c4c1ea829f125e 0x19042e087c1140e 0x14ec2b88f25203a 0x4f412682530d9e) (w 0x1be460183a1077a 0xbec1b58b39100a 0xd141828f4b042e 0x6b40d881c30686)))) (q (q (q (w 0x2941b58ee1037a 0xd0a2b8caeb1faa 0x29646f34c038946 0x2b941cc813d060a) (w 0x10142d38ac094b3 0xef452c44058806 0x362e1b3835d1fc6 0x6b40d884051806)) (q (w 0x144c05285b7037a 0x15c62b88aeb1faa 0x3cda575cdc31e41 0xa8423d85bf0afa) (w 0x27c43ab8a9f0f6e 0x300e72681a30e76 0x272c2c684510f5d 0x2bac60189d3133e))) (q (q (w 0x18c432384931b66 0xe5c30582630502 0x140c35786870d06 0xac016853509aa) (w 0x56c22380530016 0x844104820f0df2 0x159c3668a851b5e 0x127c551402b8b6e)) (q (w 0x1e3400b850d0b1a 0x49c4b68aa91172 0x6242db802b020a 0x36bc1dd817702ea) (w 0x6b40ae838503ce 0x34465786308057 0x402434f8011009e 0xe5c6b1830d02fa))))))) (q (q (q (q (q (q (w 0x844104820f0df2 0x111e36681cf035a 0x31429a8e77084d 0xa140be80071192) (w 0x6b422380710502 0x3165428567039e 0x111e60c87bd1829 0x275404f845116a1)) (q (w 0x28723d7c9a3112a 0x3eac3d78c150f7a 0x14d414884090c7a 0x4024343808101a2) (w 0xe5c6b1830d02fa 0x73c0d6815d041e 0x2a1430685670d9a 0x19a41618dcc81a3))) (q (q (w 0x1eec3cb8b3f08fa 0x1ebc24e8c150f6e 0x17dc34989e48523 0x1c40be88c90a6a) (w 0x31430d80d1072a 0x2a142b381cf035a 0x39c08140c5900a 0x13e1fe804f02b6)) (q (w 0x346073850f0205 0x14d430586830bad 0x18c47d582910812 0x11406982370cee) (w 0xa24146804f02b6 0x82440286f9018a 0x2a1430681ad02ba 0x73c2b386cd01a2)))) (q (q (q (w 0x343460a404f841e 0xeac54540c5893a 0x2254437809f127e 0x39dc15d80c513c2) (w 0x403c30686311f56 0xc34342869f1af6 0x82410788050df2 0x3722068c6cd0422)) (q (w 0xa2406a84931932 0x20403580d115ea 0x534297817d0022 0x13c0828127023a) (w 0x159c0e781ad02ba 0x16dc2c98f45150a 0x201401581cf035a 0x16344d1402b814a))) (q (q (w 0x1f4c2df866913c2 0xa743ac8a19152e 0x13e402901d0c82 0x206413858d102d) (w 0xb047e8858d1265 0x1edc14e85bf0102 0x5363ce87970e26 0x5347ad8c4d0a69)) (q (w 0x10041fb86af0d0e 0x189c33b8493099e 0x36bc37c8fab009e 0x16dc2b3880504c6) (w 0x2a143668db30c1a 0x9bc14385b70ace 0xeec1cd83990502 0xac10780a5037a))))) (q (q (q (q (w 0x127c1608a9c829b 0x205443185930756 0x261c498896f132e 0x534148c1e70b66) (w 0x5364028571014a 0x36ec186c2c30189 0x143e28788ac8d5f 0x16fc0ad873f0f81)) (q (w 0x359239fc49301a6 0x373442d893f1f2e 0x1abe35788811266 0x34477d809f0e7d) (w 0x414093811d0a5e 0x34c06780cd02b6 0x2bac35782e70cee 0x18340e188050df2))) (q (q (w 0x159c366850f150a 0x16dc2c98db3039e 0x19da068c1c3039e 0x3fb406840d39f6e) (w 0xac0a681cf1fd6 0x2202015c20f014a 0x281c52583d70346 0x407432085bf0f82)) (q (w 0x191a068c8051b5e 0xe94005878f09d2 0x5c2498499092a 0x203c401881b104e) (w 0xf4c2df82bb057e 0x1ddc3db83d7168a 0x2d120a6c2110df2 0x20041d2c49f1536)))) (q (q (q (w 0x5360a689f10346 0x20340d1849f1541 0x5d4068814d1102 0x20146d7815d02ee) (w 0x40743208af881a3 0x11a4267414d900a 0x534323cc7f0cee 0x98c1408285032e)) (q (w 0x1be40688fed0736 0x3464028daf0776 0xfca0a6ce5d1135 0x2d143d6845b126e) (w 0x2a7c3bb855508f6 0x27c41f0842f09e6 0x68c61c8bb50e76 0x5747f243f3893e))) (q (q (w 0x161c040814d07e6 0x1acc2db8aeb01a2 0x3464028daf0776 0x36ca1f9c587032d) (w 0x2940a281bd01a2 0xac0a983490ae2 0x1cfe24f8a9a81a3 0x25bc40a85930749)) (q (w 0x79c2d989871262 0x20142b880a501a2 0x34a068c02b0692 0x57424989911fda) (w 0x2a5c0d185bf182a 0x2fbc3bb877f13e2 0x221c4318599013e 0x1be4498896f132e)))))) (q (q (q (q (q (w 0x27c6e440d3841e 0x21bc1d589e0874b 0x200e035817c8f5f 0xa1c1478d6301aa) (w 0xaec24987af0cee 0x29541eb85bf0742 0x1be43bb87b707a6 0x27c40d18dc89037)) (q (w 0x36c40ae881b12db 0xaec667481b874a 0x29541eb85bf0f5e 0x1be43bb87b707a6) (w 0x21bc0b289a28f5f 0x305454c8a5493c3 0x7e413780769533 0x14d401d83ed01ea))) (q (q (w 0x11ec23e844b0812 0x8e424980cf019a 0x1be41738e490cee 0x68a067cfed0412) (w 0x2a64067889513c2 0xe943d789f10f2e 0x2bac40d8feb1fda 0xe96107880501a6)) (q (w 0x1edc0678c15127d 0x359439d89f1153e 0x22044998dcd10b6 0x2bac40d8feb074a) (w 0x83c40280d30b26 0x27c7f98bee819f 0x24d44b9886715fe 0x70c06789b71116)))) (q (q (q (w 0x53c0ab80d1039e 0x294015834902b2 0x3f7a015c8050ae2 0x16fc74a80cf893e) (w 0x16fa068c9f10f6e 0xa069c7b7019e 0xf8c03180250daa 0x1e5c067847b08fa)) (q (w 0x31f2012c0dd01a6 0x9446940d3876e 0x18341868dbb0c52 0x201406881a50346) (w 0x4f478e839e804b 0x5740698024874b 0x5fc1c280d10346 0x20145758daf1b92))) (q (q (w 0x10c38d87ac804b 0x2a7c3db8555047e 0x13cc217813d0e42 0x30e41cb873b13e2) (w 0x5740c581a3176a 0x3f0c8094043893e 0x4f41d0819104be 0x1314021839f0736)) (q (w 0x34a021c2c1028a 0x1c4478e81a302ba 0xa7402787590c52 0x534160804304c6) (w 0x36bc35980250102 0x18342b386cd1ece 0x20140de8a8515d6 0x62c1cf40259b62))))) (q (q (q (q (w 0xde409e8f1d072e 0x159c7b3802506e2 0xac2b880a50b6e 0x3eb414f4025837a) (w 0x281c3898a4b168a 0x946d940438582 0x13e1d58a9c804b 0x15c405280250521)) (q (w 0x109c29a4025900a 0x5f4003811d01e6 0x34e09e8fea81a3 0x186c71c80d119ca) (w 0x183435786290c4e 0x159c7b38a850d9a 0xde482b80d281a3 0x3d9c57580d106e2))) (q (q (w 0x36cc2db85930ace 0xac01281cf0386 0x21c2012c805014a 0x204c2c6802b86a2) (w 0x26044a388ab12ea 0x260c44288f9125e 0x3f7a068c5b31e42 0x33c2df87c10086)) (q (w 0xac41340cf9a4a 0x23444f389a9121e 0x3724067896b138e 0x19400140cf9b5e) (w 0x27c423d8f530346 0x1e7437381110226 0x2d940218f650eee 0x269c47e894f06a2)))) (q (q (q (w 0x30da069c49f0b1a 0x243c021818b8f3a 0x53424f80d31352 0x3446d880cf0102) (w 0x5fc6d985b31b5e 0x2067c185b303ce 0x58408984950f09 0x68c0d285bf02be)) (q (w 0x152c2a789f1152e 0x302c067c7770efe 0x218c04f8bef0b32 0x265c44389950eb6) (w 0x22bc498896f11f6 0x2fba068c94b1312 0x21941a88c0b019e 0x269c4cd88b3129e))) (q (q (w 0x33e692809f0daa 0x34e1d184951a79 0x16fc2de82bd057e 0x1edc1eb8fd7158e) (w 0xd446b289f10eee 0x279c4d4890f10ea 0x33c4b589c711a2 0x2bac6d88dc9013e)) (q (w 0x70c6d980d10b26 0xe140128081039e 0x964028571014a 0x26142c78b5d0b7d) (w 0x16dc0de81ad10c6 0x205424f80910582 0x15c4052893112de 0x10c6984081900a)))))))))) (q (q (q (q (q (w 0x1b7c40f40cf893e 0x33c148c81701a3 0x9e412183ac819f 0xa7414f83ab8632) (w 0x281c3898b4507aa 0x127c16085bf0f82 0x112e48088a11012 0xeb22aac0cf1009)) (q (w 0xa741a5827984f2 0x1c4c5a2900107aa 0xb042df87c1140e 0x21dc4468801093e) (w 0x1b941c2844b0aaa 0x24f22aac8051b5e 0x1e5c23d859988a2 0x203424f85bf0f6e))) (q (q (w 0x20146d785551266 0xefc57e839a8aab 0x41046948cbc8d5f 0x15542c386f50d5e) (w 0x79c0bf83bf1f56 0x2042b385b31fe2 0x2972040c025014a 0xac5b2877713e2)) (q (w 0x251c45589751026 0x221447c892f1302 0x112a015cdaf1e42 0x5fc3728385019e) (w 0x68c2c1847a819f 0x1f043db8a4b0f2e 0x24cc406849f0b7e 0x2d92067c805019e)))) (q (q (q (w 0x21f444c88010e7e 0xac6d780cf1102 0x382067c8050b6e 0x10bc2be844b9336) (w 0x17041f1845b09e6 0x1e743e0847b08fa 0xa44372849f0086 0x13ce3ce8e148087)) (q (w 0xa741ab835504f1 0x281c3898b4507aa 0x127c16084f304f3 0x228440488fd121a) (w 0x10e37280431202 0x127c0c58a4b14b9 0x10e0218933101a 0x2d9424f8a070315))) (q (q (w 0x21f444c88891002 0xac06780431102 0x79c6d7817f0b6e 0x2d92015c805070a) (w 0x20544ca849f207e 0x16cc498896f11f6 0x15c405280810056 0x26ba015c025100a)) (q (w 0xac7a240439e56 0x20639a87768057 0x44c197871300b9 0x16fc51387c10222) (w 0x18f45fa405d893a 0x161c0c086f50346 0xd2c1a683d500ba 0x127404f8fbb1cc2))))) (q (q (w 0x2f94694405d8586 0x6067d18f20819f 0x14d466c85f71779 0x3e9c1fe895909c2) (w 0x1a7436484051a0e 0x2ba40a78f6f077a 0x6062b381cf0302 0x3c7408e80e71ff9)) (w 0x2bd41cb839902fa 0x39e2b38ff10852 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,222849156487340519047714390022),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,1188999232510689289),(15,3813882065134531181969828853543102339344777250),(18,623989487873842728602409746585),(21,554664542298685876233319948432),(33,123159127523403),(39,37782510945682611908247581),(40,7822338328240803946633),(46,23112091064167811438471913738793943642805102698525),(47,846853145309220565352855535686),(52,4219238909606520932819894937985166),(55,8781650092566125314246),(60,3166841946425577600608726120151796729356886022),(61,85837127803408787347546131),(64,97023233842045227813298190),(69,12322888955985366491143),(82,67708074078626796776308889),(86,67708074110142646372671631),(95,36890255539784608810526375036708798598),(96,927837191354318991),(97,963870386419859607),(98,4169432588352093806640),(103,76473487382213449053814957),(104,9664421904),(105,90552084902864711843188478208395966570701061502550045),(112,2515266406971510306941989988876316),(115,2821383226738936145570744138258185762723012753),(124,123615100178952994481725446),(158,1026919683100868776),(159,963870386017198219),(160,8818512056613516525702),(166,1134993974026280990),(179,9335174031210079281335),(180,963856087936098331),(181,122407096840658888262115334),(184,1734183115005848895502),(192,42041886241353816893840135911185195086),(195,5132066196709630056598758428704925),(197,15938405764483546472462),(199,121508115734677),(202,121508585685149),(206,1544751716363321358),(250,873790146729820294),(251,873792345753075846),(252,873796743799586950),(253,124804368777350),(256,14905419600110310195234),(257,873791246241448070),(258,873793445264703622),(259,873797843311214726),(266,107214464712872),(271,10847144907794660253702),(272,10847144912192706764806),(283,819750800968704134),(284,1035927981531660455),(285,1035923583082487942),(286,1035927981128999046),(293,133051510906910),(307,2170465435547780508135207559380998),(309,6899798441129872670736),(313,95669055742090),(314,8781717634463827353766),(316,4828280135642474533777314887129099747046072334),(319,98967590600810),(328,1179664),(332,8782746403573205529156259024199694),(376,1071984270166507591),(380,11289920815357093109778),(389,837771247731761298),(390,34155991763780352464134191),(391,1089973376486105234),(398,13872496536163193389109),(399,102816753819818),(446,1116998273120780440),(448,1116994424628682904),(466,8412557569709464420506),(468,16242098262),(469,2515266397298923036788905084207132),(470,2515266397298923014271456770277404),(498,188022327369750),(501,8523422700980246069390),(505,6936682921528617173085),(514,139103590678684),(520,157784281153592),(521,12027736546106405347334),(529,1035945575865450695),(530,963885233048445062),(531,1035941177416278150),(532,5132066189152146416907261819691153),(539,824254950418882710),(545,136903225057464),(547,34156139337732942140547119),(549,307037240588872625725987373084),(553,2028466291749516073564784185065478),(554,13826097355),(555,13691871370),(560,846779546028318867),(561,71939277553795899520565386),(580,936862535504150670),(581,70124486651089690659840030),(582,8781650092566124912779),(593,12550856883),(594,15033172059),(595,242),(599,8892357580805304344770),(600,9335174031210079502548),(601,8412728724089973891266),(602,8966117537701803770003),(603,8412670175645416308881),(604,8892344068353730928655),(607,8892357587952331268290),(608,8412728724089973784721),(610,134702725243050),(611,1071953480082710663),(612,8892402627246401388689),(613,1071984816164249742),(616,1080987069898670224),(617,8265100726655300206736),(619,1072112598055007392770637832206),(620,1089951383434608731),(623,12470512453668838203410),(626,117661972979858),(627,133055135768722),(646,927821796849270862),(647,134702188167317),(657,14564352151),(670,133055269003350),(672,1753174),(685,8412692696941886718105),(692,9187505493132019597506),(696,67708074011070052714094679),(697,1117015867454570701),(713,138553498763357),(716,864741161536413760),(717,1585329197751664719),(724,138553297805468),(733,12987052816778924785737),(737,36574286124867379909812249),(745,194621209395299),(746,1022413884181561479),(747,1982691),(748,125903880405126),(750,13429788191944845393964),(758,13208413754460270772294),(777,13208413748962376736809),(780,13282160193960348811304),(791,1117024664621465800),(792,1080992019110232232),(793,74962293209714411527602344),(794,1117024664621220008),(799,711637468185468958),(800,8855301942176215605295),(803,596759038729692493554572984464),(805,138554573168844),(806,131957301805228),(807,138554371571884),(817,911186135677808726171221499951),(823,15906513073),(832,4316799350066922192914),(845,13724936101522781667380),(853,9150688575525389566132),(854,1117027414004367540),(856,9298276039463032750258),(858,124523824041332732282282032),(867,131957033476281),(878,139104932995265),(894,14351864145614343323654),(895,589328980125787104889837568134),(896,14499438098204019736582),(897,14315123789751604543522),(898,2312442300355490579888528234397714),(899,14942159955973048975366),(900,15089733908562725388294),(901,15089887040847405711394),(902,3449143),(903,3023169),(904,3514655),(905,3547439),(906,1860017436120989718),(910,3350793),(911,3318029),(912,3481873),(913,3547409),(915,3186967),(916,3449113),(917,3514649),(918,3547417),(919,1099011912292032595),(920,3416349),(921,3547421),(926,9187573042176412975271),(928,14499591230488700059682),(929,14647165183078376472610),(930,14794739135668052885538),(931,2434136767347830231678982132613144),(932,3187015),(933,8228094636420488282251),(934,3186983),(937,91583030719768198914498574),(939,3481903),(943,3186995),(945,2312358120432819174024336059219974),(946,3055923),(947,170980568432728),(948,2548015),(951,3547447),(952,3416379),(953,8892357563211104788625),(954,80273610948709),(960,4169432579004432842800),(961,8523395679932775022793),(962,2028448957264014187361744988487686),(963,3285347),(964,3318087),(965,14942313105852063088706),(966,711649014735487006),(967,15052993570294320398402),(968,1035908187906162790),(969,28110883009826141495312406),(970,136355683172443),(971,3383631),(972,2951834876848101343246),(973,24181431311148993462222862),(976,13023811191989384503318),(977,34760196396652087829258262),(979,3514711),(981,8892357580805304238225),(985,176478126571608),(986,1080944184179867760),(990,3023201),(991,702641815480746012),(993,1116972981198831736),(994,3383655),(995,3449191),(996,3481959),(997,2271889873848535090615370251567138),(1000,80273610948714),(1002,3088753),(1003,4169450606599229603919),(1004,1884387),(1011,16040878255),(1013,3088737),(1014,136355885244595),(1018,136355885326525),(1019,9334921798841869369497),(1020,122408203798455938494070850),(1021,8264843986837359870045),(1025,711654513434574991),(1026,1425454),(1032,1099011912359174291),(1041,133050571382800),(1046,684627416971264024),(1056,810742502202212376),(1063,42041379089494071296704197233121697823),(1065,1099011914909532372),(1071,8892402621749313249456),(1084,95669055742107),(1099,16241918016),(1103,783706608773414958),(1105,819735405792378934),(1106,837749804301860922),(1107,864771402066083904),(1108,1035943925054292115),(1110,116560246309013),(1112,963869287847886934),(1114,80273610948698),(1116,1008886590141939808),(1117,56826413405905891104096402),(1118,56826413405898744144216202),(1120,8965959893570152513674),(1122,842270998531358858),(1124,116011027513491),(1125,4169450593402942357552),(1127,10551947485560401289245),(1129,1135006073687965820),(1131,9335043396580825981066),(1133,67103315912804819283296390),(1139,810743601982406702),(1153,819754099772031030),(1166,68917036670121387039621213),(1195,5132063720829920483788770644697288),(1196,133605831188693),(1206,1860125195172528142),(1225,614090803779130756717471260720),(1234,9335115457474271305909),(1237,1008905284121591904),(1244,125908511481958),(1259,1982555),(1261,2064508),(1262,16242311280),(1264,1080949679992332315),(1265,68915671624574030218207382),(1266,2064626),(1268,8264925050529462878257),(1269,1026942225639678146),(1270,8781650092015966339210),(1271,11142049619144025038865),(1272,3383583),(1273,2629919),(1274,176473696845846),(1275,15101190319),(1276,9150621011627119288416),(1277,9150621011629736509529),(1278,69518842983037269615321177),(1279,1445681871819456550),(1280,9150666047626010296409),(1281,846779546229465235),(1282,36574286156398625823326246),(1283,3547457),(1284,157784281120816),(1285,103366643826715),(1286,3449209),(1287,36574175471422335386845231),(1288,1445722008624889912),(1289,4464634540573453647920),(1290,9150593986187708997784),(1291,3579082729848245289008),(1292,3383599),(1293,3088671),(1294,13577312604388730871887),(1295,36574175471427284195803161),(1296,4464634536726706651192),(1297,13872496542763753201752),(1298,2892063),(1299,34155733486838173420216342),(1300,3579064711049407283214),(1301,16644522104),(1302,12483543070),(1303,4464580488031405129753),(1304,8191286701271417012363),(1305,34155733468823773836951566),(1306,16107651184),(1307,15436562534),(1308,8855473062466563088465),(1309,8855148803293056737310),(1310,2028448957264014187371642338213922),(1311,100617260703894),(1312,3579064711049407315990),(1313,614090803816416130059610947782),(1314,1040449725382910154),(1315,71939498950755776856178823),(1316,86321394434072),(1317,3547423),(1318,11142297321521979711530),(1319,103366643630123),(1320,309519165923712734181814820878),(1321,1094478076094898346),(1322,1441214007528063023),(1323,1080949679992873053),(1324,626472620216036571570293244058),(1325,123157785346139),(1327,1585329197751664657),(1328,68916963040788673358667911),(1329,186),(1330,1288079525166702606),(1331,11142315338119512449038),(1332,91280762353413122446049294),(1333,12987471685631076999248),(1334,8965991420966902775942),(1335,968374535870169230),(1336,11437526296992653131814),(1337,76171477315281164759933111),(1338,999917328803635350),(1339,7933005284633293947047),(1340,166578092195854),(1341,2914797255920890142746),(1342,1288059732078305294),(1343,139104596893867),(1344,1445681871819423758),(1345,1771099121151404851214),(1346,1121523864993988761),(1347,1139547611231568050),(1348,176473696813070),(1349,2398346971950243561486),(1350,851266649557827642),(1351,133605831123122),(1352,1121530463808848073),(1353,1139513522008596634),(1354,963850593868234838),(1355,3514721),(1356,34155733486838174628380719),(1359,3481935),(1360,157786428899408),(1362,16912957498),(1363,3793251322183958780422254418452494),(1364,707150362641645626),(1365,1080959577744744497),(1366,9335079445721964413122),(1367,11437814539463432650783),(1368,1076465869292830766),(1369,34156139261147557071765518),(1370,3383607),(1371,4464634531777360658488),(1372,463040959722099916802475171888),(1373,2398328961401300058134),(1374,1544765462205054998),(1375,1292563883072208918),(1376,16980418780),(1377,3449175),(1378,3247018808627060531226),(1379,1585333595798102089),(1380,3383639),(1381,3088727),(1382,1697905443869343766),(1383,10588822942266880737311),(1384,1292563332980850710),(1385,1400667868462891030),(1386,1040432131183337622),(1387,337597330710339251349895452273822281416735),(1388,3579064714900986707990),(1389,29319845722928921377816598),(1390,7121285487298574753916),(1391,255042247670909128711262617617),(1392,14315123807345938333762),(1393,1139544862250991788),(1394,16980418748),(1395,3579064711052628901902),(1396,1139547611231617208),(1397,1135029716073955406),(1398,869297544769192109),(1399,133606032556210),(1400,16309330098),(1401,1139516821147631770),(1402,103366643826827),(1403,842270997189091467),(1405,29319845686878681667256334),(1407,1008892084880662555),(1408,842260551895662682),(1409,8191196638075298168971),(1410,122060220686486),(1411,7342241041083160715278),(1412,932341340804694166),(1413,1085473625686343855),(1414,1139547611231699122),(1415,2398346971951317434382),(1416,15503990991),(1417,184174707933264),(1418,1400636528287465486),(1419,15503966383),(1420,1139547611231748312),(1421,2744607),(1422,9335137999662871871633),(1423,1085494517078286505),(1424,1035945575462789254),(1425,3247018808625449869326),(1426,1044962120432017583),(1427,1040432130981970062),(1428,8781492448434473517195),(1429,1134992875118403645),(1430,130857387450534),(1431,13208413754460270542886),(1432,2398328957551734079502),(1433,16309330130),(1434,9335169526511208620205),(1435,869297544702107818),(1436,16711983288),(1437,842274297670213779),(1438,1085498366644265136),(1439,3481969),(1440,9150593984535890436142),(1441,8523395675534191083655),(1442,1441187618644942865),(1443,7084382987553988771984),(1444,1035927975893524519),(1445,103366642786347),(1446,102816753819802),(1447,1400645325454360590),(1449,2028404384168011861222355525255174),(1450,13872496542762679066649),(1451,2398346971951317467150),(1452,71938724056882700748931207),(1453,1116998270905163831),(1455,13872496542762075086873),(1456,596759038729692485308101558416),(1457,36572404372303933834919974),(1458,11806461178466844139537),(1459,13577312602189237444625),(1460,1103505068840812700),(1461,34155991682700714220847121),(1462,11807055738833969094712),(1463,5030631847936351928743985414856735),(1464,1116999922856960055),(1465,1117027414004408500),(1466,76472823083253461693989016),(1467,34154552728568326877552662),(1468,2398346976349900914710),(1469,139102986346675),(1470,8264789916147932979215),(1471,8264852992934283698191),(1472,3579078226246335963158),(1473,1071960626908471438),(1474,1071952929991499918),(1475,1085473625686335657),(1476,111230510447942460804562992),(1477,29319808829440772280672285),(1478,1085497268072218825),(1479,11437765008663691845682),(1480,1080977166776803345),(1481,8264825944947636494359),(1482,1085491220020134095),(1483,1139544860908855483),(1484,1657454966879428688),(1485,71939646493174924548374592),(1486,8412683685342639022215),(1487,8855301948225745174700),(1488,6715326495140123959319),(1489,13577366650333239574576),(1490,1040449725315760270),(1491,999917328870465671),(1492,68916963067816319242567830),(1493,8191291231262544814215),(1494,16175128798),(1495,8412728726839155589314),(1496,69521425950599287017750662),(1497,16624574910307145563291670),(1498,3579064710499651502097),(1499,1116998273120706712),(1500,13872496542762007986201),(1501,7084382990303103352984),(1502,75264635363109006095352008),(1503,1139544862251253964),(1504,1035929630799093894),(1505,69519986937908557633470598),(1506,8486326530506415587462),(1507,76473561182720885954093260),(1508,8154415755863763951803),(1509,8539496118570289373311757392994342),(1510,1094477526070509718),(1511,1094477526070542490),(1512,869297544030929050),(1513,1099011914909311159),(1514,846779546229530781),(1515,1585320401323089945),(1516,1121530462063894697),(1517,136905573990569),(1518,6715398548333900587023),(1519,16107044971),(1520,8154384215269987958920),(1521,3247018815222519644182),(1523,3579082729845963309078),(1524,1288077324264357913),(1525,1094498968359362743),(1526,2066283061724846407694),(1528,1121520017039089872),(1529,1085497268072095913),(1530,1292595222710714416),(1531,1288061931101593622),(1532,1040449725517127830),(1533,932341341543014542),(1534,3579064711052628934726),(1535,1950157048700657686),(1536,1292563883072307222),(1538,193528073035868),(1539,1288077325875011598),(1540,1697919189174255696),(1542,26296534923594534450774047),(1543,999917878962176135),(1544,1089970077414260850),(1545,569519521424225367597751271618),(1546,1585329197751697487),(1547,999917328870719577),(1548,111225344855148633803726895),(1549,76473524203658295884832949),(1550,8486331036855090659496),(1551,1585329197751697425),(1552,1288077325875011610),(1553,1067476821644869837),(1554,2515308503280075497729613917339700),(1555,824256049930616982),(1556,869295345343209638),(1557,9187550532427432263849),(1558,1139547611231781084),(1559,5111783787408652626005323712725159),(1560,5030592245946530158944270576828599),(1561,138555110088899),(1562,3579082724901046706193),(1564,2951834874649078087697),(1565,193528878342224),(1566,11437373169657520209951),(1567,95669055742095),(1568,1139544312227045589),(1569,1049444828667314345),(1570,76473561164708137047490754),(1571,1040450275608510671),(1572,4464634531777360658457),(1573,1288072926217846801),(1575,11806425149669825175577),(1576,101167352135815),(1577,1121530462130938039),(1578,596759038729620380977033912376),(1579,972895731106177177),(1580,134156727500883),(1581,41210997066852412905024768521708699798),(1582,4169319985712931749905),(1583,1094475876803010707),(1584,1139540462862344379),(1585,3247018815222519644185),(1586,8966117537150907105427),(1587,1139544860908806301),(1588,12618009843415447429145),(1589,71938244396500788295458962),(1590,4464503924087350042638),(1591,931027632943218496799532130360),(1592,1020159315771765876592269074488),(1593,314456800247770870948035793811314557714566),(1594,176478126538832),(1595,9335079443521531822237),(1596,7896044219949998620695),(1597,1085494518957662409),(1599,1085498367919333552),(1600,8892402627796627103889),(1601,1139544311555875029),(1602,1139544311555596466),(1603,1040432681274646678),(1604,3579082729848245289016),(1605,74962256325246109491724454),(1606,9334894772295564476554),(1607,1139516821147566234),(1608,1115169303443433507736411460740919381498912774),(1609,9335147005764091478195),(1610,8523395679932774531207),(1611,8191327264457543041159),(1612,3579082725447916797974),(1613,1139544311555645621),(1614,846779546028187787),(1615,123616354638624696635285538),(1616,12618036865563303231567),(1617,963870386016215063),(1618,1094477526137757862),(1619,8523395679932774604935),(1620,1121502422705299632),(1621,71939646596776408078729384),(1622,1139544862318362829),(1624,9187505488733838868674),(1625,8523395679932774801543),(1626,9187505488733100589209),(1627,1121523865061171353),(1628,1139547609687875765),(1629,14462706746241732370438),(1630,846779546229653676),(1631,8929070911221921120426),(1632,842273746773524627),(1633,9187518998433074962585),(1634,842273747780214938),(1635,1121523865061089449),(1636,1121523315305275561),(1637,1085498367650693201),(1638,71939646596776410830545111),(1640,1288059732078313497),(1641,1094478076094898330),(1642,1121529911972421813),(1643,626472924476854022259514900667),(1644,1139544862318100653),(1645,869297544769175725),(1646,73450729886136926427529384),(1647,76473745663680668939780273),(1648,1085473625619234989),(1649,73450582312183786861117594),(1651,4169450602750334599185),(1652,4464634536726975152184),(1653,1008927826257715356),(1654,15503966415),(1655,139104932954300),(1656,74051171072425263914254424),(1657,1950160347168391206),(1658,8966117537701804040339),(1659,9187564043225576104141),(1660,1071974922707345558),(1661,133604757094517),(1662,1094477525197996179),(1663,1585333595798167632),(1664,73148203409419531283742855),(1665,1040449725315375251),(1666,1121523865060974745),(1667,76473745663671871638831260),(1668,76473708765688919074701484),(1669,10588976097642378879001),(1670,1589832797848731696),(1671,4169432588351825117201),(1672,289712426013869455805281026054),(1673,73449401725068866288173190),(1674,1139547609419415733),(1675,2066283061724846432270),(1676,1139544311153000629),(1677,1139544858761240749),(1678,9298280542513306992820),(1679,5111783787408689352836095596200105),(1680,116009685147786),(1681,8191327264457945694343),(1683,9335174031210146365609),(1684,1139541010403442861),(1685,1013428126947156118),(1686,16912924726),(1687,1116992773347090489),(1689,874052771088428882229130289166),(1690,873792346357121158),(1691,1490998),(1692,4464548965583463874585),(1693,1445681871819456526),(1695,102816485294234),(1696,1094478076094660755),(1697,6715263414508368551990),(1698,133605831155925),(1699,1139513521471725722),(1700,8781442908838572466311),(1701,8781695141206178521257),(1702,8892402596458196713614),(1703,71939277553795349765021835),(1704,119311374639250),(1705,69520872399639044158505094),(1706,8781695141208057569449),(1707,133055739748507),(1708,1094478076094881962),(1709,4169401058206027431950),(1710,139102986313901),(1711,1121529913046163637),(1712,1040428282691272873),(1713,103366643761299),(1714,1288079523287638030),(1715,91280688606964826207805454),(1716,1950150451093954574),(1717,1657454962584191024),(1718,67103352950434546278785162),(1719,1950085030084952078),(1720,873796744135131270),(1721,8781582533072008765578),(1722,1896081971361939512),(1723,16616688737389691836617105506075492358),(1724,71938244391981243870298246),(1725,71939609680754869359984774),(1726,16643981403),(1727,1040455773166624934),(1728,1896045683048497174),(1729,1067476271821914268),(1730,9335151502765642449052),(1731,5132053817913626361665721742885019),(1732,15369437304),(1733,5132063716899029799458981585035414),(1734,1049460773398061206),(1735,1445686270402904102),(1736,9187577545776375971992),(1737,71939609680763667063554191),(1738,6973162020229423120398),(1739,7195054434899507363926),(1740,16175055055),(1741,8486511180284925698087),(1742,1360178899908419626),(1743,716156463526002778),(1744,1860017436120891414),(1745,1040445877024710791),(1746,1139531665762648237),(1747,2068969203979630533421375311396870),(1748,9187564047075276095689),(1749,138554572750960),(1750,138552290164795),(1751,927828394320977935),(1752,16913006656),(1753,16913268832),(1754,16913121358),(1755,12322888959833724805134),(1756,13577312602188029493265),(1757,16913399920),(1758,12885925952),(1759,34154552733070276163715086),(1760,10469728284),(1762,16913317990),(1763,3209985700644520189966),(1764,16912728094),(1765,12322934001327489499150),(1766,7600923336362504347663),(1767,27505239328232134907518993),(1768,1139516821147066461),(1769,71939498851661743459262606),(1770,564559297937638673671957897362),(1771,837768498281513018),(1772,55012618834602977764950150),(1773,71939498793112749145948328),(1774,71938244450550581296488618),(1775,71938244450550581296488621),(1776,4827679007647792551463010193096734),(1777,968374537145409671),(1778,810742502202261534),(1779,9335169527061367193780),(1780,864790096045736000),(1781,824256600088977543),(1782,9298244511517264707756),(1783,64683398103117569458937942),(1784,833262149740863630),(1785,1071958427885191337),(1786,76473487157030168680571050),(1787,121510397894802),(1788,9003105604190109843602),(1789,9335151511010368905354),(1790,9335128978718580891786),(1791,8781492448434943377550),(1792,138548934877277),(1793,532370741000900062143799582873),(1794,9003105614084372316335),(1795,9150287705671201398812),(1796,1116976276981891161),(1797,74961998034795331998515350),(1798,596759038582136557562832109744),(1799,36574175471427282584936465),(1800,1085494518353567920),(1801,64986662710816038026526806),(1802,100952906816085069752877070),(1803,788217355763310608),(1804,8191142586083341156487),(1805,9187577558973266985127),(1806,69518842685763405895426071),(1807,846779545893945483),(1808,9335043399330477482155),(1809,16175194339),(1810,1139547611231781052),(1811,131957301805227),(1812,549710667370013839713662861458),(1813,8781690624410935222407),(1814,8781442908838773792903),(1815,711618774205816862),(1816,100951135518820380163948558),(1817,1004399485672153223),(1818,76473265980763713637466300),(1819,100949106403997718168330257),(1821,1067475718978773158),(1822,71937949248595609076981926),(1823,13577348635934797389872),(1824,36574175493948579860906031),(1825,1139516821147680944),(1826,16241639454),(1827,42041805158762564794876512124622209180),(1829,10603946014),(1830,1294366),(1831,1139543211641364653),(1832,133051511037982),(1833,596756016009306079611686912194),(1834,9335137974922652352681),(1835,76473745596118974592286888),(1836,711627570298839070),(1837,1094475876803190934),(1839,1117024664621260968),(1840,97025631923314147166126128),(1841,1085495067505451184),(1842,9187564022332975931565),(1843,9150404799260976144438),(1844,1117024664621293736),(1845,74959009283906837427200087),(1846,1121523865061171383),(1847,1117015867252736089),(1848,1134975281925840971),(1849,7896134288640320413774),(1850,67102135172563114608607318),(1852,1139516820946280621),(1853,15973671119),(1854,1071953480082833547),(1855,8929061902373466046630),(1856,747778050271052348067766730782),(1857,8892199937224012447774),(1858,9150688559029829476539),(1859,31133418919791602235465750),(1860,58639839069350577686372486),(1861,1008925627905581208),(1862,74960522101592658407694488),(1863,13691871387),(1864,74960522106096258035064984),(1865,7121262955002826727478),(1866,9298086833846011830353),(1867,7600761199081552486428),(1868,869298094457921712),(1869,4827778044664619290737872855204008),(1870,1071953480082636839),(1871,7121276478999942758446),(1872,9298194954321929101383),(1873,7121154843320854896670),(1874,648571678896660496),(1875,1099011914909589718),(1876,9003105614086855344295),(1877,8265069165717538734161),(1878,7637740263321761865758),(1879,39549157744366023161490262293113553030),(1880,1116991675178483832),(1881,9335043396581698453678),(1882,9039449585004812304440),(1883,9039904513996642492566),(1884,711654513434615946),(1885,589328374592853540312551121064),(1886,554664543110365136223456182425),(1887,7121285486199667310766),(1888,968375087236792473),(1889,15973753047),(1890,1139543211641372845),(1891,623996742166589643080634540199),(1892,623996742166607659678502912169),(1893,76473708765689468830515373),(1894,76473265800571343117942840),(1895,73450729886136926427553966),(1896,124806650757288),(1897,8412557571359201657000),(1898,564559297457987292910505246854),(1899,8412526040113757872262),(1900,869297544769167533),(1901,58337570707452373950128295),(1902,869298094524981417),(1903,1121502422705234089),(1905,13872496542763753201720),(1906,68915893003520062491336849),(1907,842270998262898835),(1908,842274297670353043),(1909,1094477526137757831),(1910,68915671629080378624761991),(1911,76473708765672976156090523),(1912,103367622207080622914215958),(1913,5132063720527504372269550660837528),(1914,8560311685525890449543),(1915,626472622319213125289305907372),(1916,995382389470544010),(1918,75263934283211826116313222),(1919,9298262511619103187123),(1920,8781492450084345192587),(1921,76473708765688919074701489),(1922,5829819707764255350814),(1923,968375087236792467),(1924,1040432681274720431),(1925,869298644481982494),(1926,7600770183740147687454),(1927,71939461931154746920763562),(1928,1121521114201645228),(1929,1076490618572988554),(1930,1139513522210095258),(1931,616567892008974100318041473176),(1932,19647258430254539801411598),(1933,9003105585495996219539),(1934,1026919682631098536),(1935,623995229164649726271867469996),(1936,122609975640142),(1937,927840490828922958),(1939,8486430115490425069607),(1940,1139547611097211064),(1942,85765866643483),(1943,1288115259294605326),(1944,1982650),(1945,1089996466230231208),(1946,1139547611231748280),(1948,9150620988537844391975),(1949,1139516821147631786),(1950,10551947470166701629457),(1951,1085495067438088337),(1952,1139544861982597307),(1953,11437373169657520111647),(1954,1835104),(1955,11437787536558037327910),(1956,36574175471422335386771481),(1957,16242180192),(1958,8781501455634198249638),(1959,1441214007528095791),(1960,98967590600795),(1962,4464359784710018383897),(1963,1441187618913443865),(1964,1121502422369714342),(1965,7932973744041330139274),(1966,1103488573884522677),(1967,2914801762269296582678),(1968,1288072927291629590),(1969,138554707279968),(1970,2398328957001978265617),(1971,16711983320),(1972,100953791849970842697588750),(1973,589316285113278448538756702378),(1974,8965986917367544127627),(1976,1099011913835569335),(1977,8191327264458147258515),(1978,1076485117055426698),(1979,14362820694),(1980,3427974836415235819003942357270562),(1981,8744797145060078903469),(1982,8781442908838773768327),(1983,7895918079570966880271),(1984,14362320982),(1985,16913186902),(1986,4929214851785857893864218459160721),(1987,1040432681274515591),(1988,747804643539490373091471999016),(1989,76472970648195005167239307),(1990,8781582520977380950155),(1991,1094498968627724434),(1992,1035927981732978822),(1993,6288136293114493781555763174891542),(1994,1071953480082833423),(1996,117570471175457090184601610),(1997,5132046388762307026720897019256989),(1998,1010195645752699359689353789506),(1999,227051231723534),(2000,2398346975798534291481),(2002,5050916750347700484649892280025264),(2003,1139547611231649980),(2004,36574175471427284128694297),(2005,1687630),(2007,1085495067438227601),(2008,76473450488747293545136322),(2009,7896026205551489368087),(2010,1292559484488859662),(2012,139104060121269),(2013,626454483561325359927453483055),(2014,64684283546847403920375894),(2015,626472924476817976968210743453),(2016,1139544311555612853),(2018,931043344219167655751412285492),(2019,9335174029558261653676),(2020,103916131229862),(2021,10551947481162623344671),(2022,72846377841457033391915177),(2023,10552366373101231136782),(2025,16913465464),(2026,252),(2028,42041622480886404010206984958741176334),(2029,138551015956659),(2030,65288783413194361027068039),(2032,16912613392),(2033,68915671624575129729958038),(2035,9150404794861318774800),(2036,12885647424),(2037,76169411027718040785748122),(2038,130304678666394),(2039,8781582520977380917383),(2040,1139547609419391129),(2041,176473696845838),(2042,130845172359183),(2043,282270278373146871828672757766),(2044,648567827518971919),(2045,1572928),(2047,136904835883177),(2049,3209985700644520189978),(2050,932341341543014539),(2051,19647258394225191952760849),(2053,65288783422201560281809041),(2054,5030394137756774186594208221356063),(2056,8781582520427289559175),(2057,2398346971400487747601),(2058,96723215973965195295293487),(2059,708148855891274656407001358367),(2060,9150233632238566301712),(2061,58639691477385238230941830),(2062,1080977169931051089),(2063,869297544769151130),(2064,4624869765985163605556354891448466),(2065,106394622792065170369339409),(2067,9187550532425552830630),(2070,138550679789622),(2071,827013463056335586910334738449),(2072,3210026235790281293849),(2073,16912678936),(2074,75264635291046463315312792),(2076,8781492448434943303822),(2077,34155364430346315352104985),(2078,450657932477955240280648253454),(2089,76473745663667471444754604),(2090,133053792608320),(2091,68915413320611903885770907)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574681,get4 s2574681 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574681 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc342c380cf0de9 0xd245428ae90c1a 0x2752067c5671f76 0x169a08ec9a30dbe) (w 0x1a9c186c6770986 0x393c66c864505ce 0x33c7fd432f8df2 0x1014073832f023a)) (q (w 0x1834682891c819f 0x2cfc54b86690b7e 0xb0c1ea877d0efe 0x415c1cf40e7893a) (w 0x39c44b432f9e3a 0xde4542862913ba 0xef42149053065e 0x3fc40c080cf0742))) (q (q (w 0x73c2db8567080a 0xf5a067cf450386 0x12547ce40818102 0x2b1c2df85bd01f2) (w 0x1dfc4f88a970346 0x16543c740e78eee 0x17443941818b2e 0xd444b389c3119a)) (q (w 0x27c435a405d9f76 0x23f442b890d1aca 0x27c24e82c300ba 0x16fc06985bc80bb) (w 0xaf415f83d3158e 0x27c404087770f6e 0x277c0d1858f06a2 0x27844d188c7137e)))) (q (q (q (w 0x27c437890912c2 0x393c285830c81a7 0xc3637c8cd90c8a 0xc321aacdc110c9) (w 0x35f44d3430d85ce 0xe6c6b1817c86af 0xe8c1e9442984e6 0x3592261c0e70e06)) (q (w 0x176c4cd86b91436 0x1bf426144f38bbe 0x253c36f895c8987 0xa843b48a708aab) (w 0x3ad20f7c1ef03da 0x60437984990a9e 0x155426187090b0e 0x10a402c84f303de))) (q (q (w 0xbdc5f681110226 0x20415e82bf197a 0x27c1aa835706a2 0x34c69b830d100a) (w 0x3fec726880500ba 0x34e24a8a3c80bb 0xc6c27b82bd0932 0xf4c1ea85bf0b7a)) (q (w 0x1cc43bb87b7030a 0x359411f873713e2 0x269c758858f02ca 0x259c4e188cd10e6) (w 0x152c57041ef813e 0x3e642df85bd092a 0x2144432816d0afe 0x5b6563885d10d2))))) (q (q (q (q (w 0x253c384818101cd 0x13cc6b281611166 0x2b1c06e811302da 0x27c454b81a3034a) (w 0xd441e987770efe 0x13dc15e80d281cf 0x2b1c2df85bd0636 0x1edc0c283d307aa)) (q (w 0x1cdc4f887310eee 0x163c6b28165047e 0x23d447e88571206 0x7bc07389011142) (w 0xee47fd8e4d013e 0x201402e83a1077a 0x70c0678fab1e8a 0x2014012802b039e))) (q (q (w 0x3f7411d4025814a 0x94c2b38cc301fe 0xdac5428129068a 0x4074334897c8057) (w 0xeec0158eff030e 0xa6412987dd1da6 0x221436683450c1a 0x2a1416081e71b5e)) (q (w 0x16cc76085670252 0x25cc49789491026 0x2ce42b880a512de 0x176402802506d6) (w 0x13a067c1bd0b6d 0x33c0f388631bde 0x265c40a849f0582 0x3bfa027c9871262)))) (q (q (q (w 0x159c0f386cd0056 0x29402785b31d82 0x2014012836b0ae2 0x85c57d404f80ba) (w 0x6c44c283450b1e 0xb0406781e710c6 0x24c440a849f0122 0x18c2069c36b130e)) (q (w 0xfa453b85fb030e 0xac1df84e70a6a 0x79c182834504a6 0x3b042b38129150a) (w 0x17402780d30b66 0x2cec2b880a5100a 0xae012836b1672 0x13e01581c31d79))) (q (q (w 0x330c2fd84e70a69 0x143c0ad80450476 0xc14366834504a6 0x3b042b38129150a) (w 0x2cec01581cf009e 0xd12015c02506d6 0x29ac6c587c11ad2 0x33c0f381ad0362)) (q (w 0x2441608f81132e 0x262c0128815093e 0xac4ca8931130e 0x15c440280a512de) (w 0x13e3848180808b 0x29402281c30b6d 0xd247ed8ec0808b 0x85c5e689e480bb)))))) (q (q (q (q (q (w 0x17404083a11e32 0x1762d98daf0252 0x1d4c13182170541 0x33e1828a53179a) (w 0x201402e82c11fc1 0x3b0202ec5b31b92 0x1b6c1a4897f060a 0x3c8444282c10102)) (q (w 0x20142d98daf1026 0x116c2c4874681a7 0x11ec2df85c1085e 0x135c3ce87c108fa) (w 0x209444c89a7093e 0x39e4b389c3136a 0x1f042df849f0521 0x5b604083490532))) (q (q (w 0xc1406783491d81 0x208c40b40cf8252 0x34c067816d0582 0x5b640285b31b5e) (w 0x3fc01c8c73084d 0x2dcc356853507fa 0x3b041a282fb0fda 0x191455540ff8252)) (q (w 0xd9c1ae80811fc6 0x1bd437980ff0692 0x4a4067816d0b0e 0xefc57285b31b5e) (w 0xb0413c4081900a 0x1f040c585be81ff 0x2224400849f01fe 0xe140408877111a)))) (q (q (q (w 0x1b940bf85b31b5e 0x20640283bf01a6 0x204445884f1331 0x1741df80d301ce) (w 0x79c0158025028a 0x29402285b31b5e 0x334a015c571100a 0x68c4a0805d82ba)) (q (w 0x2063e08a4b0db6 0x4152069cd2913c5 0x161c37a80d3060a 0x251454680810b7e) (w 0x2204499849f1b7a 0x24e449a892f101a 0xe140f38daf0056 0x4a42d98805014a))) (q (q (w 0x3e7a015c025008a 0xf4c7f5877702ba 0x3b041d0834906ba 0x27c4f28305019e) (w 0x39e2d98aeb1b92 0x2241408be116d1 0x33c52986f50de2 0x34c4f18157077a)) (q (w 0x1b6c4bf83051d82 0x16cc4028f21110a 0x34e0e784050252 0xc1406783bd13c5) (w 0x101404f84a70252 0xc3408e40cf900a 0x278c1a483bd1f76 0x101409483051d82))))) (q (q (q (q (w 0x33c44588890496 0x201405280e701a6 0x73c01280450b66 0x2662012cffb0056) (w 0x1b5c4d4402b94b6 0x246a022caa50dc6 0x9453140a58dae 0x150c1a88c88804b)) (q (w 0x34e0728680819f 0x3cd429d860d1a1d 0x93433a40e795d2 0x55e3718f2081ff) (w 0x7ea0b6c3490689 0xc147758f8f15ea 0x261408a88fc830b 0x215c2c78ad6830f))) (q (q (w 0xe5c6948f1c8317 0xfbc1f4860283df 0xa662bf879284f3 0x341a18dc3011979) (w 0x16f2214cae90ad6 0xeb214cc7a10532 0x7ec7c7431d863a 0x130e7698c1c88b7)) (q (w 0x135e002800702f9 0x3c52279c4d91169 0xcba27bc00f1da6 0xeec70f432f827a) (w 0xee41de83a48ae3 0x17ee192813c874b 0x1abe1e485a51b49 0x1b3c57482531cfd)))) (q (q (q (w 0x1c6e09e90208dcf 0x1bca39ac1f92035 0xbf476045fb8bf6 0x1be458e42fd86ba) (w 0x1cfe5a7833686bb 0x25c43a3c5b51111 0x1e4e37c8d928eb7 0x7ea3d0c63b08f5)) (q (w 0x16ea3d6c7d9046a 0x2b2400f45bb8932 0x150c35f401f8f2e 0x10342f947af86a2) (w 0xeec1db8de49037 0x23e41a889809047 0x240c1a88eb0909f 0xde431186ca90a3))) (q (q (w 0xf241e38dd690bb 0x22cc4a78a3c90d3 0x324c1cb486f9336 0x19dc173880c90e3) (w 0x21d637c8493093e 0xcda463c3bd0279 0x23d61cb88d185ee 0x2b8242dc58f10b5)) (q (w 0x191443a47278e4e 0x3c7243ac49d127e 0xa0465f48fb8502 0x3424175813c9207) (w 0x3b2a4b0c3b515ca 0xec478e49678786 0x31724b5c399073e 0x3e3a4dfc45102ca))))))) (q (q (q (q (q (q (w 0x207a4e3c13d0026 0x278e49088931e7a 0x25c4444809f1e5d 0x38dc4054a3d9232) (w 0xf04768491f923e 0x2a846b24a5d8786 0x9343024a778b1e 0xf045714a8584b2)) (q (w 0x4f465e4a9b841e 0xc6c54ec2eb05ca 0x191c727431b85ca 0xc6c7218add0c8a) (w 0xed457286e50df2 0x18ec2be89a08c8f 0x2a5c14e8dcb182a 0x1f4c3ed87130f2e))) (q (q (w 0x1b7c4cf463b8fba 0x19a43078aa39396 0x4747d583570c76 0x1e5c3d0829c8c77) (w 0x1e863e087b70e26 0x20140e28daf0c75 0x390c66f82bb203a 0x129c53181db0c8e)) (q (w 0x1a145424aa5804a 0x1be465e8ae305ea 0x135c11b8c8a950b 0x407c1458f410d0a) (w 0x10a4542820915da 0xed437c8e43154a 0x76c32381c503a2 0x2a1601284a714c6)))) (q (q (q (w 0x18ec08e82c50521 0x225231dd01d1b5e 0x1a0c29a4aa59e0a 0x18d423e8cab0812) (w 0x169c3db83fb0f2e 0x3d042c386a30b7e 0x2c1a56bc6f918c2 0x1a2437985350b0e)) (q (w 0x135c11b8c8b0d0a 0x1be456b81ef1fda 0x218256bc3b515ca 0x2b5c790888514ee) (w 0x53c56e863b0b6e 0xddc1b9836d02b2 0x36bc323901d150a 0x20140e881db038a))) (q (q (w 0x9453186e5094e 0x191e09e8f8e8c77 0x1a324e3c5b3138d 0x2b5e1908a858656) (w 0x28f236bc6d71241 0x299c4bd4a3d9aca 0x3b444e34a67922a 0x84c1d7831a938f)) (q (w 0xdb61d7836d07be 0x246a31dc63b1fa9 0x26fc4cc4aeb8dc2 0x18ee31d8f4495f3) (w 0x1c6e10a80130e35 0x2bee3528c1b0de5 0x2bf6105820f05e9 0x21fa583cc3b0de9))))) (q (q (q (q (w 0xd1258ec915013e 0xbec65e4b4f849a 0x390c57282e5153a 0x3afc38d4a9d876a) (w 0x2a747ea4b519da6 0x9431d836316bb 0x4a42db4b6994c6 0x305444a4be5838a)) (q (w 0x31840d18587110a 0xa2c3888a9702ba 0xa7c7698759203e 0xd0c1a28217049a) (w 0x76c0e28daf17ca 0xed47218ae50576 0x9431d8363100a 0x204a5b4cb6914c6))) (q (q (w 0x3f525f2c97d058a 0x2d7448d4b6996d2 0x26bc01283630dc2 0x76c57c88188dc3) (w 0x7440e288671116 0x25cc4d786e11362 0x18ee012863b16d2 0x29da370cdad1229)) (q (w 0x28f442c4af9893a 0x2e2452b4a3d9e5e 0x2cfc3db85bf0b0e 0x267a5aec73b13e2) (w 0x18f45594b698daa 0x27846478fd904c6 0x2ace5ae81a302ba 0x21b24f1c9e31341)))) (q (q (q (w 0x23f25c4c9071716 0x392c3a34b8ba01a 0xd247664bef8b6a 0xc6c1978e430c8a) (w 0xd5c253854306da 0x74436e83b515ca 0xdb62a182988637 0x298c31d85b50635)) (q (w 0x18ec2d88541004a 0x2bf4481431b9e8a 0x10a41ef81db05ea 0x2b8a481c3b506ee) (w 0x302e1078c038d4a 0x264a5c4c6df1711 0x76c7668817058a 0x150c1da8e430692))) (q (q (w 0x31842c38b8a9327 0x2e244c9828b05c6 0xd5c08e88050a86 0x302c197854117de) (w 0x16c40e88903094e 0xed4572863b0b6a 0x3d1418d8a63004a 0x23453b49039faa)) (q (w 0x26144c889938956 0x2e2640a8863110e 0x1d1a073c2c501cd 0x242a125c5b50496) (w 0x1d1e36d8299022a 0x205c7fc84ab1565 0x277412587471217 0x32dc29d83a9076a)))))) (q (q (q (q (q (w 0xed40e885b10852 0x20923a3ce430576 0xa645ae85430956 0x62c5b78115202e) (w 0x62e4028bef0b62 0x242e1da890b1345 0x218c4c889931029 0x1d1c5f7890b0316)) (q (w 0x390c15d82eb04b2 0x20142d88a63076a 0x240c0ed837303a2 0x3f547a2863b004a) (w 0x2cec1da81848317 0xd8c2d88a2d0496 0xf0438d424b8b6a 0x2bd40be47478786))) (q (q (w 0x10a425349038732 0x1aac5298a628853 0x10143a386f10852 0xa0457e836303a2) (w 0xc6c1ef82f50516 0x744202874703b6 0xc6e012818b06c6 0x298a214cb8911bd)) (q (w 0x62c17583631c86 0x248a355c0250636 0x1b8c492880b01ce 0x289479740e78db6) (w 0x205c7fc892594be 0x14ec07389191346 0xd12073c20b0dce 0x93473689dd82a2)))) (q (q (q (w 0x7440738e4304b2 0x248a073c1db06c6 0x1b8c40588591326 0x3fe42a189249327) (w 0x24644d189a7102e 0x4141b649259326 0x93448583450f2a 0xed472181850576)) (q (w 0x92c07389251676 0xd8c0e881db0b62 0x1aac012818b0636 0x1aac21488050c76) (w 0x18ec2da85b103b6 0x296a073c02503a2 0x6161b182eb1c86 0x1b8c4d98ca51235))) (q (q (w 0x27a414f82170db6 0x1cec3ab81851362 0x76c40c808d1aca 0x219c44589990636) (w 0x940c5836303a2 0x18ec2da80e711c6 0xb941ef40259faa 0x1aa481a86f281cf)) (q (w 0x20f43718832830b 0x2b9472785fa8317 0x20cc7e5882a8497 0x3e9a18dc839107a) (w 0x21221b6c69d206a 0x30aa214c83d0db6 0xa622fdc6f9199a 0x37a214cc10d0a8a))))) (q (q (q (q (w 0x30b4379828d078e 0xa64498463b8d3a 0x944998881106a 0x1aae2d885b90526) (w 0x268c0d28a2514bd 0x151414c8ff9102e 0xea23cac5b10752 0x16c41b68795021a)) (q (w 0x10a42dc8293004a 0xd94794836d03aa 0x16c42dc8293004a 0x2e1c458436d878a) (w 0x1bd437986450d4a 0x16f452f85871322 0x68c02e89168f2b 0x1e543e08a4b14ca))) (q (q (w 0x1760ea8815011a 0x191e0098ed10c8d 0x12a422f84ed0895 0x27c43db85c10b7a) (w 0x3fe440b8c6d034a 0x22d2276c94f021a 0x1e56009800f0012 0xa644d381d509d9)) (q (w 0xf1402e44ed82fe 0x13b44c2853d130a 0xa4c0128e6f0dca 0x1b7c422405d8b72) (w 0x9429ec83d09db 0xdb402e85b90526 0x39fa02ecbef0b62 0xdb611586231e6a)))) (q (q (q (w 0xba417181850e35 0x21ca0c2cca903c6 0x1d1a419c9a71702 0x3ae41a1490b990e) (w 0x78c772839915ea 0xc140f7491b87be 0x10144198ecd094e 0x4342a048338b72)) (q (w 0xd6c1b088330a7a 0x298c1da891b0692 0x20ce2dc84051cde 0x17bc1c682950cc9) (w 0x183417b85d10c7a 0x2a1c81a868b0dde 0x1f1c59f869d1e6a 0x1cec79884d50ee2))) (q (q (w 0x2fdc63187370e72 0x219448c89a302c6 0xa4c012818b0532 0x20f20b1c5b10b72) (w 0x58c63c810d0dc6 0x16e41498025146e 0xdb429d8f770b62 0xed41e087470dce)) (q (w 0xd9479484050742 0x942d8805d1066 0xd940c285b90526 0x16c414980251066) (w 0x2fbc2dc805d080a 0x58e086898c80bb 0x6161ef82ef03c5 0x1aaa0c5cae50e35)))))))) (q (q (q (q (q (q (q (w 0x10344e6405d80ba 0xe362dc85b6852b 0x3eac04f8a330239 0xc3618681e28bdf) (w 0x1aae41c85511301 0x27c24e8a771c11 0x1cde7038a010d56 0xcbc0ae830d0bde)) (q (w 0x1014149802514b2 0xc361b0835b0b72 0x295a0abc1571229 0x1edc2de85c1093a) (w 0x55c04f8a3d13e2 0x161c762891c8bdf 0x28f44f887b70b7a 0x10142f78157013e))) (q (q (w 0x154442245ef8b72 0x382436f877193b2 0x9418685ef0f8f 0xd6c1c685b90526) (w 0x1b7c45a430d86c2 0x3c00485ef8fa2 0xc341e180138026 0x16e4202835b06c2)) (q (w 0x25fc0828e5a861b 0x218479086db1702 0x247652b85bc9067 0x27c45ae87b7093a) (w 0x20ce419809f147a 0x20ca492c09f15f1 0xb8c174871b0e6e 0xf7c48d81e30576)))) (q (q (q (w 0x10141498025030a 0x1cde18685b9071a 0x1a2a0abc3b502ad 0xd1473f87d90a56) (w 0x19e437582530c3e 0x127452b82eb0cee 0x1edc2de85c10926 0x55c04f8a3d13e2)) (q (w 0x1d1c1e083b50df2 0xe34202830d0e6e 0xa4c01287c70b72 0x15646c141578b72) (w 0x1aa462986f30de2 0x78c17182e90e36 0xc361b2840507be 0xd141298f351e61))) (q (q (w 0xf043a386e70a4e 0x55c1b2830d076a 0xa4c012838d080a 0x28820abce4d0b72) (w 0x75480e430da03a 0x1bd40f7824b0e6f 0x1edc2de85c10b0e 0x3eac04f81a313e2)) (q (w 0xf1452c815d15ca 0xcec3f685348497 0x102437a86f303de 0x127460a847d0b0e) (w 0x63472741ef95ca 0x4f478e83968e8f 0x1edc0f78a010e8e 0x68c39d89f1153e))))) (q (q (q (q (w 0x92c29d86ab013e 0x945728a5902ba 0xd6c1e285b90526 0x17020f7c36106ca) (w 0xb947cd424b8e6e 0x68c4f887b70496 0x3c840b781d51b5e 0x25dc4a48f23122a)) (q (w 0x205a39bc3c50df2 0x369a3a3c80b1f96 0x19a414f861703da 0x3f2c4d14669858a) (w 0x287c33448339246 0x269c0b789268cd3 0xf8c3a388330cd2 0x11ec083810900c6))) (q (q (w 0x2cfc18d81a50346 0x1eec3898a4b0f2e 0x92c80e87c10f6e 0x16e4149802503aa) (w 0x26743ca4107813e 0xe3408387368213 0x19141728b60820f 0x92e37c86af03aa)) (q (w 0x92c6eb86e30211 0x249a083c5b9020e 0x1aac18d8fcb0aa2 0x11443b8431b9c12) (w 0x754125901d08f6 0x3ac2334c6ab0b72 0x2a7c33488410aa2 0x382404f831b0e76)))) (q (q (q (w 0xe340f781070d56 0xd241ad836506c2 0x16e41498025065a 0x63437a410782ae) (w 0x1c6c145901f03df 0xc6e1e283df15ca 0x1c4c5258fcf053d 0xa2c80e8b06871b)) (q (w 0xf142dc824b0cd3 0x62e1e2818a8d5f 0x127c41285510ff9 0x1cde2de85bf0d56) (w 0x1bcc3528a9d1e61 0x1b740c587370b0e 0x16e4149802505ea 0xf7c0ea87c10d5e))) (q (q (w 0x35ac500418b878a 0x14ec2c386cf0dea 0x96480e85c10b7e 0x1f043ee818b05d6) (w 0x75415d8daf071a 0xa4c012810707be 0x41e0ab83c50b72 0x36bc44a8e2f1ab5)) (q (w 0x75412585511112 0xd941b08de51132 0x94415815706b6 0x41c44285b90526) (w 0x1f043898e808317 0x223c38d831b0d5e 0xf141ef82bb03aa 0xc6e3078d0e8497)))))) (q (q (q (q (q (w 0x182444c88910aa2 0x1be4293852f0d9e 0x93412c85b7068a 0x20ac74188950496) (w 0xf7c15d85b9004a 0x92e1e281d51002 0x117403e871f0401 0x11ec032827b048a)) (q (w 0xa7c14e80cb0192 0x1edc38987230f2e 0x22642a885c10f82 0x92c1888afd0dba) (w 0xaec6d78801093e 0x5fc0c583df03aa 0x944158157078a 0x223443b85b90526))) (q (q (w 0x24ca032c107110a 0x1edc3cb847b0b32 0x161c31d889680fb 0xe0c43a807d0b7e) (w 0x16e414980251bd2 0x4145e689108193 0x1b6c0d28a651282 0x2e6a083c7c11496)) (q (w 0x55e37c8493093a 0x55c2e081071265 0x93c12e89430aa2 0x9441a836904aa) (w 0x2442083c5b90526 0x204525818b94ca 0x15442de89330f82 0xd7c37989430b0e)))) (q (q (q (w 0x41c06483270652 0x22046e68835125e 0xa4c012805d00ca 0x1a7444b40818b72) (w 0x161c2a886f31286 0xf2403e85bf0b82 0x373441a892f10ea 0xa4c012805d00ca)) (q (w 0x62c499407d8b72 0x3260d1815d198a 0x1bcc3528f5d1e61 0x41e49685bd0b0e) (w 0x14ec2a88d151285 0x3244f887b7020e 0x22046e68835078e 0xa4c012805d00ca))) (q (q (w 0x293a064c0810b72 0x29941508911151a 0x5741a28933042e 0x292c0d281a3020a) (w 0x1b7c07041078e26 0x18ac49e840709d2 0x2034176815706ba 0x127424f8499127e)) (q (w 0x1b942e085bd092a 0x24dc4958939125e 0x2ba444b4157925a 0x55c29d85511286) (w 0x3246f481070f82 0x1b940bf808100fa 0x1944408dcd106a 0x16e4149802500ba))))) (q (q (q (q (w 0x9402e806503ca 0x296202ec5b90526 0x1961e18a63035a 0xb947658e470de9) (w 0xf0c37c864519b2 0x1961b2806480fb 0xf7c0d882bb1acd 0x1f0438983c300ca)) (q (w 0x2064e38f3280cb 0x1940e480910521 0x16e40e084050102 0x1f480e85c080cb) (w 0x32a203ec5b91cde 0x1f41b28f290cd2 0x16cc1e181c90382 0x271c4eb407d8b6a))) (q (q (w 0x15142de85871582 0x1f442081091162 0x16e4149802500ca 0x1962da8fab0b66) (w 0x6c41a182fb1e61 0x1941ad83c115f6 0x3c7479d40658b66 0x2065728ed300fb)) (q (w 0xd841ef81b1169d 0x41e81788168193 0x242c7bb891f0dc6 0x8340d88797076a) (w 0x16cc03280c906c2 0x24520abc1c90f6e 0x6640c5c75b0dc6 0x3a9474b42458b6a)))) (q (q (q (w 0x55c39b85c1093e 0x3241da81c1048a 0x942da80650392 0x1e20abc5b90526) (w 0x20544c6858f0116 0x252c4c4891702d2 0x1e641d8863115e 0x9403c86e3123d)) (q (w 0x1e63cb85b90526 0x1e5c03c81071309 0x1f043db87330316 0x3ca41b6901d0b82) (w 0x70411f820b02ae 0x72406483b50742 0x16cc2da806506c2 0x1b9c73740798332))) (q (q (w 0x3241da80790a76 0x16cc032820b06c2 0x1962dc8293004a 0x3fea03cc60f1275) (w 0x279a02ec05d00ca 0x692032c84d0aa2 0x15144cb408b811a 0x1b4460840c9909a)) (q (w 0x382436a8064820f 0x1aac24e8a0080cb 0x55e2dc85bd0b7e 0x5a64b88091102d) (w 0x204c4be8e0f12f1 0x3f520c5c8391302 0x414513405d80ba 0xb8c172901c848b))))))) (q (q (q (q (q (q (w 0x9ee09e8b0c8497 0x2ba46a2862d0ae9 0x3ac460436d9e6a 0xd0c09d838d801a) (w 0x35121e2c3051dd6 0x11147d3857514ba 0x1a7479a8ae9206a 0x11761078966878f)) (q (w 0x1bec66e8e2314e5 0xbc5e64495975a 0x3dd42c38e208933 0x13543db8beb0b7a) (w 0x1c45f48c6313e2 0x1bec529839902ba 0x16661da8545060a 0x3b4c1cb8ebf1e39))) (q (q (w 0xed457286dd08ba 0x3f542cc84a688bb 0x16661e7805d14c6 0x3d64316c5ff0d25) (w 0x18b631683408c77 0x3d6429185f91cd9 0x422334c3650686 0x4f478f46ab9ea2)) (q (w 0x3b1c61446af86b6 0xd6c78f46d18416 0x3074334863a8dcf 0x18ee37d830506ca) (w 0x25bc4c88e6f0b35 0x7ec4f881370f6e 0xe640ae80eb0342 0x1ac476883b11eda)))) (q (q (q (w 0x16e4082863b092a 0x1f6224ac3051d7e 0xd9453986698bfe 0x1c7e1828343179a) (w 0x12543588ced0fb1 0x3afc37d871f0c76 0x4dc0fd4495860a 0x148c5f5463b825e)) (q (w 0x3b241a187d91cda 0xd84614822b04a6 0x1141828ebf092a 0x5141e7805d0526) (w 0x41c46944958b32 0x27c6d68b1c8e47 0x2ce473284c28e67 0x1274514474786ca))) (q (q (w 0xbec75f475b813e 0x325436386068ee3 0xce41378e750842 0x1b1e1cc839b0606) (w 0x1e561b0820b1a3d 0x14da24ac49513c9 0xf0c07348338836 0x19ec53a8e3481cf)) (q (w 0x2f12431c64505ca 0x218a43ac13d0012 0x388c7e088750786 0x194436e8e0b160a) (w 0x63426b48638df6 0x9cc3228c6110ef 0xfb4454807103ee 0xed45f58f3b0732))))) (q (q (q (q (w 0x19447118a63060a 0xf3c02e82930df6 0x8540048ed4911f 0x223c7984897801e) (w 0xd8472a48af892a 0x223c457845d88ba 0x1a2a447c4950526 0x17e42fa83450a46)) (q (w 0x17e634e8f3515d2 0x27c58e816f12e1 0x15e2457c1a50342 0x14e421d85fd1906) (w 0x346c57148b18a66 0x21ac5c0899e9183 0x242e149865c91a7 0x14cc29c843b0af1))) (q (q (w 0x246e34e8e1a922f 0x28541fd84571755 0x1420e8d6d0af2 0x307412683de923f) (w 0x3adc356492b8682 0x232448b46ad96e6 0x25bc4a4823503ea 0x68c082809f179a)) (q (w 0x16f43e08a4b0342 0x37f46308e250b0e 0x1bec2dc82931e26 0x1c40ae83cf00ba) (w 0xed452983050732 0x33d465987c29193 0x389429d85511cde 0xa4c32e8f131192)))) (q (q (q (w 0x17437d81450b72 0xc141cc8071079e 0x7da464c3b514a6 0x22a443bcc6110ee) (w 0x9cc5f5828707da 0x1c446486570fb2 0x1bec1828a530732 0x16641e7805d0526)) (q (w 0x125453183b5111e 0x1ab45d486f2892b 0xd141268ed28b33 0xed45728e430686) (w 0x21d61b08874911f 0x37b224ac495094d 0x17e437d48c98c3e 0x1254516492d86ca))) (q (q (w 0xd0c0758d34926f 0x3bac7858399072e 0x37224a0c883060a 0x1f645394967892a) (w 0x25064a08e4492ef 0x37ea4bfc495126e 0xed47b68a531d6a 0x221424e86fb1132)) (q (w 0x39445d6889519da 0x3cc43b49899126 0x294c5f58399050e 0x21de1da83051eda) (w 0x224c4c487d91ca2 0xd8444c8de50aa2 0x25fc1a4835b06ca 0x1254441893712ce)))))) (q (q (q (q (q (w 0xbd224ac3cf00ba 0x183c5b349378516 0x2ba448d89dc92cf 0x159c429497f86c6) (w 0x1a744bf85f50ad6 0x15ae1b18f3515d2 0x343a4bfc5431625 0x15ac37d4989858a)) (q (w 0x40ca2b5c3631e52 0x3c6904993892a 0x1bec57687710c5a 0x8ac18283431b12) (w 0xd8c4f2862d994a 0xf3c02e8a631326 0x39b436849b38526 0x33741a1825302a2))) (q (q (w 0x26cc1498305194a 0x2794531899306c6 0x1dc42ff86b09367 0x271e1828ca50df6) (w 0x7d43588f6d1da1 0x329461986d11d7e 0x1acc59d89e5060a 0x264c1b18f870526)) (q (w 0x33724eeca631366 0x1acc14983050da2 0x264c1b189dd1366 0xa724c9c9e514c6) (w 0x2bb478e49b394f2 0x294c76785ff190a 0x2b9437d8305194a 0x323a4eece43076a)))) (q (q (q (w 0xa046308a25831a 0x277422e82f5126e 0x10a222ec1e31c86 0x11741268ca5092a) (w 0xf3c02e85b90526 0x117653189931c86 0xed45728ce10985 0xa4c4ee84a68987)) (q (w 0x298c4c983cf00ba 0x5447368f0293bb 0x82410583b5111e 0x11741268ca504b2) (w 0x298c72189dd05d6 0x1dc4420445d9326 0x11740ed82e305d2 0x298c24a82931c86))) (q (q (w 0xb144d9445d9326 0x28a636c884893bb 0x161c41c82451799 0x211c6308ced0bfe) (w 0x21dc71182870fb2 0x20dc1da86fb14a6 0xd8442088451452 0x264c22e835b06c6)) (q (w 0x298c24a83cf00ba 0x20ac1b18940848b 0x9161228a63092a 0x117642385451321) (w 0xd9461982050d5d 0x19ea24ac5d906c2 0x15d41fd84430c9e 0x3d6476786290e7a))))) (q (q (q (q (w 0x4841b287471cca 0x1c7c3588a8f026a 0x1bec5d687711c46 0x119474745d9860a) (w 0x193e05d8eac88cb 0x2e82320c2930c81 0x5dc2b846af865a 0x1d1e1df88688ae3)) (q (w 0x384a420c0111b2d 0x194426448698a26 0x250632d90108993 0x35ca2fdc6230bf5) (w 0x3b450149918cb6 0xbee17d8ce29327 0x1e52501c7e71e1d 0x16745e347958dba))) (q (q (w 0x1a621c80689453 0x3c6a519c20f1d95 0xff47d24a3d8612 0xe4a78002949f) (w 0x30ba225c94f0895 0x544204a579672 0x28a63518a289083 0x3b6a527c3f5149d)) (q (w 0x127c23d4a5986b6 0x134e1fe84d294b7 0x16e412285d913c9 0x1141e7805d0526) (w 0x1d4244865c94bb 0xfd421d84430e6a 0x18b470d869f0aea 0x329477586b30e7a)))) (q (q (q (w 0xc141cc83b1073e 0x1f6435844438df6 0xe641d78443138e 0xd0c62f81af0352) (w 0x1c7a0d7c305038a 0xf6c37d83990352 0x27940d7c305035e 0x1742dc8a5d0526)) (q (w 0xf6e1228045079e 0x110e098812b03ed 0x4d40d58d0110d1 0x236c05b865c8c5b) (w 0x30fc03683030d8e 0x144c1cd86fb0732 0x1252363ca6f026a 0x25dc1cc823502f2))) (q (q (w 0x1b9c1b283b11eda 0x27941828bcd0686 0x91402283db026a 0x205c2c787fe87b7) (w 0x29761438f1c92ef 0x3c0a03ec13d00f9 0xb1418d4a6595fa 0xf0457e8e9894eb)) (q (w 0xd1c3348f8e8783 0xc141cc81a902f2 0x1bec5318a79876a 0x9141ed83cf00ba) (w 0x1f641b64a8d894e 0xa0413943c7878e 0x1b1c6ab8ba8953b 0x175c37983df08da))))))))) (q (q (q (q (q (q (q (q (w 0x4d43568a651bce 0x1ab61da8ae50782 0x236c11a891f0cb9 0xe640388dfd02f2) (w 0x1ab41828bcd14a6 0x210409a83b50df6 0x1ab60e281c90a26 0xa4c2dc824514c6)) (q (w 0xf6c54683cf00ba 0x2b9443a888e8d8f 0x218c5194875876a 0x1dc45d688750412) (w 0x298c431c3b515ca 0x2a3412281350d8e 0xa4c1e7805d07b6 0xc0c316901e8d8f))) (q (q (w 0x4d41a28343111e 0x14e424286fa8c5b 0x3c407a8a6f017e 0x18b41878007001a) (w 0xd941a185131082 0x72436e83c1026a 0x1bec2fc891a817f 0xd9436e8345017e)) (q (w 0xf3c02e82930d8e 0x914546813507b6 0x3d60e68f63017f 0xa4c07a81af0149) (w 0xc3e05f81cd136e 0xc3c07a85d90089 0x390a07ac1cd0526 0x183433d430f86c2)))) (q (q (q (w 0x2fc0e68f4a8783 0x1bec53c802a87b7 0x2fc0e680f507b6 0xf6e05f8db281eb) (w 0x1ff2242cf0d1121 0x39122fcc8250a92 0x36bc6b7462d81ea 0x2ee45528b110fe6)) (q (w 0x21dc1a48e230fb2 0x37ec139869515da 0x294c1cc826300e2 0x222c14983b5060a) (w 0x221c5168883017e 0x77c41581e11132 0x18b437d80bf1116 0xc3a316cfd501ea))) (q (q (w 0xe6452e828712c2 0xed46f38ae5191e 0x1b1e05f8f4a861f 0x20fc35d8a1b17d1) (w 0x2bb41a483631cde 0x37ec0ae82730d2a 0xc14529839900e2 0x2bac4c389b5076a)) (q (w 0x1bec3168293135e 0x18b605f8fd5094e 0x3ac43b8669068d 0x1c4139817d002a) (w 0xed41828a530732 0x1bec1498a631083 0x3d4253862d03b2 0x17640d740f59faa))))) (q (q (q (q (w 0x2bb439e8151078a 0xd941828ca50686 0x1b1c14989b7014a 0xf1a052c0bf01ea) (w 0x1b1c052856b125a 0xf12052c0f506ca 0x2a7c6db41af86ca 0xf1e1f6868a878b)) (q (w 0xa4c25381af14c5 0x2940e680f503be 0xec41d78eb0814b 0x6be206899e81eb) (w 0x252a2b5c4a11b6d 0xec437343e587ca 0x263c2a488448bb3 0x38fc3ea8a228c5b))) (q (q (w 0x6760b2819c8d8f 0x1b9e11886591915 0x1f564c685491085 0x29cc3588a591949) (w 0x1bec18288050fce 0x21d64f280a5008a 0xc143ec87710d61 0x2734162881c911f)) (q (w 0x223e44789e491b7 0xfe61f483f91861 0x32941568b370d61 0x279453986fb060a) (w 0x223e022888f0fb2 0x1ac47688f6d0929 0x1dc44e38137025e 0xc1432c871f0da2)))) (q (q (q (w 0x223c4f280450df6 0x2344d9449590ea 0x1c7e3c184068da3 0x16623c1c0a51009) (w 0x297479d833b1dde 0x3c0c1048cdb0c92 0x1dc41878d091bce 0x1e0c187c3b515ca)) (q (w 0x1ab453c4599892a 0x2fac1f68877039a 0xe6403887d904e6 0x166437d830514a6) (w 0x130a2ccc495076a 0x2e1c519808106b6 0x218c53c44c3876a 0x22a40fb88770262))) (q (q (w 0x1a4c038827307da 0xc1452987d90732 0xed42cc84c30df6 0x7640be44c3892a) (w 0x9b461480808b33 0x294c3ec8c85055a 0x130c25386fb060a 0x2065318495076a)) (q (w 0xaca015c0bf0055 0xc6c40044c39c7a 0x3bc218dc8991116 0x29fc571419d833a) (w 0x10242278bfc90c7 0x1a5c303870b0f1e 0x183430b86150d32 0x12743eb8a210672)))))) (q (q (q (q (q (w 0x237447683491e76 0x23ac4748b4111c6 0x23bc472889d11b2 0x18f47218277050e) (w 0x379c7818d09014a 0x1dc41da85d7061e 0x9de040849519da 0x17f431d86830a71)) (q (w 0x201405f895510ee 0x9cc6fd87830d5a 0xc14529839900e2 0x2041da86fb04ee) (w 0xac4024277892a 0x23c0ce402b84ee 0x21ec40388e1021a 0x23744768855105e))) (q (q (w 0xc3c05288df11de 0x20437d884119da 0x77c0ec81cd092a 0x2462052c02b03c2) (w 0x21644058915137e 0x676491892110fe 0x3a8c5528e590f35 0x7846d78895110a)) (q (w 0x277440b4277839a 0x9dc36f89a31e5a 0x7846d781d904d2 0x1d343e74269839a) (w 0x9c2ee86170442 0x11346dc8667053e 0x2cfc3ab8c3904ca 0xb142508dcf18ba)))) (q (q (q (w 0x224c40f816f0e76 0x278c4ea89d912f6 0x36bc0ce82691342 0x78405288051622) (w 0x1b9419681cd03b2 0xac24a80810bd2 0x2045d68081162e 0x2061818f068057)) (q (w 0x2961a082a3072d 0xfe20cec26d1e39 0x292132c3f507da 0xc1c78340a59da6) (w 0x1a3c284891684d3 0x138c67a8307025e 0x1ed47a4882c84ef 0x352187c791114e))) (q (q (w 0x1e435f41938326 0x1ee45038a0d14aa 0x131203cc5c10f82 0x29cc3588ca5055a) (w 0x30cc18287e71c0a 0x1f6417d86b08673 0x2f0c5e643f9860a 0x5ec1fc4495860a)) (q (w 0x12541c6830f0276 0xac37d8339100a 0x1144f285b91cde 0xc0c0978bc4871b) (w 0x292c0d08dc88a13 0x5dc70085bd0f82 0x19418783f902ba 0x2f140828135100a))))) (q (q (q (q (w 0x1bec182833904ee 0xe3401585b913ca 0x2f046604065808a 0x39d21c6c11b1676) (w 0x1f647c745398252 0x12541c681290bbb 0x279437d83050672 0x3302032c04500ca)) (q (w 0xef427b43399786 0x163c3d146158736 0x2ae05581ea8c2f 0x415c1118df11949) (w 0xe7c1dc83bd00d6 0x1a5e182827114a6 0x402a34cc3050bb9 0x9bc27b46ad86ce))) (q (q (w 0xac7fd44f78c2a 0x26241ac87fc8c2b 0x1e23c1c60f141e 0x1e0c4218a3906b2) (w 0x212430b883c80f3 0x3434c479b9076 0xd643cd88288f47 0x185c4cf479b941e)) (q (w 0x1e6c4e7898d10d6 0x4d403c81bf0f46 0x1e230bc02b020a 0xac30b81bb0142) (w 0x3d9203cc615100a 0x210c40e889106b2 0x2a4c41446178f06 0x20f42148b81060a)))) (q (q (q (w 0x41450783591056 0x1fc07b83f28f07 0x234c0a485bd077e 0x1dec3bf8729152e) (w 0x210c448835914aa 0x1fe08286170f06 0x3de50783590851 0xfce4e786d91395)) (q (w 0x1fc07bc49501ee 0x1854032880500f2 0x16e409581e480f3 0x1fc0dd81e480ff) (w 0xe841df8b570112 0xc0c1cf839904c6 0x16e40158079061e 0x201430a82c300ca))) (q (q (w 0x20a45c0883c80f3 0x234c448407f9056 0x1fe03f8359141e 0x5dc03f810501ed) (w 0x224207bc80502f6 0x10a41ac8a0f02c6 0x5d40bc849500fe 0x3dc187850901d6)) (q (w 0x1854402802b00f2 0x15442768e0880f3 0x1b46a381ea80ff 0x1e207bc1bb0142) (w 0x407455c407980fe 0x3652095c0b100da 0x58e1cf839904c6 0xc0c3c88a75002d))))))) (q (q (q (q (q (q (w 0x70c044812b02c6 0x201416181210376 0x4a43d184a6802f 0x1254253412180f2) (w 0x1b6c4b241218242 0xe6c1cc81f7060a 0x22d45c087bf077e 0x4ae082811b0f1a)) (q (w 0xc3e1cc830309e5 0xefc50b838d0ff5 0xb0c2dc830f0742 0x4ae0958495100a) (w 0xe6c1cc830303ed 0x5c090812a861f 0x5e03c861500ca 0x275c095c3051f1d))) (q (q (w 0x46c214c1fb116a 0x136458044ed8252 0xe340be44d982f2 0xe344eb8aa8871b) (w 0x13642768495070a 0x5c09084ed092a 0x1ab40f3401780f2 0x13660948fbc871b)) (q (w 0x1ddc19f8a191b39 0x98c78e83d506ce 0x3c544c583a1077a 0xc0c284830f073e) (w 0x48426c8e75002a 0x201430a82c300ca 0x48600b854300f2 0x3902276c1290a81)))) (q (q (q (w 0xe3431e823b02da 0x355c3f685050dee 0x2f14299839109ce 0x13b424a83f30752) (w 0xac006817b02ee 0xea20b6c8050b72 0x136424a8e750a12 0x14ec2a1812102da)) (q (w 0x1e430a8065002e 0x27fc1ea4017823a 0x5e00b8a6280f3 0x48645286e31169) (w 0x9c40b6c4a3073d 0x12421c6c01714c6 0x138434743a98cb6 0x5dc34b84a687e7))) (q (q (w 0x2f4c4eb44d982f6 0x13642f085e7133a 0x5c1c68a6309b3 0x14e4416438d80ca) (w 0x81c0a2838289cf 0x99427387350406 0x48421482078a26 0x33041118f1c8243)) (q (w 0x2fac5e980ef0bce 0x3c543ec83bd094e 0x54181830f073e 0x16e4015812114c6) (w 0x9961c6801700ca 0x482187c85b1265 0x1f9c37d41218b72 0x10a607984a717d6))))) (q (q (q (q (w 0x85c1a485d11409 0xd1c1a186930d2a 0x28dc3078f310d1e 0x3c407580f30852) (w 0xac1c682650242 0x10a43da4121802e 0x1941328a3509b2 0x5e1ab8121002e)) (q (w 0x1960bc817b0f85 0xce2090ca49103d 0x195437d42658606 0xe3632984908673) (w 0x205a214c957080d 0x34e44224491839e 0x21b43d1858f0252 0x24f41fc83bf191a))) (q (q (w 0xce41cc84950742 0x1b7c00b802b060a 0x312226cc4a714c6 0x1a54094883d1c12) (w 0x388c6468bd30f46 0x12541d083f90df6 0x298c18283390732 0xac26c8933094e)) (q (w 0x7e464643f9802e 0x10ec21f815a89b3 0x18ac02884488877 0x121e2578486887f) (w 0x2f12273c2071529 0x1ac37f44ed8caa 0x2d1c76744f380e6 0x101c315843f0cf6)))) (q (q (q (w 0x2904726443f88e6 0x14b421f849300fe 0x415c08281290a46 0x1a5c1de86eb09da) (w 0x13143fa86b10df6 0x1c40bd817714a6 0x1394103807300ce 0x2a3c1f680f30bce)) (q (w 0xac1828beb17a6 0xfe40ae80170b72 0x1a4a03fc7d9094e 0x298a1fcc0f101e6) (w 0x3baa03fc35700fe 0x9540ce443f94e6 0xfca0cec2b70572 0x138c34943f38d46))) (q (q (w 0x14c2276c30708e7 0x2a02282c3ed07d2 0x3192284ca550586 0x14e62eb81fb0c76) (w 0x21a4182817b15ed 0x175e16687808ba3 0x12ca30ac6af1f65 0x101a256c4ad1452)) (q (w 0x157c2ae89c512d2 0x1ab61728f1c8c2f 0x16a2357c4151559 0x16a60e9814f15d2) (w 0x6ea096c12d0969 0x80c64544b5827e 0x368c0fd8da303ea 0x1b6e04881628db3)))))) (q (q (q (q (q (w 0x1b345ed8bbb0d19 0x8341bd8b388dc7 0x142c34846ff8426 0x9c46a946918a02) (w 0x1e0e5ad88f28e6b 0x14da3c8c3531089 0x24ca3cdc033005e 0x312a3d1c8891662)) (q (w 0x4223dfc49f1542 0x217a173c2ed05ce 0x2ccc38f47cf88d2 0x1f5e7b38bbc8e3f) (w 0x1a2a3f6c5b3194d 0x2252403c6c90bee 0x201c298463f8c7e 0x20a620c8a609017))) (q (q (w 0x1bc2416c38514c5 0x1a147bd8a7f1e9a 0x8c43738ed1068e 0x9417e8129086e) (w 0x68217ec5ab0df2 0x14a430146e7957e 0x1be42f085e31666 0x20be3f28fc48bc7)) (q (w 0x225241dc3fb19d5 0x325a420c885093a 0x85c01d4849826e 0xcec37148558152) (w 0x36343ec85a90d1a 0x3d9c5748aad0c42 0x14d219dc69d0d92 0x1c3c33145a9900e)))) (q (q (q (w 0x310c33d466394aa 0xb9433d48078c66 0x2fcc374868e90b3 0xd409c823701da) (w 0x187420b85350c12 0x16ac01285b30df2 0x8de08586e681db 0x26f22aec55d1559)) (q (w 0x34bc1eb485b8dbe 0x2166322885890bf 0x39d2435c16519a1 0x174628981350ba2) (w 0x21d640e821d1011 0x21de180826d0279 0x232243dcf731c51 0x344a43fc6510412))) (q (q (w 0x21dc1cc488f993a 0x8cc6a448778736 0x229653688c4913b 0x22a611a81371799) (w 0x334c038817503ed 0x16ac19c48c994a6 0x236658d8a7c91a7 0x2f3246ec17503f5)) (q (w 0x237e7b8822b0a56 0x409a471c49d13a9 0x182a472c659044e 0x23a632c84210466) (w 0x29b40ba81f7072d 0x313a476cc9d111e 0x25f447c88390f66 0x23723d9c973125e))))) (q (q (q (q (w 0x114447148dd82ee 0x111a471c47f08fa 0x8ac1a0463f8c7e 0x3a477c3051e22) (w 0x42c7b045718ae2 0x242444a8847122b 0x24660e8837e922f 0x377248dc27103ed)) (q (w 0x247e1e982bb0742 0x304a496c3511795 0x2a9a4a5c5010a0e 0x1ddc52a4957813e) (w 0x25966d7829c92c3 0x2626280850b1ee1 0x262e4e6821d1211 0x142c66a8bdb1e2d))) (q (q (w 0x1c2c41749c78a02 0xe9c1d18a0d0432 0x42c7d087390dce 0x34ca10cc35119a2) (w 0x12745138c15020a 0x30d42c187be905f 0x273e2d58bac939b 0x272a42dc85b1339)) (q (w 0x2d9406849d78dbe 0x5ec1cc40d18ef6 0x106436f87d10fea 0xbdc082868d0a6e) (w 0x3443868a71066a 0x4b43ec89d7043a 0x2a045b2412d9fd2 0x205c10e89dd8582)))) (q (q (q (w 0x4b44998169133e 0x71c0e58b5b06ae 0x216c2ae8aad0b56 0x59411b412d9faa) (w 0x1b7c4368893108a 0xa7a11bc9d7043a 0x19ec72682bb0ea6 0x183417b868d0dd2)) (q (w 0x874386892d14e2 0x7746d789d701a2 0x1f644698805046e 0x2afc7b040d186a2) (w 0x7744ee8816846f 0x87411b810b107a 0x344444899f013e 0xd5c469880506a2))) (q (q (w 0x20147d5812d1ff6 0x273c42d859d097e 0x34dc7ea8a6311a6 0x207c17b86da81a3) (w 0x5ec0e582c316ee 0x24f442287d113aa 0xbdc0b48162825b 0x2c041618b770396)) (q (w 0x1b7c49989a3107a 0x20140e387ed025a 0x105c29b8105162e 0x36fc4ea412d8b56) (w 0x1b7c6df89a28db7 0x39341a8809f0db6 0x2c5c402812d1ff6 0x16ac20b8537020a)))))))) (q (q (q (q (q (q (w 0x157438f84e306ae 0x16742cf885b155a 0x298c2d580d11f56 0x207a096cd371faa) (w 0x183c2eb84a10396 0x175e4e589d5103e 0x183c4e7c2cd16d5 0x1b7c4cf89a3102e)) (q (w 0x72c1ab8ffb0bae 0x207a2ebc1c716b6 0x86442281dd139e 0x272c4ea81650c1e) (w 0x230c4dd886d1126 0x3fa433e83510dbe 0xb3459849dd86ae 0x18dc71f49e3811e))) (q (q (w 0x11dc3e28b3f0bda 0x1e0459887770efa 0x11de307835110be 0x1ce22f6c87b0d25) (w 0x345c0d286811aea 0x1ca43bd46378216 0xe8c07d83d3028e 0x1bf438b87030082)) (q (w 0xb1c16586370136 0x57c0b089e308ee 0x266c41e810b0432 0x269c30783511166) (w 0x7744e7881681f7 0x268c1a8860f01f6 0x269c4998889133e 0x175c4ee88651342)))) (q (q (q (w 0x1554372882d0cfa 0x2ab42158fab01a2 0x34dc7ea812d10b6 0x3ee2d98bac81a3) (w 0x25404d81110e11 0x153c6b281a10f1e 0x26bc4f881650a96 0x1ddc46189bb1126)) (q (w 0x315415d83d70dbe 0x1164234846d0f9e 0x444648412d86a2 0x35942dd85bf0226) (w 0x1dfc4f88a970342 0x29da0a3c1650eee 0x1d7424982cf013e 0x8fc30f87430cf2))) (q (q (w 0xe9c1d18cd904fe 0x51c1eb83d30742 0x5943df881f0ee6 0x230c4dd8893135e) (w 0x142c1f983010dbe 0x197c09685a709d2 0x161c2aa80fb0ca2 0x3fa41ab8dc106a2)) (q (w 0x3445318fd510b6 0xb9c40b40fb9f56 0x3f142df8311093e 0x1dfc3f18a0d152e) (w 0x152c1eb878b0ef6 0x315415d860d0a9e 0x11a423687cf0ce6 0x266c4a7858708b2))))) (q (q (q (q (w 0x51e73e8a6c825b 0x205c012842105ce 0x127c70485330a6a 0x16fc2de8217020a) (w 0x2ad454b8a710666 0x266432887770efe 0xc0417b89a706a2 0x283430c8fc48433)) (q (w 0x16fc51087b90a9e 0x1f343f284930d36 0x8fc30f870b0cf2 0xe9c1d18cd90212) (w 0xf5c1e982bb0742 0xfcc28383010432 0x169c27485010a16 0x24cc4cc8351025a))) (q (q (w 0x266c4598865134e 0x197c3288fab01f6 0x3f54372867d0b0e 0x3ee2f480d114c6) (w 0x1b7c4ea8a99135d 0x2c5c402412d86a2 0x4b62d98587025a 0x266454c8b1711c1)) (q (w 0xd5c1a8812d1346 0x3eac7fd85b30b0e 0x1c0a096c0fb01a2 0xf4c16382cb0746) (w 0x2545038f9907ae 0x305464c8a770f82 0x224c4ea8165093a 0x1b7c46189bb10da)))) (q (q (q (w 0x3fa41ab8351094a 0x3fd40d142198aaa 0x350417c815d14e2 0x9c43af81f701ae) (w 0x205c6ee8703113a 0xb1c16583a10746 0xf5c1e982bb059a 0x19645038a4b0ede)) (q (w 0x2a6460a88e10f82 0x22244d1899906a2 0x22cc43289a71266 0x3eac10c867d1336) (w 0x20b42c380fb025a 0x35e69b80d114c6 0x1e1207dc3c11259 0x27404b80df0a96))) (q (q (w 0x29c419a86110b7a 0x2ad44968a97053e 0x1ddc3bd877f1432 0x25e1a8821d07ae) (w 0x29c0508cfd0fa1 0x8245f08c3f0356 0x19ec319881f04be 0x161c04b82bb0582)) (q (w 0x2014236846908b2 0x24f44ec89bb1186 0x27625286df1396 0x29c0508cfd09b1) (w 0x8245f0826b187e 0x19ec319881704be 0x266404b82bb0582 0x22cc4d38933133e)))))) (q (q (q (w 0x1164531809d1336 0x19544028fab0aaa 0x11b442d883b0852 0x1f6464185a708d2) (w 0x35c06885871faa 0xaec07d8738813b 0x27c10e80971aca 0x26ec43688931396)) (q (w 0xd5c25286df1186 0xe8c13340fb8aaa 0x1dec3aa83d30542 0x44433d860d125a) (w 0x8dc15d82bf0226 0xd4404f821d012e 0x269c444899f1332 0x266c45988651342))) (q (q (w 0x34dc04e8ffb01f6 0x19544028fab0aaa 0x161c42d883b0852 0x169c236846908b2) (w 0x3f5406b87d91906 0x70c40f409781a2 0x31450f82cd108a 0x27543078351093a)) (w 0x1b7c4ec893d1396 0x4ec219094a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,27202970889757340920266758),(4,1026919682631073927),(7,1026919682631073931),(9,125356406571176),(11,74962256289212361784475745),(13,1188999232510689289),(15,562165413741641321675455296180960576946210),(18,123160269013145),(21,136354341593271),(33,123159127523403),(34,2064570),(39,16617317571321613030285861654378921990),(40,7822338328240803946633),(46,1004403328727646255),(47,846853145309220565352855535686),(50,9150427321111833264248),(52,497712046973484638866670493838),(55,8781650092566125314246),(60,2398346971951317467174),(61,85837127803408787347546131),(62,76472970675220451356410024),(63,9150621010532305518689),(64,968376736571383955),(69,1288055334031769617),(75,41210997091619979436045838697893380252),(78,41210936217157393462345448326360064055),(82,4624854911611423452702424729747624),(85,67706930236360894685839503),(86,67708074110142646372671631),(95,106115153797167),(96,927837191354318991),(97,963870386419859607),(98,4169432588352093806640),(100,9298122867041077305433),(103,36573585126071831024336951),(104,41210997052005898178913669901121405084),(105,4316911943906366947368),(107,41210997066861178650338233199910895772),(112,2515266406971510306941989988876316),(115,1139543209829400749),(118,23112704508907111558495007633233518647171171664046),(122,9150454359204419666040),(123,42041379176152595236606647301972344971),(124,123615100178952994481725446),(127,8892402629997260775591),(131,1089970077414260861),(132,98967590600794),(142,1966192),(144,86318776516624),(149,8966135550998922846354),(158,1026919683100868776),(159,963870386017198219),(160,8818512056613516525702),(163,4929214851785857893864218459160710),(166,1134993974026280990),(171,106394622792125097779667036),(177,56523849801464234482458638),(179,9335174031210079281335),(180,927820694115704847),(181,122407096840658888262115334),(182,102816619511962),(184,1734183115005848895502),(192,123314123386407213708361757),(194,596754805902741702082668232856),(195,963870381855465495),(197,5030631862445306618696730487144504),(199,121508115734677),(201,62871116281940435107168392),(202,121508585685149),(206,589328374371474593181169139854),(215,1035877398157582407),(247,1139540460714565787),(250,873790146729820294),(251,873792345753075846),(252,873796743799586950),(253,124804368777350),(256,14905419600110310195234),(257,873791246241448070),(258,873793445264703622),(259,5030592245946530068857430998073478),(266,107214464712872),(271,10847144907794660253702),(272,10847144912192706764806),(283,23878351220449002249248790),(284,1035927981531660455),(285,1035923583082487942),(286,1035927981128999046),(290,869295344000442415),(293,7600927850414807457873),(306,69520134534379144305860742),(308,1094492919300546707),(309,6899798441129872670736),(313,95669055742090),(314,8781717634463827353766),(315,614091709994231467421266542739),(316,130857454854339),(317,626472924476817994559859818664),(319,98967590600810),(328,1179664),(330,8855473044873370263623),(332,436899197472727065),(376,1071984270166507591),(380,11289920815357093109778),(381,8966135536155247419546),(382,5132063721434457185073231388139673),(389,837771247731761298),(390,594273483849899977915524382776),(391,864776896872423488),(397,5030592226601097161536542526013470),(398,4192708897484432990538671336357066817151451164),(399,102816753819818),(407,68915671611059932532818076),(412,16175055023),(413,42041886288396143107916380645363302592),(426,1277980),(427,2031736),(430,9335137991416534663313),(438,5132066197314019215469570044534936),(446,1116998273120780440),(448,1116994424628682904),(454,8892330556458291216526),(466,9335079425928473149594),(468,8191286724913870004366),(469,2515266397298923036788905084207132),(470,2515266397298923014271456770277404),(480,1085497266528452713),(482,15680196381248863199246),(483,134156727894211),(493,1135030264353185839),(498,188030850195478),(501,8523422700980246069390),(505,1139544310817661106),(508,133605830647955),(514,139103590678684),(520,157784281153592),(521,12027736546106405347334),(529,1035945575865450695),(530,963885233048445062),(531,1035941177416278150),(532,42041866001038708603197611320584765634),(539,824254950418882710),(541,7416487435122425118868),(543,76171477315281164759916679),(545,7158160953350030549130),(547,34156139337732942140547119),(549,37480131907821365445066780),(553,2028466291749516073564784185065478),(554,13826097355),(555,13691871370),(557,8966081488009433268358),(558,8855401009271242760281),(560,846779546028318867),(561,71939277553795899520565386),(562,14832722075),(569,1094498968694833299),(578,8486430102296889712670),(579,4888650042855715440461663555862722),(580,936862535504150670),(581,70124486651089690659840030),(582,8781650092566124912779),(584,86321931173904),(586,73450729886136376067539078),(588,8965959893569615552647),(593,12550856883),(595,242),(598,626471110977408107626031079618),(599,8892357580805304344770),(600,9335174031210079502548),(601,8412728724089973891266),(602,549710061689389224559683682443),(603,8412670175645416308881),(604,8892344068353730928655),(607,8892357587952331268290),(608,8412728724089973784721),(609,8781487945385206186150),(610,134702725243050),(611,1071953480082710663),(612,1085494517279621265),(613,1071984816164249742),(616,1080987069898670224),(617,1008923428546789520),(619,86871888846983),(623,12470512453668838203410),(626,117661972979858),(627,5030592245945681478077302210347094),(630,1094498968694874259),(633,589328980125787104886683426950),(635,76472970648196653763477643),(642,122060287959235),(644,4169256925423617753102),(646,927821796849270862),(647,134702188167317),(657,14564352151),(668,68614731585881716523352198),(670,1245208),(672,1753174),(682,67),(685,8412692696941886718105),(686,76472970819354333613318338),(692,9187505493132019597506),(693,100949475365900790123339790),(696,8412557569709195894923),(697,1117015867454570701),(713,138553498763357),(716,8301904114769202397322),(717,1585329197751664719),(724,616567893005273939377871536278),(737,36574286124867379909812249),(744,601705962408625650961581490310),(745,194621209395299),(746,1022413884181561479),(748,623995229164667742869735792818),(750,1094501167650979986),(753,1094501718413795543),(758,4929185149688465855344579009822872),(759,9799024774),(764,9150269686874108518416),(765,9187519004481060266153),(777,13208413748962376736809),(778,7896026205551489114135),(779,8302012232500166361208),(790,963853891262038105),(791,1117024664621465800),(792,1080992019110232232),(793,74962293209714411527602344),(794,1117024664621220008),(797,1022435325195247754),(799,39880044803784018705873102373522890782),(800,1080969473349263407),(803,8966144558197707735208),(805,138554573168844),(806,131957301805228),(807,932341339932188702),(817,4178651781483469062619582400233519),(820,16040878247),(823,15906513073),(832,4316799350066922192914),(840,1094498969097773234),(843,5132051337498636936644635561001099),(844,8966153565397432328338),(845,13724936101522781667380),(853,12081004712),(854,72846193216372715340259496),(855,626466576952150699860255367362),(856,9298276039463032750258),(858,124523824041332732282282032),(867,36574286196933771584536624),(872,1771099123350428139537),(875,12483272810),(876,41210936236966550301621408345160302730),(877,594243257789531276626687606798),(878,139104932995265),(880,138552291049550),(881,616567893005251421378190950552),(883,2066283055127776673814),(895,1121522214183026840),(896,14499438098204019736582),(897,14315123789751604543522),(898,2312442300355490579888528234397714),(899,14942159955973048975366),(900,15089733908562725388294),(901,15089887040847405711394),(902,3449143),(903,3023169),(904,3514655),(905,3547439),(906,1860017436120989718),(909,8412544060560386654376),(910,3350793),(911,4929197529088858709148429392117954),(912,3481873),(913,1135040159085330600),(915,10293733599277256081474),(916,3449113),(917,3514649),(918,3547417),(919,1099011912292032595),(920,3416349),(921,76169927532036401605632015),(922,569514986882342018429739950214),(923,106394622638973023098249308),(926,9187573042176412975271),(927,16624574905800796888285198),(928,14499591230488700059682),(929,14647165183078376472610),(930,14794739135668052885538),(931,1139514620849135674),(932,3187015),(933,8228094636420488282251),(934,3186983),(937,91583030719768198914498574),(939,3481903),(941,34155733468823774910734358),(943,3186995),(945,2312358120432819174024336059219974),(946,3055923),(947,170980568432728),(948,2548015),(951,3547447),(952,869297544702107822),(954,80273610948709),(961,9150449851754151936057),(963,3285347),(964,3318087),(966,711649014735487006),(967,15052993570294320398402),(968,684613670927802423),(969,69823805015486530030190735),(970,9187568552321285021865),(971,3383631),(972,2951834876848101343246),(973,999917878961627271),(976,106691651544554202632413198),(977,58034268917984248614535182),(979,3514711),(981,8892357580805304238225),(982,1022417731935420554),(983,113643491624268673533354039),(985,39881383643388025501506792008601681967),(986,1080944184179867760),(990,3023201),(991,3579082724898160984081),(993,1116972981198831736),(994,3383655),(995,136349643186265),(996,3481959),(997,2271889873848535090615370251567138),(999,1085498366912733360),(1000,80273610948714),(1002,8486466127797655748697),(1003,9187577558973267247304),(1004,1884387),(1011,16040878255),(1013,3088737),(1014,1040450275608092807),(1018,136355885326525),(1019,9334921798841869369497),(1020,122408203798455938494070850),(1021,8264843986837359870045),(1025,711654513434574991),(1026,1425454),(1027,614091105973980459235259416752),(1029,616567893005273942676473569490),(1032,1099011912359174291),(1037,13208332681419566997542),(1041,6973711525362110013470),(1044,68916963040788673559994503),(1046,59),(1047,36890458415854176860092574909100974094),(1049,8523395679932774998166),(1053,123160135016604),(1056,8855364983771751915550),(1060,8191327264457543311495),(1063,9150512902143969075257),(1064,74960116241692341310070841),(1065,1099011914909532372),(1066,59848285106969610317520935),(1068,9335137996364538454189),(1069,229),(1070,1121530463137374361),(1071,11807033199947460124720),(1073,1139544862250991787),(1076,7932942225441410891910),(1077,10551947467966604615705),(1079,27203930336646697224339496),(1080,76473524271219437389439146),(1082,8486322008206566809616),(1083,73450656103665879947215002),(1084,95669055742107),(1085,549710667370013839715072196760),(1087,1135039612752101545),(1095,601697498931764164178862096518),(1099,1026919682631073959),(1102,8781690607368437637255),(1103,783706608773414958),(1105,819735405792378934),(1106,73449401720558119835222150),(1107,864771402066083904),(1108,8966158069546815512711),(1110,116560246309013),(1111,86445796998760749590634518),(1112,344406966321076396266860669537587553304726),(1114,80273610948698),(1116,1008886590141939808),(1117,56826413405905891104096402),(1118,56826413405898744144216202),(1120,1139544862250991793),(1122,842270998531358858),(1123,76472970657206052846985384),(1124,73449401725068868234485894),(1125,4169450593402942357552),(1127,10551947485560401289245),(1128,1396214294466838550),(1129,132506252402863),(1131,9335043396580825981066),(1132,1508736113819459598),(1133,8855473062466562695215),(1134,1022419930287661190),(1135,604188189938207345853903331497),(1137,100954160811876113608917006),(1138,1121523314097250473),(1139,810743601982406702),(1140,1040455773166362759),(1142,73449401725068867697614982),(1143,616567590331079147607972741289),(1146,93698687838172068329078806),(1149,1026919682966642856),(1153,6936818042712249041042),(1157,1080995317645164591),(1162,10551893424772149927961),(1163,708174244735740890134583304239),(1164,74960522092585459421347997),(1165,7158178969948368552070),(1166,12987588777571517210712),(1167,6490960391267036498490452380942385),(1170,34155733482334573792845853),(1173,69520355917831526730317998),(1174,1042418959786412277015595376678),(1179,8855504605810728960144),(1184,932341341542989959),(1189,569519521608692809984114229442),(1195,3793251326415531231001928995749919),(1196,133605831188693),(1200,1855545173246148655),(1202,91281500151110780208930858),(1203,111225640025575111036100625),(1205,68915893003518413156712602),(1206,1860125195172528142),(1211,702640713217318928),(1215,1508772402132869200),(1220,1094496219781619895),(1221,8855473083357954695207),(1224,932353986262196362),(1225,103366643605651),(1234,9335115457474271305909),(1237,1008905284121591904),(1241,1771099123350428139534),(1244,125908511481958),(1247,34156102417216046910119953),(1251,5050921696969480116896857270435992),(1254,3579082731498452017169),(1259,15435874395),(1261,2064508),(1264,1080949679992332315),(1268,8264925050529462878257),(1269,1026942225639678146),(1270,8781650092015966339210),(1271,11142049619144025038865),(1272,3383583),(1273,2629919),(1274,176473696845846),(1275,15101190319),(1276,9150621011627119288416),(1277,9150621011629736509529),(1278,69518842983037269615321177),(1280,9150666047626010296409),(1281,8375664084311025746090),(1283,3547457),(1284,157784281120816),(1285,103366643826715),(1286,3449209),(1287,36574175471422335386845231),(1288,1445722008624889912),(1289,4464634540573453647920),(1290,9150593986187708997784),(1292,3383599),(1294,13577312604388730871887),(1295,36574175471427284195803161),(1296,4464634536726706651192),(1297,13872496542763753201752),(1298,9335047902930104828061),(1300,9335147007962980720844),(1301,16644522104),(1303,4464580488031405129753),(1304,8191286701271417012363),(1308,8855473062466563088465),(1309,8855148803293056737310),(1310,1099011912291958931),(1311,100617260703894),(1312,3579064711049407315990),(1313,614090803816416130059610947782),(1314,1040449725382910154),(1315,71939498950755776856178823),(1317,3547423),(1318,11142297321521979711530),(1319,75264524673636264870224048),(1320,309519165923712734181814820878),(1321,1094478076094898346),(1322,1441214007528063023),(1323,623997044361407791257462669479),(1324,7121285486199667286183),(1325,12322861933837510909966),(1326,1067478468093370536),(1327,1585329197751664657),(1328,68916963040788673358667911),(1329,186),(1331,91281500277175285891588110),(1332,91280762353413122446049294),(1333,12987471685631076999248),(1334,8965991420966902775942),(1335,968374535870169230),(1336,11437526296992653131814),(1337,76171477315281164759933111),(1341,2914797255920890142746),(1342,1288059732078305294),(1343,139104596893867),(1344,1445681871819423758),(1345,1771099121151404851214),(1346,1094498966950027442),(1347,1139547611231568050),(1348,176473696813070),(1349,2398346971950243561486),(1351,133605831123122),(1352,1121530463808848073),(1355,3514721),(1356,34155733486838174628380719),(1357,1139544862251032757),(1358,97318457401482),(1359,3481935),(1361,1884262),(1362,8855148803289835233310),(1364,707150362641645626),(1365,1080959577744744497),(1366,9335079445721964413122),(1367,11437814539463432650783),(1368,1076465869292830766),(1370,3383607),(1371,4464634531777360658488),(1373,2398328961401300058134),(1374,1544765462205054998),(1376,16980418780),(1377,3449175),(1378,3247018808627060531226),(1379,1585333595798102089),(1380,3383639),(1381,3088727),(1382,1697905443869343766),(1383,10588822942266880737311),(1384,1292563332980850710),(1385,1400667868462891030),(1386,1040432131183337622),(1387,133605830926517),(1388,3579064714900986707990),(1389,29319845722928921377816598),(1390,7121285487298574753916),(1391,255042247670909128711262617617),(1392,14315123807345938333762),(1393,1139544862250991788),(1394,16980418748),(1395,3579064711052628901902),(1396,1139547611231617208),(1398,869297544769192109),(1399,133606032556210),(1400,16309330098),(1401,1139516821147631770),(1402,103366643826827),(1406,1080963428250927248),(1407,1008892084880662555),(1408,842260551895662682),(1409,8191196638075298168971),(1412,932341340804694166),(1413,1085473625686343855),(1414,1139547611231699122),(1415,2398346971951317434382),(1416,15503990991),(1418,1400636528287465486),(1419,15503966383),(1420,1139547611231748312),(1421,2744607),(1423,1085494517078286505),(1424,1035945575462789254),(1425,3247018808625449869326),(1426,1044962120432017583),(1427,1040432130981970062),(1428,8781492448434473517195),(1429,1134992875118403645),(1430,130857387450534),(1431,13208413754460270542886),(1432,2398328957551734079502),(1434,9335169526511208620205),(1436,16711983288),(1438,1085498366644265136),(1439,3481969),(1441,8523395675534191083655),(1442,1441187618644942865),(1444,1035927975893524519),(1445,103366642786347),(1446,102816753819802),(1448,564558995484840857727480987816),(1449,2028404384168011861222355525255174),(1450,13872496542762679066649),(1451,2398346971951317467150),(1452,71938724056882700748931207),(1453,1116998270905163831),(1455,13872496542762075086873),(1457,36572404372303933834919974),(1458,11806461178466844139537),(1460,15436062822),(1462,11807055738833969094712),(1464,1116999922856960055),(1466,76472823083253461693989016),(1467,34154552728568326877552662),(1468,2398346976349900914710),(1469,139102986346675),(1470,8264789916147932979215),(1471,8264852992934283698191),(1473,1071960626908471438),(1474,1071952929991499918),(1478,1085497268072218825),(1479,11437765008663691845682),(1480,1080977166776803345),(1481,8264825944947636494359),(1482,1085491220020134095),(1483,1139544860908855483),(1484,1657454966879428688),(1486,8412683685342639022215),(1487,8855301948225745174700),(1489,13577366650333239574576),(1490,1040449725315760270),(1491,999917328870465671),(1494,16175128798),(1495,8412728726839155589314),(1496,69521425950599287017750662),(1497,16624574910307145563291670),(1498,3579064710499651502097),(1499,1116998273120706712),(1500,13872496542762007986201),(1503,1139544862251253964),(1508,8154415755863763951803),(1510,1094477526070509718),(1511,1094477526070542490),(1512,869297544030929050),(1513,1099011914909311159),(1514,846779546229530781),(1515,1585320401323089945),(1516,1121530462063894697),(1517,136905573990569),(1518,6715398548333900587023),(1519,16107044971),(1520,8154384215269987958920),(1521,3247018815222519644182),(1522,8855364976073895190575),(1523,3579082729845963309078),(1524,1288077324264357913),(1525,1094498968359362743),(1526,2066283061724846407694),(1527,14966972446),(1528,1121520017039089872),(1530,1292595222710714416),(1532,1040449725517127830),(1533,932341341543014542),(1535,1950157048700657686),(1536,1292563883072307222),(1537,9335147007960497430700),(1538,193528073035868),(1539,1288077325875011598),(1540,1697919189174255696),(1541,1139544312495177909),(1542,26296534923594534450774047),(1543,999917878962176135),(1545,569519521424225367597751271618),(1546,1585329197751697487),(1547,999917328870719577),(1548,111225344855148633803726895),(1550,8486331036855090659496),(1551,1585329197751697425),(1552,1288077325875011610),(1553,1067476821644869837),(1554,2515308503280075497729613917339700),(1555,824256049930616982),(1558,1139547611231781084),(1561,138555110088899),(1564,2951834874649078087697),(1566,11437373169657520209951),(1567,95669055742095),(1568,1139544312227045589),(1570,76473561164708137047490754),(1571,1040450275608510671),(1573,1288072926217846801),(1575,11806425149669825175577),(1576,101167352135815),(1579,972895731106177177),(1580,134156727500883),(1581,41210997066852412905024768521708699798),(1582,4169319985712931749905),(1584,1139540462862344379),(1585,3247018815222519644185),(1587,1139544860908806301),(1588,12618009843415447429145),(1589,71938244396500788295458962),(1590,4464503924087350042638),(1591,931027632943218496799532130360),(1592,1020159315771765876592269074488),(1594,176478126538832),(1595,9335079443521531822237),(1597,1085494518957662409),(1599,1085498367919333552),(1600,8892402627796627103889),(1601,1139544311555875029),(1602,1139544311555596466),(1605,74962256325246109491724454),(1606,9334894772295564476554),(1607,1139516821147566234),(1610,8523395679932774531207),(1612,3579082725447916797974),(1613,1139544311555645621),(1614,846779546028187787),(1615,123616354638624696635285538),(1616,12618036865563303231567),(1617,963870386016215063),(1618,1094477526137757862),(1620,1121502422705299632),(1621,71939646596776408078729384),(1622,1139544862318362829),(1624,9187505488733838868674),(1626,9187505488733100589209),(1628,1139547609687875765),(1629,14462706746241732370438),(1630,846779546229653676),(1631,8929070911221921120426),(1632,842273746773524627),(1635,1121523865061089449),(1636,1121523315305275561),(1637,1085498367650693201),(1640,1288059732078313497),(1641,1094478076094898330),(1643,626472924476854022259514900667),(1644,1139544862318100653),(1645,869297544769175725),(1647,76473745663680668939780273),(1648,1085473625619234989),(1651,4169450602750334599185),(1652,4464634536726975152184),(1654,15503966415),(1655,139104932954300),(1656,74051171072425263914254424),(1657,1950160347168391206),(1658,8966117537701804040339),(1659,9187564043225576104141),(1660,1071974922707345558),(1661,133604757094517),(1662,1094477525197996179),(1663,1585333595798167632),(1665,1040449725315375251),(1668,76473708765688919074701484),(1669,10588976097642378879001),(1670,1589832797848731696),(1672,289712426013869455805281026054),(1675,2066283061724846432270),(1676,1139544311153000629),(1678,9298280542513306992820),(1680,116009685147786),(1681,8191327264457945694343),(1683,9335174031210146365609),(1684,1139541010403442861),(1685,1013428126947156118),(1686,16912924726),(1687,1116992773347090489),(1690,873792346357121158),(1691,1490998),(1693,1445681871819456526),(1695,102816485294234),(1696,1094478076094660755),(1697,6715263414508368551990),(1698,133605831155925),(1701,8781695141206178521257),(1702,8892402596458196713614),(1703,71939277553795349765021835),(1704,119311374639250),(1705,69520872399639044158505094),(1706,8781695141208057569449),(1708,1094478076094881962),(1710,139102986313901),(1711,1121529913046163637),(1712,1040428282691272873),(1713,103366643761299),(1720,873796744135131270),(1723,16616688737389691836617105506075492358),(1724,71938244391981243870298246),(1725,71939609680754869359984774),(1727,1040455773166624934),(1728,1896045683048497174),(1730,9335151502765642449052),(1731,5132053817913626361665721742885019),(1732,15369437304),(1734,1049460773398061206),(1735,1445686270402904102),(1736,9187577545776375971992),(1740,16175055055),(1741,8486511180284925698087),(1743,716156463526002778),(1744,1860017436120891414),(1746,1139531665762648237),(1748,9187564047075276095689),(1749,138554572750960),(1751,927828394320977935),(1752,16913006656),(1753,16913268832),(1754,16913121358),(1757,16913399920),(1762,16913317990),(1763,3209985700644520189966),(1764,16912728094),(1765,12322934001327489499150),(1766,7600923336362504347663),(1768,1139516821147066461),(1769,71939498851661743459262606),(1770,564559297937638673671957897362),(1772,55012618834602977764950150),(1773,71939498793112749145948328),(1774,71938244450550581296488618),(1775,71938244450550581296488621),(1776,4827679007647792551463010193096734),(1777,968374537145409671),(1778,810742502202261534),(1779,9335169527061367193780),(1780,864790096045736000),(1781,824256600088977543),(1784,833262149740863630),(1785,1071958427885191337),(1786,76473487157030168680571050),(1787,121510397894802),(1788,9003105604190109843602),(1789,9335151511010368905354),(1791,8781492448434943377550),(1792,138548934877277),(1793,532370741000900062143799582873),(1794,9003105614084372316335),(1796,1116976276981891161),(1798,596759038582136557562832109744),(1799,36574175471427282584936465),(1800,1085494518353567920),(1802,100952906816085069752877070),(1803,788217355763310608),(1804,8191142586083341156487),(1806,69518842685763405895426071),(1809,16175194339),(1810,1139547611231781052),(1811,131957301805227),(1813,8781690624410935222407),(1814,8781442908838773792903),(1816,100951135518820380163948558),(1817,1004399485672153223),(1818,76473265980763713637466300),(1819,100949106403997718168330257),(1821,1067475718978773158),(1823,13577348635934797389872),(1825,1139516821147680944),(1830,1294366),(1831,1139543211641364653),(1833,596756016009306079611686912194),(1835,76473745596118974592286888),(1836,711627570298839070),(1839,1117024664621260968),(1840,97025631923314147166126128),(1841,1085495067505451184),(1842,9187564022332975931565),(1843,9150404799260976144438),(1844,1117024664621293736),(1845,74959009283906837427200087),(1847,1117015867252736089),(1848,1134975281925840971),(1849,7896134288640320413774),(1852,1139516820946280621),(1853,15973671119),(1854,1071953480082833547),(1858,9150688559029829476539),(1859,31133418919791602235465750),(1860,58639839069350577686372486),(1861,1008925627905581208),(1862,74960522101592658407694488),(1864,74960522106096258035064984),(1865,7121262955002826727478),(1866,9298086833846011830353),(1869,4827778044664619290737872855204008),(1870,1071953480082636839),(1871,7121276478999942758446),(1872,9298194954321929101383),(1875,1099011914909589718),(1876,9003105614086855344295),(1877,8265069165717538734161),(1879,39549157744366023161490262293113553030),(1880,1116991675178483832),(1881,9335043396581698453678),(1884,711654513434615946),(1885,589328374592853540312551121064),(1889,15973753047),(1895,73450729886136926427553966),(1896,124806650757288),(1897,8412557571359201657000),(1899,8412526040113757872262),(1900,869297544769167533),(1902,869298094524981417),(1903,1121502422705234089),(1905,13872496542763753201720),(1907,842270998262898835),(1908,842274297670353043),(1909,1094477526137757831),(1910,68915671629080378624761991),(1913,5132063720527504372269550660837528),(1914,8560311685525890449543),(1915,626472622319213125289305907372),(1916,995382389470544010),(1918,75263934283211826116313222),(1920,8781492450084345192587),(1924,1040432681274720431),(1925,869298644481982494),(1929,1076490618572988554),(1930,1139513522210095258),(1934,1026919682631098536),(1937,927840490828922958),(1939,8486430115490425069607),(1946,1139547611231748280),(1948,9150620988537844391975),(1949,1139516821147631786),(1951,1085495067438088337),(1952,1139544861982597307),(1953,11437373169657520111647),(1954,1835104),(1955,11437787536558037327910),(1957,16242180192),(1959,1441214007528095791),(1962,4464359784710018383897),(1963,1441187618913443865),(1964,1121502422369714342),(1965,7932973744041330139274),(1967,2914801762269296582678),(1968,1288072927291629590),(1970,2398328957001978265617),(1971,16711983320),(1972,100953791849970842697588750),(1973,589316285113278448538756702378),(1976,1099011913835569335),(1978,1076485117055426698),(1980,3427974836415235819003942357270562),(1982,8781442908838773768327),(1983,7895918079570966880271),(1985,16913186902),(1986,4929214851785857893864218459160721),(1988,747804643539490373091471999016),(1989,76472970648195005167239307),(1990,8781582520977380950155),(1991,1094498968627724434),(1992,1035927981732978822),(1993,6288136293114493781555763174891542),(1994,1071953480082833423),(1996,117570471175457090184601610),(2000,2398346975798534291481),(2003,1139547611231649980),(2004,36574175471427284128694297),(2005,1687630),(2007,1085495067438227601),(2008,76473450488747293545136322),(2010,1292559484488859662),(2012,139104060121269),(2015,626472924476817976968210743453),(2018,931043344219167655751412285492),(2019,9335174029558261653676),(2020,103916131229862),(2022,72846377841457033391915177),(2025,16913465464),(2026,252),(2032,16912613392),(2033,68915671624575129729958038),(2035,9150404794861318774800),(2037,76169411027718040785748122),(2038,130304678666394),(2039,8781582520977380917383),(2040,1139547609419391129),(2041,176473696845838),(2043,282270278373146871828672757766),(2045,1572928),(2047,136904835883177),(2049,3209985700644520189978),(2050,932341341543014539),(2051,19647258394225191952760849),(2057,2398346971400487747601),(2058,96723215973965195295293487),(2060,9150233632238566301712),(2062,1080977169931051089),(2065,106394622792065170369339409),(2070,138550679789622),(2072,3210026235790281293849),(2073,16912678936),(2074,75264635291046463315312792),(2076,8781492448434943303822),(2077,34155364430346315352104985),(2078,450657932477955240280648253454),(2089,76473745663667471444754604)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574681 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe8c2a7854b10dd 0x281c50683d30d7e 0x1f043dc82c70596 0x183c1a88c15018a) (w 0x24cc4cf89a31332 0x116404e8865134e 0x3f543ec8c830b4e 0x34406b80971f56)) (q (w 0x8da04bcd370b0e 0x874496409d8216 0x29544d689f90ef6 0xf5a068c3511532) (w 0x27c72640d7923e 0xf5c3bb8a19053e 0x2a6408e40fb86a2 0x2eb47a2835706a2))) (q (q (w 0x25c2d085871f56 0x34dc58b88051faa 0x2d945c7881c825b 0x1cdc3e08a070ede) (w 0x6f41cc81bf05ee 0x3f541df858702e6 0x4820dfc351100a 0x3ec11b82c10216)) (q (w 0x201444989cb043a 0x20f2090c3510672 0xb040858817039e 0x222410e80fb046e) (w 0x6fc09086df133e 0x3f542d083511e8a 0x3eac1ab8339100a 0x486531812d012e)))) (q (q (q (w 0x6fe4e58a1f1089 0x1b7c4cf8a1f1079 0x3d1408e849d037e 0x47210ccb5b06ae) (w 0x20141ab858701a2 0x3eac10c882911da 0x31dc2d085a50242 0x25c53183bf15ca)) (q (w 0x3fec69b812d1faa 0x9b471d887081a3 0x18743128c0b0012 0x23b411988e91dea) (w 0xa42090c3bf15ca 0x4b615d82c10992 0x85c09680fb06ad 0x16cc37c861d0c12))) (q (q (w 0x292c48b40fb882e 0x55c54c87c1025b 0x34bc2d980fb1e8a 0x20140128fab1a6e) (w 0x160c00140fb8242 0x1e5c0d1847b00c6 0x16fc3e087b71496 0xbdc5f681111e8a)) (q (w 0x1ba41a4868d1c9a 0x31fc04482610926 0x3df4112804b0cf2 0x2cd4004862b05b6) (w 0x16cc37c882d0b0e 0xe00c87d91936 0x47436f849d037d 0x18e054803a8097))))) (q (q (q (q (w 0x1ee44968855103d 0x272c60a860f139a 0x12472686df13aa 0x10641a8804b024e) (w 0x283418e83d28093 0x1ee416382cb140e 0x183c60a80c50f82 0x266c459899f1346)) (q (w 0x3d141ab83510092 0x23b40bf86e50006 0x31dc41680fb1f56 0xefc06885b315ca) (w 0x298c04b8fd50b42 0x272024cd370b0e 0x272c422809d843a 0x27441e40c59126))) (q (q (w 0x31436f899f1112 0x946978fab1a6e 0x161c07d8049100a 0x2b9463b85b30b42) (w 0x25c53183bf01a2 0x25ca024cffb1faa 0x382451040978316 0x3d141ab901d0096)) (q (w 0xa9c7218349012e 0x304c0e486871e76 0x71434a86fb0af2 0x9c426b81f68097) (w 0x138c3438f3b0732 0x564721409d876a 0x15e41848dd501a3 0x12c04e8c130d26)))) (q (q (q (w 0x1f9c4a58c9b1b0a 0x2ab437d8b170672 0x298c02483b515ca 0x2304746404b9faa) (w 0x34da07dc3b515c6 0x62e1ab853d0b86 0x1a540e48219a03a 0x2eb42c38f4501f6)) (q (w 0xed45728aad038a 0x97e7ea8a630092 0x201c17582e500f9 0x326c2d3846908da) (w 0x1bec3ec894b0cba 0x3f541da8ae5155a 0x1f0424e812c84cf 0x1a547a281570316))) (q (q (w 0x2752096cfab01f6 0x1b7c4368893124a 0x1e8415d80d0858f 0x127460a809f105e) (w 0x3d144d089a31112 0x4b47a28fab058e 0x20141338bad04be 0x2b942c38aad0096)) (q (w 0x3f545318049076a 0x1a1c26b83988097 0x77c1da80fb0272 0x1c7c29b84e3039a) (w 0x2ebc1fe8417175a 0x3461da8ae507f6 0x221441c81651ea9 0x260443088f91e4e)))))) (q (q (q (q (q (w 0x1e44062412d92e2 0x3161ab86df120e 0x8740858353046d 0x23f44d3899f107a) (w 0x3160968e4d018a 0x4b61da88bb1e75 0x234c40281df0189 0x17b2062c0d1039a)) (q (w 0x19740ef80fb013a 0x3443ec81cd018a 0x12c1fd883b175e 0x298c37d83b515ca) (w 0xcc2025cfd50092 0x4b204ecbed1c3a 0x181a062c4e30d0e 0x21ec09c8445174e))) (q (q (w 0xe6434286871162 0xed407d818d1a82 0x2eb420b85a10df6 0x2b9463b81c103a2) (w 0x350c23e40d1876a 0x1edc3b78797013a 0x39347a287370f82 0x102404ecdaf1f56)) (q (w 0x390c09c83490a6e 0x3d046fd866b000a 0x1f641da85ed0d0e 0xce440286fb05ee) (w 0xa842f5890484bf 0x292c50686bf14fa 0x1ee41ab853d0e26 0x3d1404e87370f82)))) (q (q (q (w 0xd2404ecdaf1c9a 0x216409e82eb1c86 0x97c29d89eb088a 0x2b9463b8339100a) (w 0x323c1318d4103aa 0x326c0c6839905ee 0x70406883b50fb2 0x124531804b0b42)) (q (w 0x3d1212fc5871faa 0xd2429d8357061a 0x1a543438e4310f6 0x97c32e80fb054e) (w 0x6340ea8c8f0732 0x7042d086fb076a 0x3f54024804b01a2 0x12402581d114c6))) (q (q (w 0x27c72c88928097 0x3d12068c47d08f2 0x3443cb87b70b7e 0x102415b88051f56) (w 0x32043048493019a 0xc0409e861f049e 0xf743e785a707e6 0xe04572858703c6)) (q (w 0x16ac37c83b5030a 0x68c42040d18b66 0xe64044815d08fa 0x1824536819d0812) (w 0xdfc7798271049e 0xb747218ddd113a 0x62a0c2c3b515ca 0x6144028917093a))))) (q (q (q (q (w 0x1f043db8a4b0f2e 0x3d1434a81e302ae 0x34460580fb1f56 0x298c02483b50b0e) (w 0x16cc2d586f91faa 0x127408e40d18096 0x1a542148f450316 0x320c2d38d8508d2)) (q (w 0x161c06887d91f56 0x298c02483b515ca 0x16ac41d86f91faa 0x377c3fb40d18096) (w 0xed458582df02af 0xb4416b832e830b 0x62c0ab8e428317 0x34401281851816))) (q (q (w 0x298c02483b515ca 0x16cc2d586f91faa 0xc69b40d18096 0x23b40908fab0b56) (w 0x34463b817f0096 0x298c02483b515ca 0xbac70840039faa 0x1a247a080ed14ba)) (q (w 0x65464783010d0a 0x31ec1da8ae5031a 0x48617586ac81db 0xd247a287c70139) (w 0xc0413181211c86 0x6540768c8f05ee 0xc402818d03aa 0x12c2d985ab0b0e)))) (q (q (q (w 0xed457280d118ee 0xe7ea8a630092 0x1a540ea82191e89 0x16ac2c3800301f6) (w 0x298c02480d10096 0x12406881d11faa 0xba4171832e8007 0x12e2af833a8093)) (q (w 0x222a04ec0ab0375 0x26bc4d88819137e 0x792055c99910ce 0x1f5c2b38523013a) (w 0x1f64641868b1b0e 0x1a745318339162e 0x3f54001804b1076 0x80c05381ea813b))) (q (q (w 0xef40dd80f7027a 0x361c3718d850a46 0x252c5868d5f0d16 0x20ec34e86511c46) (w 0xc53186fb0dfe 0x141c4e340d19faa 0x55e053820281db 0x2e7c12d80d50142)) (q (w 0x6162fa8ed11e6a 0x148c0dd80f702ad 0x2c343458d87027a 0x1bfc0f58d91030a) (w 0x1a746c283bd0772 0x1bec51e80d10cba 0x11bc234869d013a 0x12c53180ed0b4e))))))) (q (q (q (q (q (q (w 0x12c0f28fd50006 0x361204ecfd50006 0x1f644a58b0d118e 0x3f54001869d14c6) (w 0x3b4413d40d19076 0x14046c283bd01db 0x2f6c1b880d11016 0x2742b38f6715d2)) (q (w 0xc34e8a630096 0x16cc0f2404b9faa 0xa2c6ee409d8b56 0xcbc1de826d1c4a) (w 0x159c7f8802517b6 0x16ac2d98405013a 0x1a74531804b0df2 0x3632025cfd50006))) (q (q (w 0x73455684d70272 0x135c09c409d8b56 0x140440585a90b66 0x27441d8d850fae) (w 0xddc52e8c8f1ac6 0x2ba43648bdb06de 0x3d04572846d1962 0x298c02586dd076a)) (q (w 0x12e7ea80030d3a 0x9204ec14f1b19 0x1b8c04e86f91bba 0x3efc4608e270fb2) (w 0x32c436486210c4e 0x168434e83bf15ca 0xefc5728c770b4a 0xdbc52e8a24813b)))) (q (q (q (w 0x31dc7df8bd9013a 0x16841df8cd715ca 0x1a7402585a50b46 0xe7ea8a630006) (w 0x334c52988491a69 0x179c3fa8aad0aba 0x224a025c4ed17a6 0x1e8a04ec93d0db6)) (q (w 0x36bc320809d0dbe 0x3b4412d84490982 0xd245db8ae30772 0x329440281050252) (w 0x33d42e885370d06 0x105c38f85ff0bea 0x388c556855d1152 0x12c2f087d90fce))) (q (q (w 0x1bec4c48fd50b3e 0x2eda025ca630006 0x9cc0be8eeb1c06 0x334c5298071040e) (w 0x388c2768bd30fea 0x294a04ec6fb0672 0x792068ccd300e2 0x3aa40078ca506ce)) (q (w 0x34437683b9077a 0x144c45485d109ce 0x100c37d83051faa 0x298c02589890b4e) (w 0x34427340f78006 0x19745e98de30fea 0xc1428980f70fb2 0x298c025809d0df6))))) (q (q (q (q (w 0x17f45d8409d8006 0x138c08d84ed0a72 0x274003800d04ee 0x12e00186fb0096) (w 0xb547848fb9065d 0xe0c1348204813b 0x944d2832f1f16 0x19cc454861f013a)) (q (w 0x262418287cf0852 0x11a42d985ab0df2 0x18ec521409d88da 0x8c434b8bcd0a5e) (w 0x237a07bc5b30df2 0xc1457a8f8b0dda 0x55e1828c5a8237 0x22940ab812f02f9))) (q (q (w 0xbf407b89a50236 0x20ec20285b31152 0x26242d585a708da 0x334c068817c81ef) (w 0x1f642768bd30fea 0x20ec2d3809d01ee 0x12c2d585b3080a 0xc53189891faa)) (q (w 0x2edc01288288097 0x378c775840704e6 0x23245298ae501a2 0x12c2d285a1077e) (w 0x3f5453183051312 0x27cc7a7404b8006 0xa07bc1a1013b 0x14d208dc04b0056)))) (q (q (q (w 0x1f6430081578af2 0x4bc2768cc106c6 0x20ec09680c50102 0xed44c483051b0a) (w 0x46c2d585b3032a 0x298c1828fd50096 0x23bc768404b8006 0x7ec06883b9077a)) (q (w 0x3dc427181671152 0x298c0b387d90d3a 0xe7ea80030096 0x12e4a886df12bd) (w 0x4bc0fb40038006 0xd0a040c3471bc6 0x3167f18ed3063e 0xf1a08dc19d1009))) (q (q (w 0x190c203812f87de 0x6165608c2d0d3a 0x21f20c5c7a70a35 0xea0f5cca30c2a) (w 0x178425f405780ae 0x2a440c2420787de 0x95432342198d3a 0xa2c36486cf0d42)) (q (w 0x3d9c5278da90c4e 0x99e34f8bda84bf 0x81c556856904bd 0x167c42985e11c46) (w 0x81e34e812f0b3a 0x3d9c36486271559 0x1a7409782070abe 0x23e46e38884840f)))))) (q (q (q (q (q (w 0x371c482425f92de 0x8f2134c98d1122 0xdbc6ed423d8062 0x3da44c7427786ea) (w 0x3dfc40a427b88a2 0xb7604781a4858f 0x348a173c32906f5 0x11f217ec5b1026e)) (q (w 0x2c6c6e5430d813e 0xc766c686308623 0x353219dce6107ad 0x3ed40d2436f8caa) (w 0x4ea1e3c08d06eb 0x35da201c005001a 0x37403080230486 0x6940d1829f053a))) (q (q (w 0x18618c8a4b0e26 0xf52121c5b11065 0x18650383d700c2 0x31ba18cc49d18e9) (w 0x1ce44f88a0d0eee 0x10ae3bb8c70880b 0xa7c1eb83ab07a9 0x1cec4f887570eee)) (q (w 0xb0c04f81a31366 0x11a624e8ae68757 0x11be34d876505f1 0x67223bc2c513dd) (w 0x2fac7b887e70652 0x13665648518894b 0x7e2273c0a32071 0x3b9a274c9410166)))) (q (q (q (w 0x118c1d443038606 0x13b62bb8c2288c7 0x3a29cc6590c15 0x153e1388dff170a) (w 0x14642bbc6950e5d 0x168e3db8a6a8b07 0x122202ec05d1269 0x5e42db446588ca)) (q (w 0x22404f811a8b53 0x2b4c199411b8df2 0x10344e845bb8812 0x17467b088048b87) (w 0x175e00780091d5d 0x17b61bc83711e39 0x185630d865104f1 0x253230ccd2f0f05))) (q (q (w 0xc729461d8a0a 0x3b4472b462787e6 0x20fc57f8fa08c63 0x377a31bc93511fe) (w 0x682356c65505aa 0x3eaa049c0931f32 0x213c49746db8b5a 0x152408685188dc7)) (q (w 0x1bf616686668dd3 0x181237fc3bf072d 0x1be464587930996 0x1be46e982b68e2f) (w 0x9ee13d847a8e3f 0xf7a397c3611db9 0xebc76c872f014a 0x194c33b40a58426))))) (q (q (q (q (w 0x16342de44bd897a 0x1cbe54483d28b1b 0x1cde30f86510cf1 0x1afc1eb86610b81) (w 0x27c450687770f6e 0x27c47b046618e72 0xecc1cd47558eee 0x17de2fb86c88ecb)) (q (w 0x12d61398c3f0969 0x9b41d882d11bb9 0x1b2417386ce8ee7 0x35c0448a8885cf) (w 0x92364c26d2072 0x18e423b478183be 0x1cec59f87570cce 0x27c69d4783858a))) (q (q (w 0x13923c2c2c314aa 0x1a4c547878b81e6 0xc0456b87918732 0xad411e82b28f27) (w 0x1e8665a8ae8847b 0x25023d1c5af0049 0x374433347c78466 0x3d023e6c4ab183e)) (q (w 0x83c7e347cf8c7a 0xee426286f08faf 0x1f2e12487ca898b 0x19cc15d860d1425) (w 0x21e45a647e38cee 0x20446fb47f5863e 0x37e2403cb970d1e 0x3e2405c8110602)))) (q (q (q (w 0x20be0d181a50226 0xe5a38ec71d0301 0x20ce1dc8f1510f2 0x210634983f909c9) (w 0x1eac33d48498732 0x1e2e280878a8cf7 0x13fc33a8b3d1f61 0x3cd458c868f04aa)) (q (w 0x1bea314c69d0c52 0x2a1465e484f8f02 0x214e180820f1c46 0x21564448187034d) (w 0x19fc02f86d50d35 0x1f943cf851709de 0x126c24b878e80bf 0x126e2a285c0892f))) (q (q (w 0x23c475865b12f9 0x78444a8821011a 0x135463144ef839a 0x21664fa83d28cff) (w 0x8c469087d917d5 0x2442433c271194a 0xbca437c92706a2 0x248a179c2050406)) (q (w 0x25ca0b7c9a302de 0xb0c14d48718156 0xa740d28aa48537 0x2092389c7131496) (w 0x10243cc7fd06a6 0x3aec74d4041848e 0xd6c05242478df2 0x9b41d88f6a814b)))))))) (q (q (q (q (q (q (q (w 0x21ee37c8ed905a2 0x146c28e84eb09bd 0x1c3e3878c1889bf 0x101c028844101a9) (w 0x26cc1c48b5680a3 0xe2c7f983d48713 0xb0c04f8389070e 0x11f42178180870f)) (q (w 0xe2624e85bf0b82 0x2cc21c5c70f1e9d 0x2d8a217c34f0216 0x1544674444186a2) (w 0x200e07888028e1f 0x26ca44ec34f1a2d 0x58c1cb815d04c6 0xe8404e81a29163))) (q (q (w 0xb0c0b188b102ba 0x10c438e801a813b 0x11f406585bf0b82 0x1e5c3908a97053e) (w 0x1ddc3be877f1432 0xcfc47e401b893e 0xcfe1df8bd48197 0xf5c1a4834f0195)) (q (w 0xb0414e8a190eee 0x9ac0da82630062 0x2241cc83971602 0x267c2498b428197) (w 0xa7452685c102d2 0x1ddc3bf8a19152e 0x6d65648c6882d3 0x1f8a135ce0917cd)))) (q (q (q (w 0x16b4012471d86a2 0x22c61a783348e43 0xb040468a811689 0x231e0ee88169177) (w 0x206246fc2d50279 0x210a470c7fd0532 0x22444c689ad0532 0xef46d248eb933e)) (q (w 0x11744d848ef8b3e 0x5360a6888a88bb 0x407448fceab1361 0x226c0a6863e9247) (w 0x2254442888b1102 0x18fe0bb8592829b 0x1c6a086c10d130d 0x2d44052c0a50446))) (q (q (w 0x1c6e1b286b31b12 0x98c028808902e1 0xfd41fd8ee9010a 0x15d409d840303c6) (w 0x149c34f83b31e16 0x347466386cb1256 0x82c129822b049a 0x31440d888050e36)) (q (w 0x941a18105042e 0x1acc6c48aed014a 0x1461b284a31eb2 0x264c45c80bf113d) (w 0x1441da808595ea 0x2bb41a18c51014a 0x1acc1b28f591b12 0x2141a140518946))))) (q (q (q (q (w 0x2012042c4a318a2 0x2141da81b187b6 0x128c1a08aed014a 0x17845e98106810b) (w 0x27241068aed0426 0x2142f385e51e82 0x3d0439140858946 0x179c10885e517a6)) (q (w 0x2141b0835b0bc2 0x3c741ec8396814b 0xd841ad887b048e 0x26ac05f8e9e820f) (w 0x36ca109c36106b6 0xd6c4b581ad048a 0x21425180a506c2 0x14d40868170848f))) (q (q (w 0x2f8410b86010112 0x3cc1fc8bcd04ca 0x78c26b857900aa 0x20ec2d3812d1d72) (w 0x379c37a86a3032a 0xa1c1318af50de2 0x222c1b1883f0502 0xd841ad896b035a)) (q (w 0x41c10983b1072e 0x14404284a3014a 0x25ac0d68245048e 0xd84251835b014a) (w 0x2940838805010a 0xa028c4a3010a 0x130a042c6f91cf6 0x14453140a58446)))) (q (q (q (w 0x4360d08898820f 0x25cc4d784510f31 0x84e6d78a82832b 0x9161b4822b1949) (w 0x196456a8f011d71 0x93c5a68f1c848f 0xd6e30a896284cb 0x15141b1c10f0a35)) (q (w 0xece2da86fa8763 0x196c0388b2709e5 0x27dc08386fa87b3 0x2946ed43db8cb6) (w 0x27a4541888a814b 0x84c44244c39362 0x84e4b98be5039a 0x2a6a279c1cd1df9))) (q (q (w 0xd9473c8f230d52 0x1a7e1fd84568aeb 0xb1e04685f9058d 0x15d2083c6db020d) (w 0x1441ed802b1dbe 0x3d2a1edca63076a 0x32a44b98ced1d9e 0xed401580bf06ca)) (q (w 0xf6c4028a6300a2 0x296476b41b18362 0x128c1a08223045e 0x2ce40d883db9db2) (w 0x298c028802b06ca 0xd9459c83da8363 0x6c436d8a630056 0x6c436d802a87b7)))))) (q (q (q (q (q (w 0x6c436d86fa8aeb 0x1aa62518f588bf3 0x295a38dc4a314c5 0x195c3b88cbd076a) (w 0x2bb41a181050426 0x20142dc85f90e36 0x6c40f0836507b6 0x298c2ba86a9042e)) (q (w 0x100c07588c48427 0xd0c39e855f09e6 0x84c1828eeb15da 0xd940ef81cd0d52) (w 0x298c0d883db0aea 0x1b743298db481d7 0x171c02841b181d6 0xd9439e81b10df6))) (q (q (w 0x298c0758e650d52 0xebc585877080a3 0x3bb402887951dae 0xd9459c86a91cca) (w 0xaa028c0eb14c6 0x3eaa028c051020e 0x2f32075c6fb0ca6 0x1262083c039006e)) (q (w 0xa0c4c940318062 0x152455b41b18606 0x6840b589708427 0x4144558947110a) (w 0xd967688aee82d7 0xc145e7828304ca 0x1dda1edc327049e 0xf4c6d8449992da)))) (q (q (q (w 0xfb45f544998932 0x264c279c1f703f6 0x2ee441a457594a6 0x28343bb83d31286) (w 0x2faa2fcc73913e2 0xc0c07781b11eea 0xf6c66946a9801a 0xf6e1828343068e)) (q (w 0xfe43f385ff0929 0x1c354834707b6 0x19a437d46a9860a 0x3e3a334c305068e) (w 0xef421f86c50a6e 0x179c00481070d52 0xd0c127868d0652 0x135a21fc305068e))) (q (q (w 0x298470186f50b4a 0xbf436283830d62 0x294c52e865d0256 0x1aa40838235087e) (w 0xd1c12783db0df6 0xd0c34683290bce 0xef46da412b860a 0x3b5c068865705fb)) (q (w 0x14409581f5092a 0x93c37d86a901d6 0x179c5f583ed068e 0xd0c334868d0652) (w 0xbf476b412b860a 0xab4117865b14a6 0x1a342f383290256 0xd1c1a1824f0cd2))))) (q (q (q (q (w 0x2df2095c6fb060a 0x12cc31f8dc91932 0x12642448493096e 0x4ec039806b0a5a) (w 0xfb41b584d7040a 0x2fac5478a730692 0x195c40287d9183a 0x41435482fd0cb6)) (q (w 0x57410882090742 0xef418283bb1fd6 0x116a156c051041e 0xab40bd8131026a) (w 0x83c1de83bb1fd6 0xab6354830500a2 0x4bc7028ea90475 0x8ee105832b1f92))) (q (q (w 0x1a6437d86571f55 0x1bec09586a9026a 0x1bec35485dc85fb 0x401c49a432b860a) (w 0x12cc32088191116 0x201432e8489096e 0x14b42f380170d2e 0x1f645f5868d02ce)) (q (w 0x1cc03583cd07e6 0x414028801102ee 0xbf407582ad0742 0xcac18286fb0476) (w 0x3dc402432b8256 0x1ed43c6850d0cb6 0x1440ae832b114e 0x41437d86a901d6)))) (q (q (q (w 0x3de17e83a10256 0x32941b4801716fd 0x5e5ab8079042e 0x5c44083c71019) (w 0x122425b84b30c82 0x5e082813b0a5a 0x3c7400b81290d31 0x2fac3468a8f0bce)) (q (w 0x9c43ec88050cba 0x13cc03680750022 0x14407b8bcf04c6 0x4ac15683a10d52) (w 0x1bec11d82fd01d6 0x1d447c44017860a 0x5745e7826302d6 0x286454581a10132))) (q (q (w 0xd241e8877713e2 0xb0c11f822b194a 0x25f44978f23110a 0x17a432c8657100a) (w 0x144196823b002e 0xab41d08105060a 0xbf407586fb0256 0x3de2bb86e8802f)) (q (w 0x1ddc2a48ac9156e 0xb0c1b483d11302 0x3c8c442883912de 0xd24028897d125e) (w 0x5ae32b85dc8277 0x1aa418288050276 0x84c4c0413b9dd6 0x20e44b7869506d2))))))) (q (q (q (q (q (q (w 0x196c7028ab11e46 0xd24193813b0526 0x2c7758125026e 0xe8415682fd002e) (w 0x1bec075830500a2 0x1f9c3c840178256 0x15d409b86fb060a 0x4ee095801701a2)) (q (w 0x4dc354830502d5 0xb0c5048be882d7 0x24bc442883912de 0x4ec402816b12fa) (w 0x49409b81310692 0x3440ae85751dd6 0x1bec095801719a6 0x295200bc05101d6))) (q (q (w 0x1843ce40eb9422 0x4ae1078df480c3 0x288a09dcfcd1c19 0x4ac326416b8a86) (w 0x18c0f3412b9c4e 0x27604f809c80c7 0x3a7211dcd8f14a9 0x150c2de42ad85b2)) (q (w 0xd02195c58705fb 0x19ec40f436b8946 0x257c16182c113aa 0xf4633081a0879b) (w 0x10fe0a4818307a5 0x8a6114836906d5 0xdae1668bf51895 0x1bca22dc653090d)))) (q (q (q (w 0x7ec4548fd51016 0xca45e988110fb2 0xd0a194c4a701a2 0x32f4194848790ce) (w 0xca610784a714a6 0xca619483b91fa9 0x12564c7862d0a31 0x268444981650341)) (q (w 0x27c4564849510d2 0xefc43683d30eee 0x32941a483671faa 0xe84122822b13b2) (w 0xf6c082828304fe 0x24f400284a70726 0x394c32e449989aa 0x1fc37d8475135e))) (q (q (w 0x14ac0b386ed002e 0x26f47c78fd50a46 0x3400283db12be 0x1f64547868d118a) (w 0x30fc1948499094e 0x1fe1c988c50506 0x2b84380859100f5 0x154c3a7874d0e62)) (q (w 0x8411087790a9a 0x1e40b183d7156e 0x1bac351886d079a 0x3f544d08845077e) (w 0xd241b3825504ba 0x91411589d9194a 0x2fac34a87d90bd2 0x129c49e807f1ee2))))) (q (q (q (q (w 0x26f446189bb065a 0x98c40283a112ba 0x8fc1c988c500b2 0x1ee194828304fe) (w 0x1ee03d83b51fa9 0x224c0bd81310fa1 0xf4c3bb89f10342 0x93c5e681050606)) (q (w 0x129c5e7815d0692 0xf347af801680ff 0x5ec375852b1126 0x2fac3468a8f1f1e) (w 0x41418187d90fa2 0x85c126822b04a6 0x1fc7758ca50686 0xed41de893d04fe))) (q (q (w 0x201403d8bcf1faa 0xe8419489bd094e 0x9fc1de8fd480f7 0xca42538ca50446) (w 0x1a5c7ea407f80f6 0x58e253817b02ee 0x5e43ec82471405 0x59e25383f902ea)) (q (w 0x37c4158828904fd 0x59c3e88031045e 0x129c1c9807f02c6 0x1fe03d8329137a) (w 0x2b247b884d50929 0xf4c55b87770d2a 0x20449e89d90c5a 0x9941b0836906ce)))) (q (q (q (w 0x9c4433827f0692 0xf6c5e7810504da 0x129c1d0807b00fe 0x1ee194895f137a) (w 0x224c018867f0949 0x110c2ba898f0c5a 0x2f3404089d9108a 0x9fc111836906ce)) (q (w 0x257c4de826d090e 0x57452980d10652 0x1fe253807b19a6 0x129c1c18e251fa9) (w 0x2fc2cc89ae8103 0x110c2ba81250102 0x344669895f1326 0x142040c4a714a6))) (q (q (w 0x25ea028c26314f6 0xa844ea809f097a 0x12f44ea40bf8536 0x1ddc04f8a5512f6) (w 0x207c05f8a190ea6 0x14449e83491176 0x2a741318cd302ba 0x2045e6821701a2)) (q (w 0x32f41048a53050e 0xca403d807f100a 0xac1c140bf894e 0x1f647c78e030b66) (w 0x3f542798e25046a 0x2f3405f889302f2 0x34466983290102 0x32f41438209100a)))))) (q (q (q (q (q (w 0x129c03d8a5300fe 0x3bac2ba834280ff 0x129c03d80d100fe 0x1fe068857480f7) (w 0x8c418181b104e5 0x34845f587d903f6 0x27c0b84081894e 0x178427b8fd4817f)) (q (w 0x204253807f0726 0x179c78e41638456 0x8ac0b1868d05f6 0x1fc1418393194a) (w 0x58e2538eeb0686 0x5a0b3ca6f1f1d 0x222427280bf0a56 0x1f645f58a8f02ce))) (q (q (w 0x9c4036880502c6 0x1ec36f82630726 0x3403f8105042e 0x3bac65283430102) (w 0x13040f240bf894e 0x2a3c7c780d50252 0x8ac80987d9102e 0x24cc402824d04a2)) (q (w 0xed41de8697001e 0x3f54444899d0772 0x2c04554806b00ce 0x4400680bf179e) (w 0x41403f83a10102 0x129c7758ca50686 0x19e03d86df070a 0x20644488591265)))) (q (q (q (w 0x2c041d08fd5076a 0x3dc4a140bf82ba 0x20d449883690bf2 0x2b0c3bb83d31bd2) (w 0xd240d0873913e2 0x28342c186ba81ef 0x1ddc3bd85491592 0x22041b483d31132)) (q (w 0x3dc4158de5110e 0xe841a483b5077a 0xf4c2ec894481ef 0x21345f489f10eee) (w 0x129c07b8dc9132e 0x19c1a4807b0da6 0x4dc09281310742 0x2f3c18f815d017e))) (q (q (w 0x1ec36f84a714a6 0x3de08280670692 0x1bdc3368e5f0c99 0x1f6440585d5164a) (w 0x1a94642835f04e6 0x14033820b041e 0x41e2538031020e 0xa9c12a83650339)) (q (w 0x58c2ea8f8e82c7 0x19c19e827302cf 0x129c0188007000a 0x4dc1c98fd5020e) (w 0x3be4630417581ee 0x19c0ba8287176e 0x4c40928007000a 0x2972092c0f71faa))))) (q (q (q (q (w 0x8a471281318bca 0xe4c7ea8107024a 0x41e09b80f7094e 0x2d34462828302cd) (w 0xc409b810719a6 0xcf42538005000e 0x1bea018c0f700ce 0x41e13884f30d52)) (q (w 0xc403f83bf16e9 0x1d541e94125894e 0x16ac4448933002e 0x1b7c40288c50806) (w 0x414033834900f6 0xc403f83930742 0x1cba09bc0f7094e 0x22244ce89330236))) (q (q (w 0x4dc08389f71f56 0xd2403d86df024a 0xe8407b833d020a 0x1fc1da8067064e) (w 0x3c72083c4a70062 0x84c4d3412586ca 0x1a544c2853d1266 0x1dda09bc3b50742)) (q (w 0x269c1e9854909b2 0x59e4c2853d1266 0x4d409b8f7109aa 0x1ec36f83b5020e) (w 0xda41d081050692 0xc9c141812506ce 0x129c07b803100fe 0xe0a018cfd500ce)))) (q (q (q (w 0x42203fcc9b161a 0x3de529831f077a 0x5c7d587210705 0xa1c4ab820f1c4a) (w 0x85c1a4880504e6 0x1c41c982631112 0x2f341278fd501ee 0x129c01883db00ce)) (q (w 0x41e03d86df1266 0x8c409287d91909 0xc45e6824f04da 0x4d67ea8067094e) (w 0x93c7ea80f7020e 0x1b7c0338031179a 0x201402884a700f6 0x1b7c44480f7026a))) (q (q (w 0x2f34127821700f6 0xc41ed815d00ce 0x1fa028cfd5094e 0x2c3470185b30056) (w 0x5e407b87ad1f1e 0x93c7ea805102f6 0x19c0188bcd07b6 0x298c253807b0dbe)) (q (w 0xc62ab86168057 0x214a028c69d0d15 0x21475340678caa 0x1fe2008a2880f7) (w 0x28c207bc65b1a9d 0x195c71541078b6a 0x5d632c8d54826b 0x304a0d8c3fb1051))))))))) (q (q (q (q (q (q (q (q (w 0x2b9471a42138a0a 0x8a60cc88ae8447 0x118a10ac2150bad 0x176c3e5422f8cb6) (w 0x8d610787f48463 0xb1a122c06b07b1 0x4ac32542478332 0x9461e786628257)) (q (w 0x2122141c17b0a9d 0x12841b542a18d22 0xbee32b86d8858f 0xeaa135c14504d5) (w 0x24400d4303870e 0x6c61ff81b08037 0xa0a122c0050489 0x83431440af815e))) (q (q (w 0x146406986ba8507 0x135467d8bb881a7 0x144c2538495108a 0x84688431f93b2) (w 0x16c7a18c3d0d76 0x196c05c8f7c8653 0xe7c03a88c4867b 0xd7e08f8e188687)) (q (w 0xd865868f750df5 0x34da1b2c7e71f1d 0x135428c8367821e 0x152401584a70d1e) (w 0x1ddc34a8ac906ae 0x15247fd83d3156e 0x18641d0853d06ae 0x3f541cc83b50056)))) (q (q (q (w 0xe641de84a706c2 0xda61cf82711faa 0x4742bd8b1f133d 0x166c2de8409081a) (w 0x2b2454b8c690762 0xd3c1e987770efe 0x3eac29e8ffb0a8a 0x16d469b81251e8a)) (q (w 0xef41da83690b5e 0x3c541cc839f0742 0xda67ea802b094e 0xec35282570249) (w 0xec426a84090d1e 0x217c406436b98d2 0x127c16f82e11f4e 0x16f42e0811d0b0e))) (q (q (w 0x2b2450387b70b36 0x9b415d836b0f52 0x8cc15c82b70726 0x3eac3ec81fb0a8a) (w 0x34dc0db8f8f1e8a 0xac2d785b50372 0xd9429e817b1faa 0x129c289836902f2)) (q (w 0x13f406c846e836f 0x2d7c0a48333062e 0x1cb42a4810f06a6 0x2b243f487a90ede) (w 0xadc12c812481b3 0x2d411986090d4a 0x129c3e889cb0d1e 0x1a9432341b99faa))))) (q (q (q (q (w 0x2d434785d504b2 0x2c04119860b0c12 0x6e436f899d133e 0x13544c88fab081a) (w 0x36428d85190812 0x9b41b083570a92 0xe147ea86e50cfa 0x144c0bc836502f6)) (q (w 0xac69b810f094e 0xb8636f87d08373 0x85c15c80b5017e 0xf4c3bb8ab5066a) (w 0xe5c7fd83a1069e 0x34dc08781b91e76 0x5e429e8365036e 0xac253836902f6))) (q (q (w 0x2f6a05fc5131faa 0x6de34e868f1aa2 0x1dec5648a0d063e 0xd3c1e9827f0eee) (w 0x3fec1d083bd0772 0x3f542538f3b072e 0xac69b810f0a26 0x72c7a241b98a7a)) (q (w 0x2a5c5b28bd7103e 0x3fec3f987f1140e 0x1254721831f0af6 0xd5c1c0835301b2) (w 0x2a7413982871c4a 0x19f436f81b90726 0x144c7ea86e5094e 0x43c05f8805070a)))) (q (q (q (w 0x5ec29e802b1a6e 0x12fc06a41b982f2 0x47440b803d1332 0x2d940a5843f17ae) (w 0x281c3968a97189e 0x1a8c35d87f30fe2 0x1354065868f0d2a 0x36472185191ff6)) (q (w 0xd5c1c0854906a6 0x9cc14282871c4a 0x129c33e8393153a 0x2fc40283850dca) (w 0x14f40158d37021e 0xcfc432899d02f6 0xf60dc89511faa 0x129c09b8c5902cd))) (q (q (w 0x3fec1a783a11faa 0x6dc0158d370a7a 0xe5c1de83b90012 0x2674580803d1e76) (w 0x3f5425381790372 0xac69b810f0a26 0xc543b1403d8a7a 0xcd41f2802701ca)) (q (w 0x1ca428d85190292 0x7c42a28ab51592 0x40c47a287770ef6 0x3fec2d7834f07a6) (w 0x9bc1d083b5096a 0x32341cc839f00b2 0x14f469b810f007a 0x3f54253867d0056)))))) (q (q (q (q (q (w 0x9e05f83850a26 0x183424986792039 0x283454b87af14d6 0xd441e9877b0efe) (w 0x3fec15782a51e8a 0x6ec58483a1038e 0x34dc2898399038a 0x9c41b083570056)) (q (w 0x70c2538fd504da 0xb84580403d804e 0x1e2c37940bf82f2 0x33a434a80cb8d1e) (w 0x129c36f886d0b1e 0xac69b83511faa 0x32c253413786ae 0x12a47bc40cb9faa))) (q (q (w 0xe9c1d185950b2e 0x2adc6748a211e3a 0x205c06586950d4a 0x22cc4a7899b10ca) (w 0x150c1a88137133a 0x71c0e28f451ff6 0x144c0e1803d0726 0xac69b8027067e)) (q (w 0x9b4138836106ae 0xb8201ec4a71faa 0xf408c8d9f023e 0x1aaa01ec02704e2) (w 0xee41b280b5170a 0x5ec0bc80bf077a 0x3f54253839f072e 0x150c54b859a8197)))) (q (q (q (w 0x3cd408e877f06ae 0xb6c7fd811987aa 0x1c7c0b183a10996 0x6b478a8399074a) (w 0x1f642ea82330576 0x3f5400380b51f1e 0x129c57886f904da 0x16d47d585af1e8a)) (q (w 0x59e28980cb007a 0x58c16d82590231 0x129c15d82a50546 0x47208cc26d1faa) (w 0x166c2e0860d1996 0x1dfc5068a970f5e 0xd442a183d30ef6 0x2c342f68d2682c7))) (q (q (w 0x3fec08c816306ae 0xe641d283a1076a 0x3eac0b380bf1e2a 0x16bc2da8af11e8a) (w 0x9b4138803d0df2 0x144c7ea84a70196 0xf60158d37004e 0x2b2434a8c590a31)) (q (w 0xd442a18777156e 0x3d145748357202a 0x71c0e18151029e 0x30fc7fd81bb020a) (w 0xe841de8393076a 0xac69b8fd5094e 0x9c01e87a3100a 0x6c05b8faa8197))))) (q (q (q (q (w 0x205c1608b6502d2 0x4dc4a7899b10ca 0x3f5419f85130a86 0x20140158d37028a) (w 0xe640bd80bf0386 0xd5c013803d0f46 0x6c0e38f448037 0x3f542538e25004e)) (q (w 0x6c0e28ffa8037 0x9c0658cbd050e 0x20ca00dc263007a 0xe7a065cfd5041e) (w 0x1bea08cc01b0356 0x46401d81378bfa 0x243ec8047045a 0x144c2538af11f1e))) (q (q (w 0x5e401e80cb0f46 0x47c7ea8397077a 0x6c1cf817b017e 0x28ba00dca63004e) (w 0xf610e80278c1e 0x33a2065c3b5100d 0xd5c7a281198a86 0x5462c385c5028b)) (q (w 0x32f41c081df0289 0x390c1a48151162e 0x1f6434e86950056 0x129c28980cb0b0e) (w 0x374a0a2cfd5076a 0xa0454e8f75054a 0x2f40f085a882a3 0x182401984830406)))) (q (q (q (w 0x93c12e86fb0e3e 0xa1c0988f13197a 0x544721814518c2 0x2b9400d83ef0fb2) (w 0x3cec1da839900e2 0x129c28980cb0d4a 0xed41cc88411faa 0x3f5428980cb0d46)) (q (w 0x3b420a2ca63094e 0xe720b1c3bd0772 0x38943c5846d1c4e 0x1f6430d81630de6) (w 0x2c3434e8b1917b6 0x298c2898fd5094e 0x5a616c81e682cf 0x6de29d816706ad))) (q (q (w 0x101c379846d1c49 0x1a74311862102c6 0x1bcc3c583988373 0x3f54531869d0a26) (w 0xf4c7fd427f894e 0x7ac28c87a9140e 0x9fc1d0816306f2 0x13fc0dc8f350692)) (q (w 0x2c340b38af10fb2 0xfb426a81b706ae 0x144c7ea802b094e 0x59e53181450036) (w 0xd5a0dbc3110349 0x129c7ea8167150e 0x187c16d867482cf 0x9fe3218e4f1da2))))))) (q (q (q (q (q (q (w 0x8c2142ca4b1ec1 0x1aec1e984350626 0xb0c50687770d72 0x1ce44f881ed057a) (w 0x3d8411b8b311b8e 0x87a11bc115013e 0x3d0c28e8751081a 0x2ad4564870703fa)) (q (w 0x1ddc0f880e31fee 0xe641d083d316f2 0x308402d809b02ba 0x4541c28f61180e) (w 0x28845038b6c81c7 0x7c62cd849d0f82 0x173a0fec1630de5 0x104a151cb95095a))) (q (q (w 0x39428e42a58bd6 0x847fb42a5854a 0x3d0c61e83a300b6 0x1dbc1e98c071842) (w 0xa9215eca071496 0x1d7c7e282f90002 0x1c2c38187890fca 0x90418983a70402)) (q (w 0x3d0c61e83d307ae 0x1ce44f8870d0eee 0x34a152c351022a 0x151c1d382e18482) (w 0x1ddc15283d307ae 0x1b9c4f887a90fe6 0x59446782bd2006 0xeb2188c11506a2)))) (q (q (q (w 0xf5c189827d0482 0x27c43bb83d304fb 0x45480186e71842 0xc7e1df8a0b0627) (w 0x19f4188836590da 0xe147ea86e5094e 0xac69b835114c6 0x39340b381451ff6)) (q (w 0x25744dd88c30036 0x1b941b243118dbe 0xd4453183851faa 0x39340b381451ff6) (w 0x230c0158d370036 0x16121b2c6df1376 0xbe42c8844d09ba 0x80406987610ff2))) (q (q (w 0xe8c1d382410e8a 0x1fcc3bb83d307ae 0x1b9c4f887a90f62 0x59446782bd2006) (w 0x26ec4ae831106ca 0x129c33e86df1186 0x3fec1a88a63070a 0x393408a8167028a)) (q (w 0x8060158d370036 0x14742068237043d 0x1a6c17c800101ca 0x1f943b0874f0a7e) (w 0x1c2c3a2874101a6 0x27c43bb83d70482 0x1b9c61083a3074e 0x22cc08a80812006))))) (q (q (q (q (w 0xaf43f987a91336 0x231a11bc351129e 0xf4c3bb89f105ba 0x20f47a287050746) (w 0x1a040698bb90a86 0x1ea44cd88b3022a 0xd444a782bd0fe6 0xc46253867d070a)) (q (w 0x2de404d83a316a5 0x4541a8831117da 0xc464cd894f1166 0x19543648f15065d) (w 0xafc40b811d100a 0x3f5411f82c90596 0x5147fd835114c6 0x6c726811502ce))) (q (q (w 0x25444ce802b1a6e 0x26c60342c98402 0x2de43bb8ff713e2 0x4540ff83a707a6) (w 0x145426f41ff82c2 0x2ad43cf832901c6 0x26c3bb80f913e2 0x1ea408a8b3107ae)) (q (w 0xe141a882bd0fe6 0xb24188409b82be 0x57c0b081ff0136 0x19f40bf823702ba) (w 0xe147ea86e5094e 0xac69b835114c6 0x39340b381451ff6 0x8044a788b30036)))) (q (q (q (w 0x38e18f88648137 0xe147ea86e50136 0x5147fd835114c6 0x34dc00d8e4d02ce) (w 0x8044cd88b30056 0x3f5437280e28137 0x3fec1a88a63070a 0x6c7268167028a)) (q (w 0x266c459802b1a6e 0x33fc7a240e38402 0x12220b0c4930976 0x137c20481610686) (w 0x26440b80f90f3e 0x22cc08a82931eca 0x1f043d4809b1f56 0xd44100894f057a))) (q (q (w 0x3fec0158d3702ce 0x19f45318385028a 0x38c0af815d094e 0x57e044801b1c9a) (w 0x16b403f89ed080d 0x1e3c7a282db08b2 0x150c2a382b701f2 0xca410b80210a7e)) (q (w 0xf4c3bb8ab51e86 0x37fc1d0810904e2 0x196c1cc8f15073e 0x3f54044815f100a) (w 0x25444cd88b3133a 0xaf43f9809b1f56 0xd44100894f01c6 0x3fec0158d3702ce)))))) (q (q (q (q (q (w 0xe1400d8e4d028a 0x574253867d14c6 0xf4c1d380d28043 0xa9416487770a8e) (w 0x301c5988dc713e2 0x3f54372815d0042 0x26c4cd88b3022a 0xaf43f987a902fe)) (q (w 0xd44100894f01c6 0x3fec0158d3702ce 0xe1400d8e4d028a 0x86253867d14c6) (w 0x1ddc2a382e107ad 0x30841d389f1054a 0x8404090030dce 0x38c15e87a90fe6))) (q (q (w 0x22cc4a7899b0136 0xd4472681150402 0xe140b38d371ff6 0xac00d814514c6) (w 0x3f5437284a70cfa 0x20142d58b168037 0x8c42de8a551e8a 0x1a6c2f483f109f2)) (q (w 0x1c2c34687e50fb2 0x1afc35d82490d2a 0x1b9433e87b70fd2 0x129c00d85411faa) (w 0x138c481402187ae 0x17a43ec869314c6 0x1d3c1988297043e 0x150433e87410e0a)))) (q (q (q (w 0x422040c4a70036 0x2f7c53183ed0d5a 0x174c3498c850dbe 0x19f42f486130fb2) (w 0x26e11f84a71faa 0x298c1f68ddf0429 0x2bc47ea8693190a 0x346409240d3894e)) (q (w 0x298c00183971bbe 0x129c00d85411faa 0xfac32c80d307de 0x1d843c3809b1546) (w 0xafc538880505f2 0x20411f82410596 0x41408881130112 0x2ad43e281a10346))) (q (q (w 0xe9c15d802113e2 0xf4c1eb83a10746 0x6c2a08af10cfa 0x860cc817f094e) (w 0x2b1c2c7894f009d 0x38147618f450b7a 0x3eac04a809f100a 0x1a3409787d907d6)) (q (w 0x44408980890d2a 0x6840d186bb020a 0x1dfc4f88a0d152e 0x2bc401087770ef6) (w 0x86253801b0a82 0x844dd86df1335 0x86015882d1a6e 0x1d3c52a8001043d))))) (q (q (q (q (w 0xe9c3a082310e0a 0x176c21a82490746 0x1ae419983d307ae 0x27c4506870d0eee) (w 0x60d086e70e72 0x11f4027c2bb1f29 0x1cec4f88a9f0d6a 0x5a447d4081893a)) (q (w 0x68c04482b70572 0x101c13f811d0102 0x102420b86011e8a 0x14f437c85ab004a) (w 0x41408585330a6a 0x311c7d580030002 0x1a941f787d90bd2 0x19f434786930d2a))) (q (q (w 0x15045788fd507e6 0x5fc1e784a70036 0xe140158d370332 0x206010853b14c6) (w 0x1bcc0b184cb1a95 0x2ca204ac6590a52 0x325429b8d790c02 0x138c1f68683012a)) (q (w 0x132c0ba40958cb2 0x32146bc8f01065e 0x201432c809511d2 0xfac7d58003013e) (w 0x6840d181050112 0x298c0cc8af11faa 0x150425384e307da 0x32ec19840958036)))) (q (q (q (w 0x8c4382874114aa 0x44c2ed84350492 0xf5c00086b90222 0x61e983a70746) (w 0x1b9c538811105f1 0x1f843af87450482 0x177c27a869b0fbe 0xf5c1d183a70002)) (q (w 0x2834386877707a6 0x17a404a873913e2 0x3f5437284a70cfa 0xe140158d3702fe) (w 0x204010853b14c6 0x195473e88bc8003 0x8610b821d100a 0x19540478e7b1f55))) (q (q (w 0x25608e8805059e 0x2d147d58f3f101d 0x68c04a809f0126 0x84538876d0e22) (w 0x1c0c382811d0eba 0x1834124860f0e86 0xe8c1d382bb0bb6 0xf4c1eb86b90742)) (q (w 0x5fc33e87770fd2 0x298c1c28d370332 0x1a54551808109c6 0x150400087d90d1a) (w 0x24e253802b0036 0x6640bf83a11205 0x8940fa409594c6 0xad415b812504e2)))))))) (q (q (q (q (w 0x398a04dc655166a 0x201404f8fab095e 0x1834307811d0136 0xf4c3bd8a0d0d72) (w 0x2bc41f982bb012a 0x32145518a630d66 0x1f6434686951faa 0x224253801b0a82)) (q (w 0x12bc67c8428812b 0xb6c19740d38ca6 0x27c4028b350136 0x183c08e80d31f56) (w 0xf5c3bd8a0d0d72 0x27c40d18089012a 0xfcc08281110126 0x6640bf86b315e2))) (q (q (w 0x138c1f68d3714c6 0x3f546428aa30102 0x43ec868d0d2a 0x129c015801b0a82) (w 0xaec010811c8127 0xf4c1eb860f0742 0x27c450687770d72 0x24c0d086e70e72)) (q (w 0x1f64551868d0d2a 0x34dc04084e30002 0xac00d854114c6 0x60cc817f094e) (w 0x446186df1165 0xac1a88d368003 0x14ec2fe85308043 0x1a3c34a86bb0df6)))) (w 0x3d140e582908103 0x199c1c584a10127 0x1bcc37783a10c7a 0x958586))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,53801663377681600171188250),(1,133605495595214),(4,1026919682631073927),(7,1026919682631073931),(9,125356406571176),(11,1094496767792570446),(13,1458263),(15,562165413741641321675455296180960576946210),(16,97864655577145),(18,123160269013145),(19,36574175471421784959795225),(21,1499314),(24,1013429227600052344),(30,36574175471421784959868953),(32,9740205157030922625030),(33,123159127523403),(34,2064570),(36,564558995484822840029362749585),(37,195),(39,1071952929722081295),(40,1139547611231699154),(43,4056972195766900522854823616430215),(46,8265145753304180457519),(47,123323051700608133906350132),(48,6794854825180840984646895549014030),(49,37222400274501039187275391815931461767),(50,9150427321111833264248),(51,1094507216642728117),(52,497712046973484638866670493838),(55,8781650092566125314246),(60,2398346971951317467174),(61,1099011914909606109),(62,76472970675220451356410024),(63,1139544312495481045),(64,62478644999421646263823526331891523640),(66,133605629862103),(69,1288055334031769617),(73,10671095824),(74,7464553205556285398450967750909999),(75,5030631862445970944682165109637176),(77,23112760263494028497325110022514000898986274341006),(78,56523849616824347482513439),(82,589328374334572097834562478252),(85,72543814029877285057462351),(86,67708074110142646372671631),(87,71939498824640145560690827),(95,842260551895695494),(96,927837191354318991),(97,963870386419859607),(98,68915671624570731549229206),(100,9298122867041077305433),(101,76473561196225635710099634),(103,36573585126071831024336951),(104,1094478076094898315),(105,42041866001036290677712858972174172310),(107,792353563387089416319635300408),(108,849264348114804446113095409689),(112,2515266406971510306941989988876316),(115,1139543209829400749),(117,36574286196931570010882095),(118,76473745663674068514472104),(122,9150454359204419666040),(123,8191286724913870004363),(124,123615100178952994481725446),(125,626472622282310604104041676952),(127,8892402629997260775591),(131,932332544376094859),(134,10552654589738923278358),(140,4464634536726975143992),(141,4624941567414210309292962447876111),(142,1966192),(144,8892357570357997478059),(146,8965928365623847772328),(149,8929305125891811532982),(150,76471679376108744644722834),(151,16376553667),(152,130304208887976),(154,1040445325188653191),(155,127008828539079),(157,4888650042855826120924456008679593),(158,1026919683100868776),(159,963870386017198219),(160,8818512056613516525702),(163,4929214851785857893864218459160710),(166,623994323614077728408478277662),(168,68917147409137023103361162),(171,5030592243830799285141530316308630),(177,1139535512979595432),(180,67706930245376890906067100),(181,113643491678320666228826199),(182,102816619511962),(183,1080966172666748955),(184,1734183115005848895502),(186,1044962122311000233),(192,123314123386407213708361757),(194,76473745663681218024734920),(195,963870381855465495),(197,1932092624492609558),(199,121508115734677),(201,62871116281940435107168392),(202,554659400821745250258175344654),(206,589328374371474593181169139854),(215,1035877398157582407),(216,999917328266371207),(218,15237447501882203758617),(219,34155733428288628411514894),(220,42041886288398561291628534474988863675),(223,569498361717041313238466822200),(245,963870386419859479),(247,1139540460714565787),(248,5131994359915333628980348752240696),(251,873792345753075846),(252,873796743799586950),(253,124804368777350),(254,9335151504415446753448),(257,873791246241448070),(258,873793445264703622),(259,9335174031211086225629),(265,69521425955105635693084872),(266,71939498793112199188775054),(268,76473745663681218024767700),(272,10847144912192706764806),(273,9335115465721481019580),(276,10552465453942837600278),(279,8191286722713302974602),(282,102816753819822),(284,1035927981531660455),(285,34154552733074675485499430),(286,71939572589096243238879400),(289,1040450275608486038),(290,67103279127421206809239691),(291,614082942625356764696279244815),(293,7600927850414807457873),(296,510065452324945934145810792495),(303,529900603209179365515435851790),(306,68915671633577930871070874),(307,1121529912375287977),(308,569517102317950776764696772622),(309,614047579331280521680648347670),(313,95669055742090),(314,8781717634463827353766),(315,616566079062971041391935086764),(316,130857454854339),(317,100953792403915795887415310),(318,435582034721137810437682472017824189792284),(321,626472924476876547953024975017),(322,1950102072515092502),(328,1179664),(330,8855473044873370263623),(332,436899197472727065),(333,11142342363015744405542),(336,73450582465323217091780786),(337,5132051337500039064859365858730178),(342,8781438401939000901671),(355,34156139256653302219358225),(366,1288072926217814033),(371,75264192533143952200892568),(376,1071984270166507591),(377,594269858843580798572375916678),(381,5030631862747612108302154076405898),(382,1585333595798208599),(385,20605326094563295209068776838272352282),(389,837771247731761298),(390,12322785372643577421855),(391,864776896872423488),(393,168796671107463374580538196658610071896090),(396,1445717609303179343),(397,5030592226601097161536542526013470),(398,72544146395566073649102998),(405,1585388572990251095),(407,68915671611059932532818076),(412,16175055023),(413,626454483561325360477209296944),(414,932341891634372743),(415,1139513522008613021),(426,1277980),(427,2031736),(429,136904701403248),(430,9335137991416534663313),(431,8191142586083341181063),(432,626472924476790946573279649930),(433,12617969311017995788313),(435,100061396803607),(438,5132066197314019215469570044534936),(439,1085463729074946190),(442,1771099123350428106766),(446,1116998273120780440),(448,1116994424628682904),(452,67797768020189296992907233754454663182),(453,34156139337725794375401519),(454,8892330556458291216526),(468,8191286724913870004366),(472,12618009843414642122777),(473,15973605535),(480,1085497266528452713),(482,15680196381248863199246),(483,1771099123350428106769),(488,2454451365810428662616239160639510),(493,1094477526070411414),(498,188030850195478),(505,1139544310817661106),(508,133605830647955),(514,86749762600709384699387960),(520,157784281153592),(521,12027736546106405347334),(529,1035945575865450695),(530,963885233048445062),(531,1035941177416278150),(532,42041866001038708603197611320584765634),(533,124528694463666546408955960),(535,2398324453952106733582),(539,824254950418882710),(541,7416487435122425118868),(544,4464404830053416173606),(547,34156139337732942140547119),(549,37480131907821365445066780),(553,2028466291749516073564784185065478),(554,13826097355),(555,13691871370),(557,596756015898580572025390678210),(558,8855446079355061403737),(560,846779546028318867),(562,8154397743114857177230),(564,4169401058206027399182),(569,1094498968694833299),(571,11142342353119804121105),(578,8486430102296889712670),(580,936862535504150670),(581,70124486651089690659840030),(582,8781650092566124912779),(584,86321931173904),(587,123314603015258981840576578),(589,1585320400987488281),(593,12550856883),(595,242),(600,9335174031210079502548),(601,8412728724089973891266),(604,8892344068353730928655),(607,8892357587952331268290),(609,39881383564149585715570954143646531598),(610,1139540460647653546),(611,1071953480082710663),(612,1085494517279621265),(613,1071984816164249742),(616,1080987069898670224),(617,1008923428546789520),(619,86871888846983),(626,117661972979858),(627,8781492448434943303819),(628,512565815771121345115649622159),(630,5030624433294504206967720870740120),(631,8855513639399537377295),(642,122060287959235),(644,4169256925423617753102),(646,927821796849270862),(647,134702188167317),(657,14564352151),(668,1040455772025512102),(670,1245208),(672,1753174),(682,67),(685,8412692696941886718105),(686,76472970819354333613318338),(692,9187505493132019597506),(693,100949475365900790123339790),(696,8412557569709195894923),(697,1117015867454570701),(710,1585335794821455960),(713,138553498763357),(717,1585329197751664719),(721,15201080974476223193168),(733,60147306544628731920924694),(737,9150620954450769600583),(744,1288125156241432598),(746,1022413884181561479),(753,1094501718413795543),(759,9799024774),(763,9187577554025263595719),(765,9187519004481060266153),(778,136905372786883),(780,1116998272919207993),(782,122060287795286),(787,344406135512986974992809942024395962204338),(791,1117024664621465800),(792,9335174022960654942376),(793,74962293209714411527602344),(794,1117024664621220008),(795,554655172754509353296666787871),(797,1022435325195247754),(800,1080969473349263407),(803,8966144558197707735208),(806,131957301805228),(807,932341339932188702),(823,15906513073),(847,13624746122),(854,8892204445222357557421),(855,626466576952150699860255367362),(856,9298276039463032750258),(867,36574286196933771584536624),(872,1771099123350428139537),(875,12483272810),(877,15101321294),(878,139104932995265),(880,138552291049550),(881,9150512907648506642489),(883,2066283055127776673814),(894,13577312604387119996945),(895,1139513522008703133),(896,14499438098204019736582),(898,2312442300355490579888528234397714),(900,15089733908562725388294),(902,3449143),(903,4464634536726974890009),(904,3514655),(905,1072128615400135867293025615886),(906,1860017436120989718),(907,5030631862748276263157399928823974),(910,596759038729620380978912960567),(911,68916999835184433292689550),(915,10293733599277256081474),(916,3449113),(917,3514649),(921,76169927532036401605632015),(922,569514986882342018429739950214),(923,1085494517749383337),(927,16624574905800796888285198),(931,1139514620849135674),(932,3187015),(933,8228094636420488282251),(939,3481903),(941,34155733468823774910734358),(946,869297543829495962),(947,170980568432728),(948,2548015),(951,3547447),(953,8781523983528879317165),(954,80273610948709),(960,122608499933337),(961,86744597003439445391958033),(962,34155069282441685553725471),(965,121510397894811),(966,711649014735487006),(969,1094498968627798197),(971,3383631),(972,2951834876848101343246),(973,999917878961627271),(976,626472924476817982466171535513),(979,3514711),(981,8892357580805304238225),(983,113643491624268673533354039),(985,39881383643388025501506792008601681967),(990,3023201),(991,3579082724898160984081),(993,1116972981198831736),(994,3383655),(995,1040445325121503367),(996,3481959),(998,7464798320403150999799123879002129),(999,1139544859096866925),(1000,80273610948714),(1002,8486466127797655748697),(1003,1139547611030061237),(1004,1884387),(1009,596759038729620380978912960568),(1011,16040878255),(1013,3088737),(1014,1040450275608092807),(1019,9334921798841869369497),(1021,8264843986837359870045),(1025,806231205188165775),(1026,1425454),(1029,73753441109525380510212277),(1037,13208332681419566997542),(1041,6973711525362110013470),(1046,59),(1047,1012721392766761445256419581966),(1053,123160135016604),(1063,130854837141657),(1064,74960116241692341310070841),(1066,86446092128651533319618574),(1069,229),(1070,1121530463137374361),(1071,11807033199947460124720),(1073,1139544862250991787),(1077,10551947467966604615705),(1079,9150449853946866901047),(1080,72543814246051167488573536),(1082,8486322008206566809616),(1083,73450656103665879947215002),(1084,9150269686871960772624),(1087,1135039612752101545),(1095,601697498931764164178862096518),(1099,1026919682631073959),(1102,2398324455051618361358),(1105,819735405792378934),(1106,73449401720558119835222150),(1110,116560246309013),(1112,11437274089914821189654),(1114,80273610948698),(1116,1008886590141939808),(1118,56826413405898744144216202),(1120,1139544862250991793),(1124,73449401725068868234485894),(1125,4169450593402942357552),(1128,1396214294466838550),(1129,132506252402863),(1131,9335043396580825981066),(1132,1508736113819459598),(1133,8855473062466562695215),(1134,1022419930287661190),(1135,72846193157825370428661928),(1136,67705454357186021446377488),(1137,100954160811876113608917006),(1138,1121523314097250473),(1139,810743601982406702),(1140,1040455773166362759),(1141,8486511197881273352294),(1142,73449401725068867697614982),(1143,1139534414541709485),(1146,93698687838172068329078806),(1149,1026919682966642856),(1153,6936818042712249041042),(1157,1080995317645164591),(1162,10551893424772149927961),(1163,708174244735740890134583304239),(1164,74960522092585459421347997),(1165,7158178969948368552070),(1166,12987588777571517210712),(1167,8855446074956477890641),(1169,1080987069696835665),(1174,1042418959786412277015595376678),(1179,8855504605810728960144),(1184,932341341542989959),(1195,3793251326415531231001928995749919),(1196,133605831188693),(1200,1855545173246148655),(1202,91281500151110780208930858),(1203,111225640025575111036100625),(1211,702640713217318928),(1215,1508772402132869200),(1221,8855473083357954695207),(1224,932353986262196362),(1225,103366643605651),(1244,125908511481958),(1247,34156102417216046910119953),(1259,15435874395),(1261,2064508),(1264,1080949679992332315),(1269,1026942225639678146),(1270,8781650092015966339210),(1272,3383583),(1277,9150621011629736509529),(1278,69518842983037269615321177),(1280,9150666047626010296409),(1283,3547457),(1285,103366643826715),(1286,3449209),(1287,36574175471422335386845231),(1290,9150593986187708997784),(1292,3383599),(1294,13577312604388730871887),(1296,4464634536726706651192),(1297,13872496542763753201752),(1301,16644522104),(1303,4464580488031405129753),(1308,8855473062466563088465),(1309,8855148803293056737310),(1310,1099011912291958931),(1311,100617260703894),(1312,3579064711049407315990),(1313,614090803816416130059610947782),(1314,1040449725382910154),(1315,71939498950755776856178823),(1317,3547423),(1318,11142297321521979711530),(1320,309519165923712734181814820878),(1321,1094478076094898346),(1322,1441214007528063023),(1325,12322861933837510909966),(1327,1585329197751664657),(1329,186),(1331,91281500277175285891588110),(1332,91280762353413122446049294),(1334,8965991420966902775942),(1336,11437526296992653131814),(1342,1288059732078305294),(1343,139104596893867),(1345,1771099121151404851214),(1347,1139547611231568050),(1349,2398346971950243561486),(1355,3514721),(1358,97318457401482),(1359,3481935),(1361,1884262),(1362,8855148803289835233310),(1364,707150362641645626),(1365,1080959577744744497),(1366,9335079445721964413122),(1367,11437814539463432650783),(1370,3383607),(1371,4464634531777360658488),(1373,2398328961401300058134),(1374,1544765462205054998),(1376,16980418780),(1377,3449175),(1378,3247018808627060531226),(1379,1585333595798102089),(1380,3383639),(1381,3088727),(1382,1697905443869343766),(1383,10588822942266880737311),(1384,1292563332980850710),(1388,3579064714900986707990),(1389,29319845722928921377816598),(1390,7121285487298574753916),(1391,255042247670909128711262617617),(1393,1139544862250991788),(1394,16980418748),(1396,1139547611231617208),(1398,869297544769192109),(1400,16309330098),(1401,1139516821147631770),(1406,1080963428250927248),(1407,1008892084880662555),(1408,842260551895662682),(1409,8191196638075298168971),(1412,932341340804694166),(1414,1139547611231699122),(1415,2398346971951317434382),(1416,15503990991),(1418,1400636528287465486),(1419,15503966383),(1420,1139547611231748312),(1421,2744607),(1423,1085494517078286505),(1424,1035945575462789254),(1425,3247018808625449869326),(1429,1134992875118403645),(1430,130857387450534),(1431,13208413754460270542886),(1434,9335169526511208620205),(1438,1085498366644265136),(1439,3481969),(1444,1035927975893524519),(1445,103366642786347),(1450,13872496542762679066649),(1452,71938724056882700748931207),(1455,13872496542762075086873),(1460,15436062822),(1464,1116999922856960055),(1467,34154552728568326877552662),(1468,2398346976349900914710),(1469,139102986346675),(1473,1071960626908471438),(1478,1085497268072218825),(1480,1080977166776803345),(1481,8264825944947636494359),(1482,1085491220020134095),(1483,1139544860908855483),(1484,1657454966879428688),(1486,8412683685342639022215),(1489,13577366650333239574576),(1490,1040449725315760270),(1494,16175128798),(1495,8412728726839155589314),(1497,16624574910307145563291670),(1498,3579064710499651502097),(1503,1139544862251253964),(1508,8154415755863763951803),(1510,1094477526070509718),(1512,869297544030929050),(1513,1099011914909311159),(1517,136905573990569),(1518,6715398548333900587023),(1521,3247018815222519644182),(1525,1094498968359362743),(1526,2066283061724846407694),(1527,14966972446),(1528,1121520017039089872),(1532,1040449725517127830),(1533,932341341543014542),(1535,1950157048700657686),(1536,1292563883072307222),(1537,9335147007960497430700),(1538,193528073035868),(1539,1288077325875011598),(1540,1697919189174255696),(1542,26296534923594534450774047),(1543,999917878962176135),(1546,1585329197751697487),(1547,999917328870719577),(1548,111225344855148633803726895),(1552,1288077325875011610),(1553,1067476821644869837),(1554,2515308503280075497729613917339700),(1555,824256049930616982),(1558,1139547611231781084),(1561,138555110088899),(1564,2951834874649078087697),(1566,11437373169657520209951),(1567,95669055742095),(1568,1139544312227045589),(1570,76473561164708137047490754),(1571,1040450275608510671),(1573,1288072926217846801),(1579,972895731106177177),(1582,4169319985712931749905),(1584,1139540462862344379),(1587,1139544860908806301),(1589,71938244396500788295458962),(1590,4464503924087350042638),(1595,9335079443521531822237),(1597,1085494518957662409),(1601,1139544311555875029),(1602,1139544311555596466),(1606,9334894772295564476554),(1607,1139516821147566234),(1612,3579082725447916797974),(1613,1139544311555645621),(1614,846779546028187787),(1615,123616354638624696635285538),(1616,12618036865563303231567),(1617,963870386016215063),(1618,1094477526137757862),(1621,71939646596776408078729384),(1622,1139544862318362829),(1624,9187505488733838868674),(1626,9187505488733100589209),(1628,1139547609687875765),(1630,846779546229653676),(1631,8929070911221921120426),(1636,1121523315305275561),(1640,1288059732078313497),(1644,1139544862318100653),(1645,869297544769175725),(1647,76473745663680668939780273),(1648,1085473625619234989),(1651,4169450602750334599185),(1654,15503966415),(1655,139104932954300),(1656,74051171072425263914254424),(1657,1950160347168391206),(1659,9187564043225576104141),(1662,1094477525197996179),(1663,1585333595798167632),(1665,1040449725315375251),(1668,76473708765688919074701484),(1669,10588976097642378879001),(1670,1589832797848731696),(1675,2066283061724846432270),(1684,1139541010403442861),(1685,1013428126947156118),(1686,16912924726),(1687,1116992773347090489),(1691,1490998),(1695,102816485294234),(1696,1094478076094660755),(1698,133605831155925),(1704,119311374639250),(1705,69520872399639044158505094),(1708,1094478076094881962),(1710,139102986313901),(1712,1040428282691272873),(1713,103366643761299),(1720,873796744135131270),(1725,71939609680754869359984774),(1727,1040455773166624934),(1728,1896045683048497174),(1730,9335151502765642449052),(1740,16175055055),(1741,8486511180284925698087),(1744,1860017436120891414),(1749,138554572750960),(1751,927828394320977935),(1752,16913006656),(1753,16913268832),(1754,16913121358),(1757,16913399920),(1762,16913317990),(1763,3209985700644520189966),(1764,16912728094),(1766,7600923336362504347663),(1769,71939498851661743459262606),(1770,564559297937638673671957897362),(1772,55012618834602977764950150),(1774,71938244450550581296488618),(1775,71938244450550581296488621),(1776,4827679007647792551463010193096734),(1781,824256600088977543),(1784,833262149740863630),(1785,1071958427885191337),(1787,121510397894802),(1789,9335151511010368905354),(1792,138548934877277),(1794,9003105614084372316335),(1796,1116976276981891161),(1799,36574175471427282584936465),(1800,1085494518353567920),(1802,100952906816085069752877070),(1803,788217355763310608),(1809,16175194339),(1810,1139547611231781052),(1811,131957301805227),(1814,8781442908838773792903),(1816,100951135518820380163948558),(1817,1004399485672153223),(1819,100949106403997718168330257),(1823,13577348635934797389872),(1825,1139516821147680944),(1830,1294366),(1831,1139543211641364653),(1833,596756016009306079611686912194),(1843,9150404799260976144438),(1844,1117024664621293736),(1845,74959009283906837427200087),(1847,1117015867252736089),(1848,1134975281925840971),(1849,7896134288640320413774),(1852,1139516820946280621),(1853,15973671119),(1854,1071953480082833547),(1858,9150688559029829476539),(1859,31133418919791602235465750),(1860,58639839069350577686372486),(1861,1008925627905581208),(1864,74960522106096258035064984),(1865,7121262955002826727478),(1866,9298086833846011830353),(1872,9298194954321929101383),(1877,8265069165717538734161),(1880,1116991675178483832),(1881,9335043396581698453678),(1884,711654513434615946),(1889,15973753047),(1896,124806650757288),(1902,869298094524981417),(1905,13872496542763753201720),(1909,1094477526137757831),(1914,8560311685525890449543),(1915,626472622319213125289305907372),(1929,1076490618572988554),(1934,1026919682631098536),(1939,8486430115490425069607),(1946,1139547611231748280),(1948,9150620988537844391975),(1949,1139516821147631786),(1952,1139544861982597307),(1953,11437373169657520111647),(1954,1835104),(1955,11437787536558037327910),(1959,1441214007528095791),(1963,1441187618913443865),(1965,7932973744041330139274),(1967,2914801762269296582678),(1968,1288072927291629590),(1970,2398328957001978265617),(1971,16711983320),(1982,8781442908838773768327),(1985,16913186902),(1986,4929214851785857893864218459160721),(1989,76472970648195005167239307),(1990,8781582520977380950155),(1991,1094498968627724434),(1992,1035927981732978822),(1993,6288136293114493781555763174891542),(2000,2398346975798534291481),(2003,1139547611231649980),(2004,36574175471427284128694297),(2005,1687630),(2007,1085495067438227601),(2025,16913465464),(2026,252),(2032,16912613392),(2035,9150404794861318774800),(2038,130304678666394),(2039,8781582520977380917383),(2045,1572928),(2047,136904835883177),(2049,3209985700644520189978),(2050,932341341543014539),(2060,9150233632238566301712),(2062,1080977169931051089),(2065,106394622792065170369339409),(2070,138550679789622),(2072,3210026235790281293849),(2073,16912678936),(2074,75264635291046463315312792),(2076,8781492448434943303822),(2077,34155364430346315352104985),(2078,450657932477955240280648253454),(2089,76473745663667471444754604)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574681 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a543418c170d75 0x1df45068b3f012a 0x3eac0018a550ef6 0x2c5c32b85fd100a) (w 0x1f645d6811d0df6 0x3f54071c4a70b66 0x42600d85410042 0x1bd431e8a1d0125)) (q (w 0x3eac00183a1059a 0x2cfc5ce83d307ae 0x1fcc3f78805140e 0x129c30786b901d6) (w 0x1bd43228cbc8127 0x116439341119faa 0x15442a5811707ce 0x3d1406f85f3080e))) (q (q (w 0x176c21a84090832 0x14dc313833514e2 0x14ec55a87c5125a 0xf4c55b87770ef6) (w 0xc10e81110742 0x47419c80d3100a 0xfcc00c81330126 0x1acc2538af11faa)) (q (w 0x15042d98d370042 0x298c726802b0036 0x2fc1cf40199546 0x4146d040d383ee) (w 0x20140dd8777043a 0xe84138806d07a6 0x34c0bd8399073e 0x34dc0108aa30032)))) (q (q (q (w 0xac00d85410b66 0x181a00cca631c9a 0xa6c0dd82170a5a 0x5ec1cf826300da) (w 0x1aec29d87ed01a6 0x1ddc3bd8a19141a 0x20140758a550c1a 0x645d68b17023a)) (q (w 0x1a4c34a83ed09c6 0x39342d981090d1a 0x6c2a0800114c6 0xd52000c021094e) (w 0x1b67ea8a63067e 0xefc34988dd0731 0x34e53184a71faa 0xe6206fc2c10da1))) (q (q (w 0x34c27187d102ee 0xefc253801b0a82 0x235a069cfd514c6 0x4265318355077e) (w 0x38b2089c65b1cf5 0x47440f865505b6 0x1efa08bc49d093e 0x1e6440f81458afa)) (q (w 0x57e36f80890152 0x102461c81cf103d 0x49c023815f0076 0x45c51085510a7a) (w 0x44c7d582250dbe 0xb1c0eb881e822f 0x45c7a288d3023a 0x1a9400481131f56))))) (q (q (q (q (w 0x1bd4379863d0d2a 0x1504578810904da 0xefc01084a70036 0x34c0028fd514c6) (w 0x1b472683550dbe 0x298c1df83970002 0x42600083551faa 0x42c2a883d10239)) (q (w 0x3d1422b853d08b6 0x1694042841d0362 0x4240018c770b42 0x1b7c4af80d3000a) (w 0x15045788fd507e6 0x34dc01084a70036 0xd540368e4d0056 0x42c13540d38002))) (q (q (w 0x16840d88f450a7a 0x4264a8858718ee 0x1c343bb827d0665 0x684373873913e2) (w 0x3aca08bc10b1f42 0x10140d18089045e 0x107408485370a76 0x1acc2538af10b62)) (q (w 0x49c0028355077e 0x22cc4cd81170a7a 0x3934531838501a6 0x840008d3700da) (w 0x6c2a08fd50dca 0x312c24841098056 0x1ae4307811c82bf 0x23a434a8aa30136)))) (q (q (q (w 0x3f542ea868d190a 0x1acc253801b0a82 0x112a04dc00714c6 0x296c563854b089e) (w 0x205c7a287bf176a 0x22401980a91a56 0x49c4a889a10136 0x1cec54f8739141a)) (q (w 0x1ddc1eb82bb0f6e 0x4247d5815f13e2 0x22cc4cd81170a7a 0x34c3728d37070a) (w 0x1b472683551faa 0x6c2a08a630002 0x4720afc0210056 0x57c40283030222))) (q (q (w 0x15040848fab0006 0xd541df84a70036 0x298c06988b31336 0x1b94000806d1c9a) (w 0x37c40b41099faa 0x20141ce8263039e 0x14f408488ed1552 0x22cc4cd8951022e)) (q (w 0xe141aa83bf01a6 0x1b45318d371c9a 0x3f5437280210002 0x3342000c4a70056) (w 0x3b0c29e8f451a16 0x31841438f1315ba 0x2fe40a880031c86 0x1a3c3ec86950d4a)))))) (q (q (q (q (q (w 0x393475c84e307f2 0x1b945808aa9116a 0x129c00d854115e2 0x1c41c2802b1a6e) (w 0x298c79d83b50732 0x1b60008ffb1faa 0x12ac7d58d990239 0x205c7048a21093e)) (q (w 0x1a540e681c91e8a 0x1acc2d986fb1bf6 0x3d12069ca63076a 0x37ec0ec869516aa) (w 0x2e5a06fca63076a 0x2145aa81098d2a 0x37c76186fb1e8a 0x42c0d08739141a))) (q (q (w 0xd4c0698e4d09ae 0x1c453184a70a7a 0x7440e2812c81a7 0x1504036800701a6) (w 0x3cec0158d370036 0x47fd83b50732 0x135a036ca631faa 0x2b72069c1d1038a)) (q (w 0xc7218c61050e 0x1f643528bf902a2 0x1f4427183f90d1e 0x2bc43728f5b01a6) (w 0x1c4253801b0a82 0x298c79d83b50732 0x3d12069c95f1faa 0x31845aa8f131d86)))) (q (q (q (w 0x2fe439c8003141a 0x1a3c3ec81a10d2a 0x138c4c983f90216 0x150405f87d11c9a) (w 0xac69b84a70036 0x3cec1da839900e2 0x34c29e8fd514c6 0x47fd806d0dbe)) (q (w 0x3d142a88bb4817f 0x135c0ea81d9103e 0x2e440df40df9c9a 0xce47a2881f023a) (w 0x37c2d981cd0392 0x3eac12e8ef502ea 0x89416b81131c86 0xe641438131197a))) (q (q (w 0x1b7c069853d06a6 0x3cec05f8d3700da 0x3fec5318fd5076a 0xac00d85410002) (w 0x37e1c08aec817f 0x2e5c63086a5017d 0x37c65e81130006 0xed403686df01a6)) (q (w 0x3f542538a631ff6 0x1acc015801b0a82 0xc04a40018002 0x195c59f811d1f56) (w 0x18243be8e4d1c46 0x3fec12783d31f42 0x129c1d083b502c6 0x1b61a487d914c6))))) (q (q (q (q (w 0x1b47d385a51b09 0x159c58b853d100a 0x147c2908cb10abe 0x1f640dc8b191e6a) (w 0x2c3434e8a8707de 0x45318d3706ae 0x15045788fd507e6 0x6253802b0036)) (q (w 0x2036c42f0a79 0x3aa05fca631416 0x14b434a86070c1a 0x38c0dd80950d26) (w 0x27414d8e4d042e 0x40ae811d0cba 0xc1de8c3f04c6 0x15044028fab0df6))) (q (q (w 0x1ddc50c84a70036 0x841e9877d167e 0x2fc1da8ffb0742 0x6204acfd514c6) (w 0x1a3410e869512ae 0x2545d68e231546 0xed47fd8d370042 0x1bec131800d0022)) (q (w 0x129c01588051f56 0x667ea8a63017e 0x18f408e838b1e89 0x2f6c6168e230abe) (w 0x641ab8b0d0d3a 0xe847d580030df6 0x3c40283b51ff6 0x129c00d854115e2)))) (q (q (q (w 0x2fc7ea83bd0772 0x194c08e400f94c6 0x87403c86fb0586 0x1d40078ba51546) (w 0x6c2a08263187e 0xef41d0802b1a6e 0x298c05f83b51ff6 0x5741cf88051faa)) (q (w 0x5746468a630002 0x3e7ea8a630002 0x27c1a7841114f9 0x947d58e4d0a7a) (w 0x3c2d585b10b66 0x34dc00d8541100a 0xed47fd83a10056 0x3e7ea8a63017e))) (q (q (w 0x14a433a86eb0d1d 0x1be458f82db0c3e 0x1ddc3cb83888033 0x1f8a03cc77f152e) (w 0x1a5437585bf0926 0x1f64563868d0302 0x474141801906ae 0x3fec69b882f00f2)) (q (w 0x3c1cf8125076a 0x129c1de83b902ba 0x3eac2d58f450df2 0x266c4a788b30b62) (w 0x16cc726816512a2 0xd54015801b0a82 0x3f5453180bf077e 0x2a5c3bb89f10002))))))) (q (q (q (q (q (q (w 0xab440b40198efe 0x2240cd808f066a 0xe7c0928d370032 0xef41dc815d001e) (w 0x16c47d586f9094e 0x15042d98e4d02ca 0xefc1aa802b0036 0x47ea8a63017e)) (q (w 0x414a00cc777156a 0xd3c1ab853d0ace 0x6c2a084a706a2 0xee41de802b1a6e) (w 0x298c05f83b51ff6 0x641e940799faa 0xed47fd83a100f2 0x667ea8a63017e))) (q (q (w 0x1a540978e050df5 0xd5c010853b156e 0xe7c138801906c2 0xef4007800102ba) (w 0xed47fd83a1094e 0x1e67ea8a63017e 0x1e6c04d82a70df5 0x841e9877b141a)) (q (w 0xe7c138836106ae 0xef4007800102ba 0x2fc1da8ffb0742 0x1e42828fd514c6) (w 0x6400d8541094e 0x1a4c04087d8812b 0x141404a81f709c6 0xf4c3bd8a0d00f2)))) (q (q (q (w 0x641b083570042 0x3fec007839f04e2 0x2fc1d083bd076a 0x6c2a08fd514c6) (w 0x6000815d094e 0x3e73c83390c99 0x1bba00cc15d17a1 0x179c2f289c10006)) (q (w 0x11f40d789848043 0xc14531407984f6 0x206253802b8056 0x1f61da8ae500f9) (w 0x205c4d1856b133d 0x196c7c64095930a 0xe440d18a688137 0x1de22a807702ba))) (q (q (w 0x1d3c23f83e30e01 0x7b4011822114ce 0x5bc06e85090586 0x28643cb82290346) (w 0x16cc726402393e2 0x2fe5bd813c813b 0x190c53683f3080d 0x105c21082751cfa)) (q (w 0x2c7c113867510fe 0x34e37c861f05b6 0x56a06ec1390a69 0xb40198039033a) (w 0x3772016c1270a6a 0x9c437c874b1f22 0x56c0ed805281bf 0x3ae6418fd480a7))))) (q (q (q (q (w 0x5d412c8b2d028d 0x3fc3024111844e 0x393c321813d0c3e 0x4247fd40ff8df2) (w 0x12740f88a21022f 0x3eac69b83530aa2 0x49629e8357023a 0x492096c3bf11d9)) (q (w 0x4c618280850b62 0x4c463d80ff080d 0x3f542f180eb010a 0xfb41f4815681ff) (w 0x3ac2d580ff07ea 0x16cc18483050272 0x4c6360853481ff 0xfb41f48279025e))) (q (q (w 0x4c434541518df2 0x147c34386cc8263 0x35ec3b9837b0262 0x17ec09e86f90c06) (w 0xc1409c81510bc6 0x78a098c5b30612 0x1b0c0f28cdb0092 0x32ac3b982e68093)) (q (w 0x1494294868b0092 0x54453685710262 0x4e407f85fb027a 0x178c2d585b30df2) (w 0x79a024c309060a 0x3f5207fc57109ce 0x1dcc07f413180a2 0x4c41f68a6d01ff)))) (q (q (q (w 0x16cc37c85fb027a 0x16ac02480250bc6 0x1be400880fe8263 0x4f42d580250b66) (w 0x30cc7278a4281ff 0x3fc53683f507d2 0x178c04286f9027a 0x9408881310092)) (q (w 0x1262d586f90092 0x4460ba82591ac1 0x178c012827101fe 0xc242d580491172) (w 0x24d41a780d681ff 0x11fa06bc9550ee6 0x35ec04f84090086 0x2a7c3bb80d7100a))) (q (q (w 0x2bfc0d0873b13e2 0x1be409e857104de 0x22e42d889730bc6 0x3fc41f810b0612) (w 0x124445830511fe 0x442021c5ab0b66 0x1db438885d104e2 0x17ec4da83530666)) (q (w 0x3fc41f810b0086 0x222c4b988ff1172 0x16ac2d985b10092 0x10e184830505ee) (w 0x42c17b8ad11ec1 0x20c1dd81968093 0x6846d7886102ba 0x1db43888a7d10d6)))))) (q (q (q (q (q (w 0x42c024897111a2 0x85c04285b30b62 0xc1469b86f90c16 0xc2407581010a7a) (w 0x182c2f1822d027a 0x9440286f90842 0x39342d5804311d2 0x34a437a40438b66)) (q (w 0x20e7ea8049877a 0x180c3058253112e 0x1be402186930a52 0x10e53185e3010a) (w 0x35e28784730205 0x3fe27183090d25 0x2f2098c24d184d 0x11ca0a8c007001a))) (q (q (w 0x26a2074c10101d2 0x92c48f41019ce2 0x223a0abccdb05c6 0x10da0afc1910312) (w 0x4a62d580250252 0x4f20b0c2d903d1 0x2c347d38c2d051a 0x5be43788f082cf)) (q (w 0x5d637a8b9907bd 0x1440b3851f17b5 0x3f5401080850d3a 0x345a0cdc5b10cfa) (w 0x6be47988351b9a 0x3eac69b809f1139 0x2de20d7c1af0a7a 0x6c629e8d370216)))) (q (q (q (w 0x6e630c809d1ff6 0x37cc0ad804d03cd 0xe3c08181b9004a 0x2e5c17b83a1077e) (w 0x1be43468bd30de6 0x3ac04285ab0b66 0x66c53180ff1faa 0x11c031404d8a56)) (q (w 0x1a1c0004063844a 0x3ea449f404d809a 0x24bc49d8943106a 0xd4c7074103926a) (w 0x226441588951002 0x6e6445889110fa 0x27ec4fe8c091dc5 0x51462e41bf9442))) (q (q (w 0x6e40df89a7104a 0x277c5008a20828b 0x51680e8097028a 0x65644581951331) (w 0x190c3d58439099d 0x6fe1f486750cf2 0x11ac0128c6106f9 0x10e40668407033a)) (q (w 0x3361f486f909a2 0xe3c1be8df30049 0x73e37c86f518c2 0x940a9802d028d) (w 0x3f5401085ab0df2 0x1a4c53185b10cfa 0x54e37c8f84828f 0x1421383fb0c99))))) (q (q (q (q (w 0x26c4755819483af 0x78c3b2815d028a 0x51c1be80d51b5e 0x3ac04285ab019a) (w 0x1a545f5819b0086 0x20141f483490d16 0x3f5401086f9033a 0x16cc53185b10cfa)) (q (w 0x101c0ce847104e6 0x75c53684190066 0x16ac37c83e9037e 0x19f4010804301d6) (w 0x18f453186930b62 0x2fb447f40cd9faa 0x7540dc8daf028a 0x516082815d1d72))) (q (q (w 0x16cc0a282730735 0x10c53185b10b56 0xdf4402863d0692 0x2fb469b41458336) (w 0x19e43d58daf1c9a 0x49c2638805028a 0x3ac2d986f90016 0xbdc2d8867d0042)) (q (w 0x298c5f586950d26 0x1a2c7ea86eb0692 0x5160668535020a 0x1434451811b17d9) (w 0x842d981450f1a 0x3fc2d8867d1faa 0x298c5f5869305ee 0x33429a81050692)))) (q (q (q (w 0x1d2c01281388237 0x33429a811b000a 0x97412d81cf0dd6 0x16ac2d98255049e) (w 0x66c07f8fd5010a 0x2fac34586930412 0x5a2066ca63009a 0x1d2c73e83bf076a)) (q (w 0x17ba08dc0250df2 0x79a0a2ca6301fe 0xed4051c2b50146 0x46c06f824d077e) (w 0x49c0a2801104e2 0x16ac2d986f9004a 0x1345f58fd50086 0x6bc04e411b94c6))) (q (q (w 0x49e2d982f70b62 0x390c15b8619100a 0x66c3498fd50df2 0x4e40178035019a) (w 0x3fc0268beb0236 0x3d120a3c5b314c6 0x11242148195824a 0x3ac2d586f90cde)) (q (w 0x298c2d8867d0042 0x3f5437a80430336 0xa4005852f010a 0x3fc5f5811b0272) (w 0x1340a3825914c6 0x186409340298b66 0x20140148127876a 0x1345f586931faa)))))))) (q (q (q (q (q (q (q (w 0xa608d819b14c6 0x582055c1250155 0xbc0a380290e3e 0x16cc08d8139006a) (w 0x19f47ea80210b56 0x1345f580ff0b62 0x65c055402994c6 0xae416c8395012e)) (q (w 0x11c401c80331efa 0x8240eb864d14da 0x186437a86f907d2 0x101c31581be8157) (w 0x46e1f4864305b6 0x2ac09ccdd507bd 0xfa437c86f50236 0x20d4187870e8157))) (q (q (w 0x186431b81b11286 0xe841df83b5013a 0x2142d585b30156 0x16c433e8fd50042) (w 0x1a5434982f701fe 0x66c5318beb0d16 0xa429a80cd0086 0x2ae07580e9009a)) (q (w 0x393468b809f1f55 0x3a630c853d1a6e 0x3a41ef82eb0329 0x16c40558805024e) (w 0x3f5404285ab0b66 0x298c5f5869305ee 0x2ae02680cd0336 0xcea093ce850271)))) (q (q (q (w 0x34dc08e8351203a 0x4e67fd8f4506ae 0xcc15b82bb05b2 0x46c0eb8a6d0072) (w 0x2fac10480850dea 0x9409386f90086 0x14d41f485ab0156 0x1a4c34580cd0052)) (q (w 0x298c07f819b009a 0x16c433e8fd50042 0xb4213411b81d6 0x46c1df80d70876) (w 0xa429a80ab004a 0x1be4026868b019a 0x8402180eb0b56 0x298c2d8867d1faa))) (q (q (w 0x28c11281448053 0xed42d981690566 0x1a4c37c838f077e 0x3f5453180290a3e) (w 0x6c4081402d8b56 0x27430c84450ce6 0x16c437c8579142a 0xb4012404d8b56)) (q (w 0xe841da86eb009a 0x3f5402180eb0b56 0x298c5f5868b0336 0xa428f869305ee) (w 0x135c00880de805b 0x18c0a2404d82fa 0x9c429285270b56 0x147c5f5804d0736))))) (q (q (q (q (w 0x16cc02180ff0052 0x3b72031ca63005a 0x4e2051c20915ba 0x5540cb40ab8576) (w 0x2ac6ee8261072a 0x2a432184710c5e 0x11c112803b0ab6 0x18c64e81450016)) (q (w 0x10c2d585650146 0x66c33e80210dca 0x2fac34985250a4e 0xb437a80290a3e) (w 0x16c453180851faa 0xb6c59e40638df2 0x18c2bc83fb0c9a 0x66c07585ab0df2))) (q (q (w 0xb437a80290412 0x1932031c0851faa 0x1bd410486f9167a 0xfec0428fd5005a) (w 0x3ac03180250af2 0x28e01485ab0336 0x3a2055c2090c99 0xfec05180ab05d6)) (q (w 0x18c01288050af2 0x2fac17b802d0dea 0x16cc014851f0d26 0x3f5407580850b56) (w 0xa60cd8a630b62 0xbca009ce4f0025 0x12479d83ed0012 0x2647d86931f16)))) (q (q (q (w 0x4c0048d5d0279 0x201466d80e88013 0xbdc182813d06fe 0x2601280090002) (w 0x4f478e86ff065d 0x1bd4145823c8027 0x1241de826d060a 0x66c01480090026)) (q (w 0x3f540108a6301fe 0x16c437c867d0086 0x2604285ab0b66 0x2434281fd1fa9) (w 0x2147688083010a 0xa3461640138012 0x4c53140219f4e 0xa6217883e8027))) (q (q (w 0x127452886d31241 0x1b5c6d582c30dc2 0x1be4716402d8e66 0x1564133404385b2) (w 0xb0c01488fe80c7 0xa644589351362 0x3d140a6802d13b5 0x2240c98dae805b)) (q (w 0xf4c3bb8e4d0046 0x1bcc23583a10796 0x17a40168bbf0dde 0x14440c883ca8047) (w 0x8c43f81bf0de6 0x1494210820300b2 0x96c02e86090812 0x294402834904ba)))))) (q (q (q (q (q (w 0xd143428689060e 0x1be40988347179a 0x17841f780850b62 0x8ac196823f0412) (w 0x16ac00980090fb2 0xd644c040238b66 0x4741c582511072 0x1bbc379863d0742)) (q (w 0x1a147a2805d005a 0x39f41a08ca5100a 0x183430f825904ba 0x14bc31d8cc90c12) (w 0x4a411580230a4e 0x2142d585b10df2 0x243ec85b30026 0x42c22881b68047))) (q (q (w 0x1b3a016c93f106a 0x54c000405d8c46 0x89c1f78a630107 0x28e00487d90026) (w 0x474052c35103e1 0x3fec7a283571a6e 0xe62055cfab1faa 0x56c0c486890322)) (q (w 0x79c055853b0a6a 0x28c05e8421008e 0x39f46b082b71eb6 0x2142d585b10df2) (w 0x89c53180230b66 0x241f780130fb2 0x56c0af81e68147 0x182477a852f0a4a)))) (q (q (q (w 0x28c12c825705b2 0xfbc2d585b30df2 0x1f64009822714c6 0x49443840a38012) (w 0x96477a8fd5025a 0x298c01185b3010a 0xfbc00987d9044e 0x16c42d580a30012)) (q (w 0x14d434480008147 0xadc05e84211c66 0x16c437c80a31cfa 0x4c3ec82270b66) (w 0xb6404140a38012 0x4c3ec822714c6 0x2aa041c00907de 0x16c404180a30a76))) (q (q (w 0x20e01180850b56 0x39f477a8a6d0001 0x1be4041825504ba 0x4c1138a6307de) (w 0x3f52041c0090fb2 0x188c47285251632 0x243ec80130106 0x217c1a4805c8107)) (q (w 0x14ec3ce8a0714aa 0xb0c24e846908fa 0x245c58d88e280bb 0x236441a40a39346) (w 0x17423e888111e6 0x24f202ec0a3093a 0x22044798933005a 0x1b6161806c805b))))) (q (q (q (q (w 0x228448080611c29 0x274161806d11fa 0xa401685b1093a 0xf8408e85b30b56) (w 0x243ec801300ba 0x20c01288050052 0xa62d985ab0046 0x25f441c82c3085d)) (q (w 0xa444288f9125e 0x16ac01280230b62 0xa62d98083100a 0x3eac016c09f0139) (w 0x20c40280290b62 0x34c01688048053 0x1f641f785e10052 0x32f2016c0130012))) (q (q (w 0xefc633805d8d0a 0xe3c043807680c3 0x1bcc65689f11432 0x10843428a6d0eee) (w 0x3cd4304800110be 0x1be415d8255049a 0x947ea80610c3e 0x21410480230b56)) (q (w 0x34c2d985b10182 0x1f641f785e10052 0x372030c0130012 0x8b400086890612) (w 0x6fc20386091c22 0x19e433a84d30c86 0x187c2d886f900c2 0x16ac0128fd50b66)))) (q (q (q (w 0x178401480d30046 0x2400987d907de 0x186417b81ae80c3 0xd74203806307e6) (w 0x3fec03082ed0992 0x16c4016809d1faa 0x34c01288050046 0x1f641f785e10052)) (q (w 0x16cc2d580130012 0x4e2d88fab14c6 0x8e5cb83b500b9 0x2145cb86850001) (w 0x2653180090026 0x2dec00040139faa 0x4e7ea8013010a 0x237a014c3010001))) (q (q (w 0x32b45d7402d85b6 0x2a8a02ecac11ca6 0x85c306860f0c0e 0x2ad450683310d7e) (w 0xd5c1e9842b0ef6 0x157c29085610c32 0x3fec61183a10a76 0x2e5c5df86ef0de6)) (q (w 0x47469b800105ee 0x283c47340619faa 0x26e449c83530cb6 0x3ec037820d0422) (w 0x17245d780310a7a 0x14ec2af85210ac2 0x167c08e8d3707da 0x35fc55140319faa))))))) (q (q (q (q (q (q (w 0xd5a031c217043a 0x8ec22083490d9a 0x417b8ffb0586 0x734401846480db) (w 0x2ab42598c8f082a 0x2f247a08ae51c4e 0x1a24018806300da 0xc00983ed0d0e)) (q (w 0xc042d0859f0b3a 0xac69b8a630002 0x1abc2984031823a 0x2d7a036c5130c3a) (w 0x3f543f4842b022e 0x41828d3706a6 0x18203bca63094e 0xc14025868700ba))) (q (q (w 0x41808fd50012 0x207202ec4a714c6 0x2c5c0a082cd0126 0xf5c3218aab023a) (w 0x1fcc1d08a070dea 0x1a2c34a86bb156e 0x3b0c7fd80e300ba 0x42c72681cb039a)) (q (w 0x1dc55a8333020a 0x14ec180800905ee 0x158429e83530aae 0x129c00083051a6e) (w 0x15742af835714c6 0x1860258baf1faa 0x201403786530061 0x44c259806d082a)))) (q (q (q (w 0xc2cf859d155a 0x418080090096 0x1847ea84a714c6 0x4145bc403190b6) (w 0xe84299835100db 0x1bd43438ffb06ae 0xbdc3778c61185a 0x2401883051a6e)) (q (w 0x129c53180010602 0x1be42d80611faa 0x101c1098bad00fd 0xa8c2e785310872) (w 0x172041c3010012 0x11ac04184e10d12 0x18401885cf00de 0xc047ea80090096))) (q (q (w 0x216c2538a630002 0x1764eb8b488063 0x2ad41988061843a 0xd5c1a883d30eee) (w 0xe8419c8219100a 0x1bcc5df8c7b1ff6 0x1a1c3448407172e 0x2417b804b09c2)) (q (w 0xc1469b83011faa 0x216c53184a70002 0x20e1a88b7880df 0x3f541d083b51ff6) (w 0x41828d3705ee 0x3a22042ca63094e 0x3d840d0880502ba 0x2d5429e8c571c9a))))) (q (q (q (q (w 0x1db455a87110fd2 0x303c1828d370096 0x1a2c34a84151f56 0xd5c04284170fb2) (w 0x414298843d1632 0xc047ea80090a66 0x3d142538a630002 0x19ac32e40878062)) (q (w 0x3fec37d800f1c86 0x34dc7ea834906a2 0x298c2538001060a 0x3c0438332801f) (w 0x2c641ab80850dea 0xbdc20b8415087a 0x14cc08283051a6e 0x3f54004806f0a62))) (q (q (w 0x129c53180010602 0x320c09b87d88127 0x1bc2988093080e 0xc047ea80090096) (w 0x216c2538a630002 0x14cc082808480df 0x1bbc616868706ae 0x41808fd50012)) (q (w 0x3eaa049c4a714c6 0x2c5c32b88050716 0x41808fd50012 0xc47a284a714c6) (w 0x19740318804813b 0x129c00083051a6e 0x37c40ad40a394c6 0x109c0928033008e)))) (q (q (q (w 0x29c404e80a30226 0x14dc3bb8689156a 0xd4408283d30a66 0x4745ed8357010a) (w 0x24c31e86430dd6 0x3fec37d88ad027a 0xed41c783bf077a 0x3f5400482f70742)) (q (w 0x41828d370602 0x3d1442d8a63094e 0x1bc20083fb0062 0x1f245978aa2810b) (w 0x201403183370ed6 0x34dc17b82130226 0x10242998105060a 0xc047ea80090a62))) (q (q (w 0x24e2538a630002 0x3fec29e837302e9 0x2cfc3f48c1916aa 0xc1469b876b156a) (w 0x3e9c1ab8a630002 0x18f43798695094e 0x27624e8fd50dea 0x315c3ee82851c99)) (q (w 0xd4c7fd853d02ea 0x274199834906a2 0x29144028fab093a 0x4f40828093162e) (w 0x190c3248533023a 0x1a1c342846708d6 0x3e9c37986f506ae 0xbdc03783fb010a)))))) (q (q (q (q (q (w 0x34dc1808fd50012 0x298c2538001060a 0x1be0188f4510b6 0x2163ec8689188d) (w 0x8ba04ec4e90571 0x9c453680b9083a 0x24184804b013a 0x298c00083011faa)) (q (w 0x44c00140ab894e 0x2437d40bd894e 0x298c00083011faa 0x3fea066c4a70183) (w 0x101c1a8846d1e82 0x2ba4343841506ae 0x4141a485330a6e 0xbdc02583370662))) (q (q (w 0xc1469b83010012 0x214641885b14c6 0x3f54000806f0006 0x24c1ab40d3894e) (w 0x11b47a08e250d0e 0x195c000808507f6 0x1bc0018653023a 0x298c7ea83b5094e)) (q (w 0x68471380188127 0x39340828f4115c6 0x21c0e085370d0e 0x24c20385a7082a) (w 0xc04004804b076a 0x320c018885b14c6 0x194c7ea8001010a 0x129c0378003019a)))) (q (q (q (w 0x66069876d0e22 0xd441a48ae906ad 0x3f5400c8ffb0476 0x41828d3705ee) (w 0x47405e880514c6 0x1bc00180cd0ca6 0x196c0554019894e 0x6410b8063100a)) (q (w 0x34dc0378003010a 0x298c2538001060a 0xe847ab853c8033 0x2941ab8fa70ace) (w 0x41828d371faa 0x281c253800314c6 0x6429d859b0f82 0x18e0188f451f56))) (q (q (w 0x5d434e81590249 0x18c7fd8b97076a 0x3f542cd87bb167e 0x14ec5318001060a) (w 0x127425380030032 0xc47a28655023a 0x194402e406f9f56 0x87400c8159024a)) (q (w 0xc1469b806f100a 0x3e9c53180311e8a 0x3f5400180cd0002 0x1ef40ba405d894e) (w 0x19ac08e849d0b36 0x6429d805d1c86 0x298c0188f451f56 0xc7ea80cd0dea))))) (q (q (q (q (w 0x18469b405d894e 0x298c2538001060a 0x3fec1da805c80c3 0x1845d6811d00c6) (w 0x3f54004806f100a 0x129c53180010602 0x1f64051405d819a 0x17432b865b0ca6)) (q (w 0x33cc1ef405d819a 0x1b1c51182bb0fe6 0x1bcc1ab863d0d2a 0xbdc7ea8fa70dea) (w 0x129c00083051a6e 0x1d9c198406f94c6 0xc1469b82f70692 0x161c53184a70002))) (q (q (w 0xd5a042c11d00de 0x390c66f88c119e2 0x298c0378587010a 0x2a8c08e84a71faa) (w 0xd5c2b3853c80df 0x3fec11d8351069e 0x41828d3705ee 0x17400c8a63094e)) (q (w 0x298c1da806e810b 0x196c402406f9faa 0x3fec0428063010f 0x56459f817480c7) (w 0x3e9c2e081250f76 0x195c7d58003093a 0x47403183b500de 0x298c0008fd5060a)))) (q (q (q (w 0x14ec0188f45094e 0x1da031c05d0032 0x3c29e8331156a 0x31841ab86430ab6) (w 0x34dc17b804b0dba 0x6429d885b060a 0x194c001865100ba 0xc047ea800900c6)) (q (w 0x3e2538a630002 0x29c41a88ab50855 0xd5c2b1818480df 0xc0078ffb00de) (w 0x18c71186531906 0xc1469b8fd505ee 0x14ec53184a70002 0x2437d805d0032))) (q (q (w 0x298c00083011faa 0x10240c54009894e 0xa544be400f8eda 0x18e112880480bb) (w 0x1464482810f1085 0x2d401d406f9942 0x38fc4c04085823e 0x24e333849d12f2)) (q (w 0x28e068827314a5 0x2961df8eeb1191 0x241a055c2af0735 0x242442b8809137e) (w 0x336002822e817b 0x34dc1ab80610881 0x264c48140d185ee 0xe6c401839681a7))))))))) (q (q (q (q (q (q (q (w 0x152406c851a81af 0x21f40f5882b110e 0x37e3108aac81bb 0x2071c69d17b5) (w 0x19f425340e985ee 0x3fe321813a81d7 0x2040ef828b1d21 0x1cda081c5c50dea)) (q (w 0x38c076411385d6 0x3c743a38396822f 0xe14560832f017e 0x2b0408b84a68237) (w 0x171c2e28a631972 0xbdc08a8082822f 0x469b83570a82 0x129c1d08e4d0056))) (q (q (w 0x3fec2d581170b5e 0xf7a015ca63076a 0x201416b871f049e 0x22f2092c089013e) (w 0x1c7c3a582f702a2 0xf7c1a4824f17da 0x16b40f082d703b2 0x1bcc352811b1582)) (q (w 0x171453184a70056 0x16ac2a081150b5e 0x18140308f5e824f 0x1be415d8259049a) (w 0x4a62d58541022a 0x4a41ef834917d9 0x8c65e880505ee 0x46c5608125024e)))) (q (q (q (w 0x129c01586f30d4a 0x4542d785c514c6 0x4ea011c5ab0a82 0x3932092c64305d6) (w 0x8e36d85af0046 0x23f447b81250179 0x2b0437c802310fa 0x78404086a30dea)) (q (w 0xac37986a50236 0x16bc2e28a63094e 0x28fa011c1d90db6 0x243205ec30501a6) (w 0x1da419940d3822a 0x27c1a88115053a 0x4964ec8893120e 0x61c42a83511801))) (q (q (w 0x27c36f89a711fa 0x2c5461e41279c9a 0x241c04f8351022a 0x150409389d91126) (w 0x241c1a88312824f 0x276444989bb1186 0x1b7c54f80948253 0x34dc08a81a70e76)) (q (w 0x2240948e4d0a82 0x93402682b902fe 0x20146ee811105b2 0xe1437c86db024e) (w 0x358c2d585410b5e 0xe6c0ae839705ee 0x20140938faa809b 0x134321813b005a))))) (q (q (q (q (w 0xe6c17b868502ba 0x1a8c37a86e5072e 0x1a9408d804b1ff6 0x1714560802b0de6) (w 0x129c01186f90b5a 0x16bc2d58a63022e 0x13625086fc805b 0x12c35180ff0de9)) (q (w 0xac37986a50236 0x129c37c85c51582 0x204ac5af14c6 0x44653180ff872a) (w 0x10c0fc4129805a 0x1e14444413184e2 0x4940ee86df0c32 0x16ac2a0811d0586))) (q (q (w 0x25209bc5af100a 0x1bcc352811b05da 0x171453184a70056 0x4dc36d41398b5e) (w 0x12c7fd81310272 0x171437986a50236 0x98c2d781170046 0xbdc2538d41005a)) (q (w 0x298c01581290732 0x61c388808a8263 0xa7436f87591112 0x150414882c1024a) (w 0x22c371825e8117 0xb6c04a408b9b5e 0xac37986a50236 0x16bc2e28a63094e)))) (q (q (q (w 0x1e40478e4c812b 0x13425087d30f2e 0x1b6c08e87170522 0x9c40fc8225012a) (w 0x1a14098808b100a 0x4a41cc8d4105ee 0x1bd431e802d04c6 0x1a9408d804b1ff6)) (q (w 0x16b42e2802b0de6 0x298c08b84a70046 0x131a011c5af0b56 0x2f405288c904aa) (w 0x8c1828a3f0146 0x1bcc352811b0096 0x16bc37c84a70056 0x122011ca630b8a))) (q (q (w 0x171453180230946 0x1be40258dde8057 0x298c1de86f50516 0x3fea016c0230b8a) (w 0x3e9c4028103024e 0x23bc2d585af0256 0x12417b8e4f0db6 0xef437a8fed02ba)) (q (w 0xb453180230b8a 0x1d2439240238056 0xc5401f80fd0826 0x1ca40a4814b09e2) (w 0x694636873901ca 0x1ca40a5402b8a92 0x6940158739003a 0xd4c2a4810b1a2e)))))) (q (q (q (q (q (w 0xa601484a68057 0x38c7b3832701d9 0x34da016cfa715d2 0xfe2a08e4d2006) (w 0x12647f90031115 0xc2c1cd815d007d 0x1cea01fc34905ee 0xb7424f808f078a)) (q (w 0x354c01c80cc809b 0x1e62da80bb0572 0xb2045c48d020d 0x4c253402d8042) (w 0x28e1d78d58812b 0x1e8457485692069 0x5c25340a58d3a 0x20840468894802f))) (q (q (w 0x205c4708800817b 0x3bc1ed40cd902a 0xc145f58f8f01e6 0x269c14c889881db) (w 0x3ce4ca89b51096 0x3f625383050001 0x40e00280b30e69 0x248a083c31914a9)) (q (w 0x291a08bc49317e2 0x17dc298411b806a 0xff4456843a824b 0x20fc51789b4824f) (w 0x34342df412991fe 0x4c605987c28257 0x42c66883531801 0x4de16283c68217)))) (q (q (q (w 0x2c6209cc54906c5 0x1f3206fc02d01be 0x2b8a09dc7d30f6e 0x29b457941419dee) (w 0x37720a2c1ab016a 0x13b20a3c3b501fe 0x23fa0a6c64d07f6 0x128437d8a210046)) (q (w 0x20457189090d2a 0x5461da83df0692 0x2c7c591840d04d1 0x399c486880902a2) (w 0x40f457282771a2e 0xd24060854105ee 0x54604083b507be 0x1e9c28d86090909))) (q (q (w 0x21f42a483330eda 0x97c81e81511132 0x9747168fef0066 0x2bcc43b82f714da) (w 0xd2404482ab028e 0x9dc2a08ddd04e2 0xed41ef8ae50ee6 0xce060808103d6)) (q (w 0xe5403e86a50195 0xed45728265049e 0xadc0a28032828f 0x37740608271028e) (w 0xce1da83df0ee6 0x1034060c0dd1131 0x2b7c40440dd8a82 0x2a406e8d171cce))))) (q (q (q (q (w 0x7ac81e826904be 0x6ac03582f714da 0xabc055839702ba 0x19f41c285410112) (w 0x108a035c6590cb6 0x318401d864d07f6 0xe541fc82a10406 0x2a664d807d076a)) (q (w 0x40f468b8e671645 0x23c47c40ab8a82 0x23c4c040dd9012 0x3b8c3ea408f904a) (w 0x146c737808f09de 0x1db455a87a70fd2 0x150405580dd187a 0x1a4060808103d6))) (q (q (w 0x29b401d84090846 0x30c0548af305ee 0x2041a4867d070a 0x1a7434a86e515ba) (w 0x1f412d824f15c6 0xee1da83df1936 0x2b62034c0a90375 0x4147a28a210b86)) (q (w 0x39bc491809700d2 0x9c401d81cd0392 0x93c12d806b0562 0x2b8c03e86950d3a) (w 0xd24372854115ba 0x196c37c83b507be 0x19643f38c9b0caa 0x1e2c028403b8102)))) (q (q (q (w 0x1a1c5cb40699f4e 0x71401f406b8f16 0x2f441cb80690702 0x1f9c01d826d08c2) (w 0xee1da83df0102 0xec3b98add0065 0xce1da83df0dca 0x1ce42f58a0d0d79)) (q (w 0x220c0cf8ac50dce 0x2240d5895b0d2a 0xe5415b85390196 0x25a41f48349028e) (w 0x14400580111cd6 0x43c00a83ef07da 0xf7c3728add106e 0xcc47b8541076a))) (q (q (w 0x4f201dc15d0102 0xfe1cb8df30146 0x1fec206849f15b5 0x70470b894912aa) (w 0x345c441864f039a 0x2bcc044895b05ee 0x51c01d82b70a72 0x20dc735810f007e)) (q (w 0xd2457286e515ba 0xfa400583b507be 0x150447b80150022 0xfbc1f680510102) (w 0x400c441403b8066 0xe5c0e2815d05ee 0x824136838110ee 0xfe04088f70692))))))) (q (q (q (q (q (q (w 0x1a542068acd1445 0x4bc4ad894912c6 0x196432d8655021e 0x2b7401d88371cd6) (w 0x23dc0288969007e 0x2c1f68011002a 0x15041ef803307de 0xed457286e50102)) (q (w 0xb44601807c8017 0xed400582df05ae 0x4dc40b400b894e 0x3a42019c8891346) (w 0x20453f82810d3a 0x42c1ab403b876a 0xfe29e8d371c9a 0x37c3ec40698d3a))) (q (q (w 0x172c03480fb00a2 0xbdc0ae808115ca 0x4403f84e5072e 0xed46b181d902fa) (w 0x1a6253803b17a2 0x31847d389371d21 0x1fe10483b50102 0x2c25381e100d2)) (q (w 0x1b741c08ce080d3 0x73404081df00d2 0x2434801889880d3 0x68a047c0490232) (w 0x400c525809797ba 0x1aec7278a3b0fe6 0x23c2a185871442 0x2c2a080e90092)))) (q (q (q (w 0xd240ed81c500d2 0x371a047c08106ee 0x23fc40c888b011a 0xbdc63085870232) (w 0x5746478af3050e 0x20140348541011e 0xd240ed81c50016 0x400c04b408f8102)) (q (w 0x200467388948147 0x1f0452580a3154a 0x57402482fd0a86 0x18f42c382f717a2) (w 0x2e5c66c80cb14fe 0x150404786951e82 0x201403484a7076a 0x76c0e2800b0102))) (q (q (w 0x2eb44ef408f8692 0x3d0c1318f3908ee 0xbdc3868757072e 0x6945f687390e76) (w 0x22644128115011a 0xd241bb808f121a 0x1a401283b50a82 0x7140058081100a)) (q (w 0x408c4da408f83b6 0x195c0ab40a3904a 0x45419b87831b36 0x23fc40c89af1362) (w 0x1c343db80a305fa 0x28e040873913e2 0x2040518c21012d 0x195c4b24097900a))))) (q (q (q (q (w 0x339c50c88910c72 0x4ac2a1813b0c1e 0x222c44c8a3b1126 0x1bec04b8801112a) (w 0x3184712815d0b0e 0xaec140828b17a2 0x2bb472180e705ee 0x20140e281db011e)) (q (w 0x2c1da8541004a 0x34da047c069094e 0x3d1408c853d06a6 0x161c04bc69506ae) (w 0xa2c03f86f11c4a 0x150472180e705c6 0x23c034800b0102 0x15a03fc3b5094e))) (q (q (w 0x20ec0fd85fd0bfe 0x5ec0d581a90df6 0x358c10481c9035a 0x2fba02bcbd1031a) (w 0x124c26686fb1932 0x15458c80d50bea 0x20ec26b88030a0e 0xa3c2c383dd1b0a)) (q (w 0x78c0f58e250c92 0x1a743ec8057031a 0x1b747d3806b00a2 0x574104820f06fe) (w 0xe5c03f806917a2 0xed4253808f0076 0x1f6402b80490102 0xd241bf8fa700a2)))) (q (q (q (w 0x57403582f700fe 0x23c01d8bd1072e 0x83c10484a700d2 0xee1da80810a82) (w 0xec1da869d15c5 0x15625380498dba 0x15e1ba8b4b17d9 0x209443a80271039)) (q (w 0x1a605e808d0ffa 0x3ce410e83531085 0x15e0348a8300ae 0x225444c803d1121) (w 0x2aba01ec82b10fa 0x1ce41ef821d0e1a 0x15c0d282bb11b6 0x15e040803d00d2))) (q (q (w 0x1994034c6950f9d 0x1cec5068b3f0d6e 0x69430782c50e72 0x24344048909120a) (w 0xf402b8e6717ba 0x15040e6880503d6 0x20402a800b076a 0x10346cc88f880d7)) (q (w 0x2f7441889051646 0x8c02a85411cce 0x1fe040800b00d6 0x1ce4131870d11e9) (w 0x23e10e81a502e2 0x21e4247800f0669 0x12e46d7808d0ca6 0x8740478089048e)))))) (q (q (q (q (q (w 0x2a617b8cbc8147 0x210c04683531a2e 0x1fc05189d1103a 0x15401d83b50a82) (w 0x2c402806b0046 0x393404081cd03d6 0x9a035c1e1039a 0x25e44c088391e4e)) (q (w 0x32a013c97d11f2 0x1fe25386a50602 0x26b44d8860f0251 0x23f2051c9b51b36) (w 0xcdc47e40ab8532 0x68428c85811692 0x1edc525876f1592 0xf405185bd0f82))) (q (q (w 0x1fa435d89a6817b 0x30f48018ab50afe 0x15c17483df0692 0x20c202bc081007a) (w 0x2e5c34a80570156 0xed417b80bd0b0e 0xec03f807d1cde 0xf40f5806b0146)) (q (w 0x150402a800b100a 0x5ac4d140578102 0x2e5c34a88eb01e6 0x1edc2de85870af6) (w 0x2f8c39c89f1141a 0x15c1cc815d0342 0x39bc1da81eb007a 0x1ac00588050146)))) (q (q (q (w 0xf6040854100aa 0x2dc0d580b11149 0xfdc233846b0912 0xed46308d090c9a) (w 0x2b8a02bc03b0016 0x15c2c38097812e 0x154035807f0076 0xf41da80810a82)) (q (w 0x87443c833480af 0x7240408e930956 0x2b243b787b7123a 0x2b6428d8a390f52) (w 0x28c73780570812 0x154035800b100a 0x7240e080810a82 0x43c48440bd807a))) (q (q (w 0x259c42140c1908e 0x2022065c84b0ffa 0x43c486890512ce 0x15ec40b40dd8196) (w 0x2a5c28b85bd14be 0x3743e987db1592 0x2f402b84090182 0x2c40280a31cde)) (q (w 0x2042a0805500d6 0x30202bc03d0392 0x1a404940bd81ba 0x24144e888db16be) (w 0x2b6402e840d0196 0x1ee459f8a0d017a 0x9c49185c10f76 0x28c01e81c900ae))))) (q (q (q (q (w 0x39bc0408541100a 0x9e005806b00aa 0x20e401ec6530765 0x1edc3cb8e3700af) (w 0x7ac0e487fd0b82 0x39bc01388051086 0x2042a0806b00aa 0x127c02b405d8016)) (q (w 0x72401387fd00ba 0x23e202ec08103d6 0xd9c02e4069807a 0x23fa02ec0810a82) (w 0x2042a0805d1726 0x104526405d80d6 0x323c38082630e32 0x23c0ae805b011a))) (q (q (w 0x25cc01e888b0dce 0x36c218801d081a 0x5240a5851b0a32 0x1db43ab872b0f4e) (w 0x20fc1a983350ed6 0x26b445b895311fe 0x20141da89b51b36 0x1ac02a8e6f004e)) (q (w 0x17400580810a82 0x18347d780cc803b 0x9c402821d145e 0x106005854100d6) (w 0xf7c12e823500f9 0x16e1da82ef1f5e 0x16c41280411039 0x9c02a803b0016)))) (q (q (w 0x2a5c0c085bc8083 0xcd4373876d01f2 0xd4c04c88610c22 0x25d404781d5145e) (w 0x25e44c089471156 0x1044428f271026 0x1547378805076a 0x2c040854100d6)) (w 0x20c01d00ba 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,178),(1,133605495595214),(4,215),(5,1139528366422450351),(7,1400728891425480726),(9,16309280983),(11,122058341539918),(12,1769687),(13,1458263),(14,76473044556775637373878368),(15,562165413741641321675455296180960576946210),(16,1139547611231649965),(17,16980386015),(18,123160269013145),(19,76473413563726250877870232),(20,1532085),(21,164713615011443249617939259378048704847886),(22,1139547611231650008),(24,1843415),(25,72541378996572870219743254),(29,1139528366422450349),(30,16174932127),(31,9150404802563738583066),(32,344403974969782097916014637385989467873296),(33,1004398935513636999),(34,2064570),(36,9335174031209274024123),(37,195),(38,31133418915283601272782865),(39,1071952929722081295),(40,1139547611231699154),(41,4381495708741934918596408827347078),(42,1139547609285271739),(43,1085454931571884056),(45,626470505296855544566585327761),(46,76473044556775637373878295),(47,123323051700608133906350132),(48,15435423783),(49,92919940833326),(50,9150427321111833264248),(51,1094507216642728117),(52,1085467576425365558),(53,76473044606326778549985432),(54,5571209477225171050546),(55,846820506821127387566534443087),(59,1855604000876593177),(60,71939572701689532458025119),(61,1099011914909606109),(62,9334921798841533825192),(63,1139528366422450357),(64,183),(65,4464404832802530803734),(66,59848285179034902077702279),(67,16040714286),(69,71939277558301695554011275),(71,465521975853646970280265039886),(74,1827031),(75,42041865998558595734524509800222130263),(77,932341891634380939),(78,589322027769149009063056818322),(82,5132066197314092988935067343012024),(84,846779545961201715),(85,6715051739826511667225),(86,67708074110142646372671631),(87,71939498824640145560690827),(95,9335079442970366541992),(97,963870386419859607),(98,68915671624570731549229206),(100,9298122867041077305433),(102,8265105202213756731408),(103,36573585126071831024336951),(104,74961887138134458060111919),(105,9150404781668655423511),(107,6936818038314202529935),(108,849264348114804446113095409689),(111,626472924476831506461273817282),(112,2515266406971510306941989988876316),(113,1139547611231617193),(115,1139543209829400749),(116,51),(117,115),(118,1094498968627798199),(121,9150593984534817210488),(122,9150454359204419666040),(123,8191286724913870004363),(126,1532087),(127,12550758555),(128,138546787246155),(129,8486434621845811880075),(131,34155733468823776118898735),(132,1139531664957333621),(134,10552654589738923278358),(136,1400987),(137,1085494517749522601),(139,75264487699076176057335889),(140,4464634536726975143992),(141,71939498950755777997029511),(142,1966192),(144,8892357570357997478059),(146,616567892562534070508934848722),(147,60755865068537200627622038),(150,76473524082046261934661766),(152,74961038556363733322481784),(154,1040445325188653191),(156,12618117929805699014681),(157,1020139064050529419523300655121),(159,963870386017198219),(160,76473708765688919074742444),(166,5030631864561628094587597047038104),(177,1139535512979595432),(179,626472924476817994562544238760),(182,102816619511962),(183,9150449853955188408377),(199,121508115734677),(206,589328374371474593181169139854),(218,15237447501882203758617),(245,963870386419859479),(247,1139540460714565787),(252,873796743799586950),(253,124804368777350),(254,9335151504415446753448),(257,873791246241448070),(258,873793445264703622),(259,9335174031211086225629),(266,71939498793112199188775054),(273,9335115465721481019580),(279,8191286722713302974602),(282,102816753819822),(284,1035927981531660455),(286,71939572589096243238879400),(289,1040450275608486038),(290,67103279127421206809239691),(313,95669055742090),(316,130857454854339),(332,436899197472727065),(366,1288072926217814033),(376,1071984270166507591),(381,5030631862747612108302154076405898),(382,1585333595798208599),(390,12322785372643577421855),(397,5030592226601097161536542526013470),(398,72544146395566073649102998),(405,1585388572990251095),(407,68915671611059932532818076),(412,16175055023),(414,932341891634372743),(426,1277980),(427,2031736),(429,136904701403248),(431,8191142586083341181063),(438,5132066197314019215469570044534936),(439,1085463729074946190),(442,1771099123350428106766),(453,34156139337725794375401519),(454,8892330556458291216526),(468,8191286724913870004366),(472,12618009843414642122777),(473,15973605535),(480,1085497266528452713),(483,1771099123350428106769),(498,188030850195478),(529,1035945575865450695),(530,963885233048445062),(533,124528694463666546408955960),(544,4464404830053416173606),(547,34156139337732942140547119),(553,2028466291749516073564784185065478),(555,13691871370),(558,8855446079355061403737),(560,846779546028318867),(562,8154397743114857177230),(564,4169401058206027399182),(571,11142342353119804121105),(580,936862535504150670),(581,70124486651089690659840030),(587,123314603015258981840576578),(589,1585320400987488281),(593,12550856883),(595,242),(600,9335174031210079502548),(607,8892357587952331268290),(609,39881383564149585715570954143646531598),(610,1139540460647653546),(613,1071984816164249742),(619,86871888846983),(626,117661972979858),(647,134702188167317),(657,14564352151),(670,1245208),(672,1753174),(682,67),(692,9187505493132019597506),(696,8412557569709195894923),(697,1117015867454570701),(710,1585335794821455960),(713,138553498763357),(721,15201080974476223193168),(733,60147306544628731920924694),(778,136905372786883),(780,1116998272919207993),(792,9335174022960654942376),(793,74962293209714411527602344),(794,1117024664621220008),(800,1080969473349263407),(803,8966144558197707735208),(806,131957301805228),(807,932341339932188702),(847,13624746122),(854,8892204445222357557421),(856,9298276039463032750258),(878,139104932995265),(883,2066283055127776673814),(898,2312442300355490579888528234397714),(900,15089733908562725388294),(902,3449143),(905,1072128615400135867293025615886),(906,1860017436120989718),(907,5030631862748276263157399928823974),(910,596759038729620380978912960567),(917,3514649),(923,1085494517749383337),(927,16624574905800796888285198),(931,1139514620849135674),(939,3481903),(941,34155733468823774910734358),(951,3547447),(954,80273610948709),(960,122608499933337),(969,1094498968627798197),(971,3383631),(976,626472924476817982466171535513),(979,3514711),(983,113643491624268673533354039),(985,39881383643388025501506792008601681967),(993,1116972981198831736),(994,3383655),(995,1040445325121503367),(996,3481959),(1003,1139547611030061237),(1004,1884387),(1011,16040878255),(1013,3088737),(1019,9334921798841869369497),(1026,1425454),(1029,73753441109525380510212277),(1037,13208332681419566997542),(1041,6973711525362110013470),(1046,59),(1053,123160135016604),(1063,130854837141657),(1064,74960116241692341310070841),(1069,229),(1070,1121530463137374361),(1073,1139544862250991787),(1082,8486322008206566809616),(1083,73450656103665879947215002),(1084,9150269686871960772624),(1099,1026919682631073959),(1102,2398324455051618361358),(1105,819735405792378934),(1106,73449401720558119835222150),(1112,11437274089914821189654),(1114,80273610948698),(1120,1139544862250991793),(1125,4169450593402942357552),(1142,73449401725068867697614982),(1146,93698687838172068329078806),(1149,1026919682966642856),(1157,1080995317645164591),(1162,10551893424772149927961),(1164,74960522092585459421347997),(1165,7158178969948368552070),(1169,1080987069696835665),(1184,932341341542989959),(1196,133605831188693),(1200,1855545173246148655),(1211,702640713217318928),(1215,1508772402132869200),(1221,8855473083357954695207),(1224,932353986262196362),(1264,1080949679992332315),(1269,1026942225639678146),(1270,8781650092015966339210),(1272,3383583),(1283,3547457),(1286,3449209),(1292,3383599),(1297,13872496542763753201752),(1301,16644522104),(1310,1099011912291958931),(1312,3579064711049407315990),(1317,3547423),(1318,11142297321521979711530),(1321,1094478076094898346),(1322,1441214007528063023),(1325,12322861933837510909966),(1327,1585329197751664657),(1329,186),(1334,8965991420966902775942),(1336,11437526296992653131814),(1347,1139547611231568050),(1349,2398346971950243561486),(1355,3514721),(1358,97318457401482),(1359,3481935),(1361,1884262),(1366,9335079445721964413122),(1370,3383607),(1371,4464634531777360658488),(1373,2398328961401300058134),(1374,1544765462205054998),(1377,3449175),(1378,3247018808627060531226),(1380,3383639),(1381,3088727),(1383,10588822942266880737311),(1388,3579064714900986707990),(1393,1139544862250991788),(1394,16980418748),(1401,1139516821147631770),(1406,1080963428250927248),(1409,8191196638075298168971),(1412,932341340804694166),(1414,1139547611231699122),(1415,2398346971951317434382),(1416,15503990991),(1419,15503966383),(1420,1139547611231748312),(1423,1085494517078286505),(1424,1035945575462789254),(1425,3247018808625449869326),(1429,1134992875118403645),(1430,130857387450534),(1434,9335169526511208620205),(1439,3481969),(1452,71938724056882700748931207),(1455,13872496542762075086873),(1460,15436062822),(1464,1116999922856960055),(1467,34154552728568326877552662),(1473,1071960626908471438),(1478,1085497268072218825),(1482,1085491220020134095),(1489,13577366650333239574576),(1494,16175128798),(1497,16624574910307145563291670),(1503,1139544862251253964),(1518,6715398548333900587023),(1526,2066283061724846407694),(1533,932341341543014542),(1535,1950157048700657686),(1538,193528073035868),(1539,1288077325875011598),(1542,26296534923594534450774047),(1546,1585329197751697487),(1552,1288077325875011610),(1554,2515308503280075497729613917339700),(1558,1139547611231781084),(1561,138555110088899),(1566,11437373169657520209951),(1568,1139544312227045589),(1570,76473561164708137047490754),(1571,1040450275608510671),(1584,1139540462862344379),(1589,71938244396500788295458962),(1590,4464503924087350042638),(1595,9335079443521531822237),(1607,1139516821147566234),(1612,3579082725447916797974),(1614,846779546028187787),(1615,123616354638624696635285538),(1617,963870386016215063),(1622,1139544862318362829),(1624,9187505488733838868674),(1626,9187505488733100589209),(1630,846779546229653676),(1631,8929070911221921120426),(1644,1139544862318100653),(1654,15503966415),(1655,139104932954300),(1659,9187564043225576104141),(1662,1094477525197996179),(1663,1585333595798167632),(1665,1040449725315375251),(1668,76473708765688919074701484),(1686,16912924726),(1687,1116992773347090489),(1691,1490998),(1695,102816485294234),(1696,1094478076094660755),(1698,133605831155925),(1704,119311374639250),(1705,69520872399639044158505094),(1713,103366643761299),(1720,873796744135131270),(1728,1896045683048497174),(1740,16175055055),(1741,8486511180284925698087),(1751,927828394320977935),(1752,16913006656),(1753,16913268832),(1754,16913121358),(1757,16913399920),(1762,16913317990),(1764,16912728094),(1769,71939498851661743459262606),(1772,55012618834602977764950150),(1775,71938244450550581296488621),(1776,4827679007647792551463010193096734),(1781,824256600088977543),(1787,121510397894802),(1792,138548934877277),(1802,100952906816085069752877070),(1809,16175194339),(1816,100951135518820380163948558),(1817,1004399485672153223),(1819,100949106403997718168330257),(1825,1139516821147680944),(1830,1294366),(1831,1139543211641364653),(1833,596756016009306079611686912194),(1843,9150404799260976144438),(1844,1117024664621293736),(1847,1117015867252736089),(1849,7896134288640320413774),(1859,31133418919791602235465750),(1861,1008925627905581208),(1866,9298086833846011830353),(1872,9298194954321929101383),(1880,1116991675178483832),(1896,124806650757288),(1905,13872496542763753201720),(1934,1026919682631098536),(1939,8486430115490425069607),(1946,1139547611231748280),(1952,1139544861982597307),(1954,1835104),(1955,11437787536558037327910),(1959,1441214007528095791),(1968,1288072927291629590),(1970,2398328957001978265617),(1985,16913186902),(1991,1094498968627724434),(1993,6288136293114493781555763174891542),(2003,1139547611231649980),(2005,1687630),(2025,16913465464),(2026,252),(2032,16912613392),(2035,9150404794861318774800),(2045,1572928),(2047,136904835883177),(2049,3209985700644520189978),(2050,932341341543014539),(2060,9150233632238566301712),(2070,138550679789622),(2072,3210026235790281293849),(2073,16912678936),(2074,75264635291046463315312792),(2076,8781492448434943303822),(2077,34155364430346315352104985),(2078,450657932477955240280648253454)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574681 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x3932049c08f1c99 0x2c8a049c093011a 0x22444e8808d0056 0x31c0f1817f0126) (w 0x39bc40283b50082 0x2c2a0806b00aa 0x2a45f6402b80ba 0x22444e8809f06a6)) (q (w 0x3932020c805076a 0x146c3d48a4b122a 0xec0158041081a 0x1ac02a8e6f100a) (w 0xae02e800b0a82 0x2a7c19a8e3710f1 0x146c3d487a50ede 0x2602020c21d081a))) (q (q (w 0x422049c353007a 0x26042de86bb0b0e 0x2ad454b87e9007a 0x10404983350eda) (w 0x39bc0138805043a 0x2c2a0806b00aa 0xac0e4801d00ba 0x32f45ff87c08127)) (q (w 0xf44bc849f0b82 0x24c4e8881d06a6 0xec1da802b0392 0x1ac02a8e6f004e) (w 0xae00e805d0016 0x1740e4804100ad 0x20140158843003a 0x1ac02a8e6f004e)))) (q (q (q (w 0x1ff201ec00b0a82 0x27c046883900b6 0x210c01e882b011e 0x201401d83b50056) (w 0xae02e800b004e 0x20c401ec0ab10f9 0xac040801d0a82 0x103424f8ad88083)) (q (w 0x724404806900af 0x7401589050082 0x1ac737802700ba 0x7604080550a82) (w 0x9e00e86570765 0x32f4684832515c5 0x1504013803c8057 0x9e04088f91062))) (q (q (w 0x9c47f8b110039 0x23f2013c08111f2 0x1edc3cb84751c2a 0x73447f849f0b82) (w 0x24402a85411cce 0x9c005808111aa 0x228422988fc807b 0x106207840b1202)) (q (w 0x12840118bad1211 0x10452d847b11fe 0x2c8c636873b153e 0xf40f5887d05ba) (w 0x24342a08e67003a 0x2354048883100aa 0x2024013800b0102 0x44c03e403d8102))))) (q (q (q (q (w 0x17041ef8493046a 0x27c448487b705de 0x7ac43e8f610eb6 0xf40f081c911fe) (w 0x150473388d5004e 0xec00583b50102 0x146a013c01d00aa 0xccc3b687a705e2)) (q (w 0xf63288cbd05ee 0x1a14199800f0c0d 0x32f4571814105ee 0x93c12e803d0692) (w 0xed417483df0692 0xec03f807c801f 0x9c73781eb001e 0x15040058055003a))) (q (q (w 0x7840e4803b0102 0xd24127803c801f 0x1f4175861f07be 0x2c1da854100fe) (w 0x39bc00e80270076 0x43c29e403d80aa 0xf60138541007a 0x7401e80231759)) (q (w 0x2fb42a48898807b 0x125c7184041a07a 0xdd44468895110a 0x1041a48e430576) (w 0x147427584dd0e12 0x189430384090a36 0x1e743d48aad07ca 0x16410b81ed0436)))) (q (q (q (w 0x1cfc38980330022 0x2b942a0826304e6 0x2c446d781eb004e 0x20440281cd003a) (w 0x1a8c0a68c61001e 0xed4005802b15c6 0x15401d8023007a 0xe6c0ae803e803b)) (q (w 0xc94342807d003a 0xec1da8ae30056 0x2c0e6803d00aa 0xed465e82f70102) (w 0x16f200ec03b0016 0x2d7a015ca5f12ee 0x14f434a802b0fd6 0x2b8c7a28357023a))) (q (q (w 0xec1da8e4d0382 0x74737800f004e 0x14f2013c03d00aa 0x6944f880f300ee) (w 0x33404b808d0b0e 0x328c0cc8e6f0a82 0xf401d83b5100a 0x9c005808100aa)) (q (w 0xbd2007c00f003a 0x2041268239175a 0x1fdc3c081db1c86 0x76007800b0076) (w 0x9e007800b109d 0x15cc0ad84d70285 0xce571864d0a1e 0x2254445848b0635)))))) (q (q (q (q (q (w 0x366c6c0403d9122 0x68464c873911fe 0x50c01784650926 0xfe2c3815d020a) (w 0x1edc14f85bd1b35 0x68c39d89f10eae 0x14ec4f584650112 0x197401e803f02b6)) (q (w 0x161c0c786850c0e 0x15040198c610de2 0xaec40281d115ca 0x9c00e815d038a) (w 0x358c17a825704b2 0x32fc024839705ee 0x390c0058afd0102 0xec3fb81df03b6))) (q (q (w 0x130a00ec00f076a 0x366c40c8115011a 0x4064562403391fe 0x21d201fcbdd011a) (w 0x1d5c14f898b0276 0xfc0d1873b13e2 0x2014040803d0066 0x204a019ce430576)) (q (w 0xc344b9897d0276 0x68c39d89f1153e 0x122c234403d9246 0xf444a888b110a) (w 0x102401986571b5e 0x150465f8049003a 0x77c15d8081100a 0x2bf4013815d038a)))) (q (q (q (w 0xed40ed82f504b2 0x3c3fb8e430016 0x1c454e401d8076 0x1fdc721800b003a) (w 0x131200ec00f0076 0x19ac03e8cbd072a 0x5f2019c3b505d6 0xcc00e8011002a)) (q (w 0x71472181d1004e 0x3c005803b0fee 0x11dc50c813a8023 0x195c43a8bb2803b) (w 0x202408a83751b5e 0x242400e88fe804f 0x20401383c7022a 0x36bc32b8890803b))) (q (q (w 0x4ec50c829d149a 0x21f440088951116 0x201437d8081003a 0xbdc64782630576) (w 0x141c029401d95e6 0x142d3883b0286 0xc8c7a08643153a 0x48405f832505fe)) (q (w 0x323c579801d05d6 0x76c0e287810022 0x7443fb8e4303be 0x2b94005803b001e) (w 0x2e0408541076a 0x3e79a8fff00a1 0x39a008c1650dcd 0x20410782091232))))) (q (q (q (q (w 0x9e44ad401d8dba 0xce54384a6804f 0x3f4a01dc0031859 0x1cc07b403d8016) (w 0x340c2d8841b0f86 0x374a01ec03d007f 0xf405c81350052 0x250201ec65b138a)) (q (w 0x2e44e280ff0236 0x2020ca2b0cb6 0xe9c382405381e2 0xd341a584db01ca) (w 0x250c19b851d07aa 0xf43868ac30eee 0x3084373873913e2 0x243410b8409022a))) (q (q (w 0x269c43982b90752 0x2cc0398245132a 0x1f0c01f889902ee 0x23344e187c700ca) (w 0x31ac15d838502ba 0x40a01ec9690cb6 0x23d201fc475002e 0x1ce44f3870d0e8e)) (q (w 0x454610817d0daa 0x2fec1c2815d0332 0x85c040890d134e 0x250405c8041132a) (w 0xfe01e803f0f86 0xe8407a83d51285 0x1ddc19b82f7072e 0x10639c89f10e1a)))) (q (q (q (w 0x26d454b85931809 0x71c3bf83b9091e 0xae41ea88510072 0xa2403281730b6a) (w 0x31ac44c864f0576 0x25a40ae80530342 0x18644a183a10cb6 0x69444c405581ea)) (q (w 0xe7a02cc0890176 0x27c455a833500aa 0x3ac41ea83210eee 0xae45c182bb042e) (w 0x250c1d0865b056a 0x3e4a02ac90d01ea 0x14c545870d0576 0x1643e188990e72))) (q (q (w 0x22405980bb0172 0xe8432d890d00aa 0xe6c04080f51286 0x31ac154822e80ab) (w 0x144b4865b00a6 0x43202cc0550072 0x354a020c5b50082 0xaa4020803d00b2)) (q (w 0x574040890d042e 0x1540298c6b0576 0xae201ec9690cb6 0x14c01e89410262) (w 0x129a01ec65b00aa 0x14e029804199fa 0x2fec80280b90f86 0x26c05c820480ab))))))) (q (q (q (q (q (q (w 0xe6c75882891706 0x15432d89691a7e 0x34c4ca405980a6 0xfc08285b1018a) (w 0x1544e28289007a 0x25a432d805318d6 0x4542d8899480b7 0x14c02a803d007e)) (q (w 0x243452984a6807b 0xf602c805b007a 0x16d415c8039045d 0x2264327806502f6) (w 0x14c32d8059007a 0xf653684a68073 0x3600680070002 0xb201fc0231fa9))) (q (q (w 0x1a74258807b1a8a 0xdea029c0131faa 0x19246ef80a5004a 0x58c0fe86f10516) (w 0x17841f786f91da2 0x12601180130092 0x14f4304810f0b75 0xde429d8349049e)) (q (w 0x124071800f0c46 0x1a243428d371faa 0xbdc01486f900a6 0x453183050a82) (w 0x2da4750400f8026 0x14a009cdb5081a 0x92007c00f0fb2 0xb4c10a4049815a)))) (q (q (q (w 0x129a029c6f905b2 0x1a9425340558d42 0x16e34784a680b3 0x129a02ec685094d) (w 0x1a1c25340658d3a 0x1ae18484a680d3 0x129a038cc2d094d 0x256425340779882)) (q (w 0x1f66a084a680f7 0x129a03fcb0d094d 0x30cc253408f8d62 0x25e79a84a68127) (w 0x129a04cca3d094d 0x3e3c253409b9f4e 0x2961b684a68147 0x129a001c003094d))) (q (q (w 0x21dc25340a991da 0x2b645284a68157 0x129a059c647094d 0x2c64253405180a2) (w 0x2fe10384a6817b 0x129a060c7a1094d 0x202c25340c58f26 0x19e03384a68197)) (q (w 0x129a010c021094d 0x59c25340cd825a 0x36e07184a681a7 0x129a016c02d094d) (w 0x37c25340dd81da 0xee01d84a681bf 0x2032007c00f094d 0x246c1cd40e39fce))))) (q (q (q (q (w 0x2c487407d80fa 0x3fec38e835681cb 0x3c61e085f081db 0x3ce1e4864519dd) (w 0x3fec2a083510231 0x161c07ac0091e8a 0x1bc434a86f50b42 0x3cc1ab86450792)) (q (w 0x17342d3401d803a 0x3ce1fa83f70c66 0x77c41d82230c65 0x142c07980e706fe) (w 0x82410786f50de2 0xf0c17286dd0c8a 0xd5a00ec01d065a 0x3ce2c380e781ea))) (q (q (w 0x740798e4f14c5 0x3de1de8a6281e7 0x3ce32280f319de 0x3cc34a80f719b1) (w 0x3e605f802081e7 0x1a54729853b156d 0x244c493816f1222 0x8c1088e4f0dde)) (q (w 0x3ee07c864500ee 0x40308ab51e8d 0x3fec1a883d30eee 0x2ab45c68b35100a) (w 0x1dc25f882d01f6 0x3cc07c82110c8a 0x3e41ab801d065a 0x3fea03bc04b01e6)))) (q (q (q (w 0x1f2407840f3803a 0x1104206876b0576 0xbdc2a08fab14e2 0x3b400080090ca6) (w 0x3cc551806106ae 0x2e3459a88050d2a 0x142c02584bf155a 0x33bc10886f50de2)) (q (w 0x7432280770742 0x33bc2c3869501ce 0x1dc1d086f50de2 0x2a00ec645003a) (w 0x3a542df40778012 0x18d401340e7936e 0xdba013c6f907ea 0xae2076c26d0366))) (q (q (w 0x25ca078c0b50466 0x161c60a40f39ce6 0x3ee56586be81f3 0x3fe2008bbf1fa9) (w 0x42627285031bee 0x1f64062410b81de 0xb6c33888fb0c12 0x94719894116b2)) (q (w 0x1422b838d0912 0x194c0178037006a 0x30c0858b9510b6 0x37dc6a880810286) (w 0x2407784e50802 0xbe20084e4800b 0x204077813f08ae 0xe8404140358012)))))) (q (q (q (q (q (w 0xbdc060839b06ae 0x34dc7ea8a631ff6 0x7140a7885b0002 0x1cc04083ed020a) (w 0x48c017845700ea 0xbe0778005006a 0x13941fe8ced1641 0x16d4077852d006e)) (q (w 0x35c40004035800a 0x3fc272407387da 0x400c80691bee 0x16d407780b1071a) (w 0x1401780350a46 0x4cc1c6810880d3 0x3bc0348073016e 0xd401780050b6a))) (q (q (w 0xbe42d8406800b 0x15a201ac85b1559 0x216c622406990b6 0x1d642d8cb080e7) (w 0x31da041c85b1969 0x216c19740b190b6 0x30642d8f1c816f 0x2aa061c85b0339)) (q (w 0x216c2b840ab90b6 0x2ce42d80b281df 0x225a057c85b015d 0x216c31840ff90b6) (w 0x34e42d80d28213 0x14a06fc85b01bd 0x208c6f0405390b6 0x311c00282428217)))) (q (q (q (w 0x16da086ccf700ea 0xb6c15b4113812a 0xb465680748237 0x13c0d2407580ca) (w 0x13e5038a4b07ae 0x46e32c82270235 0x25a03ac00300e9 0x372052c0a51ffe)) (q (w 0x1822090c0950fb2 0x146c04484090996 0x1edc5258ac9180e 0x45411386f90f82) (w 0x162c2c48c248113 0x380407341238aaa 0x3c73740e78b72 0x7cc40d88be8253))) (q (q (w 0x11742de412b83da 0xc5c091412d9362 0x1edc35d85bd0b1a 0x1ce44f8842d141a) (w 0x30845628a412006 0x15540704123822a 0x7e2aa801e81c3 0x1a543e08bff00b5)) (q (w 0x31604a80c480b7 0x272045c5b50115 0x3f4494409d8cb6 0x32402b40fd870a) (w 0x265c426810f132e 0x1034080847880af 0x39a064c997093e 0x11d406487970f6e))))) (q (q (q (q (w 0x15e02b81bd018e 0x15c44d81150099 0x3f4487404d932e 0xc72022c045009a) (w 0xe6a026c0bd01b6 0xada02bc2810512 0x159c016405380a6 0x93412c8608818f)) (q (w 0x298c0058fd48193 0x16c08c40e78012 0x9b4402405b8b7a 0x40604a812881fb) (w 0x40401180951f05 0x4642a48fd28233 0x40cc00781010046 0x382011c1010046))) (q (q (w 0x13540da40e188be 0x16e2de805b0f6e 0x161c17b87150855 0x34dc000810f00b6) (w 0x150401183571faa 0x4060408d2f012a 0x466440800b1b91 0x250c36a800b13cd)) (q (w 0x3944794129934e 0xbdc55e83b081cb 0x2e0058ffa825f 0x2c6d881c10b25) (w 0x394087835300b6 0x4a414c86d50232 0x2042a08a630202 0x24ca005c0950046)))) (q (q (q (w 0x3d14080800b01ce 0x8e0738ffa8017 0x3c29e803f0015 0x13c10b83348017) (w 0x120c58f405b8ede 0x1be402d40e58236 0x16406581fc80b7 0x16604a80c50772)) (q (w 0xef43e380d71bb1 0x16405b826d05aa 0x298a02cc0e50102 0x120433b40298052) (w 0xb54356836f051a 0x24c01480b704da 0x9437c80e500b2 0x1660898a630016))) (q (q (w 0xef406b903903cd 0x298c37c80b704da 0x14a049c00b004a 0x9404a86f90092) (w 0x22401540498016 0x47469b83570a86 0x150411380491c9a 0x2c0128081012a)) (q (w 0x3f52015c0590052 0xae014802b0126 0x150c0ae8b710245 0x42c3ba88b51146) (w 0xe405586ad08c2 0x9b41dd82d50f8e 0x39401480ef0166 0x44c04085410df2)))))))) (q (q (q (q (q (q (q (w 0x2c0128a6301d6 0x122201cc02b012a 0x182473486350d3e 0x2a420f80b90466) (w 0x82c1db8027193a 0x2a2024c5e90df2 0x2cc13683bb0f8e 0x1242f48095004e)) (q (w 0x107c064833c8093 0x3347ea40538df2 0x1241138b2d00a6 0x1be4089802b0072) (w 0xae531800b004a 0x298c04a80ed0165 0x109201cc00b004a 0xb6c58f8737016a))) (q (q (w 0x25401480390236 0xac2da800b004a 0x8140bc80408073 0x9c059826d01e2) (w 0x1be405785e9012a 0x3c41c78862804f 0x3f54000803d00ba 0x9c1138b2d0e2e)) (q (w 0x1be401c8029015e 0x298c0058025012a 0x9e007802b0b6a 0x5f2015c7d90189) (w 0x8f402b828908c2 0x2cc13681210206 0xe601580950df2 0x79a024c04b0405)))) (q (q (q (w 0x2c01282030086 0x484081804b001a 0x2c01281130072 0x7ea01cc02714c6) (w 0x128c6f5816d02f2 0x10e005809501ba 0x10c11e81ad00ad 0x2bc04a80b304da)) (q (w 0x122021c6f90056 0x10c37c802b015e 0x2c0128a63004e 0x5400640538072) (w 0x49c211405794c6 0x89402380c3010a 0x28c029811f016a 0xac02187d900ae))) (q (q (w 0x25437c80390b6a 0x9c531800b004a 0x3f541dd81ee8073 0x8f414583bb0156) (w 0x2cc13686f90242 0x9c01c802b012a 0x10e005802514c6 0xd44511805b0fe5)) (q (w 0x8c1ab81150a86 0x3934551811d1a6e 0x2542a088c10d2a 0xb6c5fd838f1faa) (w 0x28c024833d0172 0x40c3ec800f012a 0x9c08980430242 0x10e005802514c6))))) (q (q (q (q (w 0x5403580cd011d 0x3c3ec8043000e 0x298c01380390056 0xe40de800b004a) (w 0x1e0738f450016 0x1a005cacf180d 0x3e5d68007807e 0x209a00ac9771031)) (q (w 0xdc43654025808a 0x1a9c017402780aa 0xe600180c68057 0x43201fc0070249) (w 0x1c37d40438c2a 0x11e0038338808b 0x27b2024c0071b31 0x1c5814053800e))) (q (q (w 0x15e0038b1680ab 0x5a02cc007045d 0x1c1af4017800e 0x1e003804c80b7) (w 0x2012026c0bb1009 0x2644402405d8fce 0x2265848804810b 0x2012047c2930131)) (q (w 0x15c402405580aa 0x11e023880480af 0x2012049c2930159 0x16c402405980b2) (w 0x25604e880480b7 0x201203cc0791009 0x246c40240998206 0x1f603e8804813b)))) (q (q (q (w 0x1b32027c04f1009 0x3ea015c6210056 0x28e20681390a92 0x2a62c383a10135) (w 0xae041802b0d9d 0x18f454b80f900e1 0x1c67a7838b0efe 0x33bc2c3863d088d)) (q (w 0x1c603883a10136 0x197c1ad804300e9 0x1600280068087 0x21c02c80531641) (w 0x35446fb802c800f 0xf4c05485bc80a7 0x9601289d280b3 0x298a054c05300a1))) (q (q (w 0xf453140ab8772 0x2b60b98a62807b 0x298a057c39b14c5 0x3f453140b5873e) (w 0x1ae0358a62816f 0x298a05cc38f14c5 0x23c53140418082 0x15602a8a62811f)) (q (w 0x298a049c09314c5 0x5c531406780ce 0x2ee41680d8802f 0x298a061c1fd14c5) (w 0x3453140998132 0x31669f8a62801b 0x298a04ec09d14c5 0x1dc531407d80fa)))))) (q (q (q (q (q (w 0x26dc012898280ef 0x1ebc02787f2804b 0x15043078063022a 0x2a8c04e80c106a2) (w 0x34dc0118e4d0012 0x21c0068029023a 0xa67a28357016e 0x25407b806301fd)) (q (w 0x31405780b503f2 0xa604c80290082 0x15042a181151d0d 0x3eac0048aa3093a) (w 0x47469b8e4d06ae 0x1502014cf450052 0x39340048351181a 0xe841ab8d370046))) (q (q (w 0x10605780b505ee 0x1502014c0291fa9 0x2417b83512006 0x40118d371c9a) (w 0x18e0ae804f86ae 0x3405440298052 0xa43ec80958012 0xa604080471faa)) (q (w 0x1c01b81110111 0x13404c808500f2 0xa4003c009010e 0x13605d8138806f) (w 0xf41d0806d00a9 0xf617b805b00fa 0x29c402f812b193d 0x1dbc56487c507ae)))) (q (q (q (w 0xe9c1d185df140e 0x33c07a87c10f6e 0xd4400082f705fa 0x150c551840d0046) (w 0x22cc00f85a280ab 0x25dc2c78595093e 0x2b41aa81c300aa 0x150c026853d007a)) (q (w 0x2a8c1ab8351081a 0x40118d371f56 0xdc07580090a82 0x3d1401480770dca) (w 0x3f5200fc0811faa 0xde3ec8029812a 0x1fa4771401f803e 0x30f45718ab50d2a))) (q (q (w 0x150417b80b906a2 0x8c551811d1a6e 0xc472683570002 0x11c7ea80b7003e) (w 0xa201ec0630082 0xa601e804500ba 0x71c29e4007800e 0x34dc1a8860f0146)) (q (w 0x8c5518fab023a 0x242a0801f06ae 0xdc0238029000e 0x2a003c0570102) (w 0x2ac3eb400b86a2 0x3c9c4588838803f 0x20e41a788f88053 0x1060748b76807b))))) (q (q (q (q (w 0x29481a80c301a5 0x3a444e404780ca 0x34dc003853d013e 0x20472680231f56) (w 0x32b4034802c80af 0x24a016c065017e 0x3540d580a1014e 0x45c04b825b04aa)) (q (w 0x11c423588cb0c46 0x845df83a10212 0xec001863d0de6 0x4741618065003e) (w 0x43c0204003800e 0x10641f88ff0077 0x1ecc54b812d182a 0x2efc1e985870efe))) (q (q (w 0x2b8c29d8e8b0742 0xd241bd820901b6 0x1c032801f008e 0x16e00485410046) (w 0x2cfc4838ba3121d 0x126c08387bb069e 0x40cc24e82c30a8a 0x16c6dd8db31b6a)) (q (w 0x242a080070046 0x20e401d88f880b7 0x39bc08e8041020e 0x16c30c80090a82) (w 0x16201dc023000e 0x1ea45648a070f6e 0x135406d853b00de 0x11c028834906f6)))) (q (q (q (w 0x4c09740418a82 0x40cc1a7810f0036 0x19c71180411a5a 0x8c0048541008a) (w 0x382009c03b001e 0x1b4c219818309f6 0x16f42e083d30dbe 0x2a5c3bb814b0292)) (q (w 0xa43b68ab50e56 0xf44bd80f3021e 0x4c4ba883911f2 0x8c0048541000e) (w 0x142009c03b001e 0x1e9c28e8db309aa 0xd3c20683350eda 0x23fc6cd89ad021e))) (q (q (w 0x1504009883f12e6 0x1140078e230012 0x4e01d8023000e 0x3eac29e840d0099) (w 0x3c014caa306ae 0x34dc7ea80eb0dca 0xec00980090a82 0xee17b903a8027)) (q (w 0x26c1d090310a79 0x15b4019803505ee 0x37c047854100a6 0x1c48580650006) (w 0x8c02b8fd5008a 0x128446540038026 0x72c31e83a11012 0x15b401a80730136))))))) (q (q (q (q (q (w 0x2424161806501be 0x23e4483902d000e 0x1c011890b0006 0xe02b8013008a) (w 0x4c001802d1fa9 0x47401d853c8007 0x150469b80138036 0x6e01180070012)) (q (w 0x242a080291a6d 0x6c075800f0dca 0xe0408fd50006 0x4c003401b8092) (w 0x6c01180090a82 0x11d400b8d368027 0xe07380030026 0x21d407180110ffd))) (q (q (w 0x25840114011902e 0x30f48018ab513c2 0xfc019854105ee 0x2c4017807b0a02) (w 0xac05e83490c42 0x3dc677846d0106 0x19442e81090042 0x3f540038003003e)) (q (w 0x7442e80b28027 0x186c01380650086 0x4e0098fd50006 0x2a42b380050071) (w 0xc03f805100d6 0x34dc0098036800b 0x1f6400240139c9a 0x2a5c195842a800b)))) (q (q (q (w 0x30f42a1876d156a 0x3d141a8854105ee 0x8c1ab80090002 0x39347ea8d370026) (w 0x15bc06f40138102 0x3d9440b40178006 0x15041a8811502ca 0xd5c0278d3706aa)) (q (w 0x77400380230062 0x5e00980170006 0x2a00dc1d30005 0x4541ab8011011a) (w 0x18469b80950a82 0x5c3ec80230062 0xc00381dd0036 0x2047268fd50026))) (q (q (w 0x4740388faa8017 0x1c02286571e8a 0x4600780231faa 0x33fc249808b05f5) (w 0x1dfc7d58a970cae 0x2aec52a8107020a 0x15041a885430586 0x2469b8357023a)) (q (w 0xbdc00680071e8a 0x4400580230002 0x70c001400d801e 0x34002400f8016) (w 0x460de8002800b 0x8c000c0d10001 0x1c002800f0c82 0x2a2002cfd5001a))))) (q (q (q (w 0x1c03a8065011e 0xc2b380188027 0x2cac1608b0e802f 0x34b47f0821d0122) (w 0x36c46e28db50da6 0x4c00b8025000e 0x3c00680050fb2 0x4e0058003037a)) (q (w 0x250c24f897f1c6d 0x24d449d880d125e 0xb0400a8054802f 0x34dc0008f4506aa) (w 0x2c00883571f56 0x4c0048541002e 0x124003800d001e 0x2c00181c7000a))) (w 0x2580e70102 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  intro h55 h59 h61 h80 h95 h109 h117 h123 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574681 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3897,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1739 98),Z2636⟩,⟨⟨Z276,Z3966,Z276,Z276⟩,(R u82 Z1103 82),Z1993,(R u61 Z2919 61)⟩,⟨⟨(R Z509 u66 66),Z4042,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1268,(R u98 Z2148 98),Z3319⟩,⟨⟨Z681,Z4112,Z681,Z681⟩,Z1445,(R u61 Z2295 61),Z3619⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3914,(R u1 Z100 1),(R u1 Z100 1)⟩,Z941,Z1792,Z2681⟩,⟨⟨Z328,Z3983,Z328,Z328⟩,(R (R Z1155 u31 31) u55 55),Z2021,Z2995⟩,⟨⟨Z544,(R Z4060 u117 117),Z544,Z544⟩,(R u82 Z1319 82),Z2198,Z3395⟩,⟨⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R (R Z4128 u109 109) u117 117),(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,Z1500,Z2371,Z3716⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3933,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z971 18),(R u98 Z1836 98),Z2778⟩,⟨⟨Z350,Z4006,Z350,Z350⟩,Z1190,Z2052,Z3111⟩,⟨⟨Z563,Z4076,Z563,Z563⟩,(R (R Z1389 u95 95) u123 123),Z2228,Z3488⟩,⟨⟨(R u80 Z806 80),Z4148,(R u80 Z806 80),(R u80 Z806 80)⟩,Z1539,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3764⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3949,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1021,(R u34 Z1923 34),Z2878⟩,⟨⟨(R u1 Z421 1),(R Z4024 u109 109),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1218,Z2093,(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨Z620,Z4095,Z620,Z620⟩,Z1425,Z2256,Z3559⟩,⟨⟨(R u80 Z823 80),Z4164,(R u80 Z823 80),(R u80 Z823 80)⟩,(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2577 82) 98),Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3901,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z906 82),Z1746,(R Z2645 u123 123)⟩,⟨⟨Z300,(R Z3971 u109 109),Z300,Z300⟩,(R u82 Z1113 82),Z2006,Z2958⟩,⟨⟨Z517,Z4046,Z517,Z517⟩,Z1280,(R u98 Z2157 98),Z3327⟩,⟨⟨(R u80 Z698 80),Z4116,(R u80 Z698 80),(R u80 Z698 80)⟩,(R u61 Z1457 61),Z2330,Z3635⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3918,(R u65 Z116 65),(R u65 Z116 65)⟩,Z951,Z1796,Z2691⟩,⟨⟨Z332,Z3992,Z332,Z332⟩,Z1161,Z2029,Z3004⟩,⟨⟨Z548,Z4064,Z548,Z548⟩,(R u82 Z1329 82),Z2207,Z3434⟩,⟨⟨(R u80 Z751 80),(R Z4132 u109 109),(R u80 Z751 80),(R u80 Z751 80)⟩,Z1515,(R Z2380 u109 109),Z3724⟩⟩,⟨⟨⟨Z176,Z3937,Z176,Z176⟩,(R u18 Z983 18),Z1850,Z2799⟩,⟨⟨(R Z377 u16 16),Z4010,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1199,Z2056,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R Z588 u16 16),Z4080,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1394,Z2233,Z3495⟩,⟨⟨(R u80 Z811 80),Z4152,(R u80 Z811 80),(R u80 Z811 80)⟩,Z1546,Z2472,Z3789⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3953,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1038,(R u98 Z1942 98),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u65 Z440 65),(R Z4029 u117 117),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1225,Z2117,Z3220⟩,⟨⟨Z628,Z4100,Z628,Z628⟩,Z1429,Z2261,Z3575⟩,⟨(R u80 Z828 80),(R u98 (R u65 Z1689 65) 98),Z2594,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3905,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z912 82),Z1765,Z2655⟩,⟨⟨Z310,Z3975,Z310,Z310⟩,Z1126,Z2010,(R Z2962 u123 123)⟩,⟨⟨Z524,Z4050,Z524,Z524⟩,Z1288,Z2166,Z3337⟩,⟨⟨(R u80 Z709 80),Z4120,(R u80 Z709 80),(R u80 Z709 80)⟩,Z1479,Z2338,Z3642⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3923,(R u65 Z126 65),(R u65 Z126 65)⟩,Z961,(R u34 Z1803 34),Z2696⟩,⟨⟨Z341,Z3996,Z341,Z341⟩,(R Z1176 u95 95),Z2041,Z3017⟩,⟨⟨Z555,Z4068,Z555,Z555⟩,(R (R Z1363 u31 31) u59 59),(R Z2217 u123 123),Z3452⟩,⟨⟨(R u80 Z757 80),Z4137,(R u80 Z757 80),(R u80 Z757 80)⟩,Z1528,(R u127 Z2425 127),Z3741⟩⟩,⟨⟨⟨Z186,Z3941,Z186,Z186⟩,(R u82 Z999 82),Z1866,(R u127 Z2837 127)⟩,⟨⟨(R u80 Z396 80),Z4015,(R u80 Z396 80),(R u80 Z396 80)⟩,Z1210,Z2061,(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨(R u80 Z598 80),(R Z4084 u109 109),(R u80 Z598 80),(R u80 Z598 80)⟩,Z1401,Z2242,Z3505⟩,⟨⟨(R u80 Z815 80),Z4156,(R u80 Z815 80),(R u80 Z815 80)⟩,(R (R Z1628 u31 31) u64 64),Z2488,Z3823⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3958,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1063,(R u98 Z1950 98),Z2904⟩,⟨⟨(R u65 Z449 65),Z4034,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1229,(R u34 Z2126 34),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z643,(R Z4104 u109 109),Z643,Z643⟩,Z1436,Z2269,Z3591⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1720 34),(R (R Z2619 u55 55) u59 59),Z3863⟩⟩⟩,⟨⟨⟨⟨Z88,Z3909,Z88,Z88⟩,Z926,Z1781,Z2670⟩,⟨⟨Z317,Z3979,Z317,Z317⟩,(R Z1150 u31 31),Z2016,Z2969⟩,⟨⟨Z539,(R Z4055 u109 109),Z539,Z539⟩,(R u18 Z1299 18),(R (R Z2193 u47 47) u59 59),Z3352⟩,⟨⟨Z724,(R Z4124 u109 109),Z724,Z724⟩,(R (R Z1496 u95 95) u125 125),Z2345,Z3684⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3928,(R u65 Z130 65),(R u65 Z130 65)⟩,Z965,(R u98 Z1826 98),(R u61 Z2709 61)⟩,⟨⟨Z345,Z4000,Z345,Z345⟩,(R Z1181 u95 95),Z2045,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z559,Z4072,Z559,Z559⟩,Z1369,(R Z2222 u123 123),Z3463⟩,⟨⟨Z765,Z4142,Z765,Z765⟩,Z1533,Z2435,Z3760⟩⟩,⟨⟨⟨Z194,Z3945,Z194,Z194⟩,(R u82 Z1009 82),Z1905,(R u127 Z2850 127)⟩,⟨⟨(R u1 Z414 1),Z4020,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1214,Z2067,(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨(R u80 Z610 80),Z4090,(R u80 Z610 80),(R u80 Z610 80)⟩,Z1413,Z2252,Z3542⟩,⟨⟨(R u80 Z819 80),(R Z4160 u117 117),(R u80 Z819 80),(R u80 Z819 80)⟩,Z1643,(R u34 (R u18 Z2551 18) 34),Z3830⟩⟩,⟨⟨⟨Z249,Z3962,Z249,Z249⟩,(R u18 Z1081 18),(R (R Z1979 u47 47) u55 55),(R Z2910 u128 128)⟩,⟨⟨Z460,Z4038,Z460,Z460⟩,Z1260,(R u34 Z2134 34),(R u127 Z3260 127)⟩,⟨⟨Z656,Z4108,Z656,Z656⟩,Z1440,Z2275,Z3615⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1732 98),Z2627,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3898,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z901 82),(R u98 Z1740 98),(R Z2641 u123 123)⟩,⟨⟨Z287,Z3968,Z287,Z287⟩,(R u82 Z1107 82),Z2002,Z2946⟩,⟨⟨(R Z510 u66 66),Z4043,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1273,(R u98 Z2151 98),Z3321⟩,⟨⟨Z690,Z4113,Z690,Z690⟩,Z1446,(R u61 Z2296 61),Z3620⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3915,(R u1 Z102 1),(R u1 Z102 1)⟩,Z948,Z1793,Z2682⟩,⟨⟨Z329,Z3984,Z329,Z329⟩,Z1156,Z2025,Z2997⟩,⟨⟨Z545,Z4061,Z545,Z545⟩,(R u82 Z1322 82),Z2200,Z3399⟩,⟨⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R Z4129 u109 109),(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,Z1512,Z2374,Z3719⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3934,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z972 18),(R u98 Z1837 98),Z2793⟩,⟨⟨Z351,(R Z4007 u117 117),Z351,Z351⟩,Z1191,Z2053,Z3112⟩,⟨⟨Z564,Z4077,Z564,Z564⟩,(R (R Z1390 u95 95) u123 123),Z2229,Z3489⟩,⟨⟨(R u80 Z808 80),Z4149,(R u80 Z808 80),(R u80 Z808 80)⟩,Z1541,(R (R Z2461 u16 16) u64 64),Z3771⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3950,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1023,(R u98 Z1932 98),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u1 Z423 1),Z4025,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1222,Z2106,(R u63 (R u61 Z3140 61) 63)⟩,⟨⟨Z621,Z4096,Z621,Z621⟩,Z1426,Z2257,Z3560⟩,⟨⟨(R u80 Z825 80),Z4165,(R u80 Z825 80),(R u80 Z825 80)⟩,(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2583 82) 98),Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3902,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z907 82),Z1751,(R Z2646 u123 123)⟩,⟨⟨Z307,Z3972,Z307,Z307⟩,(R u82 Z1115 82),Z2007,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z518,Z4047,Z518,Z518⟩,Z1282,(R u98 Z2160 98),Z3328⟩,⟨⟨(R u80 Z700 80),Z4117,(R u80 Z700 80),(R u80 Z700 80)⟩,(R u61 Z1467 61),Z2331,Z3637⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3919,(R u65 Z117 65),(R u65 Z117 65)⟩,Z952,Z1799,Z2692⟩,⟨⟨Z334,Z3993,Z334,Z334⟩,Z1167,Z2031,Z3013⟩,⟨⟨Z550,Z4065,Z550,Z550⟩,(R u82 Z1332 82),Z2209,Z3437⟩,⟨⟨(R u80 Z752 80),Z4134,(R u80 Z752 80),(R u80 Z752 80)⟩,Z1516,(R u127 Z2414 127),Z3726⟩⟩,⟨⟨⟨Z177,Z3938,Z177,Z177⟩,(R u18 Z984 18),Z1852,(R Z2800 u117 117)⟩,⟨⟨(R Z378 u16 16),Z4012,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1200,Z2057,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R Z590 u16 16),Z4081,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1395,Z2235,Z3496⟩,⟨⟨(R u80 Z812 80),(R Z4153 u117 117),(R u80 Z812 80),(R u80 Z812 80)⟩,Z1547,(R u80 Z2474 80),Z3794⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3955,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1039,(R u98 Z1943 98),Z2889⟩,⟨⟨(R u65 Z443 65),Z4030,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1226,(R u34 Z2119 34),Z3221⟩,⟨⟨Z631,Z4101,Z631,Z631⟩,Z1430,Z2265,Z3577⟩,⟨(R u80 Z829 80),(R u98 (R u65 Z1692 65) 98),Z2604,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3906,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z914 82),Z1769,Z2656⟩,⟨⟨Z314,(R Z3976 u117 117),Z314,Z314⟩,Z1129,Z2011,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z529,Z4052,Z529,Z529⟩,(R u18 Z1293 18),Z2170,Z3339⟩,⟨⟨(R u80 Z711 80),Z4121,(R u80 Z711 80),(R u80 Z711 80)⟩,Z1481,Z2339,Z3644⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3924,(R u65 Z127 65),(R u65 Z127 65)⟩,Z962,(R u34 Z1812 34),Z2697⟩,⟨⟨Z342,(R Z3997 u109 109),Z342,Z342⟩,(R Z1177 u95 95),Z2042,Z3071⟩,⟨⟨Z556,(R Z4069 u109 109),Z556,Z556⟩,(R (R Z1364 u31 31) u59 59),(R Z2219 u123 123),Z3458⟩,⟨⟨(R u80 Z759 80),Z4138,(R u80 Z759 80),(R u80 Z759 80)⟩,Z1529,(R u127 Z2427 127),Z3745⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3942,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1000 82),Z1867,(R u127 Z2840 127)⟩,⟨⟨(R u80 Z397 80),Z4016,(R u80 Z397 80),(R u80 Z397 80)⟩,Z1211,Z2062,(R u63 (R u61 Z3126 61) 63)⟩,⟨⟨(R u80 Z603 80),Z4085,(R u80 Z603 80),(R u80 Z603 80)⟩,Z1404,Z2243,Z3536⟩,⟨⟨(R u80 Z816 80),Z4157,(R u80 Z816 80),(R u80 Z816 80)⟩,(R (R (R Z1629 u16 16) u31 31) u64 64),Z2513,Z3826⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3959,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1072 u117 117),Z1955,(R Z2906 u128 128)⟩,⟨⟨(R u65 Z450 65),Z4035,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1230,(R u34 Z2128 34),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z647,Z4105,Z647,Z647⟩,Z1437,Z2270,Z3602⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R Z1729 u2 2) 34),(R (R Z2620 u55 55) u59 59),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3910,(R u1 Z91 1),(R u1 Z91 1)⟩,Z934,Z1789,Z2678⟩,⟨⟨Z318,Z3980,Z318,Z318⟩,(R (R Z1151 u31 31) u55 55),Z2017,Z2990⟩,⟨⟨Z541,Z4056,Z541,Z541⟩,(R u18 Z1302 18),(R (R Z2195 u47 47) u59 59),Z3355⟩,⟨⟨Z735,(R Z4125 u109 109),Z735,Z735⟩,(R (R Z1497 u95 95) u125 125),Z2354,Z3686⟩⟩,⟨⟨⟨Z139,Z3929,Z139,Z139⟩,Z966,(R u98 Z1827 98),(R u61 Z2720 61)⟩,⟨⟨Z346,Z4003,Z346,Z346⟩,Z1182,Z2046,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z560,Z4073,Z560,Z560⟩,Z1370,Z2223,Z3464⟩,⟨⟨(R Z776 u95 95),(R Z4143 u117 117),(R Z776 u95 95),(R Z776 u95 95)⟩,Z1534,(R (R Z2456 u47 47) u64 64),Z3761⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3946,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1010 82),(R u34 Z1910 34),(R u127 Z2852 127)⟩,⟨⟨(R u1 Z415 1),Z4021,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1215,Z2076,(R u63 (R u61 Z3136 61) 63)⟩,⟨⟨Z615,Z4092,Z615,Z615⟩,Z1421,Z2253,Z3543⟩,⟨⟨(R u80 Z820 80),(R Z4161 u117 117),(R u80 Z820 80),(R u80 Z820 80)⟩,(R u80 Z1644 80),(R u34 (R u18 Z2557 18) 34),Z3831⟩⟩,⟨⟨⟨Z261,Z3963,Z261,Z261⟩,(R u18 Z1082 18),(R (R Z1982 u47 47) u55 55),(R Z2911 u128 128)⟩,⟨⟨Z471,Z4039,Z471,Z471⟩,Z1262,(R u34 Z2135 34),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z658,(R Z4109 u117 117),Z658,Z658⟩,Z1441,(R u61 Z2282 61),Z3616⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1735 98),Z2630,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3899,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z902 82),(R u98 Z1742 98),(R Z2642 u123 123)⟩,⟨⟨(R Z298 u66 66),Z3969,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1108 82),Z2003,Z2947⟩,⟨⟨Z512,Z4044,Z512,Z512⟩,Z1274,(R u98 Z2152 98),Z3324⟩,⟨⟨(R Z694 u16 16),(R Z4114 u109 109),(R Z694 u16 16),(R Z694 u16 16)⟩,Z1447,(R Z2298 u47 47),Z3632⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3916,(R u1 Z103 1),(R u1 Z103 1)⟩,Z949,Z1794,Z2683⟩,⟨⟨Z330,Z3986,Z330,Z330⟩,Z1158,Z2026,Z2998⟩,⟨⟨Z546,Z4062,Z546,Z546⟩,(R u82 Z1323 82),Z2201,Z3412⟩,⟨⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R Z4130 u109 109),(R (R (R Z749 u16 16) u31 31) u47 47),(R (R (R Z749 u16 16) u31 31) u47 47)⟩,Z1513,Z2375,Z3721⟩⟩,⟨⟨⟨Z172,(R Z3935 u117 117),Z172,Z172⟩,(R u18 Z973 18),(R u98 Z1839 98),Z2794⟩,⟨⟨Z352,(R Z4008 u117 117),Z352,Z352⟩,Z1192,Z2054,Z3113⟩,⟨⟨Z565,Z4078,Z565,Z565⟩,(R (R Z1392 u95 95) u123 123),Z2230,Z3491⟩,⟨⟨(R u80 Z809 80),Z4150,(R u80 Z809 80),(R u80 Z809 80)⟩,Z1542,(R u80 Z2465 80),Z3784⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z3951 u109 109),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1025,(R u98 Z1936 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u1 Z426 1),Z4026,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1223,(R Z2112 u109 109),Z3177⟩,⟨⟨Z622,Z4098,Z622,Z622⟩,Z1427,Z2258,Z3561⟩,⟨⟨(R u80 Z826 80),Z4166,(R u80 Z826 80),(R u80 Z826 80)⟩,(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2586 82) 98),Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3903,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z909 82),Z1763,Z2647⟩,⟨⟨Z308,Z3973,Z308,Z308⟩,(R u82 Z1120 82),Z2008,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z519,Z4048,Z519,Z519⟩,Z1285,(R u98 Z2161 98),Z3333⟩,⟨⟨(R u80 Z701 80),Z4118,(R u80 Z701 80),(R u80 Z701 80)⟩,(R Z1468 u31 31),Z2332,Z3639⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3921,(R u65 Z118 65),(R u65 Z118 65)⟩,Z953,(R u34 Z1800 34),Z2693⟩,⟨⟨Z336,Z3994,Z336,Z336⟩,Z1168,Z2039,Z3015⟩,⟨⟨Z551,Z4066,Z551,Z551⟩,Z1341,Z2211,Z3439⟩,⟨⟨(R u80 Z754 80),Z4135,(R u80 Z754 80),(R u80 Z754 80)⟩,Z1525,(R u127 Z2416 127),Z3729⟩⟩,⟨⟨⟨Z184,Z3939,Z184,Z184⟩,(R u82 Z997 82),Z1854,(R Z2802 u117 117)⟩,⟨⟨(R u80 Z388 80),Z4013,(R u80 Z388 80),(R u80 Z388 80)⟩,Z1202,Z2058,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u80 Z596 80),Z4082,(R u80 Z596 80),(R u80 Z596 80)⟩,Z1399,Z2239,Z3498⟩,⟨⟨(R u80 Z813 80),Z4154,(R u80 Z813 80),(R u80 Z813 80)⟩,Z1552,(R u80 Z2476 80),Z3800⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3956 u117 117),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1051,(R u98 Z1948 98),Z2898⟩,⟨⟨(R u65 Z446 65),Z4031,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1227,(R u34 Z2122 34),Z3222⟩,⟨⟨Z633,Z4102,Z633,Z633⟩,Z1432,Z2266,Z3578⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 (R u65 Z1694 65) 98),(R (R Z2615 u55 55) u59 59),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3907,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 (R Z916 u66 66) 82),Z1777,Z2664⟩,⟨⟨Z315,Z3977,Z315,Z315⟩,Z1130,Z2013,Z2965⟩,⟨⟨Z531,Z4053,Z531,Z531⟩,(R u18 Z1296 18),Z2172,Z3341⟩,⟨⟨(R u80 Z713 80),Z4122,(R u80 Z713 80),(R u80 Z713 80)⟩,Z1490,Z2342,Z3649⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3925,(R u65 Z128 65),(R u65 Z128 65)⟩,Z963,(R u34 Z1813 34),Z2699⟩,⟨⟨Z343,(R Z3998 u109 109),Z343,Z343⟩,(R Z1179 u95 95),Z2043,Z3091⟩,⟨⟨Z557,Z4070,Z557,Z557⟩,(R (R Z1366 u31 31) u59 59),(R Z2220 u123 123),Z3460⟩,⟨⟨Z761,Z4139,Z761,Z761⟩,Z1530,(R u127 Z2428 127),Z3756⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3943,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1007 82),(R (R Z1899 u109 109) u117 117),(R u127 Z2841 127)⟩,⟨⟨Z402,Z4017,Z402,Z402⟩,Z1212,Z2064,(R u63 (R u61 Z3127 61) 63)⟩,⟨⟨Z607,Z4086,Z607,Z607⟩,Z1407,Z2247,Z3539⟩,⟨⟨(R u80 Z817 80),(R Z4158 u117 117),(R u80 Z817 80),(R u80 Z817 80)⟩,(R (R (R Z1630 u16 16) u31 31) u64 64),(R Z2537 u117 117),Z3828⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3960,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1074 u117 117),Z1958,(R Z2907 u128 128)⟩,⟨⟨(R u65 Z452 65),Z4036,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1231,(R u34 Z2131 34),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z650,Z4106,Z650,Z650⟩,Z1438,Z2271,Z3613⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1730 98),Z2621,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3912,(R u1 Z92 1),(R u1 Z92 1)⟩,Z935,Z1790,Z2679⟩,⟨⟨Z319,Z3981,Z319,Z319⟩,(R (R Z1153 u31 31) u55 55),Z2019,Z2992⟩,⟨⟨Z542,Z4058,Z542,Z542⟩,(R u18 Z1306 18),(R (R Z2196 u47 47) u59 59),Z3359⟩,⟨⟨(R (R Z745 u16 16) u31 31),(R Z4126 u109 109),(R (R Z745 u16 16) u31 31),(R (R Z745 u16 16) u31 31)⟩,(R Z1498 u125 125),Z2367,Z3688⟩⟩,⟨⟨⟨Z141,(R Z3930 u109 109),Z141,Z141⟩,Z967,(R u98 Z1828 98),Z2753⟩,⟨⟨Z348,Z4004,Z348,Z348⟩,Z1184,Z2047,(R Z3095 u59 59)⟩,⟨⟨Z561,(R Z4074 u117 117),Z561,Z561⟩,Z1375,Z2224,Z3465⟩,⟨⟨(R u80 Z804 80),(R Z4144 u117 117),(R u80 Z804 80),(R u80 Z804 80)⟩,Z1535,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3762⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3947,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1011 82),(R u34 Z1912 34),(R Z2855 u117 117)⟩,⟨⟨(R u1 Z417 1),Z4022,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1216,Z2077,(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z618,(R Z4093 u117 117),Z618,Z618⟩,Z1423,Z2254,Z3547⟩,⟨⟨(R u80 Z821 80),Z4162,(R u80 Z821 80),(R u80 Z821 80)⟩,(R u80 Z1649 80),(R u34 (R u18 Z2560 18) 34),Z3832⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3964,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z1087 18),(R (R Z1983 u47 47) u55 55),Z2912⟩,⟨⟨(R Z484 u2 2),(R Z4040 u109 109),(R Z484 u2 2),(R Z484 u2 2)⟩,Z1265,(R u34 Z2137 34),Z3317⟩,⟨⟨(R Z666 u109 109),Z4110,(R Z666 u109 109),(R Z666 u109 109)⟩,Z1443,(R u61 Z2284 61),Z3617⟩,⟨(R u18 Z891 18),(R u98 Z1736 98),Z2632,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3900,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z903 82),(R u98 (R Z1745 u66 66) 98),(R Z2644 u123 123)⟩,⟨⟨(R Z299 u66 66),Z3970,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u82 Z1109 82),Z2005,Z2948⟩,⟨⟨Z513,(R Z4045 u117 117),Z513,Z513⟩,Z1277,(R u98 Z2154 98),Z3325⟩,⟨⟨(R Z695 u16 16),Z4115,(R Z695 u16 16),(R Z695 u16 16)⟩,(R u61 Z1456 61),Z2329,Z3633⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3917,(R u1 Z104 1),(R u1 Z104 1)⟩,Z950,Z1795,Z2690⟩,⟨⟨Z331,Z3988,Z331,Z331⟩,Z1159,Z2028,Z3003⟩,⟨⟨Z547,Z4063,Z547,Z547⟩,(R u82 Z1325 82),Z2203,Z3422⟩,⟨⟨(R (R Z750 u31 31) u47 47),(R Z4131 u109 109),(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,Z1514,(R Z2377 u109 109),Z3722⟩⟩,⟨⟨⟨Z175,Z3936,Z175,Z175⟩,(R u18 Z982 18),(R u98 Z1841 98),Z2795⟩,⟨⟨Z353,Z4009,Z353,Z353⟩,Z1197,Z2055,Z3117⟩,⟨⟨(R Z586 u16 16),Z4079,(R Z586 u16 16),(R Z586 u16 16)⟩,(R (R Z1393 u95 95) u123 123),Z2231,Z3493⟩,⟨⟨(R u80 Z810 80),Z4151,(R u80 Z810 80),(R u80 Z810 80)⟩,Z1545,(R u80 Z2468 80),Z3787⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3952,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1027,(R u98 Z1937 98),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4027,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1224,(R Z2115 u109 109),(R u61 Z3187 61)⟩,⟨⟨Z625,Z4099,Z625,Z625⟩,Z1428,Z2259,Z3572⟩,⟨⟨(R u80 Z827 80),Z4167,(R u80 Z827 80),(R u80 Z827 80)⟩,(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2587 82) 98),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3904,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z910 82),Z1764,Z2652⟩,⟨⟨Z309,Z3974,Z309,Z309⟩,(R u82 Z1121 82),Z2009,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z522,Z4049,Z522,Z522⟩,Z1286,(R u98 Z2163 98),Z3335⟩,⟨⟨Z704,(R Z4119 u117 117),Z704,Z704⟩,Z1478,Z2333,Z3641⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3922,(R u65 Z125 65),(R u65 Z125 65)⟩,Z960,(R u34 Z1801 34),Z2694⟩,⟨⟨Z340,Z3995,Z340,Z340⟩,Z1171,Z2040,Z3016⟩,⟨⟨Z554,Z4067,Z554,Z554⟩,Z1349,Z2214,Z3445⟩,⟨⟨(R u80 Z755 80),(R Z4136 u117 117),(R u80 Z755 80),(R u80 Z755 80)⟩,Z1527,(R u127 Z2418 127),Z3733⟩⟩,⟨⟨⟨Z185,Z3940,Z185,Z185⟩,(R u82 Z998 82),Z1855,(R Z2804 u117 117)⟩,⟨⟨(R u80 Z394 80),Z4014,(R u80 Z394 80),(R u80 Z394 80)⟩,Z1205,Z2059,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u80 Z597 80),(R Z4083 u109 109),(R u80 Z597 80),(R u80 Z597 80)⟩,Z1400,Z2240,Z3500⟩,⟨⟨(R u80 Z814 80),Z4155,(R u80 Z814 80),(R u80 Z814 80)⟩,Z1606,(R Z2482 u128 128),Z3810⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3957,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1057,(R u98 Z1949 98),Z2901⟩,⟨⟨(R u65 Z447 65),Z4032,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1228,(R u34 Z2125 34),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z634,Z4103,Z634,Z634⟩,Z1433,Z2268,Z3579⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 (R u65 Z1695 65) 98),(R (R Z2616 u55 55) u59 59),Z3862⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z3908 u109 109),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z917,Z1780,Z2665⟩,⟨⟨Z316,Z3978,Z316,Z316⟩,Z1135,Z2014,Z2968⟩,⟨⟨Z534,Z4054,Z534,Z534⟩,(R u18 Z1297 18),(R (R Z2191 u47 47) u59 59),Z3351⟩,⟨⟨Z722,Z4123,Z722,Z722⟩,(R (R Z1495 u95 95) u125 125),Z2344,Z3680⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3927,(R u65 Z129 65),(R u65 Z129 65)⟩,Z964,(R u34 Z1814 34),(R u61 Z2705 61)⟩,⟨⟨Z344,Z3999,Z344,Z344⟩,(R Z1180 u95 95),Z2044,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z558,Z4071,Z558,Z558⟩,(R (R Z1367 u31 31) u59 59),(R Z2221 u123 123),Z3462⟩,⟨⟨Z763,Z4140,Z763,Z763⟩,Z1532,(R Z2430 u109 109),Z3758⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3944,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z1008 82),(R (R Z1903 u109 109) u117 117),(R u127 Z2849 127)⟩,⟨⟨Z406,Z4019,Z406,Z406⟩,Z1213,Z2065,(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨(R u80 Z608 80),Z4089,(R u80 Z608 80),(R u80 Z608 80)⟩,Z1412,Z2250,Z3540⟩,⟨⟨(R u80 Z818 80),(R Z4159 u117 117),(R u80 Z818 80),(R u80 Z818 80)⟩,(R (R (R Z1631 u16 16) u31 31) u64 64),(R Z2539 u117 117),Z3829⟩⟩,⟨⟨⟨Z244,Z3961,Z244,Z244⟩,Z1076,Z1965,(R Z2909 u128 128)⟩,⟨⟨Z459,Z4037,Z459,Z459⟩,Z1235,(R u34 Z2132 34),(R Z3228 u125 125)⟩,⟨⟨Z652,Z4107,Z652,Z652⟩,Z1439,Z2273,Z3614⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1731 98),Z2623,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3913 u117 117),(R u1 Z99 1),(R u1 Z99 1)⟩,Z940,Z1791,Z2680⟩,⟨⟨Z320,Z3982,Z320,Z320⟩,(R (R Z1154 u31 31) u55 55),Z2020,Z2994⟩,⟨⟨Z543,Z4059,Z543,Z543⟩,(R u82 Z1316 82),Z2197,Z3378⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z4127 u109 109),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,(R (R Z1499 u95 95) u125 125),Z2369,Z3706⟩⟩,⟨⟨⟨Z159,Z3931,Z159,Z159⟩,Z970,(R u98 Z1829 98),Z2755⟩,⟨⟨Z349,Z4005,Z349,Z349⟩,Z1187,Z2051,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z562,Z4075,Z562,Z562⟩,(R Z1388 u95 95),Z2226,Z3467⟩,⟨⟨(R u80 Z805 80),Z4145,(R u80 Z805 80),(R u80 Z805 80)⟩,Z1536,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3763⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3948,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1012 82),(R u34 Z1916 34),Z2859⟩,⟨⟨(R u1 Z420 1),Z4023,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1217,Z2089,(R u63 (R u61 Z3138 61) 63)⟩,⟨⟨Z619,(R Z4094 u117 117),Z619,Z619⟩,Z1424,Z2255,Z3553⟩,⟨⟨(R u80 Z822 80),Z4163,(R u80 Z822 80),(R u80 Z822 80)⟩,(R (R Z1654 u95 95) u128 128),(R u34 (R u18 Z2561 18) 34),Z3842⟩⟩,⟨⟨⟨Z275,Z3965,Z275,Z275⟩,(R u18 Z1093 18),(R (R Z1984 u47 47) u55 55),(R u61 Z2918 61)⟩,⟨⟨Z498,Z4041,Z498,Z498⟩,Z1267,(R u98 Z2145 98),Z3318⟩,⟨⟨Z671,Z4111,Z671,Z671⟩,Z1444,(R u61 Z2286 61),Z3618⟩,⟨(R u18 Z894 18),(R u98 Z1737 98),Z2633,Z3896⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
