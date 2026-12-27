import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1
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
private def s2577827 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 10469965852) (lf 90119) (lf 90119)) (lf 127005338427527) (lf 7047028807) (lf 132506722107568)) (node (node (lf 918828892453732493) (lf 11677925422) (lf 918828892453732493) (lf 918828892453732493)) (lf 97318524477583) (lf 53331750363153) (lf 3416479)) (node (node (lf 954862087250813074) (lf 119860592590926) (lf 954862087250813074) (lf 954862087250813074)) (lf 12148170901) (lf 15101272277) (lf 3195205)) (node (lf 12684861595) (lf 95509714816837451367415836) (lf 827491) (lf 3375485))) (node (node (node (lf 2617368583) (lf 10604068894) (lf 2617368583) (lf 2617368583)) (lf 11342766217) (lf 99739700883462732043010058) (lf 2007157)) (node (node (lf 96216999387271) (lf 138550679928886) (lf 96216999387271) (lf 96216999387271)) (lf 62126769446957) (lf 132505178546321) (lf 3244315)) (node (node (lf 100615985488019) (lf 133055537627226) (lf 100615985488019) (lf 100615985488019)) (lf 100617327796375) (lf 68725987057755) (lf 3342675)) (node (lf 10671562897) (lf 1441187618913452080) (lf 127558852821190) (lf 13087408144))) (node (node (node (lf 92919001391241) (lf 14630469667) (lf 92919001391241) (lf 92919001391241)) (lf 96218878664843) (lf 15906480331) (lf 8121131113)) (node (node (lf 7600842271574581174406) (lf 13087801408) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 132504104607917) (lf 5973385299) (lf 3309861)) (node (node (lf 17044376608779) (lf 16108003440) (lf 17044376608779) (lf 17044376608779)) (lf 106115288719541) (lf 121510733389981) (lf 3309923)) (node (lf 864778000343957648) (lf 1728707) (lf 59930564976683) (lf 100065759117336))) (node (node (node (lf 11476787339) (lf 16912449571) (lf 11476787339) (lf 11476787339)) (lf 12684992683) (lf 114363102478534) (lf 68726792364093)) (node (node (lf 5570256915) (lf 15033983072) (lf 5570256915) (lf 5570256915)) (lf 133603213631667) (lf 9003002018649834406036) (lf 3211577)) (node (node (lf 120407060603027) (lf 133057014022256) (lf 120407060603027) (lf 120407060603027)) (lf 102816351084699) (lf 53332555800657) (lf 3408241)) (node (lf 1384611) (lf 1630279) (lf 139104396091565) (lf 86871887822876)))) (node (node (node (node (lf 1204359) (lf 95668115193886) (lf 1204359) (lf 1204359)) (lf 8486322021408760414342) (lf 14027399367) (lf 64329148424243)) (node (node (lf 43432789811215) (lf 12214362166) (lf 43432789811215) (lf 43432789811215)) (lf 96768768655502) (lf 114912858316945) (lf 3383707)) (node (node (lf 17044108140551) (lf 126457662455886) (lf 17044108140551) (lf 17044108140551)) (lf 16443187381) (lf 14564270233) (lf 3342661)) (node (lf 17044242358287) (lf 103916399599773) (lf 1876195) (lf 3506557))) (node (node (node (lf 11208302727) (lf 138549069316126) (lf 11208302727) (lf 11208302727)) (lf 12416524425) (lf 981897982156300482) (lf 68727597867061)) (node (node (lf 113811198713999) (lf 113262180548666) (lf 113811198713999) (lf 113811198713999)) (lf 62125695639569) (lf 8855378520966094717072) (lf 3490077)) (node (node (lf 10671546503) (lf 15369764960) (lf 10671546503) (lf 10671546503)) (lf 101167352037526) (lf 68725718605853) (lf 3473755)) (node (lf 15100797073) (lf 1441187618913452080) (lf 1908841) (lf 15369109520))) (node (node (node (lf 1006739467) (lf 1876003) (lf 1006739467) (lf 1006739467)) (lf 837764100167843978) (lf 15906611405) (lf 8121032761)) (node (node (lf 10035389090457605750796) (lf 15369502784) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 132503030800529) (lf 5973385237) (lf 3309863)) (node (node (lf 50031738724379) (lf 1876088) (lf 50031738724379) (lf 50031738724379)) (lf 101717107875993) (lf 139103322218701) (lf 3342697)) (node (lf 319523) (lf 696397) (lf 1630362445917274154) (lf 13087473688))) (node (node (node (lf 13624500363) (lf 105564793733166) (lf 13624500363) (lf 13624500363)) (lf 11879686285) (lf 113813011087502) (lf 1711436585126035516)) (node (node (lf 10403111059) (lf 15435874371) (lf 10403111059) (lf 10403111059)) (lf 1482805) (lf 14161600663) (lf 3506491)) (node (node (lf 102815008776331) (lf 138554706460786) (lf 102815008776331) (lf 102815008776331)) (lf 1548349) (lf 193520556769360) (lf 3539313)) (node (lf 1482921) (lf 13893181639) (lf 1135037413527748780) (lf 102265050841116)))) (node (node (node (node (lf 1335435) (lf 10603749406) (lf 1335435) (lf 1335435)) (lf 3825541159) (lf 14564335817) (lf 16443662515)) (node (node (lf 25840603750407) (lf 123157516910646) (lf 25840603750407) (lf 25840603750407)) (lf 26941189365777) (lf 132506252353743) (lf 3522833)) (node (node (lf 10256632912558071889926) (lf 13825409102) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 3825655859) (lf 1558296054712582170) (lf 3359055)) (node (lf 10671579287) (lf 139101174472877) (lf 1892455) (lf 85771570872336))) (node (node (node (lf 13355835527) (lf 12215148598) (lf 13355835527) (lf 13355835527)) (lf 32438747504683) (lf 5436448843) (lf 1135041811574325428)) (node (node (lf 96217938911367) (lf 15369453626) (lf 96217938911367) (lf 96217938911367)) (lf 132503030849709) (lf 14698586323) (lf 3440927)) (node (node (lf 1253401) (lf 133055940280416) (lf 1253401) (lf 1253401)) (lf 66524816023607) (lf 53332555702301) (lf 3375457)) (node (lf 15100780697) (lf 106115490054320) (lf 66528037642313) (lf 133050571571216))) (node (node (node (lf 2885804043) (lf 868387) (lf 2885804043) (lf 2885804043)) (lf 4094009387) (lf 1695823) (lf 2072819)) (node (node (lf 14027202705) (lf 133053792796736) (lf 14027202705) (lf 14027202705)) (lf 8855301943827363070096) (lf 16443416787) (lf 3408175)) (node (node (lf 50029859659787) (lf 131956831289446) (lf 50029859659787) (lf 50029859659787)) (lf 1531963) (lf 139103053652125) (lf 3506539)) (node (lf 1368227) (lf 1745091) (lf 68726792478797) (lf 10201374744))) (node (node (node (lf 86321394720907) (lf 119858445107246) (lf 86321394720907) (lf 86321394720907)) (lf 15906218125) (lf 53331750412361) (lf 3162371)) (node (node (lf 14161240211) (lf 16107044931) (lf 14161240211) (lf 14161240211)) (lf 4094107701) (lf 14094483606) (lf 3375425)) (node (lf 8043618172539944263818) (lf 68723839311931) (lf 15101305041) (lf 3252619)) (node (lf 1876149) (lf 15503843527) (lf 1657386792527724592) (lf 113260167282716)))) (node (node (node (node (lf 873787397950750854) (lf 123155906297886) (lf 873787397950750854) (lf 873787397950750854)) (lf 3825541129) (lf 1663051) (lf 16309313715)) (node (node (lf 87420906365067) (lf 12214681654) (lf 87420906365067) (lf 87420906365067)) (lf 35737416622097) (lf 123709085556881) (lf 3293463)) (node (node (lf 100615985504407) (lf 15369715802) (lf 100615985504407) (lf 100615985504407)) (lf 3691405335) (lf 990912328639266970) (lf 3539279)) (node (lf 10671595673) (lf 9298010295745849426076) (lf 128108608643271) (lf 100065222246416))) (node (node (node (lf 7305658333200028598407) (lf 1335363) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 58827026554891) (lf 7315628109) (lf 942183)) (node (node (lf 6420178585566483398790) (lf 133053390143546) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 106114751783057) (lf 14698569875) (lf 3178789)) (node (node (lf 119309428007061) (lf 15436914790) (lf 119309428007061) (lf 119309428007061)) (lf 35737953443865) (lf 139103322218715) (lf 3490145)) (node (lf 12953264273) (lf 680003) (lf 132506789404873) (lf 86871619387416))) (node (node (node (lf 10403029131) (lf 16241279011) (lf 10403029131) (lf 10403029131)) (lf 4094009357) (lf 1504245711217672206) (lf 1990843)) (node (node (lf 1812127763) (lf 13826023502) (lf 1812127763) (lf 1812127763)) (lf 102816619602099) (lf 14564368533) (lf 3162419)) (node (node (lf 85232590957988797898440714) (lf 16107044970) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 1414163272302936090) (lf 9298167940976811278492) (lf 3309933)) (node (lf 434211) (lf 1745101) (lf 110016382146554406048989228) (lf 131951596797976))) (node (node (node (lf 112711552835723) (lf 126455514972206) (lf 112711552835723) (lf 112711552835723)) (lf 1360113478899417102) (lf 62127843434513) (lf 3260675)) (node (node (lf 15944596496403) (lf 983107) (lf 15944596496403) (lf 15944596496403)) (lf 7852171285) (lf 66526963769417) (lf 3506497)) (node (lf 33537051025421) (lf 68723839311925) (lf 106994141352965631956762658) (lf 3424633)) (node (lf 100617059377319) (lf 8486430125394151096454) (lf 132506789224625) (lf 126454307012636))))) (node (node (node (node (node (lf 155655) (lf 138548935098396) (lf 155655) (lf 155655)) (lf 127005875298439) (lf 4899528713) (lf 1085497268139327664)) (node (node (lf 1171471) (lf 138550143057966) (lf 1171471) (lf 1171471)) (lf 96218744414351) (lf 62128917192721) (lf 3482023)) (node (node (lf 954862087519248530) (lf 123159127523406) (lf 954862087519248530) (lf 954862087519248530)) (lf 16443154611) (lf 14564368537) (lf 3227973)) (node (lf 12684861581) (lf 106115557187757) (lf 860261) (lf 3391869))) (node (node (node (lf 4764852231) (lf 131951999451166) (lf 4764852231) (lf 4764852231)) (lf 15637749927) (lf 120410416455883) (lf 68727597867123)) (node (node (lf 113809185431687) (lf 105565599039546) (lf 113809185431687) (lf 113809185431687)) (lf 62125695672337) (lf 132506252353681) (lf 3277083)) (node (node (lf 10671546515) (lf 14630715482) (lf 10671546515) (lf 10671546515)) (lf 101167352135846) (lf 53332555816989) (lf 3211609)) (node (lf 12953313433) (lf 175926223011896) (lf 127558852821158) (lf 113259361976336))) (node (node (node (lf 900812294115631238) (lf 14631067738) (lf 900812294115631238) (lf 900812294115631238)) (lf 102816082649227) (lf 13758980237) (lf 8121131097)) (node (node (lf 7600842271574514024582) (lf 113262583201856) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 132503030833297) (lf 6241820755) (lf 3326245)) (node (node (lf 32437673631771) (lf 16241279077) (lf 32437673631771) (lf 32437673631771)) (lf 101717107974297) (lf 139103053766813) (lf 3342691)) (node (lf 1008893188419813520) (lf 1859779) (lf 58830516477995) (lf 102264782405656))) (node (node (node (lf 13624270987) (lf 16912769148) (lf 13624270987) (lf 13624270987)) (lf 11611234445) (lf 936862535504150670) (lf 1711436585663037532)) (node (node (lf 5570453523) (lf 1876035) (lf 5570453523) (lf 5570453523)) (lf 133602945163411) (lf 14564352199) (lf 3359035)) (node (node (lf 120407060603019) (lf 16107110512) (lf 120407060603019) (lf 120407060603019)) (lf 12550824091) (lf 1585320401323098192) (lf 3457393)) (node (lf 1417379) (lf 56630151028807) (lf 132507057627309) (lf 10940022812)))) (node (node (node (node (lf 1335431) (lf 100066161770526) (lf 1335431) (lf 1335431)) (lf 8486322024707295297670) (lf 14564270279) (lf 63228563054643)) (node (node (lf 43433863553039) (lf 13087719478) (lf 43433863553039) (lf 43433863553039)) (lf 96218677297294) (lf 123709085573321) (lf 3178761)) (node (node (lf 30238650343447) (lf 13825294414) (lf 30238650343447) (lf 30238650343447)) (lf 16443220149) (lf 1008925627771322520) (lf 3211591)) (node (lf 157232243359766) (lf 106115557138589) (lf 1908965) (lf 3539325))) (node (node (node (lf 13355786375) (lf 11677319203) (lf 13355786375) (lf 13355786375)) (lf 15637881001) (lf 927853687049044106) (lf 112434528969722038816768052)) (node (node (lf 96217938911371) (lf 119859250413626) (lf 96217938911371) (lf 96217938911371)) (lf 62126769446929) (lf 8855446076609772716176) (lf 3522845)) (node (node (lf 12282224791) (lf 126458870415456) (lf 12282224791) (lf 12282224791)) (lf 100617260679318) (lf 68725987057749) (lf 3490139)) (node (lf 15101075615) (lf 12953559225) (lf 66528037642343) (lf 126453501706256))) (node (node (node (lf 1812045835) (lf 1335397) (lf 1812045835) (lf 1812045835)) (lf 837765199679471754) (lf 14832738445) (lf 8120901689)) (node (node (lf 10035389090457605750792) (lf 126456722931776) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 132504104607889) (lf 7852433429) (lf 3326247)) (node (node (lf 32437673615379) (lf 16912449637) (lf 32437673615379) (lf 32437673615379)) (lf 864792845495992472) (lf 123709890863261) (lf 3359083)) (node (lf 352291) (lf 11953940565911115726914) (lf 1630361895557480490) (lf 113259898847256))) (node (node (node (lf 7453250302387237781643) (lf 11677491246) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15906250925) (lf 1712209) (lf 16980484285)) (node (node (lf 12013723795) (lf 15436636262) (lf 12013723795) (lf 12013723795)) (lf 3825639475) (lf 14497235142) (lf 3522875)) (node (node (lf 120407194820747) (lf 16912449656) (lf 120407194820747) (lf 120407194820747)) (lf 35738222026805) (lf 1585320401323098192) (lf 3359091)) (node (lf 1876137) (lf 127007486189767) (lf 1974385) (lf 105563585773596)))) (node (node (node (node (lf 1597579) (lf 13087522846) (lf 1597579) (lf 1597579)) (lf 7046766631) (lf 15638077641) (lf 134706483716275)) (node (node (lf 43432789794823) (lf 12214640694) (lf 43432789794823) (lf 43432789794823)) (lf 35737416622121) (lf 123709085573265) (lf 3162391)) (node (node (lf 87421443301523) (lf 138552290541646) (lf 87421443301523) (lf 87421443301523)) (lf 3825655847) (lf 1558295504352788506) (lf 3408207)) (node (lf 10671579279) (lf 139100905906333) (lf 7047274595) (lf 86871082516496))) (node (node (node (lf 11208417415) (lf 12482723875) (lf 11208417415) (lf 11208417415)) (lf 58827026571307) (lf 6241755211) (lf 991347)) (node (node (lf 113810124955783) (lf 126456320278586) (lf 113810124955783) (lf 113810124955783)) (lf 106114751783081) (lf 16309199059) (lf 3473695)) (node (node (lf 10330573028832560988180) (lf 15033368672) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 66524279136281) (lf 68725987057693) (lf 3408225)) (node (lf 12953297041) (lf 1597507) (lf 66528037642281) (lf 9664659472))) (node (node (node (lf 2885902347) (lf 1335402) (lf 2885902347) (lf 2885902347)) (lf 7315234859) (lf 1504246261309063238) (lf 2072795)) (node (node (lf 7674638247921714299016) (lf 12885884992) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1466419) (lf 14295916693) (lf 3457327)) (node (node (lf 50031738740763) (lf 133056342933606) (lf 50031738740763) (lf 50031738740763)) (lf 33539064422427) (lf 9298167940976811344076) (lf 3539307)) (node (lf 1400995) (lf 1679561) (lf 68726792478765) (lf 15369175064))) (node (node (node (lf 95117487743115) (lf 123156980039726) (lf 95117487743115) (lf 95117487743115)) (lf 8707709976289488486540) (lf 44535523123217) (lf 3187075)) (node (node (lf 14161436819) (lf 16107724912) (lf 14161436819) (lf 14161436819)) (lf 3825639445) (lf 1777753) (lf 3408193)) (node (lf 8043618171440365453450) (lf 68723570860085) (lf 15101272273) (lf 3277175)) (node (lf 1026919682631073954) (lf 13893165191) (lf 1657386792259289136) (lf 119857237147676)))) (node (node (node (node (lf 1105927) (lf 10604027934) (lf 1105927) (lf 1105927)) (lf 7046897705) (lf 58829979623499) (lf 16309182643)) (node (node (lf 96216999387275) (lf 131953610063926) (lf 96216999387275) (lf 96216999387275)) (lf 62126769446959) (lf 132505178579089) (lf 3375385)) (node (node (lf 10671562903) (lf 126458467762266) (lf 10671562903) (lf 10671562903)) (lf 101717107957927) (lf 1810525) (lf 3162451)) (node (lf 10671595665) (lf 1581121) (lf 128108608643239) (lf 102264245534736))) (node (node (node (lf 13745036271623) (lf 1597603) (lf 13745036271623) (lf 13745036271623)) (lf 58827831861259) (lf 7315496973) (lf 942135)) (node (node (lf 7600770206283894702214) (lf 12483231802) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 132504104607919) (lf 16309182611) (lf 3195173)) (node (node (lf 14564139161) (lf 868453) (lf 14564139161) (lf 14564139161)) (lf 66524816023593) (lf 139103053766869) (lf 3514795)) (node (lf 15100747921) (lf 811075) (lf 132506789404841) (lf 10200834072))) (node (node (node (lf 11476770955) (lf 16241680498) (lf 11476770955) (lf 11476770955)) (lf 7315365933) (lf 114912858300615) (lf 1794235)) (node (node (lf 3422740499) (lf 14630469699) (lf 3422740499) (lf 3422740499)) (lf 100617462112403) (lf 16443482325) (lf 3277107)) (node (node (lf 87421711769747) (lf 16241279082) (lf 87421711769747) (lf 87421711769747)) (lf 1414162721943142426) (lf 9298154428528259072156) (lf 3342701)) (node (lf 434217) (lf 1876173) (lf 110016824868412175078228012) (lf 133051108442136))) (node (node (node (lf 112711552966797) (lf 11677810734) (lf 112711552966797) (lf 112711552966797)) (lf 1360113478899384334) (lf 53331750395921) (lf 3293443)) (node (node (lf 46731190542357) (lf 1597560) (lf 46731190542357) (lf 46731190542357)) (lf 93091568025198314593337364) (lf 53332287234073) (lf 3522881)) (node (lf 51129237069837) (lf 35738221912093) (lf 1035953273856082082) (lf 3449251)) (node (lf 127005875314855) (lf 1646665) (lf 132506990739664) (lf 10469851164))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10603487262) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 6715398561535624495238) (lf 5973352521) (lf 1990771)) (node (node (lf 17043571204103) (lf 102266795671606) (lf 17043571204103) (lf 17043571204103)) (lf 96768768688294) (lf 123709085573325) (lf 3514795)) (node (node (lf 1237015) (lf 13825253454) (lf 1237015) (lf 1237015)) (lf 12685090997) (lf 15101272265) (lf 3260741)) (node (lf 8117414155484147122316) (lf 106115557187741) (lf 893029) (lf 3416479))) (node (node (node (lf 2617434119) (lf 133051511095326) (lf 2617434119) (lf 2617434119)) (lf 12416589993) (lf 113813212455051) (lf 68727329415221)) (node (node (lf 96217938927759) (lf 12482797626) (lf 96217938927759) (lf 96217938927759)) (lf 35737416572945) (lf 8855446076609906966728) (lf 3293467)) (node (node (lf 12282159251) (lf 138553095848026) (lf 12282159251) (lf 12282159251)) (lf 101167352135830) (lf 68725718605909) (lf 3359067)) (node (lf 15100797081) (lf 175926223011888) (lf 127558852591782) (lf 119856431841296))) (node (node (node (lf 900812294652502150) (lf 15033172003) (lf 900812294652502150) (lf 900812294652502150)) (lf 837765199746654370) (lf 14832771277) (lf 8121131065)) (node (node (lf 1187857) (lf 119859653066816) (lf 1187857) (lf 1187857)) (lf 106114751733905) (lf 7852433491) (lf 3162407)) (node (node (lf 50029859676187) (lf 16242221170) (lf 50029859676187) (lf 50029859676187)) (lf 106115288719529) (lf 139103322218709) (lf 3178857)) (node (lf 1008911880251703440) (lf 630857) (lf 1630362445917470794) (lf 105563317338136))) (node (node (node (lf 11476885643) (lf 100067235512366) (lf 11476885643) (lf 11476885643)) (lf 15906218155) (lf 114363102478478) (lf 1711436585663037500)) (node (node (lf 12013707411) (lf 1597541) (lf 12013707411) (lf 12013707411)) (lf 6863008549520194945170) (lf 14564352151) (lf 3391803)) (node (node (lf 102815008776339) (lf 138554572243056) (lf 102815008776339) (lf 102815008776339)) (lf 12550758555) (lf 193520556802136) (lf 3482023)) (node (lf 1482915) (lf 43435608825863) (lf 1135039063399366860) (lf 95667980976156)))) (node (node (node (node (lf 1597575) (lf 102265185058846) (lf 1597575) (lf 1597575)) (lf 1384489) (lf 15638012103) (lf 13651113095330339110962)) (node (node (lf 25840603750411) (lf 113261912113206) (lf 25840603750411) (lf 25840603750411)) (lf 1450033) (lf 132505178595529) (lf 3244301)) (node (node (lf 30238650327059) (lf 131955220676686) (lf 30238650327059) (lf 30238650327059)) (lf 9002857885867424759956) (lf 1558296054712647754) (lf 3342663)) (node (lf 157232243359758) (lf 139101174472885) (lf 1941733) (lf 3383707))) (node (node (node (lf 10134610055) (lf 11678277678) (lf 10134610055) (lf 10134610055)) (lf 8560118009301034123400) (lf 981896882577490058) (lf 1135041812513980596)) (node (node (lf 113810124955787) (lf 123157785346106) (lf 113810124955787) (lf 113810124955787)) (lf 106114751783085) (lf 1728595) (lf 3359007)) (node (node (lf 12282159239) (lf 15033253984) (lf 12282159239) (lf 12282159239)) (lf 1515577) (lf 53332555767837) (lf 3539291)) (node (lf 10537345169) (lf 12953559217) (lf 62129454243913) (lf 9664544784))) (node (node (node (lf 2885787659) (lf 15435874339) (lf 2885787659) (lf 2885787659)) (lf 1417261) (lf 15906480269) (lf 66527500640313)) (node (node (lf 11879456911) (lf 12885770304) (lf 11879456911) (lf 11879456911)) (lf 7084346957107568115856) (lf 14564368595) (lf 3162411)) (node (node (lf 50029859659795) (lf 16913309820) (lf 50029859659795) (lf 50029859659795)) (lf 864792845495894168) (lf 139103322218653) (lf 3391851)) (node (lf 417827) (lf 1646787) (lf 1941613) (lf 119856968712216))) (node (node (node (lf 42333143965709) (lf 13087653934) (lf 42333143965709) (lf 42333143965709)) (lf 12684992653) (lf 53331750412365) (lf 139104664395965)) (node (node (lf 14161207443) (lf 868419) (lf 14161207443) (lf 14161207443)) (lf 4094074931) (lf 14497235094) (lf 3277117)) (node (lf 120409073901723) (lf 35738222026797) (lf 123709890961617) (lf 3309941)) (node (lf 1482925) (lf 15503794375) (lf 1657386792527921232) (lf 10469531676)))) (node (node (node (node (lf 1335443) (lf 113260301500446) (lf 1335443) (lf 1335443)) (lf 3825606697) (lf 15638143177) (lf 134706483585203)) (node (node (lf 43433863536647) (lf 15369420854) (lf 43433863536647) (lf 43433863536647)) (lf 26941189333009) (lf 132505178595473) (lf 3211543)) (node (node (lf 100615582834835) (lf 123159932829786) (lf 100615582834835) (lf 100615582834835)) (lf 3825655831) (lf 14698569931) (lf 3457359)) (node (lf 10671546511) (lf 9298023808194401697948) (lf 7047274535) (lf 10939924496))) (node (node (node (lf 13355901063) (lf 12483584058) (lf 13355901063) (lf 13355901063)) (lf 58827831877675) (lf 7315529805) (lf 991335)) (node (node (lf 113811198697607) (lf 12483117114) (lf 113811198697607) (lf 113811198697607)) (lf 97318524493969) (lf 14295916691) (lf 3490079)) (node (node (lf 10330573028832560988168) (lf 138553498501216) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 35737953542169) (lf 123709890978005) (lf 3440993)) (node (lf 15100780689) (lf 581699) (lf 108807456308923179341512744) (lf 138548129792016))) (node (node (node (lf 5033385995) (lf 16107044899) (lf 5033385995) (lf 5033385995)) (lf 4094042157) (lf 1504246261309063182) (lf 2072763)) (node (node (lf 1543675923) (lf 138551351017536) (lf 1543675923) (lf 1543675923)) (lf 63225878470707) (lf 14832836821) (lf 3506479)) (node (node (lf 50031738707987) (lf 15436021862) (lf 50031738707987) (lf 50031738707987)) (lf 1414163272303001642) (lf 8265136760400524181660) (lf 3244397)) (node (lf 1466531) (lf 1745097) (lf 68727060930637) (lf 126454038577176))) (node (node (node (lf 95118293049483) (lf 11677769774) (lf 95118293049483) (lf 95118293049483)) (lf 1433647) (lf 62128917192783) (lf 3195139)) (node (node (lf 7748434236364146507923) (lf 16241279043) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7852204085) (lf 66526963769429) (lf 3440961)) (node (lf 8043618172539877081226) (lf 68723570860077) (lf 123709823844560) (lf 3309943)) (node (lf 1368103) (lf 127007486173319) (lf 132507057856721) (lf 123155772080156)))) (node (node (node (node (lf 1543577607) (lf 15369224222) (lf 1543577607) (lf 1543577607)) (lf 11879653543) (lf 58829979639883) (lf 133605898215603)) (node (node (lf 113809185431691) (lf 133053121708086) (lf 113809185431691) (lf 113809185431691)) (lf 62125695688721) (lf 132506252353737) (lf 3424537)) (node (node (lf 10268893319) (lf 14630600794) (lf 10268893319) (lf 10268893319)) (lf 101717107957911) (lf 53332555817045) (lf 3277139)) (node (lf 12953313437) (lf 35738222010417) (lf 128108608413863) (lf 105562780467216))) (node (node (node (lf 40133852274697) (lf 13825064995) (lf 40133852274697) (lf 40133852274697)) (lf 90068884532266470469812234) (lf 14027432139) (lf 843831)) (node (node (lf 7600842263877932630150) (lf 138550948364346) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 132503030849681) (lf 8929206032956583854226) (lf 3227941)) (node (node (lf 7969822186296669536392) (lf 1876074) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524816023577) (lf 121510733455517) (lf 3539297)) (node (lf 15101075609) (lf 1630403) (lf 1049465172316979368) (lf 10939990040))) (node (node (node (lf 13624254603) (lf 983075) (lf 13624254603) (lf 13624254603)) (lf 7315234829) (lf 114912858267791) (lf 138554707230906)) (node (node (lf 5570224147) (lf 14631329882) (lf 5570224147) (lf 5570224147)) (lf 133602945179827) (lf 14832803989) (lf 3309875)) (node (node (lf 87421711769739) (lf 983146) (lf 87421711769739) (lf 87421711769739)) (lf 12685107379) (lf 9298167940976408625308) (lf 3285391)) (node (lf 434221) (lf 1876181) (lf 110016824881924623227781164) (lf 10201530392))) (node (node (node (lf 918820095555379338) (lf 131953073193006) (lf 918820095555379338) (lf 918820095555379338)) (lf 1360112928808026126) (lf 62127843418129) (lf 3326211)) (node (node (lf 117110136348821) (lf 16912449603) (lf 117110136348821) (lf 117110136348821)) (lf 12416622771) (lf 66526963769369) (lf 3547567)) (node (lf 10478164998020038606868) (lf 68723839311917) (lf 1089996469384528034) (lf 3187075)) (node (lf 100617059360903) (lf 5436416071) (lf 132506990739632) (lf 131951865233436))))) (node (node (node (node (node (lf 1138823) (lf 10940039198) (lf 1138823) (lf 1138823)) (lf 8486285992611741450374) (lf 7047159881) (lf 7852679219)) (node (node (lf 25840603766799) (lf 105565330604086) (lf 25840603766799) (lf 25840603766799)) (lf 96768768688270) (lf 132505178595533) (lf 3547567)) (node (node (lf 17044108140563) (lf 15369617486) (lf 17044108140563) (lf 17044108140563)) (lf 12416622741) (lf 15101272217) (lf 3293509)) (node (lf 1302559) (lf 103916399665309) (lf 958565) (lf 3473789))) (node (node (node (lf 4764917767) (lf 10604183582) (lf 4764917767) (lf 4764917767)) (lf 15637815465) (lf 120410416439435) (lf 68727597867093)) (node (node (lf 113810124972175) (lf 13087752250) (lf 113810124972175) (lf 113810124972175)) (lf 62126769446953) (lf 8265082710607389065360) (lf 3391773)) (node (node (lf 100615985488007) (lf 15033213024) (lf 100615985488007) (lf 100615985488007)) (lf 828762948696850582) (lf 68725718605901) (lf 3391835)) (node (lf 12953313425) (lf 175926222979120) (lf 127008761233574) (lf 123154966773776))) (node (node (node (lf 1138699) (lf 15033720928) (lf 1138699) (lf 1138699)) (lf 783720904639398026) (lf 15906513101) (lf 8121032793)) (node (node (lf 44531361898509) (lf 123158187999296) (lf 44531361898509) (lf 44531361898509)) (lf 132504104607913) (lf 7852466261) (lf 3211559)) (node (node (lf 50029725442067) (lf 983141) (lf 50029725442067) (lf 50029725442067)) (lf 106115288719513) (lf 123709890928797) (lf 3309929)) (node (lf 1008911880117485712) (lf 696393) (lf 1630362445917470762) (lf 10201096216))) (node (node (node (lf 13624369291) (lf 102266258800686) (lf 13624369291) (lf 13624369291)) (lf 12685025453) (lf 114363102445710) (lf 1711436585662906428)) (node (node (lf 14161191059) (lf 1876163) (lf 14161191059) (lf 14161191059)) (lf 8929061900174174208146) (lf 14564253847) (lf 3473723)) (node (node (lf 120407194820755) (lf 16241328242) (lf 120407194820755) (lf 120407194820755)) (lf 846779546229620890) (lf 193520556802128) (lf 3506545)) (node (lf 1417385) (lf 12027736542807803314182) (lf 1080994217999302828) (lf 100066027552796)))) (node (node (node (node (lf 1204363) (lf 105563719991326) (lf 1204363) (lf 1204363)) (lf 3288670247) (lf 13490512009) (lf 16443662563)) (node (node (lf 43432789794827) (lf 119858981978166) (lf 43432789794827) (lf 43432789794827)) (lf 35737416622125) (lf 114912858284177) (lf 3457297)) (node (node (lf 30238650327047) (lf 133054732320846) (lf 30238650327047) (lf 30238650327047)) (lf 1499191) (lf 1558296054712647706) (lf 3162443)) (node (lf 157232243326990) (lf 106115557073053) (lf 2007269) (lf 83572547584016))) (node (node (node (lf 11208351879) (lf 12214255651) (lf 11208351879) (lf 11208351879)) (lf 1400875) (lf 1679437) (lf 1103514964915290292)) (node (node (lf 113811198697611) (lf 12483076154) (lf 113811198697611) (lf 113811198697611)) (lf 97318524526737) (lf 12470512450370236071954) (lf 3408159)) (node (node (lf 6715326495144419672198) (lf 131956428636256) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35737953558553) (lf 68725987057741) (lf 3318163)) (node (lf 12953297049) (lf 12953526449) (lf 62129454243881) (lf 131951059927056))) (node (node (node (lf 1812062219) (lf 15436374118) (lf 1812062219) (lf 1812062219)) (lf 3288703019) (lf 8707854109071898132620) (lf 13872496542763149099064)) (node (node (lf 14026940559) (lf 131954281152576) (lf 14026940559) (lf 14026940559)) (lf 8855234388183685070992) (lf 14832804051) (lf 3359023)) (node (node (lf 32437673615371) (lf 15435907174) (lf 32437673615371) (lf 32437673615371)) (lf 864792845361676440) (lf 139103053717661) (lf 3457387)) (node (lf 811043) (lf 1679555) (lf 68727060930667) (lf 123155503644696))) (node (node (node (lf 9887797121270329483274) (lf 113261375242286) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 15906349229) (lf 44535523155985) (lf 1139544861982818492)) (node (node (lf 12013756563) (lf 1597546) (lf 12013756563) (lf 12013756563)) (lf 7852171315) (lf 14497136790) (lf 3350935)) (node (lf 8043618172539944263826) (lf 35738222026781) (lf 15101305049) (lf 3342709)) (node (lf 1876141) (lf 13490512007) (lf 1657386792527921200) (lf 13087506460)))) (node (node (node (node (lf 1597587) (lf 119857371365406) (lf 1597587) (lf 1597587)) (lf 7046832169) (lf 14564270217) (lf 16309313747)) (node (node (lf 43433863667727) (lf 126456051843126) (lf 43433863667727) (lf 43433863667727)) (lf 62125695688745) (lf 132506252353741) (lf 3277079)) (node (node (lf 10268893331) (lf 14630559834) (lf 10268893331) (lf 10268893331)) (lf 3691405351) (lf 14698569883) (lf 3490127)) (node (lf 87421510402190) (lf 9298023808194401632412) (lf 6912794663) (lf 95667175669776))) (node (node (node (lf 13356032135) (lf 12886237248) (lf 13356032135) (lf 13356032135)) (lf 58827831894059) (lf 5436448781) (lf 991287)) (node (node (lf 113811198828687) (lf 131953878499386) (lf 113811198828687) (lf 113811198828687)) (lf 132503030849705) (lf 16309248211) (lf 3522847)) (node (node (lf 10330573028832560971784) (lf 15435874405) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 66524816023605) (lf 123709890977997) (lf 3473761)) (node (lf 15101075613) (lf 614467) (lf 108807751456828358694338600) (lf 85772107743256))) (node (node (node (lf 9597722763) (lf 16107462768) (lf 9597722763) (lf 9597722763)) (lf 3288702989) (lf 1504246261309030414) (lf 1990875)) (node (node (lf 5570207763) (lf 13825065027) (lf 5570207763) (lf 5570207763)) (lf 92487031301390908245950482) (lf 16443449557) (lf 3522863)) (node (node (lf 50031738707979) (lf 138553901154406) (lf 50031738707979) (lf 50031738707979)) (lf 1414163272303001626) (lf 9298167940976811344028) (lf 3260781)) (node (lf 1859747) (lf 1876169) (lf 68727060930605) (lf 10201415704))) (node (node (node (lf 112710479093899) (lf 15369355310) (lf 112710479093899) (lf 112710479093899)) (lf 1360113478899417126) (lf 53331750412305) (lf 3227907)) (node (node (lf 1220629) (lf 16241942642) (lf 1220629) (lf 1220629)) (lf 4094074901) (lf 53332287332377) (lf 3473729)) (node (lf 1286173) (lf 68723570860061) (lf 1859683) (lf 3342711)) (node (lf 88859811120682653817520134) (lf 15503777927) (lf 132507057856689) (lf 15369207836)))) (node (node (node (node (lf 1543626759) (lf 126454441230366) (lf 1543626759) (lf 1543626759)) (lf 12416524455) (lf 58829174300683) (lf 1099011914909499570)) (node (node (lf 87420906365063) (lf 12214796342) (lf 87420906365063) (lf 87420906365063)) (lf 35737416605713) (lf 123709085524113) (lf 3522841)) (node (node (lf 12282175639) (lf 131956025983066) (lf 12282175639) (lf 12282175639)) (lf 101717107859607) (lf 53332555817037) (lf 3293523)) (node (lf 15100797085) (lf 1441187618913452080) (lf 127008828350631) (lf 9664225296))) (node (node (node (lf 9740205152083120300038) (lf 13825761358) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 102816082665643) (lf 14832738507) (lf 1684412238985478198)) (node (node (lf 7600842271574581174410) (lf 12885450816) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 106114751766673) (lf 1744981) (lf 3260709)) (node (node (lf 1269787) (lf 16107044965) (lf 1269787) (lf 1269787)) (lf 94300641405253634983526424) (lf 139103053766861) (lf 3162467)) (node (lf 15101075601) (lf 1663171) (lf 1080992018976014504) (lf 95667712540696))) (node (node (node (lf 10403045515) (lf 1335416) (lf 10403045515) (lf 10403045515)) (lf 11879686315) (lf 113813078204559) (lf 2072701)) (node (node (lf 3422773267) (lf 15033172035) (lf 3422773267) (lf 3422773267)) (lf 102816619585683) (lf 16443416725) (lf 3473717)) (node (node (lf 102815008792731) (lf 16912449642) (lf 102815008792731) (lf 102815008792731)) (lf 12685107371) (lf 1843297) (lf 3375473)) (node (lf 10773348927599370633250) (lf 1026937276964864194) (lf 139104396091597) (lf 138548666662936))) (node (node (node (lf 918828891648401546) (lf 133052584837166) (lf 918828891648401546) (lf 918828891648401546)) (lf 97318524510351) (lf 62128917192777) (lf 3350935)) (node (node (lf 954848893111279762) (lf 16913031292) (lf 954848893111279762) (lf 954848893111279762)) (lf 12685058227) (lf 12691900403601361141784) (lf 3178821)) (node (lf 10478164998020038606860) (lf 68723839311901) (lf 1876069) (lf 3219847)) (node (lf 127005875364007) (lf 5973286983) (lf 132506990543024) (lf 133051376877596))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21ca4b6c4b709d5 0x176a4b7c7a7053a 0xaac43449718b0a 0xa6c3ce4973853a) (w 0x114a4b9c9730f2e 0x18d44a8497588ea 0xf7a4bcc96312ef 0x1024232497b8822)) (q (w 0x18f444f497d88d2 0x1ab24c0c95512ff 0x261637889838f1a 0x1bc24c3c4fd0fa9) (w 0x26141d249898f1a 0x24bc27e87d89317 0x54c0c5498d92c6 0x248c41388bb131f))) (q (q (w 0x264e31a87d49323 0x265649586351265 0x265e054848908c9 0x24aa4ccc6870df5) (w 0x1be24c3c955130e 0x266e35a83a70d0a 0x22b23bcc77b0ef1 0x1044285499d82a6)) (q (w 0x142628483de933f 0x1cc24d0c78d0d9d 0x26960c789a39306 0x18d44bf49a78ad2) (w 0x26a631a896292ff 0x225a4d5c635104d 0x25fe4bf89550c6e 0x1b8a4d6c9a30ad1)))) (q (q (q (w 0xd6439886e38f1a 0x254424187aa935f 0x208c24187929363 0x1c1c39786c09367) (w 0x26de1e589b583be 0x62a4dcc21f0649 0x18d449549bb935a 0x1b3e4c486ce937b)) (q (w 0x16fa4dfc32d0649 0x18dc44c49c18446 0x271601684669387 0x119c4e3c43d12f5) (w 0x272e31a894e9393 0xf7a4e6c78d0ebd 0xf7a4e7c489091e 0x1a1c35b49d1884a))) (q (q (w 0x1d563b887548d6f 0x1af60ef85db0d7a 0xf2c2ed87550e05 0x1c0e4d0875e8bb7) (w 0x1ff23aac29b074d 0x1aca4e9c91f0a46 0x1ff24eac6d30eca 0xdbc3f949d786de)) (q (w 0x18d445d49d98746 0x41419249db9166 0x277e241856893bb 0x6324f0c6351195) (w 0x272423449e382a6 0x279611b82789393 0x17ca4f3c809101a 0x1d7c1d385690c9a))))) (q (q (q (q (w 0x119a326c6f10e62 0x1df436c49e98926 0x77c16b86b90db3 0x27b6095819693d7) (w 0x27be206859d0b79 0x27c6243842508c1 0x18c24f9c3710741 0xdcc33249f58612)) (q (w 0x111c2fe49f78c52 0x16cc2f749f98c02 0xa40224297852e 0x102420884ee8053) (w 0xdc1f6820693f7 0xfe424383de93fb 0x27540c649ff8812 0x280e37186f09403))) (q (q (w 0x281634186d304f5 0x168a503c18f0d66 0x26140c74a0983fe 0x1e143994a0b874a) (w 0x283e2b38a0d8f06 0x1be4508c73b0e71 0xe9450ac5671427 0x1c563b28714942f)) (q (w 0x1b5438bc73b0e2d 0x286e4d185669433 0x28763c187850de5 0x1ce434286f90749) (w 0x28863c68724943f 0x1a143744a238e62 0x289e3c286e4944b 0x28943954a298d5e)))) (q (q (q (w 0x23744218018944b 0x28ae51087809087 0x28b643188ff0031 0x20de46088370031) (w 0x211e42388e10031 0x20d645388350031 0xf7a517c3f108c1 0x14222a2c5490a8a)) (q (w 0x7fc14245098a06 0x1a0c36945498576 0x281650286f68da7 0x5be0b8800f02dd) (w 0xd5a0b8c48507bd 0x27343564a3185a6 0x17cc34387688d5b 0x18dc44646fb8df6))) (q (q (w 0x20c400c4a339222 0x1a1c36b48319116 0x28d60ff832a8daf 0x1e0a29fc53f07bd) (w 0x1a1435a4a378f0a 0x1b843bf86ba8d0b 0x2dc14346b583be 0x28ee37f83ca9473)) (q (w 0x218e4a6886303e5 0x28f64058637104d 0x19fe0ef867f0d85 0xbce1e582f31369) (w 0x1b0e13d89a10e61 0xcaa4dac4b909d9 0x65a51fc1d103aa 0x290e0b48a418156)))))) (q (q (q (q (q (w 0x29161de83c109e1 0x1cc4344871108ad 0x292605b8196948f 0x292e469863311a1) (w 0x2936443863711a5 0x293e44886371265 0x15aa528c2bb0761 0x28141d24a53941a)) (q (w 0x295e3c6871094ab 0x1e143934a598e62 0x29761f8846694b7 0x115c52fc7150d65) (w 0x118403180b894c3 0x5bc0354a6388ce 0x1692532c43f0a6e 0x7fc1454a6783fe))) (q (q (w 0xdc41b7880294d3 0x22cc1b787f894d7 0x1ffc1b788b894db 0x1f941bf888294df) (w 0xef41e185a694e3 0x29d64cd818e94e7 0x1ad64a386b5067d 0x20b6416886d0031)) (q (w 0x28fe5228a3f0031 0x20fe46c883f0031 0x2452081c3010205 0xa1a53bc7f5028a) (w 0x61253cc0af0486 0x81a53dc5510726 0x104c2de420783a2 0xb9a53ec5ff0bfa)))) (q (q (q (w 0x1fe2308c3030c22 0x29fe459881f0286 0x2a0620884150c01 0x11a4208843d0955) (w 0x1a0c3b14a8388ce 0x24d42948914950b 0xf642554a878fea 0x1e343a54a8987aa)) (q (w 0x2a361fa84669517 0x2a3e1bb823706b1 0xd2e1a681e90695 0xe9a1a6c299074d) (w 0x27343a54a91940a 0x1dae3c6876a9527 0x18042fe84470bd1 0xb323c6c1eb0456))) (q (q (w 0x28741d14a95844a 0x2a662c685e8952f 0xe8c54dca0306ad 0x2a7e3be8670953b) (w 0x2a860ef80050d72 0x17fa119c2330472 0x8dc13e4aa3851a 0x9e436783a4954b)) (q (w 0x19cc3388004954f 0x19ce3a585c88ce3 0x19ca3a5ca370ec1 0xd423346738d12) (w 0x2aa60b388468d13 0x1b42555c25f0491 0x2abe3728aad8f0a 0x2ac619783310fb9))))) (q (q (q (q (w 0xe8c559ca0306b1 0x2ade1cc83b0956b 0x79c0f48ab9858e 0x22ec11b88809577) (w 0x21941988868957b 0x2b0624683de957f 0x19a2343c6870dd5 0xddc3f946eb8b9a)) (q (w 0x2b1637187809587 0x1bda388c9cd0e21 0xe9c341c7630d06 0x23ea4e6c5f10ec7) (w 0x14fa563c8c10662 0x135c317453b8a76 0x2b263b2874e8a7f 0x99e1308267050d))) (q (q (w 0x1722565c21d050d 0x1e143a64acd846e 0xda43728358959f 0x1c0c13c46818d02) (w 0x1c0e556874c8dcb 0x1bfc38dc77d0e35 0x1bfc3be870e8e9b 0x15d2210c3cb0842)) (q (w 0xa643d7470f8922 0x9d414d8aad90fa 0x2ab64b98aac95a3 0xc92569c5cf0cd1) (w 0xccc4694ad585a6 0xfa428083de8667 0x13ba56bc4f109da 0x2b6e2828ad987d2)))) (q (q (q (w 0x81a56ec5cf0be1 0xfc423449b99372 0x2b8629b83de95bf 0x2b8e28085350ae9) (w 0x13c2572c3770fd5 0xf7a573c033006e 0x2dc2324ae989aa 0xbc01b846295d7)) (q (w 0x2bbe1f4846095db 0x17ec2ff82270b79 0x140428283de95e3 0x2bd61f984f095e7) (w 0xcaa551c5cd1545 0x79c1a74af785a6 0x2b8629a8ae095f3 0x11a20b8c48b02e1))) (q (q (w 0x12442304afb816e 0x2bfe10f820695fb 0x62580c9b90655 0x1bfa3dec7c90f7a) (w 0x1bfe1e58005153e 0x3ec07c803d0076 0x18c201dc133026a 0x6201ec66d0616)) (q (w 0x12741ef40fb83c2 0x786170832a826b 0x15ea185c68706ad 0x287c2b2457b8b12) (w 0x155c1ec85588cdb 0x156639d87668aaf 0xa1a50fc4b709d9 0x268c2b24a9f8572))))))) (q (q (q (q (q (q (w 0xc92582c18b1607 0x1e143574b0785b6 0xd5c514818c9613 0x10242d24b0b86e2) (w 0x28a41ac4b0d8826 0x2c461bf83a2961f 0x13822f4c4490bd1 0x158a589c4e909ce)) (q (w 0x11d458ac45514b2 0x2c662e785c4962f 0xae015840f0089 0x2c2439342298452) (w 0x54c288898f081f 0x4d624b81348e4f 0x2c2620e81450a21 0x18042fd826b0bd1))) (q (q (w 0x1d3c3b287288bd3 0xf7a3a7c5cb0a1a 0x2a042fe8b1b8bc6 0x26b64d6818c963b) (w 0x13c258fc1430315 0x14842884b2187e2 0x2b2e565828a9647 0x2c96233802f14c5)) (q (w 0x2c9e033805f08c9 0x143c594ca230ac9 0x15662ac87389657 0x1ce62d6847f0bd9) (w 0x2cb62b48a5908a5 0x2cbe22a8a5f031d 0x21e2598c4750bd9 0x2cd64408b338c6a)))) (q (q (q (w 0x2cde0fd85bb0b45 0x159259cc4710ad1 0x1ccc2b24b3b89fa 0x17b23c1c7830f0a) (w 0xf2a59ec5650ab2 0x47c3df47098e12 0x2d0650e8668967f 0x1194398846b0acd)) (q (w 0x2d1639885669687 0x2d1e39e89991621 0x13b25a4c3770fc9 0x15925a5c4eb006a) (w 0xddc1ab4b47968e 0x2d3e0d482cc969b 0x2d465a583f909d5 0x6325a9c4750acd))) (q (q (w 0x11d42f849a39346 0x1f940cf880896ab 0xc94019820696af 0x288c2b34b598646) (w 0x283e507866896b7 0x2d7622484470ae9 0xca25afc1bb0f7d 0xd141914b61844a)) (q (w 0x2d960a98b2a96c7 0x168a5b3c0ed0649 0x1cc42b24b6983f6 0x2db6594850c96d7) (w 0x190c2f6874b0cc5 0xfd42d34b6f8c8e 0x16844e085a696e3 0x2dce32286649383))))) (q (q (q (q (w 0x1e5a5bac15306b5 0x4140c74b77836a 0x2dee0a9851096f3 0x13ac278811f0a15) (w 0x1c1e38383ca96fb 0x159a5bfc33d0745 0x11dc044845514b2 0x1d363a683ca9703)) (q (w 0x1caa523ca470ad1 0x2624392472b8e76 0x5240a98b568e4b 0x2afc19e8b3e9313) (w 0x4fc2874abf90d2 0x2d5e2358568967f 0x199a5c1c3f109d5 0x2240c64b85958a))) (q (q (w 0x2e261f08456970f 0x29860448a610319 0x40a014c2210051 0x75c2bd410381ca) (w 0xb9e0ea82e68443 0x82a102c1d10409 0x163c317420b83a2 0x15f60eb857c8af7)) (q (w 0x91225ec3c10979 0x74c124424583a6 0x91e0e982468493 0x27ba104c1d10411) (w 0xef41fc462f8b16 0x18b62c7862c87f3 0x27d2172c1d505c9 0x163c31849ef8b1e)))) (q (q (q (w 0x92e0e9824a8c63 0x179a216c3bf0859 0xefc21545e78b1a 0x10a61df84288857) (w 0x16fa4e3c3bf138d 0x16342f245bf8b16 0x16f62c585bc8bcb 0x2ab2308c1d50c21)) (q (w 0x163c29f49f58736 0x2aae0e98aaa8a7f 0x27f201ec4db0079 0x160c2da49fd83a2) (w 0xf9e1da83e68b6b 0x16da11ec1cb0479 0x161c31545b78b06 0xb5e0e682d68c57))) (q (q (w 0x17622eec5850bb9 0xee425745d98b0a 0x7de0e481f6895f 0x29ea0e7c1cf0af1) (w 0xef44ff407b80f6 0x27ae0e689ea8af3 0x299235ac85d0d69 0x291456b49ff8a96)) (q (w 0x8ce0e5823294cb 0x1233dc67b0009 0x19d4002467d8cfa 0x19de33b80048ceb) (w 0x77a002c6790009 0x1aec0ef46798d72 0x1aee35f81de8d73 0xbea0efc6c103bd)))))) (q (q (q (q (q (w 0x1c041e542fb8dbe 0xf2e38283ca8d7f 0x18fa360c7730c7d 0x1ddc31f46df8eea) (w 0x1a9e3c286a68c7f 0x1a3a34ec77b0d39 0x1cec354468f8eca 0x1a4637e86908d53)) (q (w 0x1aaa34fc6fd0d3d 0x1df439f46ab8dfa 0x1a4e3be86928dfb 0x1b32362c77d0d89) (w 0x1dfc33a46cd8efa 0x1ae63bf86b88ceb 0x19da35fc77f0d7d 0x1d743ab46778ee2))) (q (q (w 0x163ae80048e03 0xf2a35dc75d0d75 0x1cbc34c43cb8eba 0x1a9639786a48d33) (w 0x19ea382c72f0e3d 0x1cbc383467b8e5e 0x1b2e37786ca8e0f 0x6233ec6ef0cf9)) (q (w 0x79400c41d183a2 0x75e0eb801883cb 0x620e9c1d30031 0x78c00c41d583aa) (w 0x1bbe41c801883c7 0x6238fc84b0031 0x213c00c472f900e 0x1cfe42d80188e77)))) (q (q (q (w 0x623abc8570031 0x217c00c475d8fc6 0x1dc642980188ecb 0x7ca00cc7950031) (w 0x440f9400b8016 0x5600a81f28023 0x73a0f9c83b03e5 0x8820e7c5810776)) (q (w 0x16242be42218786 0x18be111862e8afb 0x75a01ec58f0079 0xecc37741d78786) (w 0x1c7e472871e8ddf 0x1cba0f9c8e703e5 0x23ac39d472f9026 0x1cfe47b873e8e77))) (q (q (w 0x1d723abc8f30ead 0x23ec3b2475d8fde 0x1dc647787708ecb 0x27fa00cc7a10031) (w 0x296c38947738896 0x79c2de86008eeb 0x2bc43bbca9904d6 0x1df60a48b4c8ef7)) (q (w 0x263a3bfc12b10c9 0x6dc3f247858d6e 0x4400581d48f2b 0x1f8e1b783a28f43) (w 0x11242ff4807867a 0x20ee19e83a69073 0x146c2a58b490ccd 0x213e57f832a9097))))) (q (q (q (q (w 0x214e00480ed1601 0x17c242bc3530b91 0x1b7242dc3a50d06 0xca242fc2d70cf6) (w 0x297c0c648e583ea 0x10b24ffc45911df 0x119c2308a7b80c6 0x18041358a98955b)) (q (w 0x103c2894ad78bf6 0x2d261be867e95ff 0x2d364b98a710749 0x20240d480c70f2d) (w 0x114c22c872702fe 0x13ac27683e1020a 0x1cb439486ab0e2a 0x1f941bb81490a22))) (q (q (w 0x146c26a8547099e 0x1442063c41d10ce 0x14a40a486691456 0x1dfc4044b8b86ee) (w 0x1adc3bfc98f0c6e 0xf8408284530e32 0x220425984eb09da 0x31c280857508d6)) (q (w 0xf7c43d886f083a 0x1944441886d10ee 0x195c438865910ce 0x2e362598b82818f) (w 0xf7c59a80c70a02 0x2c22063c86d10ee 0x15dc4e04b8f8a52 0x2a2c22985c507c2)))) (q (q (q (w 0x25cc2f8875f14ae 0x27325c8c46b0932 0x1e5c4b9833d08f2 0x21a40d881b50f7e) (w 0x2dde0448b76939b 0x2e4e0e7867d0e85 0x106420e8a2f10dd 0x2e5e14683a4972b)) (q (w 0x4400a800b1059 0x23be47784549733 0x240b94b9b8112 0x22423c88ee973b) (w 0x2e862228b94973f 0x212c146864513e5 0x21f44cc87810bfe 0x14442e7872d1442))) (q (q (w 0x146c4408ba11716 0x1f940a484450892 0x2e1c437484b8a96 0x14443968a2f0d6e) (w 0x6fc4048797172a 0x52442588690356 0x10fc2a584450fca 0x21ec0638b350a36)) (q (w 0x196443386511106 0x2e445c587949097 0x21f443785cf083a 0x2cd443b8497090a) (w 0x1944441887b018e 0x21ea063c65910ce 0x125e0638b35172a 0x17fc1ab83af15a9)))))))) (q (q (q (q (q (q (q (w 0x42c43e868710ca 0x17342e7872d020a 0xddc5c585110e4e 0x20243f281530a52) (w 0x6323cac1ab036e 0x1e5c4048005010a 0x12bc0da819f0e3a 0x149429480e30fca)) (q (w 0xd5c28885130476 0x2624415886b06b2 0x1bc44c186e31442 0x21a41b8833d0746) (w 0x125c28387bf0f2a 0x220442580c70aea 0x1944441887b0c0a 0xc92063c65910ce))) (q (q (w 0x26fa24bc2e30242 0x173c5c5479585a6 0x31c32b88709097 0x26261fb84f0818f) (w 0x21fc4dfc6331101 0x143a59ac0c715ab 0x17342ff4b91881e 0x2e8e14686691743)) (q (w 0xea25d2c71508b1 0x143a1d4c78b1332 0x1826333877d0c12 0x2e9e0c589850745) (w 0x7425d4c10509dd 0xb4c4ee4bab805e 0x17643838758975b 0x2ebe031882c8eb3)))) (q (q (q (w 0x17562eb85d5136d 0x1df22ebc5cf0bd9 0x13b25d8c72d0d0e 0x54c5c34bb3895a) (w 0x14a40a48608976b 0x1bee37d83a68c13 0x2ede0a285290a1d 0x1efa429c0f310a5)) (q (w 0x6c443489731076 0x13c241dc1b5036e 0xc42784bb987c2 0xf9c1e384ae9777) (w 0x38433e870d0e42 0x14342888023009e 0x28442b44bbd92ea 0x2e6643b8b98977f))) (q (q (w 0xf9a3a6c74d095d 0x15441ef4bc18046 0x19fc3ad454f8a9e 0xf8425684ea8aa3) (w 0x3b425e4bc38a1a 0x16825e2c4ef09d6 0x143a5e3c3ed0b72 0x19444414bc9895a)) (q (w 0x2f364df887f1797 0x2dbc5e7c5cf10f5 0x21f423a8881179a 0x2f4607084ae96df) (w 0x2f4e2ff84130bf9 0x73c25787050e81 0x2c8c28685c501c2 0x198c3c08a211516))))) (q (q (q (q (w 0x21ec20e8bcb17ab 0x169a5ebc87f0b9a 0x21a25ecc3f70406 0x2f6e14682cb074e) (w 0x2f465918bd10a19 0x2f0622a8bc108a5 0x11dc2ff8bdb0f2d 0x266438a8bc108d6)) (q (w 0x1c745e8872d0e52 0x174435f83cb0e16 0x1074435887517aa 0x190c5eb887b179a) (w 0x13d427c86350c96 0x17465b78881137e 0x21ec20e8bbd162d 0x18d43988a571442))) (q (q (w 0x20ac43584750ac6 0x2dbe2e889bf1102 0x220a5dec2cb0c01 0x13141ef86630bbe) (w 0x173443b886d097e 0x8c0708b92979b 0x144428685c5009e 0x2884545845308aa)) (q (w 0x10742b1873114ae 0x2f4650885649727 0x3843a687831799 0x21ac43a85110a1a) (w 0x2f443a84b299652 0x2ca45e385770b8a 0x17345c9847108da 0x10742e8882b10d6)))) (q (q (q (w 0x220431a887910f6 0x2ca64df8b6f10fa 0x1c2c25783c71781 0x38400286750e3a) (w 0x1444286804f0046 0x295c510845308aa 0xc92011c5630e62 0x2e641968abf05ba)) (q (w 0x16ec16182cb0c9e 0x22042fd85ff0b52 0x13142b287350ef2 0x144428680e10e9a) (w 0x21ec20e886b10ea 0x1cc4510887f10ca 0x11b423b87970aca 0x2ca4011846b08e2))) (q (q (w 0x18dc43c887b083a 0x17445b7887d0c6a 0x26fc440882b10d6 0x38608f84ee8047) (w 0x21fc01185211795 0xe2c0084023937e 0x174623a8568878f 0x21fa385c12d1311)) (q (w 0x20ae44086330cae 0x8e011887590e2 0x199a3a4c67f0e91 0x284c2b247838f06) (w 0x10411649898746 0x40e081813c8083 0x8b62d3840d0b45 0x159255fc36f0cd9)))))) (q (q (q (q (q (w 0xfdc2774b298a66 0x2e4e50d818a96df 0x2e6608e81171059 0x2f062d483e10b41) (w 0x21a25e5c8570a21 0x29c45bf4b4d969a 0x29c64348b4d16be 0x175419d82a70741)) (q (w 0x19a433386290c4e 0x20ee41d8a708bab 0x12762ba849d1669 0x29c61ea83ed1789) (w 0x2edc0c78b770fc9 0x12b4082812b1012 0x21941f684eb09de 0x288431a863710f2))) (q (q (w 0x21f441d86f11306 0x220432b849d10e2 0x2b5406385051106 0x2cca24ec02310e6) (w 0x20ee25b84eb07da 0x16e456b4b4d9102 0x22045998b5f87a6 0x12742b88ad5018e)) (q (w 0x27325bbc02310e6 0x21f45a6855b179e 0xf54282849d16ee 0x220456a80c707a6) (w 0x127601188731106 0x12b43578a5b176d 0x10240a284eb170e 0x141432b857510e2)))) (q (q (q (w 0x20ec2ad49cd818e 0x1f944048797139a 0x14140db81ab037e 0x2b5406383d307aa) (w 0x21cc4408883093a 0x297c22a449d8046 0x22420e8b2e9077 0x4ac3cb880910f6)) (q (w 0x13bc235849f020a 0x21e443283ed0aea 0x31c44086350c6e 0x21c4011887315aa) (w 0x21cc06385051056 0x62a3cbcad50046 0x4ac40481451722 0x13ac27784ad020a))) (q (q (w 0x18dc43c886507da 0x2b5406388810c6a 0x15343f2856f0a36 0x21cc3cb853910e2) (w 0x1dba011c49d0046 0x14cc2b3449d8cfe 0x150429e83de8edf 0x15060948b6e8a7b)) (q (w 0x1e5e22a87110be1 0x283a3f2ca0d0cd1 0x812404c53306ee 0x20ae2d185a1006e) (w 0xcac19482fd05cd 0x283e0938203139b 0x2e22597c4f30ad1 0x2d360cb84ef0106))))) (q (q (q (q (w 0x2dba4e3c4cd138d 0x11144bd4b77825a 0x50c1ac497b89aa 0x2e461b883a29713) (w 0x2cba5e6c3710749 0x19ec3644b2f88ea 0x2f5616f832a979f 0x19b25ebc3d51669)) (q (w 0x12b42894bdb86e2 0x2f7e511851097bb 0x14325f0c46b0bfd 0x2a5c3334be396b6) (w 0x2f96085818a952f 0xec25f3c3790745 0x1c6422b43838706 0x2fae0c4850e97d3))) (q (q (w 0x1682304c3770c11 0x27142774bed87e2 0x27441649c587e6 0x2ebc2334bef8146) (w 0x2ebe1f88a2f138a 0x13ba5f8c5590be1 0x2e0c1f88baf01da 0x2fce0308464975f)) (q (w 0x13c25fac1251641 0xa9c33f4bf7895a 0xbac4f542a78542 0x2fee20c846497f3) (w 0x18aa5fec02f0409 0x2e523b6c7070eda 0x19045e58b3d08d6 0x2a2c51b86630cd2)))) (q (q (q (w 0x173c39887331442 0x21ec599887d0aca 0x196432b886710e2 0x21cc56a88811106) (w 0x18aa43dcad50ca2 0x494276449d893a 0xfc4070462b8976 0x18d431b887910ca)) (q (w 0x13cc44084fd0f7e 0x21cc011886f10f6 0x21ee22085fa81c3 0x2bba43ec4871581) (w 0x12ec2764ac1891a 0x20b401785a695df 0x2e6459084bb0c2e 0x21b41f889c913e2))) (q (q (w 0x142c59983d910ee 0x21bc07083d307b2 0x20b656a88810046 0xfc45178a7b08cd) (w 0x195c4168b3313e3 0x2204011886f15aa 0x2c84082877e905b 0x195c43388711666)) (q (w 0x1adc011886f0cb2 0x158c1ef873d0966 0x20b42358487091a 0x2b54439887710da) (w 0x2204011886f01c2 0x12cc43e477f89e6 0x21dc4368b83175e 0x219e1f48aac905b))))))) (q (q (q (q (q (q (w 0x8c437882d1665 0x1dde2208776905b 0x2bc2438c87b15ad 0x103456b47778eee) (w 0x12341e98657155a 0x2b543bf882c90f7 0x1462070c88101c2 0x11a222fc4f108be)) (q (w 0x8ec2e5477f87ea 0x220c2908874905b 0x2dc2070c87301c2 0x133425e48738406) (w 0x13bc0768b8290eb 0x6642854a7b87e2 0x168420a89c09667 0x2dc610e8204967b))) (q (q (w 0x38456ac65115a9 0x2e5623589ba81c3 0x277c5ccc5590be5 0x6d40704baf8906) (w 0x21fc28280c69797 0x5c42ba80e1137e 0x8c43780e117ae 0x298a5ffc86d10ee)) (q (w 0x15bc0cf83e9138a 0x2f5c0b88bff166a 0x21dc011886f01c2 0xd6259acbcb10da) (w 0x14142ba4a25944a 0x2f5c0b8855b1797 0x21b443b802310de 0x21fc06383d3166a)))) (q (q (q (w 0x21fc32b80e1137e 0xb4c1914023937e 0x8e56a802281c3 0xec2436c10b0e4d) (w 0x1f942b2486f851a 0x120c5f889de90ef 0x2b562998782937f 0x1fa59acb990ad1)) (q (w 0x524287407f8886 0x2e662d485f28887 0x2f5e01980ed03a1 0x2f6a5f8c3f309dd) (w 0xfc44bf4bdb8a42 0xe8c322866697ff 0x10dc26482f29803 0x5fc0be821504ae))) (q (q (w 0xbce28384ee84af 0x132619e8533168d 0xe925a3c33d113d 0x28545e64c0386de) (w 0x12242164c058a42 0xddc3344c0788d2 0x302e11782869813 0x13344e44c0d86b2)) (q (w 0x303e57a83f309de 0x2b72608cb411799 0x16d43274c138d06 0x13f419e89888b6b) (w 0x305e3678278982b 0x30660a5814f0cf9 0x199a60dc33717cd 0xbd61bc83a305ea))))) (q (q (q (q (w 0x307614782930cf1 0x307e1b88ab31799 0x30860a681510cf5 0x308e2a5854707bd) (w 0x148c55f4c258aea 0xdac19a83a2957f 0xa3c14981de984f 0xbc1408b709853)) (q (w 0x30ae25d8b2096e3 0xa22616c5231655 0xa646024c2f8142 0x54c5ef85629863) (w 0x2f7e15882868ac7 0xa2a619c0af08d1 0x27aa61acacb0412 0x2aac1454c3781c6))) (q (q (w 0x10f42164aab8512 0x5a40b288309873 0x30f652c84549877 0x9e261fc2230411) (w 0x5245474c41853a 0x31160a2818c9887 0x2b4a623c4d10af5 0x31261bb8a8f158a)) (q (w 0x312e1f980a308cd 0x11a44bd805f0a31 0x2b4a626c42708c2 0x13ba627c48314a6) (w 0x29f2628c4eb17ae 0x1b92629c1e70562 0xe92372cadd046e 0x21d42774c559566)))) (q (q (q (w 0x316607581d498af 0x13ba61ccc3908cd 0x2bec4e3c467138e 0xfe262dc3f315ea) (w 0x13c42768c5d8816 0x2a82630c4b918bf 0x4ec2854aa184a2 0xaac6098bcc98c7)) (q (w 0x319621585189827 0xa2a633c1ff0651 0x2bea634c1d303a2 0x316a635c3bd077e) (w 0x30d262dc0b70252 0x119c23283f100d2 0x4a4091884298db 0x169c111820498df))) (q (q (w 0x2abc1ac42058b42 0x31ce11b892c98e3 0xfcc57a84cd09dd 0x24bc24a87a698eb) (w 0x2aa263bc29b0532 0x31cc4564aa982d6 0x2abc1aa4c798cb6 0x1c0e38185c8955f)) (q (w 0x1ef263dc4150b49 0xfc42d34c7d8246 0x32061f8820498ff 0x7a410f82e70649) (w 0x13c2641c9cd040e 0x15642b54c8598ae 0x14cc624456b95ba 0x322614e879a990f)))))) (q (q (q (q (q (w 0x16242c58bed1271 0x2b7c4e38b209917 0x138c4e449c787e2 0x1b3c13b4c8d899a) (w 0x323e21284648d9f 0x172a648c2c10705 0xfc42d24c938832 0x105420684ee992b)) (q (w 0x19dc346806e992f 0x1a361bb87fc80df 0x3266132827100d5 0x13c4276803118b9) (w 0x320c01789cc98bb 0xbc01885a69937 0x327e07984ec993b 0x219a650c50b09d9))) (q (q (w 0x2f32433c3d313f6 0x11ac5fd4ca38532 0xd540fa80e0994b 0x38636b868704ee) (w 0xca4191812718b1 0x2b5c2068466994f 0x87455b448d891a 0x49c10381e903ce)) (q (w 0x2a3255bc3250646 0xfac63d4ca98166 0x2bde0fa8af687d7 0x7da63dc2730021) (w 0x5f2655c6750d8e 0x1e4a07cc14701f2 0x1e8a656c08b012e 0x32b66568815010e)))) (q (q (q (w 0x2542657c4790be5 0x15a2658c89b0c7a 0x1fc261ec475187a 0x32ce45488150286) (w 0x22dc41181430ff9 0x1d8e14d8762996b 0x32de405863d103d 0x32e64ab863d1141)) (q (w 0x1cfa65dc47508a9 0x32f64a280110016 0x32fe15982ad0015 0x22c4008800b1069) (w 0x74c0e882849983 0x330e0f980110016 0xa1c142805f1755 0x330600a8cc09757))) (q (q (w 0x1cba661c0151985 0x331640e800b0022 0x3312663c71108a9 0x2b4a662c81d002a) (w 0x33261bf85290752 0x2c0088015106d 0x2c441b4ccb9192 0x18042238a98999b)) (q (w 0x5940cb44478bfa 0x2ac6664ccf8226 0x90405881d2999b 0x334615882850512) (w 0x334e112821f0509 0x335623b84831219 0x335e29085231005 0x142a66cc70b18b9))))) (q (q (q (q (w 0x13f43db4cdb899a 0x13f43e64cdd9002 0x325c2de4cdf9246 0x10ac28c865c99c3) (w 0x22b429187e899c7 0x339e52b845499cb 0x1d0e33f8743039d 0x1152674c41d08a5)) (q (w 0x12ec62f4ceb883a 0x2b9c01b8c5699db 0x4a4058819698af 0xf845d2872899df) (w 0x4ac51f4ba58a1a 0x33ce0fe832a99e3 0xf7a67ac4770ad1 0x27c51f4cf7896a))) (q (q (w 0x65a04fc12b0132 0x33ee2778cf98062 0x316467ec0bd032d 0x33e60948cf899ff) (w 0xf4c1ec84bd1941 0x1fcc29989249943 0x188c4ad4cd799ae 0x155626a85549a03)) (q (w 0x1baa642c6591909 0xd9414546eb946e 0xd7e1af8cd286cb 0x340e1e983d50ab5) (w 0x2082543ccd7150d 0x13f44df4cd78b9e 0x13b45a5812e9a0b 0x327410082889a0f)))) (q (q (q (w 0x19642be85a29a13 0x126424f83de9a17 0xb401982888933 0xadc1588cc4893f) (w 0x343e1ec84a69a1b 0x344604e80a30e5d 0x334c14480610491 0x334e112821f03ce)) (q (w 0xf541e6813516bd 0x344e31d880a96bf 0x144268ac1350ae9 0x12841ef4d17883a) (w 0x8ac20a85be9a33 0x7dc0ed82d69a37 0x37c33d86c90dba 0x9e41aa83590042))) (q (q (w 0x1bc44d086e304ee 0xd6268ec2370742 0x26843718279009e 0xe8468e86f11a3f) (w 0x8dc68f4d1d846e 0x348611b85c69a3f 0x5d2691c521102d 0x2a42324d2580ce)) (q (w 0x7b41cb4d278926 0xe4c3374395872a 0x6ac41343938a9e 0x34a601b8c50872f) (w 0x29f2695c4130b7d 0x1ee2696c1ef04de 0x3cc1734d2f89fa 0x12a230ac3030c2a))))))))) (q (q (q (q (q (q (q (q (w 0x742698c3d507b2 0x257a699c16702d6 0x4943974d35883a 0x34e600881d09a6f) (w 0xb9a69dc0610509 0x34f6194832301d6 0x1dba69fc5e70cdd 0x6bc3c987e10906)) (q (w 0xe2c662476f8372 0x2bc6364d41871e 0x34ee69d828898db 0x350e16382c11989) (w 0x351624884a31959 0x351e69e835d0645 0x352611382230511 0x27b40b48165147d))) (q (q (w 0xf4c2464d4b8256 0xf4c216897c891b 0x226c23a888c9a9b 0xb4c310830c9a9f) (w 0x5f41ab866701ee 0xddc3538a27146e 0x285e1b78a169aa3 0x2f5a2bec3c30af9)) (q (w 0x17403f4bd78782 0x2fbe0548bee80ff 0x1e82688c0a71a21 0x4b467947a1802a) (w 0x1d361dc874c99e7 0x1db2507c009141d 0x1c636476d8b0e 0x32361e08c8c98db)))) (q (q (q (w 0x33621c9c1ef0725 0x7bc58e4cd9805a 0x31360098c4c963b 0x302607c00d181d) (w 0x1e8205fc0bf000e 0x196c64240c183e6 0x314e0f78c528f43 0x1dba642c2ab1991)) (q (w 0x22c4660476f8346 0x2eee0168bba9983 0x2732664c6850319 0xdfc54b4d5383fa) (w 0x2e760038b9c9aab 0x30fe01b859d187d 0x6ac3cc84831121 0x14cc5e84d57834e))) (q (q (w 0xd041c683b09ab3 0x244c23b87b49ab7 0x1e4423b87f09abb 0x34ec13282489abf) (w 0xd041d84d61850a 0xd141a08cc29ac7 0x359e1e98a989acb 0x20da6b4c41d1715)) (q (w 0x2c1a6b5c013002e 0x16342fe4b078242 0xbfc1924d6d8b16 0x35c601683289adf) (w 0x2b4a6b3cd670b79 0xcaa6b9c733146e 0x35de0908d7585c6 0x9040f14d79999a))))) (q (q (q (q (w 0x35ac16e82e31996 0x171e2e785c69ad7 0x35ee00881f303a1 0x16fa5d5c0651755) (w 0x526bec5a3045a 0x16ac4b54b07960e 0x34cc4f645ab92ae 0x133c25485749aff)) (q (w 0xea254c3d507b2 0x1d242db403b808e 0x329c0fe81d08e93 0x1e9c23c89029b03) (w 0x2d4057872e9b07 0x4400a873a9b0b 0xab615982ad197e 0x2c00880150ec9))) (q (q (w 0x26fa6c3c949197f 0x4ac5224d898b9e 0x363620e85129b17 0x2b5a6c7c41d0b95) (w 0x13b26c8c5fb089a 0xb405d44d189a2 0x20ea6c9c2891a76 0x12440e1483b883a)) (q (w 0x47c1924d95892a 0x36660d987e09b2f 0x9ca6cdc54b15e5 0x1fe203ec5e500fa) (w 0x540eb4d9d8a52 0x367e2c4800b0022 0x7426d0c2d90181 0x14a44914da3802a)))) (q (q (q (w 0x1aec3764da59002 0x1dfe05a877e8ddb 0x2d4a6d3c4b71695 0x42433e4d739ae6) (w 0x2b4c3a58adc9b53 0x36ae15e82868e97 0x2ba26d6c2a70e11 0x13b42788a450816)) (q (w 0x36be02c827295d3 0x35c269bccf31a6d 0x3a41924d71805e 0x1ee26d8c2df06ce) (w 0x1dbc40c4db3823e 0x36d614e87928edf 0xc926b3cd67088d 0x7fc1914db7824a))) (q (q (w 0xca40fd8da09b73 0x26ac40f4dbb864a 0x36f631a881e9357 0x209a6dfc46b08ad) (w 0x18a40ef4dc18c66 0x37160958c669b87 0x31f26e3c1a90f1d 0x2c3b84c7d8252)) (q (w 0x372649e80150022 0x372e00a800b03a5 0x54008800b107d 0x18f44184dcd920e) (w 0x107458a4dcf8e76 0x50c3f94b158116 0x374e0c689e31ba3 0x27926eac6391165)))))) (q (q (q (q (q (w 0x2c52381c2370e06 0x22ac3cd88a90a46 0x2c5645a87e9115a 0x375e481841d1229) (w 0x253a6ecc59708ad 0x54c6e84ddb8c72 0x37761d785fc9ba3 0x243a6efc41d0e4d)) (q (w 0x18f43ea4de18116 0x379631e891a9bc7 0x225e31c863b112d 0x379e44282371131) (w 0x32fc1a0882b1301 0x20ac4bf49818afa 0x32f265fc57d1057 0x32fc1a080150c66))) (q (q (w 0x168c4bf49819302 0x15f44c08345043e 0x259c31d889e843f 0x18cc31b889c9303) (w 0x18cc3ed49819302 0x1c0068d28997f 0x37a631989329a53 0x35944c04deb9262)) (q (w 0x1f8210fc58d043e 0x248a6b2c14902a6 0x37be4908ded8c66 0x87a6f8c1450fd1) (w 0x19446ee85e1075e 0x19ae33585fc843f 0x377613c89d513c5 0xec26f9c0110031)))) (q (q (q (w 0x24c2335c21f0cd6 0x5465e4df58c66 0x9e450c8454997b 0x37de31988ba9433) (w 0x21c6ee4df99172 0x7d409583289bbb 0x8dc37386d304ee 0xb4c09583249bf7)) (q (w 0x37ee11b8dfb06b6 0x52440086330ffd 0x2572415c82b1bf6 0x20ac6fdc95b0c66) (w 0xb1c14686510afa 0x67433582bb0046 0x11dc58a421f843e 0x20ae3cd855f1152))) (q (q (w 0x1954328821f1bf1 0x87e32886531bde 0x377258ac08713c5 0x1ec44128dfd846e) (w 0x37f44134dff92b6 0x37fc319895d0f66 0x37bc6fc82cb051a 0x19ac15d8023043e)) (q (w 0x87e32a86530ca2 0x2692335c4950c01 0x1162700cb53012e 0x135c4f74e03812e) (w 0x381e14d83a49c0b 0x281a704c32f0745 0x25c0c74e0b812e 0xa640438a749c1b))))) (q (q (q (q (w 0x18402b8c7a9c1f 0x2b444b988ce98f7 0x2d065a089f29c23 0x2be2709c5cf1a41) (w 0x28942884af983da 0x1a6e4c1869a944b 0x3472518ca310655 0x18dc31a836b066e)) (q (w 0x21c0c64e158c66 0x386629587069c2f 0x8f25a4c3791691 0x14ac384405180a2) (w 0x14413d423d8a5e 0x13e459c405184ee 0x38662978e189673 0x1d0a557caaf04ed))) (q (q (w 0x7da311c6230c52 0x1d0e13b82790042 0x11fc2f684070ad1 0x168c6a48d7c9c37) (w 0x387e70c86629c3b 0x14bc29584750841 0x2b4c56e8e1b0a42 0x1be451b8a851422)) (q (w 0x173c1d286f30dee 0x386e36287428843 0x4140c54e218cf2 0x3896117835a9c47) (w 0xe82713c0a31519 0x1d844cc8a3716e6 0xea433247618ed2 0x1d842f786410c92)))) (q (q (q (w 0x10e621c85da8753 0xa1a2edc5210acd 0x1c341f34761815e 0x1c362138bd687cf) (w 0x2f42714c6430ccd 0x199c54b87890c96 0x1914321898897a3 0x109c232498997a2)) (q (w 0x19c2715c09d17a3 0x2a8c1d2414f829e 0x128c3004aa38cd2 0x38be1558cae9c5b) (w 0x38c633485c10a21 0x263a719c4050e99 0x38ca71ac5211606 0x8bc54f4e338982))) (q (q (w 0xd640418c0a953f 0x20c1444c0b831a 0x1adc3438c0a9c6f 0x38ee24185da9c73) (w 0x1bfa71ec10f0ce1 0x132c06a801f080a 0x159c33384370092 0x5f40c6818b0aca)) (q (w 0x1a14508878102fe 0xd5c37486e30d52 0x1261bb81430a66 0x10de0a985211725) (w 0x2e1c265c40f1611 0x260c3788e088dff 0x148c2214e3f97ca 0x390e0a183569c83))))))) (q (q (q (q (q (q (w 0xd5a722c4830be1 0x2e1a723c3a30622 0xc5c1aa4e498d6e 0x392e4d086e304ee) (w 0x27cc1888313155d 0xc461b88e4b0de2 0x17fc540844907bd 0x1126165866a8627)) (q (w 0x38f20a7c14b029d 0x1484333466b821a 0x38f62ef83de955f 0xc4a725c28d04f5) (w 0x275413c431389aa 0x393e29089889c9b 0x30a2728c41d1449 0x38c41ac4e539c32))) (q (q (w 0x1b8c5108a371cab 0x396620e8b7a9caf 0x17221e5c3cb0d81 0x8dc2e78d1f0842) (w 0xa6c1d286f11516 0x126c68c442186e2 0x1b0611b83548937 0x1db40ee82ef0eb2)) (q (w 0x19a43338435098e 0x1bcc20286e3146e 0xe946028bdb0de2 0x2fe20eec52106e2) (w 0x10d61ac835501be 0xc8c69d849f18b1 0xd5a263c1ff18ce 0x9241424759975a)))) (q (q (q (w 0x8ac5b4476d9a76 0x15462a885dc96d3 0x18022eec41d1431 0x17ba250c5b90942) (w 0xc141914bad8c92 0x19042f74bf985fe 0x347e04b89e29a33 0x34f2566c41d1599)) (q (w 0x165413d4e5b83f2 0x8dc63889e49cbb 0x14845818b1498e3 0x13412e806e9cbf) (w 0x19a408381090876 0x28dc58f817f06b2 0x1ccc35b86ab0d0e 0x1360a183770e7a))) (q (q (w 0x1be14c808b04f1 0x9764b585211245 0x1692355c5211605 0x1a840ac4b0387c2) (w 0x275413e46778cee 0x18e44aa46a1831e 0x39860438a0693ab 0x26140c64e638532)) (q (w 0x399e14480229ccb 0x25921c0c6ed0701 0x2bc56546ed8906 0x39a602d81849597) (w 0x39ae14c80871415 0x33543d184750f5d 0x2c160a28b0499ab 0x15a429084771201))))) (q (q (q (q (w 0x8941444e6d8aca 0x2ac45a387c09cdf 0x2ac419987c4968f 0xad40fc82888667) (w 0x39c665f87dc9563 0x372e0f980111b95 0x302739c5e10bfd 0x30a2161c2c30592)) (q (w 0x148c58242c99842 0x32f64a28cbc960b 0x39d614c808b154d 0x39de3d983310f31) (w 0xc8a5aac29b16a9 0x22c3ce4e7983a2 0x15645a94e7b9186 0x10744ff4e7d96aa))) (q (q (w 0x2c8a740c0971cff 0x14843d24e83883a 0x348c4144e858f6a 0x1ff41bf89649a47) (w 0x1ff40a2891e9d0f 0x248c31b888e9d13 0x25ac31b88a09d17 0x63429184ca9d1b)) (q (w 0x3a2448f8959012e 0x3112747c7fd1046 0x3a4629184cb8996 0x3a4e298852d0e11) (w 0x9f274ac6371001 0x1ec274bc22f03ea 0x1adc6224e998c66 0x3a7631989689d37)))) (q (q (q (w 0x30c274fc6331049 0xf846df4c3188ee 0xb4c4ee8b1e9b7f 0x3a863ac8b1e93bb) (w 0x3a8e48081490fe1 0xca2752c1fb1a79 0x9ec1d381f5065a 0x18f631e88b29d4f)) (q (w 0x19e274ace950fcd 0x28b210cc6710432 0x546f94ea98a42 0x14cc3ff4df38016) (w 0x1c00481749d57 0x3abe0a988849d5b 0x34f2758c2991bf9 0x75473c4eb38446))) (q (q (w 0x3ad655e895c9cf3 0x81275bc633121d 0x3ae61e1800d077a 0x391a34ac6950221) (w 0x1abc4c18a270de2 0xd0c16e8d969c8f 0x3af61748c289d77 0x3afe110820303ad)) (q (w 0x3b0648585cf1219 0x3b0e44683311221 0x4400580150ead 0x210446d89b69d8b) (w 0x148448e4ec7922e 0x1dd45bd4ec992be 0x2dd611b8b749d97 0x28ea766c5230fd5)))))) (q (q (q (q (q (w 0x9bc2fe46938d26 0x3b4612f8dca9d9f 0x632769c09704f9 0x3a6c3964ed58286) (w 0x3b5e04b8e909d37 0xd6a76cc0971889 0x5145cf4edb8d0e 0x2c543d64edd883a)) (q (w 0x1e8a76fc8b51042 0x3b52770c815162a 0x242c41087fb012e 0x25c6e94ee3916a) (w 0x3b964558901102e 0x3b9e45d823712b9 0x3ba62918a1b1889 0x3bae3cd82370f59))) (q (q (w 0x3bb61c8838d1b0d 0x6346dacdb51045 0x3bbe36b86b704f6 0x25ac4008c431245) (w 0x2a3a778c8bb12ba 0x20044138ef38286 0x3b9277ac8bb12d6 0x27944854ef7988a)) (q (w 0x8dc4ac4ef99152 0x278c4144efb916e 0x22c3724efd917a 0x3bfe48187a71b06) (w 0x365a74dce9b171d 0xb3a081c11f0206 0x22e2780c1e903da 0x20326ffc6331bfe)))) (q (q (q (w 0x208a781c8a9012e 0x3c1640688290dca 0x3802644cc89116d 0xa743d14f078a66) (w 0x11d47744f09921a 0x1bae37585fe9dd3 0x374c785cef70fd1 0x3c3e31b88ba9e1b)) (q (w 0x50c3c84f11910a 0x3c4e65a829d0f36 0x357c77b877d1019 0x28447728efd0ace) (w 0x1b4436a8a270d0a 0x1df6656827b195a 0x1eca76fcedf1239 0x41458f4ef79bfa))) (q (q (w 0x3c5e16083b09e2b 0x1ee278ccb150f4d 0x1f2c3e687c31a3e 0x226c31b89629e37) (w 0x378e6f187c09e3b 0x54008800b1085 0x248c5828800802b 0xec416581c29e3f)) (q (w 0x3b164a08ec49e43 0x3c8e3e584fd1221 0x1adc772841d1dc5 0x11d461e85690e7a) (w 0x274c2b24e8f9d1e 0x3ba604b8ee89dc7 0x3c964848639121d 0x3352793c0971d1d))))) (q (q (q (q (w 0x347c3d24f298366 0x7246554f2b8f36 0xa742f9827b0b66 0x22dc68f891e8b67) (w 0x16ce31a85b29957 0x3cb649181531175 0x22ea00ac9190029 0x3c6c68f8f2f89fa)) (q (w 0x361a78dccdf1e46 0x13f43c74f3189fa 0x159c79184770f66 0x18e44654f338aca) (w 0x232c31a88d29e6b 0x37ce3d48df29e6f 0x3ce63ef84fd12d5 0x3c2e4068f031e15))) (q (q (w 0x2002797cf2f0f85 0x14cc4894f3b8a66 0x21c0c74f3d8fe2 0x15942908d5c9e7f) (w 0x20f40264f418ad2 0x1adc68f87f11226 0x148479c4f438e7a 0x3cec4b54f459e66)) (q (w 0x3d067a28f409e77 0x17fa7a2ceb71221 0x18cc65e4d959b2a 0x22ec6108dc29e8f) (w 0x278c0848833114a 0x370e2c3818f031a 0x3b664018ed91225 0x159c79184751319)))) (q (q (q (w 0x25727a4c55f0aca 0x313e3d98963189e 0x3d2e4b1856b12b9 0x3d36480808b0f49) (w 0x1e947a6829d04f5 0x3b044894f4d923e 0x244431a89089e9f 0x244c76086689213)) (q (w 0xc943578e229ea3 0x23327a9c1431aa2 0x103c68b4f55883a 0xe2c00a4f57831a) (w 0x38d44804f59871e 0x33544d34e359152 0xa746c449a7995a 0x14847428ec9123e))) (q (q (w 0xb40f04d898cbe 0x3d7626b84ec9eb7 0xca4278803718bd 0x62c04b8cb29ebf) (w 0xa743724cb3831e 0x3d8e04384831ec3 0x49462681d71679 0x1c2c59083f11706)) (q (w 0xec416281c29ecb 0x3d9e0f381e90732 0x1adc785898f1dc9 0x9a40c24f698e7a) (w 0xec27b5c38f0762 0x9b615f80d304da 0x3d227b5cf6b0385 0x9ca7b4ca871ed2)))))))) (q (q (q (q (q (q (q (w 0x3db61c78075075e 0x3b927b4c55f1ed1 0x1adc5108f0d17d6 0x3da47a4873d0e62) (w 0x24e25f5c55f150e 0x3046c38f698c6a 0x15a47a08cde9edf 0x33540c689830e62)) (q (w 0x61409f81b3195a 0x3ce421b8cde9ee3 0x10643934f739e5e 0x249466f8e6c9eeb) (w 0x39b67998f411d0a 0x3bc27bbc5530309 0x260c51387311676 0x2cee2af8a870d5e))) (q (q (w 0x3c6c7858b651dc9 0x4c42af8a871676 0x54c27e8b2a96cb 0x218c6608d870a42) (w 0x3bf44924f79802a 0x3c2622b8f089dfb 0x269665689a51cd9 0x38d64898f231c69)) (q (w 0x4147bdc1b31349 0x3c2413d4f7d864a 0x6cc784ccad19aa 0x270436b8a5707c2) (w 0x3d241e9873d0e62 0x3d2a7bfc51b0aa6 0xa741da80550b66 0x3cac22b84551b12)))) (q (q (q (w 0x3c6c0c68efd1956 0x1b5c35b8a57150a 0x1cc439b81070212 0x39b44d289090e7a) (w 0x32ae0988cad19aa 0x70c503838f10dd 0x1674278486f995a 0x38d404b8f0c9e97)) (q (w 0xc947be81051676 0x2cec0c74f7d8262 0x269471a81b3012e 0x3e0e09881051f03) (w 0x3b3e1608ecf0761 0x3dc61c780751ee1 0x3c2c77280871e85 0x3d247c2c3b91e1a))) (q (q (w 0x3dc45438beb1676 0x136426a80c11d9e 0xfb42ce850b07ba 0xca427884ed147e) (w 0xb8c30d870b1f06 0x4c42af8f7d05ba 0x13a42d34f7d8cae 0x16744fc4f83863e)) (q (w 0xb0428583df09de 0x3dc27c3c1ef178e 0x80c0e88f871efe 0x7bc7c1832b03ea) (w 0x185c5b28f790202 0xf0425684bb0966 0xd0432b81310abe 0x4c47c04f719efa))))) (q (q (q (q (w 0x3e0626b861e9eff 0x13b41f6859f0a16 0x157c7b8832b09e2 0x195c7bf81050262) (w 0x32b44d18e6c9ee3 0x1d40c281b3027e 0x3e142b24f89871e 0x3e245438b3b16ca)) (q (w 0x13cc26c84d50182 0x13b4285858b147e 0xc6c11685a30e16 0x3dc417186190c36) (w 0x3df41a08f7f020a 0x3dc632b81310abe 0x186c7bf81051ebd 0x3dc432b827516b2))) (q (q (w 0x2a040d98caa9efb 0x12cc5b2850b075e 0x2c046948ae7095a 0x157c13a830f0656) (w 0x3dfc0828f710262 0x3d0a7c2c6571efa 0x3b967858ee50772 0x61435b8a8716ca)) (q (w 0x314138826f0e7a 0x11ac2538a7d0ad2 0x1dee2af877b0582 0x2fac59d8ee51e91) (w 0x32ac06281b3150e 0x136426a80c10ef6 0x3ab428583dd07b2 0x13b462f83ef09e6)))) (q (q (q (w 0x4147c2861b09e2 0x3dc47be83411efe 0x195c098855f061e 0x4147bd8f6687df) (w 0xd142af81fb0652 0x2d960d98f668ef7 0x414192861b1ebd 0xd143bd8b65134a)) (q (w 0x195c098855f07de 0x13dc27d874c87df 0x2dd4287856501c6 0x10c45138a5b0e62) (w 0x1c9c21b86af1306 0x1dee0a98521131e 0x15947428d890dd9 0x2dd43d646ed8ad2))) (q (q (w 0x2fae04387a50f36 0x1cf435b8687031e 0x54c4924cab8dda 0x3d8c3d94d89917a) (w 0x3ce427e898d12ba 0x157c6558ead9e5e 0x15fc3bd4cab8262 0x546e488631982)) (q (w 0x2c7c66e4ee58182 0x18d478f4f439e5e 0x2cec0c58a7f1e86 0xc327bdc1b31ee3) (w 0xf0c307887d01fa 0xe2c1d885f917da 0x17e46cf8bec81fb 0x10dc660460f8582)))))) (q (q (q (q (q (w 0xe3c7ac88631efb 0x11ac07e860f0762 0x1e947ba879a8c1f 0x63c041808708d2) (w 0x3dd62af8a871676 0x2fb44cf86171705 0x3dd43078d2b1512 0x16441f88b251916)) (q (w 0x157c13a8b590646 0x183e1f786570262 0x32ac43d85bd1d9d 0xc8430c8ee518fe) (w 0x181430782d305ba 0x183e082865707de 0x27c451784410bfd 0x3e1624a82cb1dcb))) (q (q (w 0x257a6bdc38b1af5 0x3e2645a891d086e 0x2c642e582371179 0x2a2c4e085771f12) (w 0x1cc420c846b091e 0x3a242b2846908ce 0x63c0c58f430106 0x3e140d98a871676)) (q (w 0x2d642c883f11916 0x414098855f04ea 0x186463f8f7a891f 0x4c4307848f0642) (w 0x123e082865707de 0x298a307c29d0ad5 0x26a44d84b3b9a56 0x1eca4d4c56913be)))) (q (q (q (w 0x13f466f898d1c76 0x3d0e098855f1e72 0x2bd27bdc61b1641 0xca47bd82070c36) (w 0x2cf42774f89864a 0x9d42478f889f17 0x4fc0c2448f87de 0x11ac1c780751376)) (q (w 0x298c7ba84d909aa 0x346c1f58f850a16 0x75c6cf8b8309e6 0xfc463f85a50c2e) (w 0xd04098855f04ea 0x494096848f063e 0xfae32b83ef020a 0x12cc7bc81ef10f9))) (q (q (w 0x2df26cfc3c1095a 0x367c30f84eb09ae 0x527bcc55f14c6 0x26ea7bec8631efa) (w 0x29f464c813f1ee6 0x116c7be81e30582 0xf6456b846b08ba 0x13a430f858f13de)) (q (w 0x16f42248f79077a 0x4141a0813110f6 0xc741108125025a 0x349421e8f769ee7) (w 0x3de622285529eef 0x3ddc234805f030a 0x187c1e081e300ea 0x3df44f78101071e))))) (q (q (q (q (w 0x298c7ba846b1512 0x406098855f04ea 0x3724660871f0ef5 0x33060088863002a) (w 0x6127b8c1311ee1 0x2c9c03ac38f00ea 0x136c5448cc103c6 0x187c2c789ef09be)) (q (w 0x157c08083bd09d2 0x3dc40d98605020a 0x4941f582211ee6 0x9d4082831d025a) (w 0xfbc24783410cae 0x367c592832a8203 0x2c847bd83f11f0a 0xfcc6cf8b2487d7))) (q (q (w 0x137e1958b0115ea 0x1adc3438beb0319 0x15a464c873d027e 0x11ac22e845b14fa) (w 0xf640608ad70582 0x13cc51f850b07ba 0x186c27884ed15ea 0x112426f82d305c6)) (q (w 0x9d443d83eb19c2 0x4041f781310abe 0xfae32b848f0682 0x219c247c6171381) (w 0x164459083f11916 0x34a44cf8b2489bf 0xcac58083f318ea 0x3db4032807490cf)))) (q (q (q (w 0x247c14e87a495af 0xd6c0c4815304f2 0x1bb20c4c6d70d0e 0x8dc0c44beb9e86) (w 0x1cf435b8edf13b6 0x219c1698cab17d6 0xfbc32b81310abe 0x3534285418984ea)) (q (w 0x1c63a80a31a52 0x1fe2433c32b1602 0x255c4a78a7f1892 0x3bc431a89511166) (w 0x2a1c2b2873d0d0e 0x186c27684f30366 0x105c2774cab8abe 0x34a114c0450452))) (q (q (w 0x28fc114809d00e6 0x62465588669983 0x9d408083eb09be 0xfbc32b81310abe) (w 0x28b43bd88428203 0xfae38f8771106a 0x1e943cd84370f69 0x1cf435b818f010e)) (q (w 0x116c27584f30ad2 0x2d5a38fc77708d6 0x1dee2758a6309e6 0x1b0445e85211155) (w 0x19a479c48679d92 0x17fc2e688670aca 0x28dc398877b08ba 0x63c3578983144e))))))) (q (q (q (q (q (q (w 0x186c38f806b0106 0x88c2dd8b6305a6 0x111c1b481830302 0x7ac163887b0762) (w 0x157c1a28b651ece 0x60613a81e7048a 0x21c3d281530f35 0x1adc0c1c18f0316)) (q (w 0xfac0c08beb0e7a 0x1814082812d024a 0xd145b283ef0cae 0x6062af81310202) (w 0x88c10e84470311 0x2d940c0832903f6 0xd140f381310abe 0xf6428541018202))) (q (q (w 0x49409681d68303 0x40632c81008313 0xb3c0e1838b1ac5 0x25c35042cf83da) (w 0x20d441f8771046e 0x256478387fa87d7 0x31221f7c95f1216 0x1d7438fc5330286)) (q (w 0x20d451687570ee2 0x15a423b8eea8ef7 0x18244b3486784f2 0x3ce427e8cdf19ba) (w 0x28dc39885651e5e 0x1abc4c18a2714b6 0x6cc04b8a87031e 0x4c42af89a51c6a)))) (q (q (q (w 0x269631c89668c13 0x361a5abc4fd130e 0x157c5ab4b639e8e 0x18d44a94b658262) (w 0x6cc78f89538c66 0x70c1c783c697d7 0x281c1468d6d0762 0x3bd44ae43c7995a)) (q (w 0x353675589689957 0x32ac27e86330aca 0x1abc4c18a270e62 0xfac1e381b31966) (w 0x414098855f024a 0xe3c6bd43c78202 0x17e42fa83b11b2a 0xfc45f68c8b14c6))) (q (q (w 0x15f40988275024a 0xfae2c880330202 0x9bc54c842308c1 0x11242ff83b10b3a) (w 0xf1c1f584950596 0xcc0fa81010cba 0x269c4378f30878f 0x4c42af8275059e)) (q (w 0x3cf423a896090df 0x32ac7a485690c66 0x1abc4c18a270e62 0x289c77a4a999966) (w 0x32cc54c86af09fa 0x2a660d983ef87de 0x404082813110de 0x2cec5f6486f83ea))))) (q (q (q (q (w 0x28ba59dc27507e2 0x2cf42758d2b0a2a 0x19741f88bed1916 0x2d642c883c710de) (w 0x4042be82750646 0x2c4c58d85fe878f 0x15a407b82c108d6 0x18b4082813316c6)) (q (w 0x3c8c2b084568c5b 0x29cc2d383e10c5a 0x4c42d18bc70b16 0x145c27545618a36) (w 0x16f420681851502 0x7bc53e860104e2 0x357c28bc38f0582 0x3dc2358d5d0a66))) (q (q (w 0x2d940998b630ad2 0x1cc4799851b0ac2 0x1acc4c1869d0e2a 0x3dfc656818f0d62) (w 0x4042be81050262 0xf1c18f8341065a 0x21be2be8c7e8ac3 0x3dc28d846b0a2d)) (q (w 0x1cc409985650ad2 0x3de35889830d3a 0x1ec428bc6330f65 0x2c6e0c780871627) (w 0x157c5b181c301ee 0x19744378b570262 0x414098855f0ac2 0xc7c1a0832d0202)))) (q (q (q (w 0x146c31640f7878e 0x260c34e87310aca 0x4140d98cb30d62 0x18b65148caa8ac3) (w 0x3c8c04b81b3031e 0x169c2c5856109fa 0x4c42d18a73045a 0x32aa2b0c57d020a)) (q (w 0x32cc3578a2712a6 0x158608285610366 0xfa4540851509d5 0x197463f85bd1582) (w 0x3dc16585610892 0xd0419681010afa 0x3ab207bc3c7063e 0x1eca224c1310abe))) (q (q (w 0x15a44d489b10c6a 0x2cec58d89830e62 0x4140968449134e 0x4c454c45618afa) (w 0x269631a89a49533 0x34a59dc9bb14fe 0x2cec23584630056 0x1dec213809d00e6)) (q (w 0x2d8c5f582bf0366 0x4b454c8c7f16ae 0xc7c07b8561024a 0x157c2be83c70682) (w 0x1ce08281010262 0x58c22c84190a31 0x169c0ea83e109d2 0x219a07bc0eb14e6)))))) (q (q (q (q (q (w 0x3ccc28d80f716ca 0x1b4c38a87311df2 0x4b40c786b31306 0x4140988609195a) (w 0x3de080857d0642 0x1ddc0b1c1630a31 0xef41f484e903aa 0x15a428d846b14c6)) (q (w 0x2c6a15fc0eb0aca 0xafa1e3c73d0d6e 0x197409683c716ae 0x3c8416580f710de) (w 0x414098855f04ea 0x358c14681f1063a 0x3ac173832117f2 0x4c41f740f78202))) (q (q (w 0x31fc5e88f70857f 0x6cc096877b057e 0x3dc16780d1019a 0xb9c5fc8d630afa) (w 0x41403980eb0642 0x404098855f04ea 0x243c23b87b080e7 0x22a4770890081d7)) (q (w 0x3d646e18aae81ef 0xa5414883b106d2 0x3dc795827b051a 0x1adc51b8f0d1dfa) (w 0x39b439e87330dae 0xf7a07bc131195a 0x80c5e381e500ee 0x267c6c8407783e2)))) (q (q (q (w 0x1dc1038ce11a52 0x61403f85190962 0x3ccc09f851b148a 0x1b543428a11031a) (w 0x358c790828d04f6 0x7b417f82db0602 0x7d4192855f04ea 0x1de656857d0652)) (q (w 0x142c76783dd0181 0x13c42768bc70b3a 0xb9c00484b9040e 0x157c13a80f700ee) (w 0xca40fa83250262 0x1de080857d00e6 0x109c51785f917d9 0x303a03fc203147e))) (q (q (w 0x358c03f82071936 0x9d40f882ff05b6 0x2c84103407f8afa 0x1fc17380090972) (w 0xc9419482750cba 0x13c42ce85fc81ef 0x24079826f040e 0xec417f82e70732)) (q (w 0x3dc03b82cb0366 0x1cc13a83250652 0x133443e40778202 0xfc46458b2509de) (w 0x3de52285911642 0x9be2be8c7f19c5 0x180432e845b0a31 0xb041378c5f19c2))))) (q (q (q (q (w 0x13541ee83d90182 0x13c4276840b0a16 0x2400780ef01e6 0x1802137c9cd0656) (w 0x12c425384f10b3a 0x2d8c1608f8707b2 0x4c42af827501ee 0xa462be8bc7148a)) (q (w 0x22e44b488090ffd 0x1cf43438cab0c66 0x17f423585cd0ad2 0x13b42ce84f3177a) (w 0x3e1c0d984b109e2 0x15f4098855f16c6 0x197414882cb148a 0x157c098834104de))) (q (q (w 0x13bc2668b1c8523 0x2d8c01b8ae70582 0x2914148820719c2 0x9d403b834104de) (w 0x4c408080730abe 0x25ac024880080ef 0x22ec47c885d128e 0x304252826c8523)) (q (w 0x27f428583dd07b2 0x30c27884ed0056 0xc94173800f01e6 0xafe319896084db) (w 0x15942b484751e79 0xb3c15f8f3a859f 0x134400431d8aca 0x23e442e896b1e76)))) (q (q (q (w 0x25c61e43c79176 0xed42d98e9887df 0x3c2477d80531d6a 0x6346be81f504fa) (w 0x1b5c35b8a57150a 0x42439e87310e6e 0x33544d38569020e 0x15f41878449195a)) (q (w 0x1126080807704ea 0x25a43ff85330099 0x18cc47a88b910b2 0x13f479d404d878e) (w 0x6cc0268f49063a 0x1dc0808131018a 0x322c7c543c78892 0x16441e3844987e2))) (q (q (w 0x40403980770afa 0x25747b1896280e7 0xf1e45d896b0f66 0x1cc03b810112a6) (w 0x22f411b895e88b7 0x15944a98f3a8ac3 0x3cec624895c8b67 0x13f44c68cdd0286)) (q (w 0x1342d98f2f1e72 0x1cc22d80c50366 0x404098855f00ee 0x29c43868a2e809b) (w 0x2cf44e08d2b1706 0x16441f88c8b17da 0x27544b340739afa 0x80c51f407792a6)))))))))) (q (q (q (q (q (w 0x8dc769445b939a 0x11262c884488b67 0x214c4e680371905 0x1c360f48ea48c13) (w 0x1341a2810100ee 0x4141f08bf6809b 0x28840c784590a1a 0x1cf439886b714ae)) (q (w 0x148420e80970aca 0x2574491896b1222 0x24840758cea8ef7 0x295c319890f12b6) (w 0x219e6568e6d0e62 0x256c4908ed70ffd 0x219c0d98633121e 0x134080865b0ef6))) (q (q (w 0xc7c1f549d58262 0x3e121f5c10110de 0x3dc63f49fd8cb6 0x9d44ea89fd07d6) (w 0x1dc02681010afa 0xc7c6be49d58202 0x2a6672583b093fb 0x219e32d88670ef5)) (q (w 0x2c5c6f7841d12b5 0x1dec7448a870c66 0x3d1404b818d0cb6 0x6cc18e873d0d6e) (w 0x404026855f10ce 0x168218ec9d50262 0xafc4b1477b8b16 0x219e2be8072857f)))) (q (q (q (w 0x219c573c57d0891 0x1dc4ea8101063a 0x7ec6a3431d8202 0xd1416383b103d2) (w 0x258a58dc07713ab 0x1adc7064b1d8c66 0xafc167873d1e8a 0x269c16283b1070a)) (q (w 0x36ec082857d18fe 0xd140f581e703f6 0xb3e31c8950858b 0xc7458d82c500ed) (w 0x339a162c101009a 0x1ecc18ec73108ee 0x3a4466e81b31cda 0x337c7918097083a))) (q (q (w 0x13f44ae81310cb6 0x3e141f584ee870b 0x13432d838507e2 0x40403b82c509e6) (w 0x148432d8cde870b 0x28fa1f5cf391c02 0x19dc66f80470972 0x6347a485330a42)) (q (w 0x1c6452b86b70e62 0x13b427783e108ae 0xfac08281070212 0x3c8c5bb809708ea) (w 0x3ce447c885d12c6 0x13cc02683510262 0x19de1c282c509fa 0x219c59dc3f109dd))))) (q (q (q (w 0xb1427981010cee 0xe160808077070a 0x19de1c281011635 0x4141f5886f1221) (w 0x79c0fd8dbb12c6 0x19dc03b834503d6 0x13416284fd070a 0x3c5a026c1310202)) (q (w 0x2e2440041018722 0x1eca162c8bb1d6a 0x6cc14683859bba 0x3ad44918f1f0762) (w 0xfae13a8eed1176 0x6cc1468dff1bdd 0x194c2af8f210762 0x7cc0058da28cef))) (w 0xe346a3800b8022 0x275408083eb0cee 0xfae10f858b0ca6 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073959),(8,1026919682631073931),(10,981883686357368922),(12,657604719695413264),(17,1425454),(20,109962371203209),(21,109412682498185),(29,3122293541407430269144091266337316039026720785),(30,16443482301),(32,70124486732194071539032209),(36,2535548817783202240660741470543901),(38,623980117222848017455126929433),(40,747805852612901954708832616486),(55,11142189240628413808657),(57,73148867564296218283933847),(58,66498041301226114029617291),(59,1982694),(61,9334975834338937225364),(62,41875550150666088433361839619449159818),(63,22107899802548080690017939355434505162524214870063),(79,824246152782291087),(95,927837191354318991),(96,1026919683100868776),(99,1094498417932353582),(112,1072111691360620170398830813226),(117,8929151952371149709393),(123,596756922039371802006959341712),(124,85837127803408787347546131),(125,873791246241448070),(126,330794508326326389352533243155324127821981),(128,1139543209829400749),(129,65289816507440175504367752),(154,8892357587952331268290),(167,117570471193471488694116358),(177,8117553796212875042955),(183,981886983952629915),(184,8412728724089973891266),(192,1008925627301560472),(193,86446239720610822038478870),(196,124806851911818),(231,194621209362531),(232,873790146729820294),(233,873792345753075846),(234,873796743799586950),(235,124804368777350),(238,1393959929388056814236432653625227009948254255),(239,14905419600110310195234),(240,1094477526070509718),(241,873793445264703622),(242,873797843311214726),(249,107214464712872),(251,10847144912192706764806),(258,8523413684433464967302),(259,1035923583082487942),(260,1035927981128999046),(261,1035927981531652230),(268,16616688727486171559200521059907477510),(271,139104396050625),(272,1884387),(276,6826051995582883504262),(278,127008761258150),(281,2170465435547780508135207559380998),(286,123315045737123898500644930),(290,102266259734699),(291,95669055742090),(292,102266125508746),(293,102266259726474),(299,25942769225122153660684405521167855167062856146970),(302,1135026960918650973),(307,103915594293390),(310,99565079126535077725408902427791573907310464812566868706125291654),(311,2810223328393575094939018661463777025042088086),(328,76169189527144577037123615),(331,13577348635934796931113),(339,123616834470152191827386402),(342,69521647212432485109850214),(351,16242311280),(353,8892357563211104788625),(354,94907539812255915290624031),(356,136128068075627420567365118791552516448262),(359,131956831314032),(363,11289920813158069854226),(370,837769598330101906),(371,1089973376486105234),(377,123708346933398),(378,14020966716625669070901),(381,128150416794022560659816468),(389,1950091627960090650),(392,37781330205429361757511722),(393,72846193342493847952310448),(398,13023838208638473871374),(409,105563317280823),(421,105565532897432),(422,1441187618644942865),(431,851283146326794409),(434,842269348727054478),(448,2515266397298923014271456770277404),(449,869297544769175725),(450,356563002446351118230775742495),(457,76473561164692741804105885),(458,1135012671898730652),(459,123708011118622),(468,37783396483989135304392752),(483,623994322211845916043143143455),(485,2434171433598455644908287993331766),(499,1837524727892598790),(501,1551066595271595783949875339540469912637074821826553831446),(503,34155733468823776722804767),(508,1035941177416278150),(519,2842911),(528,2535581007247792759327058047754287),(532,119860593524939),(533,113263389532298),(534,119860459298954),(538,52174511276858908223245567086349860904),(539,37782510941179011878084630),(540,2515288693821595332952751874785324),(545,12765561280206010277917),(547,1135039612819210412),(548,1080990919330226326),(557,73148535320217264954949770),(559,66499000698578620929720463),(582,1135039611141693582),(583,73451099019200975357935814),(587,1094475876803010707),(588,8412728724089973784721),(589,8892357580805304238225),(590,2434178864865468816020628893401122),(591,96768768532615),(592,1085494517279621265),(596,72543851184605551442641040),(599,1522279351851835410),(606,1089990970819895442),(611,8523269561548874842287),(612,37783396411920546149933081),(613,32342160285471891861512206),(616,134704671662230),(623,8966198610741635440790),(644,1026940025743884441),(651,9664618512),(669,9335079443522806939842),(670,8412710713539151020189),(671,134706416525492),(672,127008089825415),(674,9335079445721964413122),(676,8892371081157080899754),(679,9335079443521531822237),(680,2515296122368525333366585419956258),(682,8265136760400859725980),(683,1135030266232520860),(684,3023201),(688,1135009369000632363),(689,240188176272918691969226989599),(693,309519165923789313520106602544),(700,72846267160992591470190726),(701,134706416484532),(702,1982691),(725,1135033558256984169),(729,91277847339953085844078623),(730,62481017768964913116192491671568973864),(731,13282196222757367775272),(734,128108541313192),(735,131957033337000),(739,13356005721448725102634),(744,1585329197751664719),(746,4237577169922119083631047376055497164277121058),(747,13577366650333239771216),(748,13429734148749316948012),(749,1585335794821455952),(750,264946674421302474197661204494),(754,138554573168844),(755,131957301805228),(756,9298244508218461757648),(772,599232500034174211926862971030),(775,2535581007247682056356713288032273),(776,134702658117778),(778,134704335896755),(785,2535600817310809674953263623241762),(789,133605159788691),(790,86749725554119195478655023),(791,15637995687),(792,138554908508340),(798,126456319918135),(799,1837534626316075062),(806,124523824041332732282282032),(821,117570471175457090184601610),(822,3579082729848245289008),(824,14351864145614343323654),(825,1860046026913169450),(826,14499438098204019736582),(828,14315123789751604543522),(829,14942159955973048975366),(830,15089733908562725388294),(831,15089887040847405711394),(832,1878104952422088730),(833,3023169),(834,3514655),(835,3547451),(836,936862532081139847),(838,8855139785649448001595),(839,3481873),(840,3547409),(841,10293733599277256081474),(842,14462490561363849658374),(844,3318039),(845,2351385),(846,3449113),(847,3547417),(848,1734183115005848895502),(850,3318043),(851,3416349),(852,3514653),(853,1292601819042373720),(854,3023135),(858,36269877760486248263516184),(859,3547423),(860,14499591230488700059682),(861,14794739135668052885538),(862,2515288693821595256373964144181282),(863,14499591248083033849922),(864,11585037196439035723823),(865,1589797059895279630),(866,3186983),(869,3350823),(870,3186987),(871,1445681871819456550),(873,3481903),(875,3547439),(876,3186995),(879,1819520227806593078),(881,3383611),(882,309519165923712734181814820878),(885,126039408962314107372666940),(886,871585958838962454437688967215),(887,80273610948675),(893,4169432579004432842800),(894,3187043),(895,264946977058585738129508089873),(896,3285357),(897,32644945066125572801159182),(898,3318099),(899,14942313105852063088706),(900,15052993570294320398402),(901,127007687368839),(902,8929264565456276480169),(903,1085491220020134095),(904,3023183),(906,3481935),(907,3514703),(909,3187027),(911,309519165923789295375412879389),(914,2842945),(915,3394610777814538117142),(917,3514715),(919,711649014735487006),(924,13577312604388663763017),(925,1035908187906162790),(927,1089951383434608754),(929,747804643539490373091471999016),(932,2434149150677748454006948261855266),(933,37783101309053563100954672),(934,34458075586179676921987090),(935,32342381650910976496189482),(938,1441214007528063023),(939,1080944184179867760),(940,94907466065759236446699543),(942,702641815480746012),(944,932341891634380939),(945,1661890389269217327),(946,80273610948728),(949,3383667),(950,837766299459616934),(951,871577494623960998076807520286),(952,80273610948714),(953,557139818393957665187208216715),(954,2842959),(955,76171219002318438591455432),(956,3449209),(957,127008962789574),(958,23021081849611938898392754890568420733954516443174),(959,1040445326933483655),(961,4612208489316651565116),(962,1950108670390165526),(966,9298244482376448442537),(970,100615380738099),(971,34156139261164601313984526),(976,108864201736338),(990,684627416971264024),(1009,1441187618846343197),(1010,1589839395187032124),(1027,11806461178467112427545),(1028,4612172460518827057181),(1045,4422075381113056373896691784826927),(1046,13355924648406880313355),(1048,819735405792378934),(1050,837749804301860922),(1051,864771402066083904),(1052,1085489020191482032),(1053,10588913033502559690766),(1055,927821796849270862),(1057,981864992377716826),(1059,1008886590141939808),(1061,37783101309053012942479389),(1063,69520060747405050101547142),(1065,1035943925054292115),(1067,109411771653769707727052827),(1069,4169450593402942357552),(1071,2312358119223893354409706884513798),(1073,1135006073687965820),(1078,27808651491856697866313753),(1079,133056410804390),(1080,1135039612819472587),(1081,1040455772629557383),(1082,1089990971155439762),(1083,4612172460519632601148),(1085,1135040712935071945),(1086,8892357580805304344770),(1099,15436529779),(1138,101167351906343),(1143,2951834876848101343246),(1156,15436726350),(1193,16242229369),(1206,133605361385670),(1207,8264925050529462878257),(1208,13429788191944845393964),(1209,864786795631353905),(1210,12322934001327489499206),(1211,131956831363184),(1212,16108011632),(1213,1026942225639678146),(1214,113813011112078),(1215,1884342),(1216,1982646),(1217,3383583),(1218,2629919),(1219,1035951069798907993),(1220,4612231007314788229180),(1221,157784281153584),(1222,1080987066072694873),(1223,1288079525166702614),(1224,10552519497145815859222),(1225,126454038732824),(1226,15436873824),(1227,932357836364963985),(1228,3547457),(1229,157784281120816),(1230,8264979067335235330075),(1231,1008925627771396248),(1232,3383599),(1233,194065882890254),(1234,1982567),(1235,4868288383930469452389225020514326),(1236,106394327599149833601613841),(1237,15436333086),(1238,3579064711049407315982),(1239,1589803657770385434),(1240,8855473062466563088465),(1241,8855148803293056737310),(1242,120411019985043),(1243,2028448957264014187371642338213922),(1244,69519986937908557633470598),(1245,3579064711049407315990),(1246,126458870571104),(1247,4169450602750334599185),(1248,8855477612254001168582),(1249,12214804586),(1250,118761216139399),(1251,1040456872140914830),(1252,68916778559838786648817806),(1253,15436030058),(1254,8929061901822569136274),(1255,8412670175645416308881),(1256,68916594069877852527411339),(1257,8855419025868775497821),(1258,8929309626192165789865),(1259,8855139778499468304443),(1260,96722109052197495596605496),(1261,15436562490),(1262,86444985328456281931112477),(1263,1585329197751664657),(1264,126456723087424),(1265,1288079525166702606),(1266,11142315338119512449038),(1267,747772005199160331514836926478),(1268,1013423728900579470),(1269,282280554095039643588122443794),(1270,100615985512590),(1271,138554908508345),(1272,1040451374650351820),(1273,11806479192865622130736),(1274,1080959577744744497),(1275,14020088512500382261301),(1276,132506722082992),(1277,14027399318),(1278,72544072590555037188817047),(1279,2914918868503522131982),(1280,166578092195854),(1281,2629947),(1282,1445681871819423758),(1283,1771099121151404851214),(1284,1044962122311065775),(1285,2398346971950243561486),(1286,3121505),(1287,8929264565456209174663),(1288,3514721),(1289,2892097),(1290,176478126571600),(1291,29319845686888028321480733),(1292,24181431311148993462222862),(1293,157786428899408),(1294,3121473),(1295,133605361385622),(1296,3383643),(1297,2892123),(1298,27808651491857247890653210),(1299,3416379),(1300,2580767),(1301,3121499),(1302,1134987379708313724),(1303,127007553347786),(1304,94907429095759373452927002),(1305,13825917006),(1306,1040432131183337622),(1307,3416445),(1308,932341891634380959),(1309,14315123807345938333762),(1310,12215107614),(1311,824241204979908742),(1312,788217356300238987),(1313,842269348257251467),(1314,1597590),(1315,3579064711052628901902),(1316,932341340804694166),(1317,16241918016),(1318,12886392896),(1319,15033876576),(1320,1085473625686343855),(1321,1715924790516842576),(1322,2398346971951317434382),(1323,3383631),(1324,2892111),(1325,3416411),(1326,127007553347726),(1327,2744607),(1328,2951834874649078087697),(1329,62871780463815627174445190),(1330,8412728722990328021142),(1331,1044962120432017583),(1332,1040432130981970062),(1333,1134992872366907451),(1334,8486340029205837258813),(1335,8929061886975671803965),(1336,1089998118048170185),(1337,15503745190),(1338,2398328957551734079502),(1339,8265123215508995563547),(1340,932347939015483531),(1341,127008090218643),(1342,8892393619499202773160),(1343,8486340030308973068315),(1344,132505715417264),(1345,72543814295617704243101838),(1346,3481969),(1347,1135030266030686301),(1348,1080987070167130256),(1349,3383659),(1350,1040445877024571527),(1351,94905289007684416478355482),(1352,2398328957552807952398),(1353,3023211),(1354,7084382987553988771984),(1355,4612208486566060326968),(1356,91281020670894842747076622),(1357,1445688469694595098),(1358,2398346977999235465242),(1359,869290945081884715),(1360,16616688737389691836617105506075492358),(1361,940931152814725640233459130428),(1362,11142315338119445266446),(1363,2398346971951317467150),(1364,8265127720761850642528),(1365,837765749099577482),(1366,981899081869263046),(1367,14020088509750865256508),(1368,824254950418817166),(1369,1445688469694529562),(1370,2398346977999235399706),(1371,41875347299334766884662372359449338012),(1372,5111763965556690314089785361506460),(1373,76171218835662161023672476),(1374,837765196256469035),(1375,29319808829428677921341469),(1376,132505044336841),(1377,8043483046404751335483),(1378,3121467),(1379,107215269077047),(1380,3481963),(1381,932341341543014539),(1382,109411771653779054783848495),(1383,3416427),(1384,1080943079768596527),(1385,14020088508102268911676),(1386,4612208489316382900253),(1387,584374196584054767858239045771),(1388,118761148981398),(1389,123708951306390),(1390,13577366650333239574576),(1391,127007486197902),(1392,8412728729038447247554),(1393,123709756711120),(1394,7084252354570109820987),(1395,1090003066722836630),(1396,1026942225169875094),(1397,936862535503962271),(1398,936862535503896711),(1399,133605159518355),(1400,8892393619499203035336),(1401,1026944424662892738),(1402,115462613680263),(1403,100615380688935),(1404,105565532823704),(1405,932356186829086879),(1406,1085491219147604166),(1407,1292583126337929242),(1408,8486326530506415587462),(1409,127558852329543),(1410,3579078226246335963158),(1411,68915560944106289157628051),(1412,104576031414278396255133725),(1413,37781330205426611837419534),(1414,127007620407462),(1415,1292566082363932698),(1416,1441220604597829661),(1417,16241524752),(1418,10551947470166701629457),(1419,34155733486843123370377230),(1420,13356005721448725102666),(1422,16107069552),(1423,1288061931101593622),(1424,127007687565462),(1425,12765709902292852490266),(1426,62871780463815627778539664),(1427,114363102093451),(1428,1585335794821431325),(1429,3579082731499056414746),(1430,3579064711052628934726),(1431,1585386373430124623),(1432,13577312604388730871887),(1433,8265118742702674141341),(1434,4169432588351825379376),(1435,1085494518957400233),(1436,1585333595798102089),(1437,127008090218646),(1438,8855477612254001307846),(1439,1558330689396105298),(1440,309517654212968340240143417392),(1441,15201049472919740883036),(1442,226505905635408),(1443,100065759207481),(1444,123617277192009961460531234),(1445,14497235079),(1446,100953275647418391828496463),(1447,68009161700279998645338271),(1448,8486475166888452751554),(1449,1585329197751697487),(1450,111225344855148633803726895),(1452,8486331036855090659496),(1453,190771777732688),(1454,130307229155533),(1455,9298244507668705976521),(1456,824256049930616982),(1457,133052987965608),(1459,950360688727310483),(1460,1040455771153162409),(1461,226505905635416),(1462,3579082731499056414794),(1463,127008089751687),(1464,100067437764751),(1465,14020088512500382269497),(1466,94904624852840169098043423),(1467,127008090022023),(1468,157240296464398),(1469,12765561280205473407007),(1470,8265096223605025980599),(1471,1441218405574606873),(1472,3579082724901046706193),(1473,127008090243279),(1474,1418702609883824188),(1475,1288072926217846801),(1477,4612172457219889520669),(1478,1094501717541298383),(1479,104576695564619044209549341),(1480,1441220604597854264),(1481,3579082725447916797974),(1482,7711175920355039723542),(1483,175933739245628),(1484,1657452763560935472),(1485,2951834876848101343249),(1486,981886983818403975),(1487,4169319985712931749905),(1488,132505111232621),(1489,114856845130850747745271857),(1490,60147454136610015368790030),(1491,2398346976348290105366),(1492,14497136663),(1493,7158129430351393734795),(1494,13577348635934797013040),(1495,4169432588351825117201),(1496,12802603387139589029917),(1497,14496743507),(1498,10551947481162623213585),(1499,12765709898993713274909),(1500,14094090311),(1501,14094033031),(1503,235851754438736),(1504,127008760471623),(1505,12766119727110164136007),(1506,1089990971088339142),(1507,132506655146185),(1508,1558361475721682970),(1509,123709823779017),(1510,1441220604597854256),(1511,10883876259756947619846),(1513,132506990485680),(1514,842273746773524627),(1515,116009685147786),(1516,127008761110663),(1517,37782510941183410327478320),(1518,1558361475654434842),(1519,1085463729074946190),(1520,132506990280785),(1521,3579082731498653745226),(1522,1288059732078313497),(1523,1441220604597829685),(1524,1945599024791339022),(1526,127558852821199),(1527,932325396946477102),(1528,118761148563591),(1529,936862535503929483),(1530,1040446976536535187),(1532,103916131229862),(1533,114363101986891),(1534,819750800968704143),(1535,13893165238),(1536,114859759342613425759461436),(1537,1441187618846277661),(1538,37782510941179012280967216),(1539,65894168840374084862853258),(1540,14020088505352482938909),(1541,777512789361363335492502020122),(1542,94907170881870340119027738),(1543,1026934524561440903),(1544,37782916774043986845720624),(1545,37783101309046965024546833),(1546,4464548965583463874585),(1547,1445681871819456526),(1548,123615100291544634567647238),(1549,1441220608355999797),(1550,117269494144196338226946082),(1551,4611978784841981575194),(1552,122407096840658888262115334),(1553,8412728729037172129949),(1554,68917073725758914401157277),(1555,1441187618846318617),(1556,122105197422654854925770786),(1557,1094501716936802451),(1558,3579078226249758515226),(1559,792729752825897095),(1560,309514329630133965006056054801),(1561,932356186829086859),(1562,8486322025257252274310),(1563,282280555164959807612756787240),(1564,8043712772873949134986),(1565,6899902026121131114550),(1567,128106460790951),(1568,11142342353119804006414),(1569,94905289007702009469853725),(1570,1288079523287638030),(1571,134706416476340),(1572,309519165923766777377276010522),(1573,114363102011527),(1574,68916852369334729495330955),(1575,594254744798715162317030096956),(1576,972886384183664778),(1577,1085497268004839597),(1578,2398346977998698528794),(1579,8929206008213478195335),(1580,873796744135131270),(1581,1026934526239301767),(1582,1035943376841785487),(1583,1035943376841785478),(1584,8486488675484553076870),(1585,1008925627771322553),(1586,66499000698578074529382538),(1587,1040432681274695830),(1588,7158124910807975280774),(1589,113812541137055),(1590,936862534161784971),(1591,981872140075745370),(1592,32340979549718945017839630),(1593,1008859097048932395),(1594,117111881121927),(1595,67707557569739948162424879),(1596,1008926719497068587),(1597,584376614251204040031361687691),(1598,716155913770188824),(1599,127008761307302),(1600,8523413689381267292294),(1601,599232499111764944048062873734),(1602,309519165923762277076787503121),(1603,309519165923789295375412863002),(1604,8855274904080005603375),(1605,15369625702),(1606,1026940026213752974),(1607,936862535705018507),(1608,1085473625619234989),(1609,1630414672719790122),(1610,127558852665510),(1611,15638012054),(1612,8744666513181148037259),(1614,127008760782983),(1615,118759269515411),(1616,73148277209927515859239058),(1617,11806479192865622056977),(1618,113808983597131),(1619,7158165463547197513866),(1620,1040445877024710791),(1621,94909974836517942407921711),(1622,927828394320977935),(1623,13577312602188029493265),(1624,131956831862896),(1625,708163969013848120570935500822),(1626,8855274911783164182555),(1627,126456052301854),(1628,138553901629564),(1629,12322934001327489499150),(1630,1089970077414260850),(1631,133051108499480),(1632,2319559285189104863058296260061331575907950726),(1633,8412526042313250930856),(1634,810742502202261534),(1635,1661872248267030542),(1636,235847324745742),(1637,864790096045736000),(1638,7084337941660231131200),(1639,842260551761551502),(1640,72844938756707060769087634),(1641,102266997956777),(1642,1080977169931051089),(1643,711637468185468958),(1644,945869183727558791),(1645,1008925627704213656),(1646,702645111263797276),(1647,981868288160776281),(1648,128108541051030),(1650,8264979100320718872634),(1652,12322906976431257542726),(1653,12322906976431257542670),(1654,8966153560996902494342),(1655,96217939001479),(1656,824246152782233734),(1657,100617260753031),(1658,1585320401054588945),(1659,8412665669296540106899),(1660,109412078534791),(1661,972864941022429319),(1662,510083890325488161882828259462),(1663,4178656753193337445729113929236614),(1664,1089939837421527146),(1665,1135028616763613340),(1666,36574175493945280184918033),(1667,7969939295830436675730),(1668,1040455770549117063),(1669,1044962120163614886),(1670,8892141388779454971934),(1671,8265100726655300206736),(1672,932325396946477086),(1673,100066162270238),(1674,72846193360509896266252482),(1675,12765628834750780792858),(1676,13577348638134156230704),(1677,131957033476281),(1678,1271288134118283426971757827006145081196797986),(1679,10551947481162623344671),(1680,13355929156955920621615),(1681,9298140884736309698590),(1682,8043694749126906568850),(1683,1013423729169260689),(1684,14496882823),(1685,131957033410728),(1686,8892366575357960495272),(1687,5829855740962542395422),(1688,1080981022584717456),(1689,8080547694432385982598),(1690,1134975281925840971),(1691,55314924076476331686182942),(1692,564559297457987292910505312390),(1693,96768768655499),(1694,8929061902373466046630),(1695,76473561182718136101077164),(1696,7121294485151041167390),(1697,8892199937224012447774),(1698,8892344068353730928655),(1700,128104850071694),(1701,842273746303697030),(1702,9298248970028995846237),(1703,8855364996965891448886),(1704,8458230325794783856397525666996250),(1705,73146875099735434166681735),(1706,4612208486566060294173),(1707,7121262955002826727478),(1708,1932112966128959517),(1709,1139516820879220912),(1710,9298086833846011830353),(1712,1067455378080784550),(1713,869298094457921712),(1714,711654509138894875),(1715,76171219033844733346939048),(1716,37782916841612276182507549),(1717,4929100957977402469016370397888576),(1718,16175112368),(1719,851281496925184150),(1720,101167351849095),(1721,37783101309056312685486140),(1722,1094475325906272403),(1723,1094475325906346131),(1724,601696894284332867983982583872),(1726,1080990919329906854),(1727,66195846784852098322382982),(1728,58639691477383589835980938),(1729,8265069165717538734161),(1730,7637740263321761865758),(1731,98967590600824),(1732,9298140900131283918875),(1733,13087727775),(1734,12765628834200420999194),(1735,13355924648408021327914),(1737,62266173752288553118916752),(1739,101167352135833),(1740,869281599232131100),(1741,8412728729038312980637),(1742,8486204904174586142811),(1744,8412557571359201657000),(1746,981870489063325789),(1747,133605361385607),(1748,1012654900665982928595003260938),(1749,1085463728873414798),(1750,18777373889419200718953653516160606242),(1751,71333560125763489681858699),(1752,6936818046012461760659),(1753,824245603361079320),(1754,8855148803289835233310),(1755,101167352135827),(1756,1040432681274720431),(1757,69823878640316744065187990),(1758,126454441386014),(1759,1504317187862159374),(1760,10604142622),(1762,1040432681274695839),(1763,1013397337533513744),(1764,98967590600810),(1765,1026919682631098536),(1766,927840490828922958),(1767,1035927979652366470),(1768,981870484633411611),(1769,10552519480646496935950),(1770,126456320385082),(1771,8265123242997524987979),(1772,12322888955985366671374),(1773,15435980906),(1775,32342160285471893740576790),(1776,8929151935873978343439),(1777,126456052252696),(1778,126458467663927),(1779,837769589873303595),(1780,15033327712),(1781,16242180192),(1782,14630674522),(1784,6862891406993494630427),(1785,810742502202146832),(1786,133055940337760),(1787,12483190842),(1788,16241868858),(1789,1982570),(1790,32342123247851515010080785),(1793,12322780866295170981919),(1794,138554908549305),(1795,1441214007528095791),(1796,1441187618913443865),(1797,2914801762269296582678),(1798,1288072927291629590),(1799,2398328957001978265617),(1800,8855301942176215605295),(1801,109412398870107956040917039),(1802,2454436501159933558788927737159714),(1803,1288055334031802385),(1804,122408351372412926619615298),(1805,963208628226785770182269026344),(1806,8855477611151066710158),(1807,8215316761691995404733564278341698),(1808,411078048925814595148352666896638757109794),(1809,157240296464410),(1810,1414224295198343194),(1811,1040445877024596103),(1812,14020088512499308765244),(1813,986402681496150155),(1814,1085495068646047889),(1815,13577312602188029632529),(1816,7708172341677700124820318760296474),(1817,34458075608697675394416658),(1818,5111707024243891956183860701814806),(1819,96768768655375),(1820,130872714015360478022459418),(1821,12987070839973862924305),(1822,76473450488747293545136322),(1823,2398346975798534291481),(1824,12765583798204147130397),(1825,11584825526706189361181),(1826,13577312604388260708369),(1827,10588723865274370416666),(1828,1950102071441309713),(1830,1292559484488859662),(1831,4612231007314721120316),(1832,264946977058585754074440089626),(1833,170157800778040553344717729201773397532706),(1834,63145348290970494991996903881989120026),(1835,8458787380978076171463203540656154),(1836,104576031414278396255363103),(1837,73146875104243433854066857),(1838,11142306355109513519118),(1839,309514329630174494103362068497),(1840,1771099121151404851217),(1841,2398288419657529606161),(1842,176473696845838),(1843,96768164479022),(1844,66497856824778177679360139),(1845,2398346971400487747601),(1846,106394770266998495654314081),(1847,833262149673730190),(1848,16241590296),(1849,1139543210835968173),(1850,2914878330610391531537),(1851,819734301381173264),(1852,7158165463545855164550),(1853,7600923328665922953231),(1854,34156139337732942140547119),(1855,32342123337935601111613454),(1856,32342123337935602185396250),(1857,104576695564622343550132250),(1858,9298140877039728304144),(1859,9298239962829606625341),(1860,8855419025868774957083),(1861,14631223386),(1862,16912924796),(1863,326707297885623003687560216498683811061774),(1865,123314123386407213708361757),(1866,12215091228),(1867,1360181106917629966),(1869,37782879876059934434238478),(1870,138554706460793),(1871,133051511152670),(1872,6369384772866435231489014251102234),(1873,8043708243427744768027),(1875,792372905794208187097280798734),(1876,76167713706561583562072155),(1879,6863008500583537827867),(1880,32342123274879160088256529),(1881,73148609107194111763841193),(1882,102266259308587),(1883,133054732378190),(1884,127006680727726),(1885,133602945179801),(1886,122108185952827929656680482),(1887,1022417731935420554),(1888,1080977168656080974),(1889,927841584031473721),(1890,1080962878159519856),(1891,539769061058762446553242501160),(1892,1135026959979126877),(1893,12359732910583863271455),(1894,7084252339178893434944),(1895,1085495066498629805),(1896,1026919682966642856),(1898,1288061931101593614),(1899,32342344752912630030786589),(1900,708177872398634426966338822175),(1901,1950091077600231450),(1902,34156102417216046910119953),(1904,708163967980767366316370124847),(1905,106394327545113236149641304),(1906,8892371094902654230704),(1907,102262634831915),(1908,34155733482334573792845853),(1910,1139516821281767544),(1911,1072128615400135867292757213198),(1912,94909974980648523646566447),(1913,94905289007684416478371869),(1915,356563003036791049824938352671),(1917,1080966172666880043),(1918,86447494243346119557873678),(1919,37222562414920511100912505753277169711),(1920,1080963428250927248),(1921,7600896314764337471503),(1922,41875550106091177529371455989481717774),(1925,708167596529302829303234773039),(1927,12482723895),(1928,12483739706),(1929,4868238866329340970683740094455835),(1930,1288112510515535901),(1932,708169407630230625300399906847),(1933,47524322924691855586508004188731334687),(1934,16107618416),(1936,596754805902741702082668232856),(1937,927825092632322126),(1938,133056343687246),(1939,326707297885623003687560216498683811061791),(1940,8855365003017232064593),(1942,981886981401468955),(1943,837753100084912186),(1945,12987435652987310841948),(1946,126456723038272),(1947,15436611648),(1948,1134990677303369817),(1949,1134992876058189917),(1950,9298086840441269624910),(1951,1288055334031769617),(1952,106394770212925612774662235),(1953,871585958838962454437688975385),(1954,16242032718),(1956,12987588805061992259676),(1957,1049465720864563350),(1958,747788327321254800621033611302),(1959,1135039061318017102),(1960,114857251103380087652335676),(1961,31240590317453359759988105569575886877),(1962,864741161536413760),(1963,32342160285471891861487630),(1965,8965959893569615552647),(1966,134704470311062),(1967,8486448143090188738710),(1968,309519165923712734181747466254),(1969,309519165923789295375412879377),(1970,72544072599580929953489079),(1972,15436914809),(1973,37222846489990919943944028053457502352),(1975,1035926882355609768),(1980,9298167940976811344081),(1981,1094501716937040022),(1984,8966135552649935339698),(1985,8523413691580491948183),(1986,8892371094902587007121),(1987,328070587754542199867627230734116361273494),(1988,73449881322398186546200726)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577827,get4 s2577827 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577827 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17841608be11375 0x22ec6c3892302a6 0x10740a989fe8cef 0x3d144ad8921012e) (w 0x219e31988b90c66 0x169c1f0867718fe 0x4141f58341063e 0x194c32889d50afa)) (q (w 0x19bc009854e87d7 0xc0c51f8f210bee 0x80c1c682db1ac6 0x40419283290182) (w 0x19de10f85b90b16 0x347c3d984951221 0x15a439e86b7162a 0x178416085ff08d6))) (q (q (w 0x2c6e45d8d871246 0x291465e84cd1f0d 0x18cc2d384ef09e2 0x219e2be886707c2) (w 0x3de63f8f8501ed 0x19dc1a08b1b10ce 0x9d44ea865307d6 0xfae328857d0abe)) (q (w 0xc0c33785f7043d 0x1da181c38d1ac6 0x4c4026865107d6 0x3bda1f5c04d0caa) (w 0x3c841d881b3051a 0xf8438a8ce88bef 0x13ac5c18f450d66 0x19de0828f83131e)))) (q (q (q (w 0x13bc79183e11d01 0x17fc235867701ee 0xd046c385e10582 0x3bb466f81530bee) (w 0x13cc13a89d50ca6 0x1dc2be895d0abe 0x13f432a8f2f0ca2 0x3de026813107d6)) (q (w 0x11d44808b050fe1 0x10741f743eb93a6 0x3c0c0a9890087df 0x17de0c7818b012e) (w 0x19de39e813f1ddd 0x70c656856900ea 0x200203ac55f19aa 0x24444b189231dd2))) (q (q (w 0x13c4205850a90cf 0x19440264b0589da 0x15a432983ea9637 0x32cc4c187310aca) (w 0x13408289a70366 0xefc4e443eb81ee 0x27261f88adf134f 0x2d5e2be870d00e5)) (q (w 0x15f45ab834513f9 0xfae58d80f707d6 0xe342f384cf0cdd 0xb9c65084bd03da) (w 0x34fa2f3c0f30c2a 0x3daa30ac1ed071a 0xb9c060826d01de 0x135c26c84d50c2a))))) (q (q (q (q (w 0x13b458283dd07b2 0xca410183250e1a 0x9b432985e684db 0x4c42af8275064a) (w 0x3dc02683eb1636 0x138c68d85a084db 0x20c7478eb689af 0x179e0d980d310ce)) (q (w 0x19bc138826b00ea 0x134c26780110722 0x328425e84a507ba 0x372203ac55f08b6) (w 0x373400a8ec507de 0x1ec7938f4487df 0x12d407880e707be 0xfbc0f78a4500ea))) (q (q (w 0xd0426b8a71188e 0x80c11481f50ca6 0x1d61a2857d1afa 0x32b42b486770309) (w 0x9ac2f38cd50386 0x1354252866f04e2 0x102c29f83d909b2 0x1d427684f1160a)) (q (w 0x80c11483ef0722 0x157c3298d7d03ea 0x9b41a283410afa 0x13458d80f70262) (w 0x2c6c1f58ae707d6 0x20ec78d407581ee 0x194c791809719be 0x2634791895d08ea)))) (q (q (q (w 0x1ee27e81310abe 0x1c34073c07315cd 0xd1407341c38afa 0x15f403a807b0386) (w 0x1d658d80f7009a 0x1d603a8b1b00ed 0x15ea03dcce51155 0x1d2073c53f09a2)) (q (w 0x1ba2026c04d0caa 0xf845be40759ab2 0x12bc04a84bf08b2 0x2f1c3a087050cf6) (w 0x5542568577039e 0x345c28685cb02ae 0x1cc452b8a211516 0x205c691841d0aca))) (q (q (w 0x20442af85910cae 0x36f411b8605100a 0x2054413880d1042 0x1344138e9f009a) (w 0x20246cc8db4812b 0x208441185cf15ba 0x208c23a8829101a 0x1cdc542804d102a)) (q (w 0x25441184750ad2 0x209a04ac04d102a 0x256026809509fa 0x350c53182dd01f9) (w 0x35047c483b1025a 0x111a07bc3f1103a 0x3f60f382c70b76 0x1cbc2d285f515ad)))))) (q (q (q (q (q (w 0xc7c092897b09b2 0x12cc5908b830e16 0x350c6628ee510fa 0x1f8407e80f70682) (w 0x1cf41f886871886 0x208440b8d230aca 0x204c40e82750cae 0x209c27e8829101a)) (q (w 0x31fa07bc095009a 0x3dc74f41c3964a 0x3e1207bc04d104e 0x25407b8e9f0cae) (w 0x209c6de804d104e 0xdd431140f7809a 0x384c14b8ad30cc6 0x1ccc5458a85146e))) (q (q (w 0x173c2b287310e6e 0x9b625b8f648453 0x207441082291a46 0x209c414881b100a) (w 0x20946de85911046 0x3dc41384fd1b82 0x1944026880d012a 0x25602688271d3e)) (q (w 0x196407bcdc11049 0x13602680950453 0x1e3c38f81b30f6d 0x1f5c04ac7d91ec6) (w 0x31c2138c7c30fbe 0x1ff43d78377010e 0x259445b8959196a 0xb1e4d189de852f)))) (q (q (q (w 0x26fc3cd871f0f21 0x1d454743758b9e 0x25640d78cb50ffa 0x3c5203ac965116e) (w 0xb4c39e83250d6e 0x1fec29980490aca 0x23b4428893b035e 0x1e421c8c8b512be)) (q (w 0xa74789879b190e 0xa74638437586ea 0x200c3da8143010e 0x1f321bac375117a) (w 0xb2c32b878f1cbe 0x2563eb83b1012a 0x14840a989af0ac9 0xfbe32b87cc87d7))) (q (q (w 0x8dc04a836907d6 0x1343e187df0fae 0x3dec0fa877c812b 0x4146cb832905a6) (w 0x159439e86b70306 0x6bc2af8657150e 0xfae1d8828d0372 0xb4c7bd86c11e15)) (q (w 0x1adc343811f1b2e 0x6bc54385650e7a 0xfac1c883690abe 0x1b0a04ac657012a) (w 0xfae04389df053a 0x11a2205c2d30091 0x51445544a5934e 0x13460c68dd30fd2))))) (q (q (q (q (w 0x3d4a26bc6330fb9 0x3cec400829105a6 0x14fe4b588bb1b0e 0x250c45c840b0ffd) (w 0x18cc6cb88f510b2 0x14fc2bdce9d0817 0x2b52160c2c1075a 0x259c40082910c0e)) (q (w 0xec41b4857b12d6 0x13473881af0582 0xfaa160c0950e1a 0x102c69e87b503ea) (w 0x9d41468f01052e 0xdd403a4297878e 0xa5c1d883690722 0x6e40268271035e))) (q (q (w 0x25402682c104e2 0x365c169829080eb 0x2f042f940958af6 0x268438b875f08ae) (w 0x25c23a827b0daa 0xafc08f84491e8a 0x1abc34083b0852f 0x8dc6fe8b15051a)) (q (w 0x3b5c79142c182a6 0x1e3c0d98f8519ba 0x1f0c3eb87cd0582 0xe4630d84ec86eb) (w 0x195c1ba811f1b2e 0xdd603a84f3009a 0x13473881af0129 0x289c547409586ea)))) (q (q (q (w 0xc0409e43758d5e 0x1e3a09ec2e70086 0x1f7c3ec87d71ec6 0x10c08143018f86) (w 0x12cc0fd83ed035e 0x2ddc276832909de 0x10e2798301023e 0x1f5c38f81b319b9)) (q (w 0x10c3e187df0fb2 0x6e40268075012a 0x25403a804d0086 0xfb4079813c8087) (w 0x365c5bb84ef09da 0x1c342798301023e 0x40c0dc82708207 0x13403a80950086))) (q (q (w 0x1d631c87da8087 0x1b5c52b8dd904f5 0xa7465787690ebe 0x40e4c987dc812b) (w 0x12209ec037040d 0x1eec3e887b713ba 0xb041f742718f8e 0x1343eb87c30f1e)) (q (w 0x50c1ba43018366 0x1d2138c7b704e2 0x1f5c3ea82710602 0x10c02687c30fbe) (w 0x1fe2138c1af00eb 0x213447489370092 0xa42024c8b312ae 0x2d6416980490c6a))))))) (q (q (q (q (q (q (w 0x10e021827104ea 0xec410e811f0651 0x10c0f481e70732 0x3402021c27100ea) (w 0x120c56e40498b9e 0x1340d787b880eb 0x3dec6cb42718086 0x289420e8815023e)) (q (w 0x208432b88171aca 0x9c43f0853306ee 0x1343dc8821046e 0x3dc021880d1052) (w 0x10e02189ab0086 0x143c20d80e30e99 0x289c52d8b751646 0x2c5427a84f90d5e))) (q (q (w 0xfbc2908e5f02a6 0x1f440d987d70f1e 0x1f0c3ef87dd0f72 0x18140268043068e) (w 0x10c1a387dd197e 0x38a42b24271809a 0x1ba43718a110f02 0x1f5c1bb8533151e)) (q (w 0x1f7413887b70286 0xd1c3dc87c30fbe 0x32fa021c04d0086 0x134138c7dd0ca2) (w 0x194402143018086 0x1340d78e7106eb 0xeb614e8bae8733 0xb041e3c6531245)))) (q (q (q (w 0x6e44ae88bb0f66 0x263c3f942c1868e 0xb0418043eb963e 0x271c7a242c18086) (w 0x1b4c13e8083012e 0xb4c0fa835b0dce 0x365c11b81430652 0x22e44ad87ff023e)) (q (w 0xd1c1cc8633128a 0x254c16083750602 0x3a7a160c3750582 0xb0402188270ca2) (w 0xb0602687dc8087 0x32444ea8da11b2d 0xc061a386591292 0xe0c0fa828d052d))) (q (q (w 0x47c6dd8329052f 0x10c2be83471292 0x10c16086590602 0x1dc32c80428603) (w 0x1f6a180c30106eb 0xc0402186330cb2 0x11dc22b404d809a 0xca464882968707)) (q (w 0x18cc4a2811f1b76 0x1341a386590afa 0x168a026c0430602 0xdd214bc1fb044e) (w 0x280413c404d809a 0x1ecc72289628603 0x134114804286eb 0x3041ee8b048087))))) (q (q (q (q (w 0x4ac19282dd0c36 0x3b3c30d8f4a809b 0x4ac02683250652 0xe660ce80428453) (w 0x157c02180fd0451 0x35c40b989ec81fb 0xca425b8207000e 0x8a624b812b1ebe)) (q (w 0x21ec2de8ecf0099 0x6742af82750452 0x2ae2026c04301fa 0x2adc16e804d03ce) (w 0x10c13a80fd033a 0x3cec3198d4c809b 0x1b5c17f8a9881fb 0x3ccc007873d05ce))) (q (q (w 0x8a60418275017a 0x2c8403f84b905cd 0x3f4114407f93aa 0x7d4699819700fe) (w 0x4ac1928329148a 0x10c32e819d141e 0x13403b407f809a 0x173c682404d80fe)) (q (w 0x1ff40458f6080ff 0x33542998f3d0f22 0x38456e868c85ff 0xa544f5440b846e) (w 0xbbc06f87af0ba6 0xd6456986690b0e 0xec41b486670d82 0x8dc17f840b051a)))) (q (q (q (w 0x1a1c66a8605061e 0x22dc299860e852b 0x335414a879b0fd2 0x25940458c40852b) (w 0xbbe3da85611226 0xbfe3c884830ff9 0x199a29fcad3123d 0x14cc1bb857b8c82)) (q (w 0x1eb43fd895d075a 0x1cf414a88b512b2 0x1ccc51b8737150a 0x1b5c1778cd50ad2) (w 0xa5666a85690e7a 0x10c32b812b09bd 0x4ac1c8832485df 0x10c177829509e6))) (q (q (w 0x202214ac399009a 0x18d462743918b9e 0x26c417f853306ee 0x1ff414e840a8bcf) (w 0x272a205c7910ff6 0x14cc1bb8c4f0d82 0x1cdc3438a850816 0x179e2f385690e7a)) (q (w 0x25ac2fac63512ad 0x22ec14e807e8c1f 0x1f0c3cd88b5116e 0x337c5d88e4080ff) (w 0x337427684ad096e 0x183c03f85e709e6 0x2adc169804d0256 0x10c14a82750732)))))) (q (q (q (q (q (w 0x179e03f88bc852b 0x18563da83ad12c9 0x19a217fc2ff0815 0xddc3338c4f0092) (w 0x1ccc5428a3705fe 0x3f42b2873d0e6e 0x25aa024c07f057e 0x35fa024c0491d3a)) (q (w 0x7d41f8865d0452 0xc941948a4509de 0x3ce466e85330256 0x10c507804909e6) (w 0x1dc02682950732 0x16ac30a4049852a 0x80c653404d92ca 0x69c024407f9cf2))) (q (q (w 0x12602181a30086 0x248a114c6191939 0x10a14ac91b0c6a 0x20243fd42ff8256) (w 0x3e02205c8b512be 0xcac2788b050b3e 0x28fc17184bb0c56 0xbfc02483470abe)) (q (w 0xcac1718a3e8b57 0xd1413a85ab040e 0x1fc22d5c2ff0092 0x18563f987fb159a) (w 0x257c4928acd1225 0x1cc454586151812 0x3e1a311c733146e 0x17f4253859b07b2)))) (q (q (q (w 0x188c2e685ff17a6 0x2b44e3459b950e 0x129c1ec8b048bfb 0xcac2ff8bd30c36) (w 0xd1c311859b0b9a 0x166e32b8a87075e 0x2a1c00985651056 0x441cc855f0cae)) (q (w 0x35b42fe8341068a 0xbfc2d58049075e 0x166c79746778086 0x442fe86771cda) (w 0x10c2af86571ada 0xd1c1cc83450682 0x4c17f8049075e 0x267c277459b8b56))) (q (q (w 0x3dbc30181ef0af2 0x39b431184b30b9a 0x157c5438ce118be 0x1cf411b8eda8af3) (w 0x4fc2e685670816 0x27b46b68a7d08d6 0xd042bc80ad0c02 0x338402183af068e)) (q (w 0x9d458082d3068a 0x166c32b8a8705fe 0xe642af80490b56 0x1fda205c59b13b6) (w 0x218c00a8dc91886 0x1946d740158022 0x540f78c7b13da 0x1cf431186870b9a))))) (q (q (q (q (w 0xbbc32b8a871cda 0xd04021855f0bce 0xeac1a38399068a 0x102c2d58049075e) (w 0xbbe30d8c5e802b 0xd5c31a83770ff1 0x1bb439e86871de2 0x18d44ae404d809a)) (q (w 0x3ce466e898d1892 0x27b409f804d130e 0x195c54382ef015a 0x81c19582d313b6) (w 0xbfc2d5840b002a 0xd14021855f04ea 0x5602483470732 0x13c4017861b0655))) (q (q (w 0x195c0b98cf9032e 0x540038009024e 0x10c0d383990086 0x146403180bc802b) (w 0xf642588ae91642 0x3e1c25c8d38809b 0x34cc0cb804d160a 0x2914507857d04de)) (q (w 0x9d46b6865d0256 0xd141a383410abe 0x10c00a8049075e 0xa7404586c2809b) (w 0x3f45898f451e66 0x35f422481f5057e 0x13409583450afa 0x1241a38015033a)))) (q (q (q (w 0x3c467e404d8086 0x13b4507845b14f6 0x13403b40fd8256 0x5602181a7002a) (w 0x1363d9808b1221 0x65a177cde10f61 0xd8c0cb42ff815a 0xe661018c9d0656)) (q (w 0xb7c1ee84bd1609 0x196c64883251b76 0xf841c18f4487bb 0x4ac51f87a10bfa) (w 0xd9a205cd4b0106 0x102c16f8bd51d2e 0x352c041812b1626 0x1b5c52b80150086))) (q (q (w 0x102e2b2873d0e62 0x1cc45898a570705 0xf841f88e6d1e46 0x35b420584f309de) (w 0x64c1ee83ab075e 0x4ac1cc8d4b0106 0x6742be865b150e 0x5402186590346)) (q (w 0x2dc6c243838abe 0xf7613a8e108733 0x2d7a205c11b18f9 0x24e4156445b87ae) (w 0x15e60958d36855b 0x35ba2cdcd6d14f9 0x160c3a44305860a 0x12a626684a88b07)))))))) (q (q (q (q (q (q (q (w 0x36d221cc5850871 0x16142a845ab9e26 0x7660ec8e148aa3 0xc4a2f3c3711681) (w 0x69c1c143139ada 0x11dc22a43838086 0x19de1ea8d0e8c47 0x5432c838300ed)) (q (w 0x49c09081d28707 0xf8422b8f4e8d03 0x17cc2f885a90b42 0x1fe008807e8d1b) (w 0x115c103868d1219 0xec41f0828d043a 0x295c542835d0f42 0x20c2be87310e6e))) (q (q (w 0x35c40e880ad19aa 0x4ac194832505be 0x81e0d389ed1b16 0x2b4103865b1cd9) (w 0x362c4f68d7103a2 0xb7c19481a3034e 0x352a103c12b064a 0x4ac0c9816d18ae)) (q (w 0xc9416f820706bb 0x2d8a103c12b0652 0x28fc02b806104e6 0x32843d085e519f2) (w 0x9ce4f6812b0abe 0xb7c05e8ae71601 0x179613a8009001e 0x27b42f2865b04e5)))) (q (q (q (w 0x9ce1a083450256 0xcac1b0807d16c5 0x5a40b2835d1942 0x4ac2af827302da) (w 0xd140d181a7033a 0x81c1d583af0682 0xe0c00a804304ea 0x372a00ac0150cb2)) (q (w 0x524616407d84ca 0x7cc583807e840f 0xe347808d6280ff 0x3cc5908cfe83e7) (w 0x996173800f01de 0x2fb413d808b1e89 0xeb439e85a90dae 0xafc589829d13be))) (q (q (w 0x283c132832b03ea 0x7cc6c5812b00ee 0x5432a857d034e 0x3d220f9c2750086) (w 0x337c2918e411446 0x12b430483f10ca6 0x337479784ef09da 0x67409581f309e6)) (q (w 0x10c00a86550346 0x7ce00a865104ea 0x9ce3d986350f55 0x33840f483451d65) (w 0x7cc3288655043e 0xb9e00a80430256 0x17f45908cdb01f9 0x155427740fd8256))))) (q (q (q (q (w 0x1fc181862f1942 0xc940808329160e 0x194c0d1819d0256 0x87c2c5865113aa) (w 0x13bc66d84f080ff 0xd04132832b0c5e 0x87c5078c9700fe 0x7cc32a82e70ca2)) (q (w 0x4ac00a855f04ea 0x10c0d181a71b16 0x10e2e7892c802b 0x195c4068c43102d) (w 0x195c543407f8cb2 0x3bec14e87ac8203 0x52440141f3846e 0x22ac29487e884cb))) (q (q (w 0xc0e0438c4485cf 0x20943d889210ffe 0xd8623c86e486bb 0x31221c1c1430601) (w 0x52448d438d8292 0xb7c0ea43ab8ff2 0x15560ff8d7c875b 0x17964998291104d)) (q (w 0x131a346c5550045 0x8c361c1ff14e6 0x166e6b3859a8dcf 0x24cc4b58f3b10ed) (w 0x7fc30c83228ddb 0x6f40d1876e8e0b 0x1c7e29085648e2f 0x294455d8d2d0b35)))) (q (q (q (w 0x88c3b647418576 0x3342223c4470b36 0xcaa340c6811aea 0x7fc144849f0452) (w 0xe3c22342298576 0x8c15d8a510e82 0x25bc497449f8cb2 0x12f23a0c1a70356)) (q (w 0x196403b44a98952 0xef41e88b7c8e93 0x1df61f08ba88edf 0x16b62d785ad136d) (w 0x16be58f81430eb1 0x14a43acc6571235 0x341449547c79812 0x6cc0db87d50f56))) (q (q (w 0x8dc070482b835e 0x20ee41587f881c3 0x173c31a88b30f8e 0x41401d4867851a) (w 0x36dc3ea847d0e76 0x3aec3d58cf3064a 0x8c15682b905ba 0x23a4426837701c2)) (q (w 0x20ec34f828d126e 0x17bc56e86470c92 0x219c3c58787150a 0x253c2e788b3051a) (w 0x148448d403b8c6a 0x1fe40db86571256 0x3862e787c715a6 0x6ac40f8a7f1d41)))))) (q (q (q (q (q (w 0x261a156c7f91166 0x202459489b10372 0x22cc3fc82ad1256 0x1eac4ef892a8373) (w 0x6bc0d981b7130e 0x1adc3438a110372 0xda4070878b0f12 0x253c2e7803b0762)) (q (w 0x1d2431a89571166 0x1d6201dc97700ee 0x1f1c3c586871886 0x6e61d7803a81c3) (w 0xab63e38a0d1651 0x19042d88e1f03bd 0x2a1451b85ed13ee 0xa8c15487370e66))) (q (q (w 0x6cc3d589b11352 0x261c15687f91056 0x24dc474884d1256 0x38e443c42ad8c6a) (w 0xddc3e380e10f16 0x6ac3fc881f14fe 0x18d445982ad036e 0x18d44ab894f0b9e)) (q (w 0xd1c03b87490372 0x369201dc9770076 0x3864008c090cae 0x38ec0dcc6571245) (w 0x1ecc4b581b71266 0x359460642ad8366 0xae40d380a91246 0x3d2424187b30cae)))) (q (q (q (w 0x12479d88091102 0x25ac400837712c6 0x16bc41340499176 0xddc02489330356) (w 0x12645d896b1002 0x1c5c16982911265 0x25ac0248d97037a 0x1e2c34386b712c6)) (q (w 0x173c07087891422 0x25ac45d896312ba 0xa2418f8cc08093 0x1ecc31580a91896) (w 0x13cc4408f4908d6 0x5479d88090906 0xddc4b189330dda 0x361c1a3896b1002))) (q (q (w 0xa461d78341068a 0x209c0a18c0b0589 0x173c1d782910356 0x20041bb896312ba) (w 0x284402488bb12d6 0x1e2c3c486b70d0e 0x25742e788bb01c2 0x3d0a024c96b12c6)) (q (w 0x26fc3b386571422 0x25ac2e7828d15ba 0x3864b187b30906 0xa4656985210371) (w 0xca40968d3b18b1 0xe2c6c381f90646 0x220407083b1071e 0x6bc49982c10fba))))) (q (q (q (q (w 0x23ec0db81b3033a 0x143c262870681c3 0x14840a9841b0cc6 0xdcc4918b1903be) (w 0xa4432b82a90b26 0x28dc1ba87390bda 0x120c5108a8b150a 0x209c39887370e66)) (q (w 0x6dc0ce82ad1266 0x173c4a388f910ba 0x9344b5896312ba 0xd146c381b30f66) (w 0x21c1cb42918682 0x12414880e08553 0xec4aa88bb12ba 0x396a01dc74900ee))) (q (q (w 0x6dc4de404983d2 0x7a600a8df481c3 0x31fc224822300e5 0x196c490407397da) (w 0x1ffc4128edd0523 0x18cc5898f4512b6 0x546fa81ab037e 0xec011857d00e6)) (q (w 0xa5c26342ad857e 0x7fc2aa8a73068a 0xab601d857d055a 0x22e4160c29d06c1) (w 0x18cc5898f4512b6 0x15f40398e9d195a 0x546fa81ab037e 0xb16156803b0046)))) (q (q (q (w 0x15521b0c3450e19 0xd8416283758afa 0xab615f803b055a 0x24b40a181011891) (w 0x4063fa88ad1032 0x1e4c40a84791e09 0xb1665688211b6a 0xe321b0c3771c85)) (q (w 0x20843f088170a52 0x3464331438b901a 0x1abc3598a37150a 0x22ac2e78087188a) (w 0x22d4644879b05ce 0x123c5c1438d8fd2 0x4b453185730916 0x16441f88c8b09be))) (q (q (w 0x1a1470b438f8cae 0x2a3c0df86e90f5e 0x256465a8823125e 0xc021cbc8b70ffa) (w 0x6fc3da829d010e 0x137a224c8290286 0x22b44968eff04da 0x69c3a0892f1252)) (q (w 0xb1223ec12b0356 0xb1640e838b04da 0x8c16286570719 0x18542d58a8e8717) (w 0xe3665685cf13ca 0xa7465785290af5 0x1eb4485891d06ee 0x2a14369838d0ff6))))))) (q (q (q (q (q (q (w 0x1acc5138acf146e 0xe3c6568dd30d5e 0x6fc162838b0cae 0x8c00a847d0202) (w 0xe5c01d82ad0cb2 0x1964011801508fa 0x1122080c03b055a 0x200c2b089350356)) (q (w 0x540808965117a 0x40615686590046 0x131c30c82b31af9 0xb160ff8a730646) (w 0x34ec30c81890655 0xb141a283af0aaa 0xec156810103fe 0x7a60f480228203))) (q (q (w 0xab60808659036e 0x3bfc6fe826d1229 0x25bc3198931125a 0x2064494892f0f4e) (w 0x6cc0ce88ad126a 0x54080803b036e 0x131a080c2ad0046 0xdd4136c3450566)) (q (w 0xec0ff8a73055b 0x34ec0c442b38202 0x1864162832b075e 0x9b42aa82b3058b) (w 0xec08081ff14e6 0x5ec0bc874a8203 0x1adc3488b870192 0xa7423c8add0ed2)))) (q (q (q (w 0x20044138cad0f66 0x24440db81ab037e 0x258c2be895d00e6 0x220400a89331102) (w 0x5e6080803b12d6 0x11ac20c8a2f1221 0xaa437287030582 0x1eca0bdc5cf053a)) (q (w 0x22ec0bd82b3837e 0x24cc0bc865912ba 0x25ac01d8881002a 0x35f20bcc10112c6) (w 0x23ec156417b8afa 0xb1401d81790202 0x5e40ff826d1afa 0xee01d810111f6))) (q (q (w 0x24d2080c4f31765 0x256a0bcc883002a 0xab63ff88b91de6 0xb1600a81ab1be9) (w 0x20c6a28a5d1959 0xe2e1f88afc86eb 0x1444487838d8832 0x14a40a28a5b1612)) (q (w 0x20941ae89210d5e 0x18cc4b487ff12b6 0x196c1628df5037e 0xe3e01d8077002a) (w 0xe3c1cbc1b71be9 0x8a1c7c023002a 0x289c15642c5858a 0x20940a1818d0d5e))))) (q (q (q (q (w 0xebe4b487ff1172 0x70e1f884910385 0x6fc1ba8633075d 0xec03b82c503d2) (w 0x541cb838f0046 0xe3448841e98046 0x1abc52d8b8f0a22 0x248c6d28145188a)) (q (w 0xb16400865b12ba 0xe3e0a1862d0319 0x209c1ba82c51176 0x6dc0d581bf1002) (w 0x25ac44080151266 0x7a601d807703d2 0x14d429b845b07bd 0x8c00a89bc858b))) (q (q (w 0x1fa4181879a872f 0x28a458a43039156 0x29fc3d5891b151e 0x255c4a788b30ff2) (w 0x6fc0d58dbd0c6a 0x196401183970cae 0x8c00a80e103d2 0x1ba41548cc881c3)) (q (w 0x32ac41387b30286 0x6dc0d581bf1002 0x5407088bb1266 0x3860f486590046) (w 0x1cac59084ad0885 0x310c51286e91bae 0x2a1c11b83770292 0x5e43fa892d122a)))) (q (q (q (w 0x4ac0d5819d115a 0x3c621cbc023002a 0x1ba46eb86851f0a 0x8dc1bb8c43144a) (w 0x24b448a8a8714ee 0x22b40bc88190fea 0x5e61cb8023002a 0x106420e838b1dc1)) (q (w 0x14a43748a250d0a 0x8dc1bb807f1aca 0x1f844148821102e 0xe34454407f901a) (w 0x1abc52d8b8f0a22 0x1fa445a8303028a 0xc0e45e88ab05ce 0x27ac363800303ed))) (q (q (w 0x3482001c1cd0d72 0x83c00185810b0a 0xd6413e825505da 0xe11b89e516ea) (w 0xb5c2ec87010db5 0x199c118843b05f2 0x5fc0be80f90cd2 0xddc1b0852906b2)) (q (w 0x5fe4af87fb0fae 0x2a3c3f9420f8006 0x37441078925123a 0x289c5678a370da6) (w 0x374c35786b30d4e 0x6fc1ba807f0606 0x17ac1878179037a 0xe5c01185910c0a)))))) (q (q (q (q (q (w 0x2b3c369800282f3 0x83e35786b3144e 0x1e9c0a98087162a 0x22b440c892d122a) (w 0xe5c0bc81b70366 0x542c88605061e 0x54c10741798046 0x196432b8178841f)) (q (w 0x38601d81e901c2 0x187a0bcc3450091 0x27ec1ef84b31eba 0xc6c5228ce10c02) (w 0x314c2f18d61063e 0x127c1108447068a 0x35b413a80770cb2 0x7a601d80e10576))) (q (q (w 0x2ec09581ab04dd 0x8c62be8c7f193a 0x2ec137c4bb17e9 0x8c4114868103a6) (w 0x1f411f85ff019e 0x131c1a083471986 0x29cc1448d3b04da 0x35b40f481ff050a)) (q (w 0xee01d80e10576 0x2e4234407d8caa 0x341de8013077e 0x7a64f3882081c3) (w 0x1ecc0a182a90601 0x8a60118eb51002 0x8a203cc079089d 0x8c4b187b3053a)))) (q (q (q (w 0x8c632880768453 0x8bc1aa426d8076 0x2d4c5118d168553 0x205a17cc1490a46) (w 0x37aa181cd651ba2 0x347a18dc023002a 0xc6a1a0c097041e 0x22aa18dc03b0ca2)) (q (w 0x1e6c4548edd0ca6 0x22dc45a880d0fd2 0x1ffc14e8382868b 0x8a415f86331626) (w 0x8c656823701ee 0x15f403983451bf6 0xec0df81b704da 0x194403e831b0356))) (q (q (w 0x5e42aa407d8076 0x1f432886550afa 0x39ca03ec03b04da 0x7d45b185a71b7e) (w 0x1c54146827d1ab6 0x3d1435983010da6 0x8dc07b8dd31ba2 0xdd40e18dfb1bf2)) (q (w 0xc6c0d581b7037e 0x19442be89d50ca6 0x9b403e86550046 0x19dc58240f78076) (w 0x2ec19581ab01e6 0xd1c067845d024a 0x34f4739803103c6 0x29cc2d38d3b0512))))) (q (q (q (q (w 0xaec0ff8d5b1986 0x27542be858b01ee 0x1f43288655043e 0x36da01dc03b04da) (w 0xf043b7407d85be 0x7e469d40cf879a 0x5e61718db681ef 0x2c020e1c1251369)) (q (w 0x1d6210fc2df024a 0xda41b342298a42 0xc6e08f8a3e84db 0x27321a2c3711171) (w 0x26221a3c32b01e6 0x276c1b886350452 0x1d2403b89e10bea 0x393c48d42298076))) (q (q (w 0x26e45ea437586e2 0xe2e6358c688707 0x1d521c6c6cf0749 0x2cd439e86491332) (w 0x17ca1cbc29b0ad2 0xa6c323864b0ec6 0x8a43288952875f 0x10ee27984ec8453)) (q (w 0x27b2223c16719e1 0x4c458244498156 0x1a5c2578111097e 0x37433e80050e42) (w 0x1adc4c789e3003e 0x1594595873d095a 0x17ca227c1530abe 0x2f5222ec3a70c92)))) (q (q (q (w 0xc6c3de447d824a 0x794098834e8637 0x33c18d8e7901f6 0xc6e76688c4819f) (w 0x23e44b5842112b9 0x3ad41ac448b928e 0x5241d286f10dc6 0x22ec440829b06de)) (q (w 0x22ec118848a891f 0x258c440803b11a6 0x2c02245c2290e92 0x127e03b812505c6) (w 0x41439e86b71321 0x23e442e844f0aca 0x113e41389231176 0xf7c51084251685))) (q (q (w 0x12b425983e90a1e 0x2e4a26fc4ed09de 0x137c0828727194a 0x23ec4a4844f09e6) (w 0x22ec4138153008e 0xdac2d644df9246 0x2a141d285f306da 0x14de328896a8a6b)) (q (w 0x27b42bdc4df0a42 0x1d24245830f015e 0x248c4aa863900ee 0x2f2462f45818452) (w 0x2e4c39881051442 0x25722c2c47516a6 0x317c2568513083a 0x26ec39881051442))))))))) (q (q (q (q (q (q (q (q (w 0x1aca2c9c9110ad2 0x14d64c186f10a6a 0x16ae27d8c271b59 0x1ecc2d581ad0fb9) (w 0x260c37885350556 0x25544a388f910ba 0x13fa29ac91108ea 0x1c24391867d020e)) (q (w 0x13bc1fc83fb0d7e 0x26444f181050126 0x21742c984f30a6a 0xec469894711f2) (w 0x147428f8475008e 0x54c2c285231002 0x112441385811222 0x258c3a488bb0916))) (q (q (w 0x1dc32b82291246 0xc1c09c834e89ff 0x18ac19580f503f2 0x49417184bb02f2) (w 0x13fc3b2807701eb 0x4e6114803b0916 0x285a0bcc5851221 0x2bac2358287051a)) (q (w 0x200424782f91222 0x19c01d88d302ba 0x122e45d806500be 0x122c41384df02f1) (w 0x18e403b805f12ba 0x4fc3a4830f1246 0x8a44aa89630272 0x122e3ba8ce882f3)))) (q (q (q (w 0x5e4290823112d5 0x1da0bcc2291246 0x5e60bc82318cae 0x123e30f86511c09) (w 0x13b46db80770442 0x1d9407880e901de 0x3a6114813902f2 0x4e60b281690ec9)) (q (w 0x36aa0bcc06917e5 0xb7c1c144ff8136 0x14d61b889888707 0xadc07b45818a42) (w 0xf6c2208af081ef 0x1616556846107a6 0x33e03b80f5019d 0x3d615b81f90509))) (q (q (w 0x2d9a2c9cc1b1ca5 0x214c64140f381e6 0x16b643e84608b57 0x36da223c16b088d) (w 0x77429b45af891e 0x1dc30286591176 0x3a42f587b30532 0x2204491894711f2)) (q (w 0x77601d822911a6 0x1d940ee809913d9 0x8a43b284490452 0xb8c427849683bb) (w 0x33c0ee812100ee 0xec2af81dd001e 0x125471541dd8462 0xa646fe895c892f))))) (q (q (q (q (w 0x2742bd45b1904e 0x248c30285b10f66 0xbb461b457b9176 0x2dd428982550526) (w 0x3ad420e89e506b2 0x22ec0a9894712ba 0x296c3698881012e 0x347c35786b3144e)) (q (w 0x196445d857b1222 0x774413830f1246 0x22043b2803b11a6 0x195c03b86050452) (w 0x2bc26f425580ee 0x13fc3d942ed8c0a 0x289435b822f170e 0x54c68b841d0e5a))) (q (q (w 0x1484176891112ba 0xdc4413830f1246 0x234c45d865112d6 0x195c07482290076) (w 0x1d9412a80770cb2 0x127c0eec1dd0452 0xe8c3ca835684ab 0x33a176c6f90dd2)) (q (w 0x774007803b0abe 0x8dc60f40cf84aa 0x95616986c083bb 0x127e0fe80b51555) (w 0x2463a84bd15e9 0x169468d832689bf 0xe2a2bdcc7f0c3a 0x18c233438b816e)))) (q (q (q (w 0x17661468d3a8b63 0x12140b884b314c9 0x5c67b8a648bdb 0xefc230461595b6) (w 0xef4275462d877a 0xa1c4fa46418782 0x4641a74663851a 0x7440ea8e790656)) (q (w 0x21c2340c1e501f6 0x70235fc7770b16 0x16342fd46cf830a 0x49463046e58b16) (w 0x1d5414d8a048ddb 0x1c0e3bd8b3c8e03 0x29ec62881d718fd 0x304c455471787e2))) (q (q (w 0x186c2ce832a8e47 0x5c239cc4ed09de 0x2da438647418962 0xefc2118af28e1b) (w 0x19ce11786728e97 0x14144a488fb07bd 0x28bc21f89f08eb3 0x1dbe23c8c128ec7)) (q (w 0x223444c8799110a 0xb023bac89b1142 0xdbc63842c18116 0x1e6443288850116) (w 0x1dde44687e71132 0x35f23bdc12315dd 0x2b4a3c4c1d101f6 0x22d445b88bd06fe)))))) (q (q (q (q (q (w 0x136c30f47958fd2 0x5a43ab44db899e 0x90c61a47c782ca 0x102620484ea9013) (w 0x20764a088f307bd 0x307a341c6830741 0x18dc4b588bb1d6a 0x17fc61f828d0516)) (q (w 0x3a2a415c30f0bd2 0xe9c3788a210a1e 0xc3c199882b0cc6 0xa2c3bb482b8a36) (w 0x17fc39c8c3f051a 0x13bc32c86510bd2 0x28842878f4c8eef 0x7d41d386f11342))) (q (q (w 0xc941958023065a 0x1ddc3ba866314d2 0x13bc32c851b1056 0x156c1ed861b095a) (w 0x198e32884ed099e 0x29343baca690045 0xddc20e8a25046e 0x1fac46688c311aa)) (q (w 0x146c33188a3118a 0x2d741fc86590ca2 0x5cc2ad800700ca 0x13b427784bb099e) (w 0x6ac0c981911a06 0x19440cf81a50352 0x28920c8c13f0cb2 0x1e6c20e823706e2)))) (q (q (q (w 0x1e8c3d687a50f6a 0xa3414380230532 0x198e54d83a08327 0x1dde4ae804d18e1) (w 0x22643cc808b18e1 0x1dde3bb8637111a 0x20ae74a83771d19 0x221a245c48b1a2d)) (q (w 0x312440043338666 0x20ee4ae896b12c6 0x22643f38c491135 0x345c492484d9142) (w 0x642427c95f1226 0x64c0ee41918ae2 0x1dc451681490046 0x74c3ae8c69106e))) (q (q (w 0x48c0948c6f106a 0x18dc3b241dd832a 0x12ec018875d9062 0x77427684ef032e) (w 0x28fa0eec6590ca2 0x214e095862b19f6 0x214c0d481ab03b9 0x7760cf81910a36)) (q (w 0xa341d3822f1565 0x112c21f85ff00d6 0x214e535857116ba 0x34ec169828d0cc5) (w 0x13ac2cc862f09b6 0x16f4429855b099e 0x1b942f48d031a92 0x198e3288a6b0ae2))))) (q (q (q (q (w 0x17fc0348c990489 0x8c3bb828d0326 0x194428d8a6b0cc6 0x196478885710cb2) (w 0x996132892490a7 0xc3403582d30551 0x3fc225843f0553 0xaa207fc00f0ab6)) (q (w 0xf6426e84290102 0x3524158801101fe 0xaa621f842881ff 0xb34134825f00d5) (w 0x17342ff822701fe 0x1bcc3718a370cd2 0x2a5c1d186210de2 0xaa428d8a6b04ca))) (q (q (w 0x214c78886e50bd2 0x19441ca8571168e 0xa1a07fc34b0cb2 0x1ddc040802304d2) (w 0x8bc03581930896 0x29ac154851b06b2 0x3a2c0a48e948103 0xe8c37886e30102)) (q (w 0x321445b408194d6 0x22d43cd88bd0fd2 0x2d1c07f80811156 0x19440958195149a) (w 0x6ac0d281a90cb2 0x27944e18ef08103 0xe7c37889a10dc6 0x2b4207fcf1114d6)))) (q (q (q (w 0x2d1c07f828d0bfe 0x110c3f54269949a 0x1bc41d388a3118a 0x9ec36889a114b6) (w 0x17a419681f507ba 0x9a439c83250656 0x31c2ad83db16ba 0x133c30d83f90106)) (q (w 0x13bc0cb8a41095a 0x196428d808109da 0x194468181a9000e 0x2060d581a50ae2) (w 0x2472063c63d1109 0x64404042698a7e 0x143c134408183ba 0x28dc52d884f0323))) (q (q (w 0x2060cf808083bb 0x1d72154cc3f18a1 0xc360e0811d022e 0xec4146882b0eed) (w 0x136c01e89ef1ba2 0x166462c861f00fe 0x340c01a84e907f2 0x2bc203fc6590ca2)) (q (w 0x185c2ad85a716ba 0x194468184eb099e 0x1fc186434b8dca 0x15c437285e90046) (w 0x25c489407f8ca2 0x29ac54b80ff1052 0x1fc1658a4d168e 0x188432c80230a36))))))) (q (q (q (q (q (q (w 0x187c31881e5022e 0xfe42cc84db09d2 0x15c437285e91a06 0xa3401a865118b2) (w 0x156c5ae85ff1e22 0x31641fc859909b6 0xaa41a58d03006a 0x15c432886e50bd2)) (q (w 0x1d7203fc6590102 0x156c5ae8af116de 0x340c27684bb099e 0x17fa07fc6e50ca2) (w 0x2ec066830d9ac2 0x3fc01a807f1556 0xaa432c80810696 0x15c432886e50bd2))) (q (q (w 0x29ac54b8e8c80ff 0x354474a40ff968e 0x28f41f58dd10d5e 0x1ed420e8b9e8553) (w 0x244c492896504ca 0x6fc154882912be 0x27bc31880ff149a 0x187c26d8621007a)) (q (w 0x13b40828c59022e 0x7441fc84bb0b3e 0x146c5558c511a52 0x196404086511a06) (w 0x18dc41d403d80fe 0x8c51e8dd1109a 0x204328851b007a 0x85435d403d80fe)))) (q (q (q (w 0xbd412785870e3a 0x199c26284af179a 0x73442780ff8746 0x1bc41ab835901c6) (w 0x289c52d8a3703ba 0x37446e986af1306 0x3c443028a6b147a 0x13ba0e6c6510cb2)) (q (w 0x2ec127c031005a 0x20c0e68a4d037e 0x196428d8f11007a 0x242a01ec07f0102) (w 0x8dc4c1891d1a3e 0x1fe1d28c1f0de2 0x2354154c5cf1ad1 0x1fac46288cd1186))) (q (q (w 0x345c3fd434b919e 0xd641bb87f10fe6 0xfac3578a2714b6 0xaa441143959ba2) (w 0x205c40a88210fc2 0x72c07180fe8553 0x29ac1ac81dd06ae 0x260c3788a37144e)) (q (w 0x37446e9839f8d5e 0x103c77e43b18552 0x1f0a214c265109e 0x1cb40dd86b717ca) (w 0x8bc0c9444b8f36 0x289c3788359179a 0x39da0c9c6af1306 0x8c3318ec3170e))))) (q (q (q (q (w 0x146c0c98dd3195a 0x28f46e8865902de 0x156a0b7c65114d6 0x133c26dc22f0ee6) (w 0x6ec5a38d07156a 0x29ac51e8dd102de 0x5be00786590ca2 0x17fc12f82bb0489)) (q (w 0x133c2ad8b5d0ee6 0x3c2b881bd1a0e 0x29340b78e8c848b 0x5be32c8651048a) (w 0x260c51b86f11545 0x29ac51e8dd30d5e 0x30fc69d42458ca2 0x4bc05f84ef0576))) (q (q (w 0x3c00381bd037e 0x29341228428817f 0x146c0b78083017e 0x194437285e90cb2) (w 0x19640408f110ae2 0x22473b40bf807a 0x77437983a31d86 0xfac08284ed095a)) (q (w 0x5be5358dd10326 0xe8c25681dd0de5 0x5bc0dd8b471a0e 0x19643288a6b039a) (w 0x2b0a0b7c2a91ba2 0x64e52d81dd0a1e 0x1b8c39587810321 0x1e420c8c3590dd2)))) (q (q (q (w 0x6441bb87f10112 0x8bc0c986af1ba6 0x12b4267855b0ee6 0x29340de81bf1a0e) (w 0x1964328851b02de 0x5be1548dd1001e 0x6f40c984ad1a0d 0x7346e98a4d0d5e)) (q (w 0xaa46e8816f0106 0x3a3400786510a36 0x136c0c8416f8ca2 0x112a0c8c4ad099e) (w 0x22dc76e8b8f028a 0x22a445a88bd0fd2 0x5bc40688851156 0x1964328803d017e))) (q (q (w 0x18bc195403d8102 0x2fe27684ef0c36 0x1dc441f8ddf1085 0x5be082812d0e5e) (w 0x28fc30d8d290655 0x64e315816f09da 0x26643c08c01101d 0xddc3968a210076)) (q (w 0x1f844138d651a2e 0x6f640b88151042 0x1abc51b8a6b1545 0x24720e6c9830de2) (w 0x3744011823702fe 0x16f42a481c082ff 0x28dc0bf80f709fe 0x1abc11786a7144e)))))) (q (q (q (q (q (w 0x47c0de83eb072a 0x194430280bf020a 0x5fe2f58193061e 0x257c4898ddf1249) (w 0x2fc0bf81051052 0x194468186e50bd2 0x146c040803d0ae2 0x4140c884ec82ff)) (q (w 0xec4041839f07d6 0x1944302851b14d6 0x6461548dd10cb2 0x19440c8803b0695) (w 0xfe20c8c51b0326 0x13bc011861b146a 0x1adc0828ed909da 0x213c20e872d0e4e))) (q (q (w 0x257c489892504ca 0x1c0bf81911052 0x340c040851b0326 0x2fa0bfc03d0ca2) (w 0x17a432c880d1c46 0x196445885710ca2 0x1e5401d88a28323 0x288435b87810322)) (q (w 0x1fa40a28b090e5a 0x203445588a9116a 0x196428d803d02fe 0x203a01ec6510102) (w 0x208441187930ede 0x18dc4ae417f902a 0x64e0a9850e8323 0x6f60da8b9f0f69)))) (q (q (q (w 0x6f2122c0890f69 0x24944b2841d02a6 0x6f6414895f1226 0x9964c7840f0325) (w 0x41425689ab052a 0x103464b85b909d6 0x15c437285e91846 0x1dbc46442a98a36)) (q (w 0x2074483893d0f52 0xcf42f3434b984a 0x244446187cb0556 0xe56760890d0f46) (w 0x25744ac83710ba9 0x1bc4428893b119a 0x260c1dc841d146e 0x263c13287270d5e))) (q (q (w 0x1e741b88ad2873f 0x1e045c387ad0f5e 0x64c3968a210d6e 0xe7c08284ed095a) (w 0x1dbc462439f82a6 0xe7c48e87a5123e 0x5fc1a583fb072a 0x15c40db81b1036a)) (q (w 0xaa42a585470a36 0x6f43288081007a 0xf404086510552 0x308c22d89da82ff) (w 0x331c56e41bd9162 0x1e6c155808908f2 0x22dc0db81b51146 0x22d445e841d037a))))) (q (q (q (q (w 0x5fc40688ab1152 0x19643288081007a 0xdc460a8910807b 0x146c48188c30f96) (w 0x39b45274081807a 0x5fe5e686f91422 0xe8c14686eb0de5 0x29341b88b4702fe)) (q (w 0x6f61b88c1482ff 0x24b4466895d0fae 0x5fc09580be8553 0x11dc602417f8ca2) (w 0xd2e49688cd0f5a 0x17a21cfcde5111d 0x66c28d86e502fe 0xf42ab819d0332))) (q (q (w 0x19dc7bc417f8ca2 0x155c0cd817f0763 0x27ca0bfc651007a 0xdc437887811746) (w 0x6460c8889887f3 0x295c5108bc319d1 0x3574206cb45083a 0x244c4af89350a36)) (q (w 0x155c0bf819b124a 0x2fa0bfc651007a 0x39243d9440f823e 0x54c5bd85810e5a) (w 0x10745278a4d147a 0x2e1c4c183f88853 0x25743d681530662 0x10a44108899119a)))) (q (q (q (w 0x17a42078a331d16 0x714328851b0dca 0x2232198c03d02fe 0x1f2c71a810b0076) (w 0xf432c8903102a 0x20621fcc65102fe 0x24b43e78dd710da 0x2dec51e44299122)) (q (w 0x2ed43d6444b883a 0x1adc510844b1042 0x10a4799873d0e62 0x6bc1fc803b1d16) (w 0x5fc2ab851b0662 0xcc6328803d0762 0x203c41381bd0f71 0x3b2c31143b19032))) (q (q (w 0x24943da841d0112 0x24d4414895f1226 0xf4328851b0662 0x42c6ef433182fe) (w 0x262474587dd113e 0xec45268a4f06e2 0x155c28d81ad0552 0xf40bf8a330662)) (q (w 0x54c24543f98ca2 0x103c28d83b08853 0x112e32886e50bd2 0x248c46281bd0f99) (w 0x4146ef81bd922a 0x20420780bf0552 0x1b942f4840f0a36 0x5fc1fc844b0ca2)))))))) (q (q (q (q (q (w 0x10a404040bf807a 0x47c15483b1037a 0x133c27584ed07c2 0x2fc23584450aa6) (w 0xf4328851b07f2 0xaf441c408182fe 0x133c011846b0aa6 0x1cc42768d1f0ace)) (q (w 0x1cb451081050d6e 0x249420e8b7b0e4e 0x24d4414895f1226 0x5fc19881b30102) (w 0x194401e85570a36 0x1e9c6c18c128103 0x103205fc8c7125e 0xd2a0bfc0bf19aa))) (q (q (w 0x23344ac87ad0556 0x3354609417f82fe 0x24743d2891f118a 0x6641ca817f122a) (w 0x2042ab851b0336 0x27aa0bfc03d0ca2 0xa84175831501b6 0xe8c4c78357042a)) (q (w 0x266435b8687179a 0x54c1b88f510f16 0x241448689011186 0x28ac56941bd902a) (w 0x375c40c837116f6 0x231c4978915125a 0x26645c888ce8553 0x377c5bd872d062a)))) (q (q (q (w 0x103423a88231136 0xbb2198ce8b083a 0xdc4082834b8e56 0x233c0a98ddf16f6) (w 0x107420684751046 0x173c1b887e4872b 0xe5448f88c516a6 0x2ecc0ee43318662)) (q (w 0x2d4c5c98733020a 0x25640a9837108ea 0xcc4410891d119a 0xaa43288605037a) (w 0xf4040851b02fe 0x77623a840c82ff 0x257c489892512ca 0x146c0bf8331926a))) (q (q (w 0x5fe0408651007a 0xe56206803b1d15 0x13b451084ad0325 0x10dc2b381050e62) (w 0x20544808f290763 0x2a7c01143f99206 0x278c68f85c90106 0x2e7c35b8ac90f4e)) (q (w 0x2dec0a9872d0e52 0x24b46eb88190b9e 0x1032207c92f122a 0x10a62ab851b1e52) (w 0x10a448f84750729 0x11d41d843958a36 0xe54410891d12b2 0x146c0ce83f9081e))))) (q (q (q (w 0x5fc19886510aae 0x194401e851b0102 0x5fe23b840c8103 0x1cd419e87790c9d) (w 0x13141878565089e 0x12b43a68d0709ee 0x181468b850d029a 0x11c4236841d115e)) (q (w 0x103423585e90b52 0x5fc3cd819b101a 0x22ac45488b50aae 0x22c428d803d115a) (w 0x196404087c30ca2 0x1cc47978564829b 0x20d4023814d1442 0x22d40bf879b035a))) (w 0x146c45688ab1152 0xf42ab80810cb2 0x14d8ca2 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,33069976172687890742095584226902422332824149508110),(2,14794586003383372562438),(5,1026919682631073959),(8,1026919682631073931),(10,106115153797167),(12,657604719695413264),(17,1425454),(20,109962371203209),(21,109412682498185),(29,1581239),(30,73450545571837270575136962),(32,70124486732194071539032209),(33,1008875043591921760),(36,8929061902373466005673),(38,927820696128970767),(40,747805852612901954708832616486),(55,11142189240628413808657),(57,1090003066722992335),(58,111225787599529899735777297),(59,1982694),(60,71334740861516989502693515),(61,8265123232005697019962),(62,102816686727315),(63,36225641371021966860524909589868830746),(64,73450397984372781833797691),(74,279805884750195533073965260814),(79,824246152782291087),(95,4868332964280764660575275081007163),(96,1026919683100868776),(99,126456320933946),(103,1035928529945018465),(112,932352336927637648),(115,134706416222358),(116,1080990366688133217),(117,8929151952371149709393),(121,116010826260627),(122,1085468127255675049),(123,1085468127255666827),(124,85837127803408787347546131),(125,873791246241448070),(126,2698704627816781999455011839202399185246814352),(127,4237577169921977054765201233464968788150861842),(128,10067058771),(129,15436283928),(154,8892357587952331268290),(156,842260551895662712),(158,1035937327380496551),(166,40380188979916691483253677567201296449),(167,117570471193471488694116358),(177,8117553796212875042955),(183,4422075380206435827714153524199483),(184,8412728724089973891266),(188,114363102224523),(189,1090003066722517158),(191,65285942299321496775548945),(192,1008925627301560472),(193,86446239720610822038478870),(196,124806851911818),(200,1491050),(201,12765561280206010277919),(220,16308437082),(222,343044507118254901573787523238914349973563),(225,120411020255379),(230,5821675550873284423277748748296251),(231,194621209362531),(232,873790146729820294),(233,873792345753075846),(234,873796743799586950),(235,124804368777350),(236,299613830707999702000601530415),(238,65286163705289126410149967),(239,14905419600110310195234),(240,1094477526070509718),(241,873793445264703622),(242,873797843311214726),(244,91280762353413122446049294),(249,72542412014223955658661931),(251,10847144912192706764806),(258,8523413684433464967302),(259,3579078226249758760989),(260,1035927981128999046),(261,1035927981531652230),(263,47688366808428672603897123629693132814),(268,16616688727486171559200521059907477510),(271,8486344547653704114310),(272,1884387),(276,126456119107681),(278,127008761258150),(280,1884379),(281,2170465435547780508135207559380998),(286,123315045737123898500644930),(290,9297807599670978142223),(291,95669055742090),(292,102266125508746),(293,102266259726474),(295,14496686215),(298,11585361481450796834863),(299,25942769225122153660684405521167855167062856146970),(302,1135026960918650973),(306,3394610782212584628246),(307,103915594293390),(308,114856808282398596600119356),(310,842270998262923325),(311,1094501716937072787),(312,16979787800),(313,15436218384),(328,133053457252442),(330,15436824666),(331,1040455771018895529),(339,123616834470152191827386402),(340,39881383673102818053686491022726234171),(342,777499491546196923390670266399),(345,123708011118608),(351,16242311280),(352,37783101309046414865981457),(353,8892357563211104788625),(354,623994626103886146435678953666),(355,34155733468797385222266894),(356,136128068075627420567365118791552516448262),(359,131956831314032),(363,11289920813158069854226),(370,837769598330101906),(371,8043618171438351753274),(374,129361814882671981649944602),(375,8929151952371149299727),(377,123708346933398),(378,14020966716625669070901),(380,34156102444244244965580829),(381,128150416794022560659816468),(383,932332544376094859),(384,1771099123350428139534),(385,981871590654828571),(386,103916131229846),(389,1950091627960090650),(390,8892267494516890919078),(392,37781330205429361757511722),(393,8892326058356624605360),(397,8043645193034236928064),(398,13023838208638473871374),(409,864791194214334521),(416,2312459644815663563120083932143647),(418,8929061869933241573437),(419,8929174493463661822102),(421,104881067035475740862144538),(422,1441187618644942865),(430,708174850526816272957429399599),(431,851283146326794409),(432,11585118260681968443421),(434,842269348727054478),(442,569518309140674933807521472571),(448,2515266397298923014271456770277404),(449,69520134534379144305860742),(450,356563002446351118230775742495),(453,7637740263871517638790),(454,2398346971951317467174),(455,41874454786647334155798229902417960974),(456,37783101309056311880015901),(457,76473561164692741804105885),(459,36574175444400738629328943),(460,932341339932188702),(463,126458468417626),(468,37783396483989135304392752),(469,8486484144393913065499),(470,7158178974346951868550),(471,4464621021529241034799),(483,16979525722),(485,2434171433598455644908287993331766),(494,1080969473349263407),(499,1837524727892598790),(501,10552519480646496935958),(503,133600864059416),(516,118761350373577),(517,87421308977176),(528,2535581007247792759327058047754287),(533,113263389532298),(534,119860459298954),(538,52174511276858908223245567086349860904),(539,37782510941179011878084630),(540,307042076882487431396084695084),(541,14094090329),(545,12765561280206010277917),(547,986388934379659398),(548,824254949747802251),(557,1135039612752502985),(558,111232981865750740874043440),(559,66499000698578620929720463),(574,102816619479187),(582,1135039611141693582),(583,8966135552649733808306),(587,1085487920612253835),(588,8412728724089973784721),(589,8892357580805304238225),(590,2434178864865468816020628893401122),(591,7637789816663504404615),(592,1085494517279621265),(594,8412692695292820635790),(596,599235522865317664702025842832),(599,1522279351851835410),(606,1089990970819895442),(611,8523269561548874842287),(612,37783396411920546149933081),(613,32342160285471891861512206),(616,10552519497145680912398),(619,10201489432),(623,1089990970483851399),(644,1026940025743884441),(651,9664618512),(666,4612231007314788229179),(667,16308469880),(669,9335079443522806939842),(670,8412710713539151020189),(672,127008089825415),(674,9335079445721964413122),(679,9335079443521531822237),(680,307042983687456028022492430370),(682,8855477611151603654824),(683,1135030266232520860),(684,3023201),(688,1135009369000632363),(689,240188176272918691969226989599),(693,309519165923789313520106602544),(700,6752310067928769839134),(701,40380168722265586201373020524677218454),(702,1982691),(704,4612231007314721120315),(705,297137347494716228791800496162),(706,8892366591303026860230),(713,3568289393054962089273142158938163622671933474),(717,9298244507115460067496),(725,599232500034115663481835536518),(726,72846193301955953345216706),(727,73450582447306619223425171),(728,936862535571259531),(729,91277847339953085844078623),(730,62481017768964913116192491671568973864),(731,13282196222757367775272),(735,131957033337000),(739,13356005721448725102634),(744,1585329197751664719),(747,13577366650333239771216),(748,96218408640561),(749,1585335794821455952),(750,264946674421302474197661204494),(754,76170591614823062465085490),(756,9298244508218461757648),(758,73450656270311162935525526),(762,138553901154425),(763,708167596529302829295919685654),(766,8523422696578978332811),(772,599232500034174211926862971030),(775,16913318012),(776,134702658117778),(778,8412728721340858810515),(789,133605159788691),(790,13960339651),(791,15637995687),(792,138554908508340),(799,1837534626316075062),(800,1769667),(806,124523824041332732282282032),(821,117570471175457090184601610),(822,3579082729848245289008),(824,14351864145614343323654),(825,1860080661596823626),(826,14499438098204019736582),(828,14315123789751604543522),(829,14942159955973048975366),(830,15089733908562725388294),(831,15089887040847405711394),(832,58639986625279972223303814),(833,1661864000654606384),(834,3514655),(835,3547451),(836,936862532081139847),(838,8855477611151603597358),(839,3481873),(840,3547409),(841,10293733599277256081474),(842,14462490561363849658374),(844,3318039),(845,2351385),(846,3449113),(847,3547417),(848,1734183115005848895502),(850,3318043),(851,3416349),(852,3514653),(853,1292601819042373720),(854,3023135),(858,36269877760486248263516184),(859,3547423),(860,14499591230488700059682),(862,2515288693821595256373964144181282),(863,9298244507117607805128),(864,11585037196439035723823),(865,1040432681274704047),(866,3186983),(869,3350823),(870,3186987),(871,4462605538603796465946735408185484),(873,3481903),(875,3547439),(876,3186995),(879,1819520227806593078),(881,3383611),(882,16175112400),(883,1040432681274703918),(886,8486488675486767669382),(887,80273610948675),(893,4169432579004432842800),(894,3187043),(895,264946977058585738129508089873),(896,4169256925423617753102),(897,1080990919330308294),(898,8966158076143683952815),(899,14942313105852063088706),(900,15052993570294320398402),(901,127007687368839),(902,8929264587446643253417),(903,1085491220020134095),(904,3023183),(906,3481935),(907,8523368653385798598790),(909,3187027),(911,1585335794821455960),(913,4422025845073779622935226843930641),(914,2842945),(917,3514715),(919,711649014735487006),(925,1035908187906162790),(927,1089951383434608754),(928,68917073739271363154796738),(929,747804643539490373091471999016),(932,1884347),(933,8412728727938801459403),(934,34458075586179676921987090),(935,32342381650910976496189482),(938,1441214007528063023),(939,1080944184179867760),(940,1013429227398725752),(944,932341891634380939),(945,1040453024588890319),(946,80273610948728),(949,3383667),(950,837766299459616934),(951,37783101309046415268732945),(954,1040432130646196270),(956,3449209),(957,133605159592083),(958,14496096279),(959,1040445326933483655),(961,4612208489316651565116),(962,1950108670390165526),(964,72544072590559982507868294),(966,9298244482376448442537),(970,940910601038799641240698101818),(971,34156139261164601313984526),(976,108864201736338),(990,684627416971264024),(995,8855279415932480438384),(1009,1441187618846343197),(1027,11806461178467112427545),(1028,69520134529876093897367686),(1046,13355924648406880313355),(1048,819735405792378934),(1050,837749804301860922),(1051,864771402066083904),(1057,981864992377716826),(1059,1008886590141939808),(1061,37783101309053012942479389),(1063,104581381537576550012780570),(1067,109411771653769707727052827),(1069,4169450593402942357552),(1071,2312358119223893354409706884513798),(1073,1135006073687965820),(1079,133056410804390),(1080,1135039612819472587),(1081,1040455772629557383),(1082,1089990971155439762),(1086,8892357580805304344770),(1099,15436529779),(1138,101167351906343),(1143,2951834876848101343246),(1156,15436726350),(1193,16242229369),(1206,133605361385670),(1207,8264925050529462878257),(1208,13429788191944845393964),(1209,864786795631353905),(1210,12322934001327489499206),(1212,16108011632),(1213,1026942225639678146),(1214,113813011112078),(1215,1884342),(1216,1982646),(1217,3383583),(1218,2629919),(1220,4612231007314788229180),(1221,157784281153584),(1223,1288079525166702614),(1224,10552519497145815859222),(1225,126454038732824),(1226,15436873824),(1227,932357836364963985),(1228,3547457),(1229,157784281120816),(1230,8264979067335235330075),(1231,1008925627771396248),(1232,3383599),(1234,1982567),(1237,15436333086),(1238,3579064711049407315982),(1241,8855148803293056737310),(1245,3579064711049407315990),(1246,126458870571104),(1248,8855477612254001168582),(1250,118761216139399),(1251,1040456872140914830),(1252,8523422702080093708430),(1253,15436030058),(1254,8929061901822569136274),(1255,8412670175645416308881),(1256,68916594069877852527411339),(1257,8855419025868775497821),(1259,8855139778499468304443),(1260,96722109052197495596605496),(1261,15436562490),(1265,1288079525166702606),(1266,11142315338119512449038),(1268,1013423728900579470),(1269,282280554095039643588122443794),(1270,100615985512590),(1272,1040451374650351820),(1274,1080959577744744497),(1276,132506722082992),(1279,2914918868503522131982),(1281,2629947),(1283,1771099121151404851214),(1284,1044962122311065775),(1285,2398346971950243561486),(1287,8929264565456209174663),(1288,3514721),(1289,2892097),(1290,176478126571600),(1292,24181431311148993462222862),(1293,157786428899408),(1294,3121473),(1295,133605361385622),(1296,3383643),(1298,27808651491857247890653210),(1299,3416379),(1300,2580767),(1301,3121499),(1302,1134987379708313724),(1303,127007553347786),(1304,94907429095759373452927002),(1305,13825917006),(1306,1040432131183337622),(1307,3416445),(1308,932341891634380959),(1309,14315123807345938333762),(1311,824241204979908742),(1312,788217356300238987),(1313,842269348257251467),(1314,1597590),(1315,3579064711052628901902),(1316,932341340804694166),(1317,16241918016),(1318,12886392896),(1319,15033876576),(1321,1715924790516842576),(1322,2398346971951317434382),(1323,3383631),(1324,2892111),(1325,3416411),(1326,127007553347726),(1327,2744607),(1328,2951834874649078087697),(1329,62871780463815627174445190),(1331,1044962120432017583),(1332,1040432130981970062),(1333,1134992872366907451),(1334,8486340029205837258813),(1335,8929061886975671803965),(1337,15503745190),(1338,2398328957551734079502),(1340,932347939015483531),(1341,127008090218643),(1343,8486340030308973068315),(1344,132505715417264),(1345,72543814295617704243101838),(1346,3481969),(1347,1135030266030686301),(1348,1080987070167130256),(1349,3383659),(1350,1040445877024571527),(1352,2398328957552807952398),(1353,3023211),(1354,7084382987553988771984),(1355,4612208486566060326968),(1358,2398346977999235465242),(1360,16616688737389691836617105506075492358),(1362,11142315338119445266446),(1363,2398346971951317467150),(1364,8265127720761850642528),(1365,837765749099577482),(1366,981899081869263046),(1367,14020088509750865256508),(1368,824254950418817166),(1370,2398346977999235399706),(1373,76171218835662161023672476),(1374,837765196256469035),(1375,29319808829428677921341469),(1376,132505044336841),(1378,3121467),(1379,107215269077047),(1380,3481963),(1381,932341341543014539),(1383,3416427),(1384,1080943079768596527),(1385,14020088508102268911676),(1388,118761148981398),(1390,13577366650333239574576),(1391,127007486197902),(1392,8412728729038447247554),(1393,123709756711120),(1394,7084252354570109820987),(1396,1026942225169875094),(1398,936862535503896711),(1400,8892393619499203035336),(1401,1026944424662892738),(1403,100615380688935),(1404,105565532823704),(1405,932356186829086879),(1406,1085491219147604166),(1407,1292583126337929242),(1408,8486326530506415587462),(1409,127558852329543),(1410,1008922878857642134),(1413,37781330205426611837419534),(1414,127007620407462),(1415,1292566082363932698),(1416,1441220604597829661),(1417,16241524752),(1419,34155733486843123370377230),(1420,13356005721448725102666),(1422,16107069552),(1424,127007687565462),(1425,12765709902292852490266),(1426,62871780463815627778539664),(1427,114363102093451),(1428,1585335794821431325),(1430,3579064711052628934726),(1431,1585386373430124623),(1432,13577312604388730871887),(1433,8265118742702674141341),(1434,4169432588351825379376),(1435,1085494518957400233),(1436,1585333595798102089),(1437,127008090218646),(1439,1558330689396105298),(1443,100065759207481),(1444,123617277192009961460531234),(1445,14497235079),(1446,100953275647418391828496463),(1447,68009161700279998645338271),(1448,8486475166888452751554),(1449,1585329197751697487),(1450,111225344855148633803726895),(1453,190771777732688),(1456,824256049930616982),(1460,1040455771153162409),(1461,226505905635416),(1462,3579082731499056414794),(1463,127008089751687),(1464,100067437764751),(1465,14020088512500382269497),(1466,94904624852840169098043423),(1467,127008090022023),(1468,157240296464398),(1469,12765561280205473407007),(1470,8265096223605025980599),(1471,1441218405574606873),(1472,3579082724901046706193),(1473,127008090243279),(1474,1418702609883824188),(1475,1288072926217846801),(1477,4612172457219889520669),(1478,1094501717541298383),(1479,104576695564619044209549341),(1480,1441220604597854264),(1481,3579082725447916797974),(1482,7711175920355039723542),(1483,175933739245628),(1484,1657452763560935472),(1485,2951834876848101343249),(1486,981886983818403975),(1487,4169319985712931749905),(1488,132505111232621),(1490,60147454136610015368790030),(1491,2398346976348290105366),(1493,7158129430351393734795),(1494,13577348635934797013040),(1499,12765709898993713274909),(1500,14094090311),(1501,14094033031),(1503,235851754438736),(1506,1089990971088339142),(1507,132506655146185),(1509,123709823779017),(1510,1441220604597854256),(1511,10883876259756947619846),(1513,132506990485680),(1514,842273746773524627),(1515,116009685147786),(1516,127008761110663),(1517,37782510941183410327478320),(1518,1558361475654434842),(1519,1085463729074946190),(1521,3579082731498653745226),(1522,1288059732078313497),(1523,1441220604597829685),(1524,1945599024791339022),(1526,127558852821199),(1527,932325396946477102),(1528,118761148563591),(1532,103916131229862),(1533,114363101986891),(1534,819750800968704143),(1535,13893165238),(1537,1441187618846277661),(1538,37782510941179012280967216),(1539,65894168840374084862853258),(1543,1026934524561440903),(1544,37782916774043986845720624),(1545,37783101309046965024546833),(1547,1445681871819456526),(1548,123615100291544634567647238),(1549,1441220608355999797),(1550,117269494144196338226946082),(1551,4611978784841981575194),(1552,122407096840658888262115334),(1553,8412728729037172129949),(1555,1441187618846318617),(1556,122105197422654854925770786),(1557,1094501716936802451),(1559,792729752825897095),(1560,309514329630133965006056054801),(1561,932356186829086859),(1562,8486322025257252274310),(1564,8043712772873949134986),(1565,6899902026121131114550),(1569,94905289007702009469853725),(1570,1288079523287638030),(1573,114363102011527),(1574,68916852369334729495330955),(1576,972886384183664778),(1578,2398346977998698528794),(1581,1026934526239301767),(1582,1035943376841785487),(1583,1035943376841785478),(1585,1008925627771322553),(1586,66499000698578074529382538),(1587,1040432681274695830),(1588,7158124910807975280774),(1589,113812541137055),(1590,936862534161784971),(1592,32340979549718945017839630),(1593,1008859097048932395),(1594,117111881121927),(1595,67707557569739948162424879),(1596,1008926719497068587),(1599,127008761307302),(1600,8523413689381267292294),(1603,309519165923789295375412863002),(1604,8855274904080005603375),(1605,15369625702),(1606,1026940026213752974),(1607,936862535705018507),(1609,1630414672719790122),(1610,127558852665510),(1614,127008760782983),(1615,118759269515411),(1617,11806479192865622056977),(1620,1040445877024710791),(1622,927828394320977935),(1623,13577312602188029493265),(1624,131956831862896),(1627,126456052301854),(1628,138553901629564),(1629,12322934001327489499150),(1630,1089970077414260850),(1633,8412526042313250930856),(1634,810742502202261534),(1637,864790096045736000),(1638,7084337941660231131200),(1639,842260551761551502),(1641,102266997956777),(1642,1080977169931051089),(1643,711637468185468958),(1644,945869183727558791),(1647,981868288160776281),(1652,12322906976431257542726),(1653,12322906976431257542670),(1654,8966153560996902494342),(1655,96217939001479),(1656,824246152782233734),(1657,100617260753031),(1658,1585320401054588945),(1660,109412078534791),(1662,510083890325488161882828259462),(1668,1040455770549117063),(1669,1044962120163614886),(1670,8892141388779454971934),(1672,932325396946477086),(1673,100066162270238),(1674,72846193360509896266252482),(1675,12765628834750780792858),(1677,131957033476281),(1678,1271288134118283426971757827006145081196797986),(1679,10551947481162623344671),(1681,9298140884736309698590),(1682,8043694749126906568850),(1683,1013423729169260689),(1685,131957033410728),(1687,5829855740962542395422),(1688,1080981022584717456),(1690,1134975281925840971),(1693,96768768655499),(1700,128104850071694),(1701,842273746303697030),(1703,8855364996965891448886),(1705,73146875099735434166681735),(1706,4612208486566060294173),(1707,7121262955002826727478),(1710,9298086833846011830353),(1714,711654509138894875),(1717,4929100957977402469016370397888576),(1718,16175112368),(1721,37783101309056312685486140),(1723,1094475325906346131),(1724,601696894284332867983982583872),(1726,1080990919329906854),(1728,58639691477383589835980938),(1729,8265069165717538734161),(1732,9298140900131283918875),(1733,13087727775),(1734,12765628834200420999194),(1735,13355924648408021327914),(1737,62266173752288553118916752),(1741,8412728729038312980637),(1742,8486204904174586142811),(1744,8412557571359201657000),(1746,981870489063325789),(1747,133605361385607),(1748,1012654900665982928595003260938),(1749,1085463728873414798),(1752,6936818046012461760659),(1753,824245603361079320),(1755,101167352135827),(1756,1040432681274720431),(1757,69823878640316744065187990),(1760,10604142622),(1762,1040432681274695839),(1763,1013397337533513744),(1767,1035927979652366470),(1768,981870484633411611),(1769,10552519480646496935950),(1770,126456320385082),(1771,8265123242997524987979),(1773,15435980906),(1775,32342160285471893740576790),(1777,126456052252696),(1779,837769589873303595),(1780,15033327712),(1782,14630674522),(1784,6862891406993494630427),(1785,810742502202146832),(1787,12483190842),(1790,32342123247851515010080785),(1793,12322780866295170981919),(1795,1441214007528095791),(1796,1441187618913443865),(1797,2914801762269296582678),(1798,1288072927291629590),(1799,2398328957001978265617),(1804,122408351372412926619615298),(1805,963208628226785770182269026344),(1806,8855477611151066710158),(1808,411078048925814595148352666896638757109794),(1810,1414224295198343194),(1811,1040445877024596103),(1814,1085495068646047889),(1815,13577312602188029632529),(1816,7708172341677700124820318760296474),(1817,34458075608697675394416658),(1819,96768768655375),(1821,12987070839973862924305),(1822,76473450488747293545136322),(1823,2398346975798534291481),(1824,12765583798204147130397),(1825,11584825526706189361181),(1827,10588723865274370416666),(1828,1950102071441309713),(1830,1292559484488859662),(1831,4612231007314721120316),(1832,264946977058585754074440089626),(1834,63145348290970494991996903881989120026),(1835,8458787380978076171463203540656154),(1836,104576031414278396255363103),(1838,11142306355109513519118),(1839,309514329630174494103362068497),(1840,1771099121151404851217),(1841,2398288419657529606161),(1842,176473696845838),(1843,96768164479022),(1844,66497856824778177679360139),(1845,2398346971400487747601),(1847,833262149673730190),(1848,16241590296),(1849,1139543210835968173),(1850,2914878330610391531537),(1852,7158165463545855164550),(1853,7600923328665922953231),(1854,34156139337732942140547119),(1855,32342123337935601111613454),(1857,104576695564622343550132250),(1858,9298140877039728304144),(1859,9298239962829606625341),(1860,8855419025868774957083),(1861,14631223386),(1862,16912924796),(1865,123314123386407213708361757),(1866,12215091228),(1869,37782879876059934434238478),(1873,8043708243427744768027),(1875,792372905794208187097280798734),(1876,76167713706561583562072155),(1879,6863008500583537827867),(1880,32342123274879160088256529),(1882,102266259308587),(1884,127006680727726),(1885,133602945179801),(1886,122108185952827929656680482),(1887,1022417731935420554),(1891,539769061058762446553242501160),(1892,1135026959979126877),(1896,1026919682966642856),(1898,1288061931101593614),(1905,106394327545113236149641304),(1906,8892371094902654230704),(1907,102262634831915),(1917,1080966172666880043),(1921,7600896314764337471503),(1927,12482723895),(1928,12483739706),(1934,16107618416),(1938,133056343687246),(1942,981886981401468955),(1943,837753100084912186),(1945,12987435652987310841948),(1946,126456723038272),(1947,15436611648),(1949,1134992876058189917),(1951,1288055334031769617),(1952,106394770212925612774662235),(1954,16242032718),(1962,864741161536413760),(1963,32342160285471891861487630),(1965,8965959893569615552647),(1972,15436914809)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577827 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d2c2568f2f16d9 0x146c45488b5083a 0x18ac78843318cb2 0xcc40a643958cb2) (w 0x5fc3cd8395035a 0x22a445a88a30aae 0x194401e88ad1156 0x536040851b0cb2)) (q (w 0x5340d9817f0f35 0x22a445585570a36 0x20401e88ad116a 0x22da0a6c6590ca2) (w 0x22a445a814d03ba 0xf404088ad1156 0x38c201ec6590a36 0x1bcc040ca21146e))) (q (q (w 0x3a8c55a8b910de2 0x24443e58c23067a 0x230c283850506e2 0x242c48989071202) (w 0x345a0a6c51b1206 0x5fe37881491442 0x1e9a0eec56f0079 0xf9467484730336)) (q (w 0x12bc3a6871d000a 0x199c0ab8155098a 0x288451b8d170a1a 0x2f3437886f314ae) (w 0x11141b88313051a 0x237c42288c7085e 0x155c2a98935124e 0x181428d841d03ba)))) (q (q (q (w 0x194401e814d09aa 0x5542b7891482ab 0x15bc4964155807a 0x1e720aac03d02aa) (w 0x310c5c38023057a 0xa345e687eb101e 0x300c46a41579aca 0x1adc34381571006)) (q (w 0x359468b872d1332 0xaf43d24157851a 0x73403f8b870046 0x24944628dd106e2) (w 0x1eb2198c28d102e 0x1fc5c38023057a 0x257c4668371039a 0xcc46b281571042))) (q (q (w 0x1b941898c23051a 0x1fe28d856d0a0a 0x1cb414689991799 0x20642228b7b0626) (w 0x245449688c71bae 0x55403f8553126a 0xf40a684d50a36 0x1c9468b407f8ca2)) (q (w 0x24b40cd80be829b 0x19440ee8557126a 0xaa449a40bf80fe 0x146c03f80bf03ba) (w 0xddc512407f8ca2 0x55620e80bf8292 0x19440ee819d0aad 0x3924396415780fe))))) (q (q (q (q (w 0x6cc5bd81530f4e 0x240c4968dd71032 0x146c0ee8557122a 0x1fe0ab807f0ca2) (w 0x244c4808bdb1185 0xf4c599855682af 0x13542af81cd8aa6 0x154419d896a83bb)) (q (w 0xe9c42783530b92 0xdac4cc8a211516 0x19b439e873106da 0x21844af84f30aca) (w 0x257c49288d5083a 0x1fc0ee803c8553 0x11d42b541dd8ca2 0x1272198cbdb119e))) (q (q (w 0x215449f84c50ba6 0x2b4c5578669042a 0xe561b882f51722 0x233c56985cf10ad) (w 0x10742868331072a 0x288439e89991a2e 0x1ccc51b87311516 0xdc413443318aca)) (q (w 0x11d45294269918a 0x203a134c91f04d2 0x2f3446288cd1cb2 0x1cf439889991442) (w 0x13cc14681570aca 0xa340ab82a90ca2 0x13cc28d85eb0626 0x157c2a98445085e)))) (q (q (q (w 0x194403f803d09aa 0x6f4489415783ba 0x2dec2c0880e837b 0x1cc4510841d0662) (w 0x37407f42a98aca 0x263c0c9837106b2 0x208442888cd02a6 0x1a1c5108a370552)) (q (w 0x1cc439989990d6e 0x158a07fc5650e7a 0x3fc134419388ea 0x20a420e819281ff) (w 0x3fc4af892512ca 0x146c0ee8157037a 0xf427986510c0a 0x6bc28540ff80fe))) (q (q (w 0x157c2a983d30aae 0xf426a865100fe 0x15bc0e6407f81fe 0x3fe328803d09aa) (w 0xcf45c78725074d 0x308c45d87c30fd2 0xca20abc8b10a0e 0x142c5be811f0c5e)) (q (w 0xac40114193882a 0xe9c1968192837b 0x12b47878999110a 0x22b42b28b6d0e7a) (w 0xc4c20a828d02ae 0x1354279851b0bd2 0x107401e88b112f6 0x228c45488b51156)))))) (q (q (q (q (q (w 0x1fc4068651117a 0x2e3a0abc65901fe 0x22d43f487951456 0x19cc1434193917a) (w 0x8c0418731051a 0x39f458b8b530ad6 0x64c6cd88ad08ea 0x20340ab88b70b9e)) (q (w 0x13cc28d88a301fe 0x194445e88b1007a 0x22a445a88ab083a 0x3c4201ec65900fe) (w 0x196403f803d0076 0x4c095816e807b 0x18dc418407f802e 0x229c2a9875900fe))) (q (q (w 0x5c1e78641148a 0xf400683d10026 0xf628d86510cb2 0x55203fc9cb12b9) (w 0xdc473a40ff846e 0x8dc73a4157846e 0x64e18e856682df 0x2e420e6c4770116)) (q (w 0x280c5c841dd865a 0x286c5c3426986ae 0xa6c5e642a988ee 0xcc62108022863b) (w 0xe565698a2b1a2d 0x208a1d8c31916e9 0x25c01143e599ae 0x10365ad8b7a87f3)))) (q (q (q (w 0x1ed2207ccf30045 0x10c4974415836a 0x10a601d8a4e8087 0x11164808475123d) (w 0x2ad2225c41d1631 0x113e1b7833d046e 0x29b41b786351001 0x12761b782ec8917)) (q (w 0x13160a4836f1449 0x1fc226ac3af072d 0xa2226dc9011c82 0xd4424544dd857a) (w 0x13fe7b489488917 0x1bfa29fc9d7119d 0x5145f24547828a 0x2004413889f0a93))) (q (q (w 0x2874703454b8fba 0x154e20e8b808aa3 0x2e922abc201185d 0x158e27684ef095a) (w 0x8061fb82010b4d 0x2b4a021c0431269 0x25c7ab45518aa2 0x1fac26588cc8ad7)) (q (w 0x15be31b89488adb 0x15c604482ab14e9 0x259a2c0c41d0ac5 0x74a2c3c6370c76) (w 0x167e1958cf3024a 0xcac19682d31539 0x31c22dcc1ff18ce 0x1ffc45c8a6f0292))))) (q (q (q (q (w 0x2fe29480be8b7b 0x22a445a84cb0fd1 0xbc10444cb9156 0x62c4c78df08413) (w 0x174e044818e8b93 0x17cc2f8825b0b05 0x179e14888b88bab 0x25a22f4c24f0e2d)) (q (w 0x14cc310c9210ca6 0xc5454e46238a46 0x19544b4463d8632 0x198e3be84568c9f) (w 0x19ce27b84fb0e11 0x25a433bc6551171 0x1bae32989208d77 0x802311c6230ffd))) (q (q (w 0x66c3ff46ff8afa 0x6a43d8471d8a66 0x107411b8a188e4f 0x278c4c28b908e6b) (w 0x1d7626380228e73 0x1d723b8c32d051a 0x22e23aec28d053a 0x193c53747738cb6)) (q (w 0x1df63ff837f0eef 0xe9470387710745 0x1e5608285d28ee3 0x1cfc2cf8125193d) (w 0x227447b8d3b050a 0xbbc13d47a98b0e 0x22740fa81ff10fe 0x2c0c22b47e58b0e)))) (q (q (q (w 0x20ae68e895a903b 0xca45ea832d1172 0x21fc39f8a5503ea 0x2dc05681950166) (w 0x227442c88f50106 0x15f42d348398b0e 0xa643be88389077 0x29c43f8b13033e)) (q (w 0x16444a289c7016e 0x4ac01d88d100ee 0x168a3bec587113a 0x1dc11588398afa) (w 0x161c44e812b0652 0x1dc0d487e4907f 0x20fc1a7477d8efa 0x1df4195832905fa))) (q (q (w 0xcf41d386f11342 0x234409581a50fb6 0x259c2c3889d0076 0xbf42dd8cc28efb) (w 0x694195883915f2 0x258401181ff1b8a 0x1dc4a282ab0532 0x2274095803b11a2)) (q (w 0x1c9e393828d0b0e 0x1df23f2c37f0c9d 0x1f943ff47278e4e 0x161c44e803b11a2) (w 0x368410681f68efb 0xca419586c915f2 0x9e402981f50cf6 0x260c4d0818d04f6))))))) (q (q (q (q (q (q (w 0x1bc408281070212 0x21c14c83a71c1e 0x1f962be8b688d93 0x319c1958af91b42) (w 0x20c53a483983fe 0x34ec121828d14d2 0x41409681250e7e 0x1b2401181ff1072)) (q (w 0x23d44a287db067a 0x1dc2c8896710b2 0x161c44e803b11a2 0x342a364c727104a) (w 0xd2465e82b10b7e 0x7fc63387a90686 0xfb42838b6f11ee 0x161c44e811f05e6))) (q (q (w 0x196c1ae45bf80ee 0xa641d286f11306 0x6c43be85bf10fe 0xec4688b130d92) (w 0xd763938587113a 0x243c5c3868505d9 0x1ffc53783f10286 0x1dc0d8811f05e6)) (q (w 0x161c44e803b11a2 0x16fe45c8727104a 0x7fc364caf90ed9 0xd341468023098e) (w 0x23dc4c186f1074e 0x23443ed833d00ee 0x259c2c3889d0076 0xd3c05d8e6e898f)))) (q (q (q (w 0xbf4004800f1642 0x319c19589cd068e 0x27944ad477d83fe 0xa641a686f11342) (w 0x1dc3be887f010e 0xcf445c8727104a 0x227401d88d10fb6 0x1df658989670b0e)) (q (w 0x24843d4c42715bd 0x263c39f890f0106 0x4b409285d3031e 0x16fc263877d020a) (w 0x2c4c03b835d1172 0x1c9c4128587113a 0x50c7328c0286bb 0x16fe0dd835c898f))) (q (q (w 0xa3414d8e2d12c1 0x18bc48780971522 0x1c9c412835d07e2 0x259c01d88d1067a) (w 0x1dc0ff887f03ea 0xab2317c587113a 0x3c37887a10dc6 0x28bc4b480c31622)) (q (w 0x11042ef87ff01a6 0x25842ff81b5089a 0x1c9c412828d0536 0x259c01d88d1067a) (w 0x1dc0ff887f0406 0x12645798587113a 0x25141ae88f70a02 0x18bc27785050052))))) (q (q (q (q (w 0x243a061c5bf0fb6 0x2a440418097138e 0x1c9c41289450186 0x23442df87db067a) (w 0x21fc0fa89670076 0x161c44e807703fe 0x25c4f4890e8187 0x27423342ad8106)) (q (w 0x1641b38a6e889b 0x12661b480d3036a 0x17c1b381b514dd 0xe8c01483690932) (w 0x258437884a10946 0xa3414d8983045e 0xab4548818f0d42 0x41409283210e7e))) (q (q (w 0x80c43f862f0186 0xd7403b81f503fe 0x1f6c19e8727104a 0x227401d88d10b7e) (w 0x1dda014c9670b0e 0x30e3ff83a31622 0x63462281430bcd 0x1ffc06186f11306)) (q (w 0x234419e8727104a 0x259c2c3889d0076 0x16fc3ed835d036a 0x295c331818e8407) (w 0x20c10144999306 0xab41f8890e8a0b 0xaf40bd42ad812e 0xab40118ab10512)))) (q (q (q (w 0x227401485050406 0x1c9c41280770b0e 0x2974487402986ba 0x2342101c083012e) (w 0x161c44e80150536 0x1d32156c0291262 0x1484327435d8982 0x2a34213873e8983)) (q (w 0x364088450588ca 0x63c13d818d004a 0x18be0968bf08b7f 0x16fc24c84310d25) (w 0xfc4487809708b2 0x260c4d08a5707c2 0xe9c08f86f109de 0x259c27e864b0fb6))) (q (q (w 0x13cc47a894300ee 0x161c44e801511a2 0x560148931104a 0x1e2218c09708ad) (w 0x147c2b340798bc6 0xec46845bf88da 0xbb2331c587113a 0x1cfa349c5651422)) (q (w 0x1a456f4727824a 0x1c9e09687268eef 0x1223bec1070cf9 0xcf453a4049844a) (w 0x41408f88250fb6 0x259c3318c671b8a 0xa141468a690106 0x161c44e807703fe)))))) (q (q (q (q (q (w 0x4ac53a88249073 0x198c2c3889d020a 0x1be43238bbe907f 0x1ec424183a70df6) (w 0x32f415882af12c2 0x20fc195822505fa 0x20c1468839065a 0xa44988a69050a)) (q (w 0x1dc0ff89670cc6 0x25a241cc587113a 0xdc42a7c1850a9e 0x394077822d14de) (w 0x22e44e6857d06aa 0x251411f826304c2 0x20e4117866311ee 0x1dc0ff832b05a6))) (q (q (w 0x32f2130c587113a 0x1bc437182610fca 0x7fc194832b05fa 0x9862c3889d00ee) (w 0x1dc0ff87e50651 0x153a3f2c587113a 0x2e4407280ef045a 0x22e44e68a6f0afa)) (q (w 0x1f9465e823f04c6 0x251413083a306d2 0xcb441c866311ee 0x7fc194832b05fa) (w 0x3962c3889d00ee 0x243c04482bd0f61 0x2b7c19e8a750aaa 0x1f6c024857d051a)))) (q (q (q (w 0x90c69d8069104a 0x1c9c095811f00c2 0x7fc41c80e5020a 0x161c44e807712ce) (w 0x39340c740618cc6 0x2092116c08701cb 0x9862c3889d0256 0x1ca131c21104ed)) (q (w 0x1f96487854f8afa 0x18443f8261012e 0x25c487849500ee 0x20e6130806110fe) (w 0x24c427d84f70029 0x2116030887f0052 0x21fc41c820300ed 0x211241cc26100c2))) (q (q (w 0x12542b48961055a 0x2741f8846708d6 0x18443f80291262 0x47c3ed8727030e) (w 0x260c3988587113a 0x9840828839031e 0xf2e27b83ca8e4f 0x159c21984fd09f6)) (q (w 0xf2a219c4550ad2 0xbdc61443cb89fa 0xcf45bf883f0266 0x21fc33188590dbe) (w 0x1bc4358869d00c2 0x10cc238846d0796 0x1acc38a89830e62 0x20e41308105031e))))) (q (q (q (q (w 0x1f6c2c88727121e 0xa4498889d023e 0x13de4a188f50b0e 0x386427dc51d0c41) (w 0xf2c2b284f70e0e 0x243c219847108da 0x23d44a185910e4e 0x47c3ed80291262)) (q (w 0x1acc38a8587113a 0x20e40c789830e62 0xf2e03b8261020a 0x1c22219c51d0dd5) (w 0x15942408e1909f6 0x47c3ed88450ad2 0x24c42c3889d11ea 0x77c33f81870052))) (q (q (w 0x383c503821105e2 0xa64116825110b2 0x1cc44a186631cd6 0x1ec4043818f1306) (w 0x414030887f0796 0x542b4448184c2 0x12041e283c908f6 0x21c0c789830e62)) (q (w 0x61c1e587b10532 0xa4498810504c2 0x986030887f0cc6 0x12c12c801d0431) (w 0x324065818d01b2 0x761788087031e 0x14c01282111541 0x63413d827901b2)))) (q (q (q (w 0xbc435b86d7031e 0xcfc4e389528097 0x1ae433886e1020e 0x23d44a189450cf2) (w 0x32e130858710b2 0x227412888e504ed 0x984030887f0b0e 0x21fc11b895a8433)) (q (w 0x195443843c980c2 0x22e4194813d0b3a 0x9dc23284670792 0x161c44e820d0422) (w 0x1b5c130806110fe 0x198c4cc83a7065a 0x53c61085e6827b 0x19e40ef89bb041b))) (q (q (w 0x125410c813d0196 0x24404b808d121e 0x743d8804b0106 0xe9c1d2832d05e2) (w 0x198c42c88f51286 0x1b5c4cc806110fe 0x15a439e86910d6e 0x9b200ec0291262)) (q (w 0xcb413e83a3045e 0xb7c5ea832503ea 0x2740c6873f027e 0x21fc33180830146) (w 0x161c44e826100c2 0x9844a28077138e 0x18443f82990f62 0x271c03b426d8cc6)))))))) (q (q (q (q (q (q (q (w 0x117a1e5c261128a 0xc4e25c81c30626 0x248222fc4b91641 0x278c39f813f0626) (w 0x20c051809d031a 0x125413688b90796 0x9842c3889d11ee 0x21fc14c87b1051a)) (q (w 0xfa136c66300c2 0xe8c17b81370806 0x307434b8111066a 0x15433880050d16) (w 0x11540c680d9004e 0x243c04b8e0d0862 0x7414c829304da 0x1b5c35b869f14ae))) (q (q (w 0x15a439e87311332 0x161c42c88f51286 0x21fc33180291262 0xde435d401d80c2) (w 0x116201fc66306d6 0x165c09bc56514b2 0x9f41c081f7047a 0x19ec029814100aa)) (q (w 0x36436b8097029e 0x1b1433f86b71c1a 0x1f6c0d680c280ab 0x30a460e80550212) (w 0x23d44a183a3007e 0x11c4075858710b2 0xa4c0148931003a 0x1adc7068663051e)))) (q (q (q (w 0xfe487806110fe 0x38f202ac23d1311 0x1544b485ff0942 0x250c47b894512a6) (w 0x198c014893111ea 0x14c472827c8187 0x30c19f81090cf6 0x1ae438386e1097e)) (q (w 0x23d44a18c290cfe 0x9842c3889d10b2 0x21fc1478293051a 0xe7419680d900c2) (w 0xcdc4b340c38cc6 0x1adc706803f0186 0x3ac23586630dae 0x11c4030887f012e))) (q (q (w 0x24c400e890f08da 0x1c1c75e403f8052 0xf7c2dd84bf197a 0x128430085e10bbe) (w 0x164c4b480c38bfe 0x1cf42b2807712ce 0x250c47b8945007e 0x21fc331885911ea)) (q (w 0x11c4075846b00c2 0x24c400e890f08da 0x30a01fc28d0052 0x23d44a188f7128a) (w 0x18443f866310b2 0x18a42da40c3851a 0x386433f8747066e 0x16440618969047a))))) (q (q (q (q (w 0x23d44a1807712ce 0x17ac014893110b2 0x18443f828f0526 0x28440a0c5650cc6) (w 0xfc37a86f90ef2 0x11b423880eb08d6 0xa4498801d121e 0x1de43988140807f)) (q (w 0xfc0c686b11306 0x21fc04b80eb08d6 0x243c236847100c2 0xfe0148931003a) (w 0x24c433f84330e11 0xe9c1d282f10052 0x250c47a88590cc6 0x198c19d89668283))) (q (q (w 0x5041b6867685ef 0x198c1d383a505ee 0x3a4c28e81588283 0x1433e86a30e12) (w 0x279406c802500a6 0x38340c6827b04f2 0x50437889831342 0x216447a894312b6)) (q (w 0x21fc04b80291262 0x14c33e414180c2 0x9ec13c80d9004a 0x260c4d08e0d031a) (w 0x2f343b94053812e 0x148449080530de2 0x250c0a08969047a 0x21fc331885911ea)))) (q (q (q (w 0x243c236847100c2 0xfc0148931003a 0xb0c16d86108283 0x19bc32a85ff064a) (w 0x266402583a68587 0x5042b2866d0e7a 0x250c4878097007e 0xa4498885911ea)) (q (w 0xfe030887f0cc6 0x19e40ef820d0315 0x244046813d0196 0xbc402582190106) (w 0x9b433683a7065a 0x1cf44cc86d70d6e 0x216447a89430aca 0x21fc33180291262))) (q (q (w 0xfc00e846b00c2 0x298c16189688123 0x108c49084df0a42 0x13bc3ed85090882) (w 0x259c51783f1067a 0x161c44e88f7128a 0x98403080291262 0x146c01f801d08d6)) (q (w 0xe9c19688250122 0x1dc33183a506d2 0x9ec0fa886e8123 0x1dc030887f0406) (w 0x11ac04886f11342 0x246412803f003a 0x1cfc130845f1dc9 0x1ec404e80a300ee)))))) (q (q (q (q (q (w 0x24414682990796 0x198c00e846b007e 0x76412806110fe 0x98427783f100ed) (w 0x5201fc01d09e6 0x24c44b384f909ea 0x56030887f0052 0x12c449085210b01)) (q (w 0x25142f183df12b6 0x13b4014893111ee 0xd1402a409184c2 0xba41a1867f1b76) (w 0x23d44a18945197a 0x24c42c3889d10b2 0x15613086630052 0x243c04b80910bfd))) (q (q (w 0xfb443f8825007e 0x18400a828d09de 0x7403b84f304c2 0x16ec1a480408123) (w 0xd04490404183f6 0x256c1ef88b90962 0xd0c2ff85df1b76 0x251402a8cbd12d2)) (q (w 0xfc487882511ee 0x13e414782930b22 0x98427783ed09da 0x13f43ed804109e6) (w 0x1ec4014893112ce 0x198c030887f0532 0x1dc00e8015051a 0x25a202ac587113a)))) (q (q (q (w 0xa3402a80911ce6 0x159a00ac01d002a 0x39c39883930c46 0x24c447b8bd30932) (w 0x7427982610052 0x21fc01f890f012e 0x54235882500c2 0x1c6202ac5e103da)) (q (w 0x10c41d383a50096 0x13bc24c83e10de2 0x198c42c88f51286 0x21fc04b84f304c2) (w 0x2482048c82500c2 0x126425887310bb6 0x984014893109da 0x2094030887f012e))) (q (q (w 0xa643d8849b09e6 0xfc487846b0122 0x198c030887f003a 0x32e4a288f7002a) (w 0x248461485bf0e0d 0x32f4258873105d2 0x1f6c02084ed0932 0x1544b384fd09f2)) (q (w 0x23d44a180cb12d2 0x24c42c3889d10b2 0x25c27982610052 0x126c25f828d104a) (w 0x11ac04882990f62 0x21fc00e803f121e 0x23dc00a866300c2 0x355200ac077128a))))) (q (q (q (q (w 0x1f6c0cc87ff0a66 0x259c27e864b0c86 0x5433180291262 0x13b432a8608803b) (w 0x2274130806109de 0xa642de403f8b0e 0x6840cc87b105de 0x24844b384fd0fb6)) (q (w 0x194c1f8895b0caa 0x744b4803f09de 0x198c014893109e6 0x54130806110fe) (w 0x1ffc0cd80ea803b 0x22e420e8207165a 0x256c32a8921121e 0x194c1f083f1095a))) (q (q (w 0xa449884ef09da 0x5401f801d04c2 0x1c742878920807f 0x2d34177813f088e) (w 0x1cc452b8a2108ae 0x21fc01489310ad2 0x742c3889d00c2 0xf842a0803f12d2)) (q (w 0xfc448784ed095a 0x106130801509de 0x66c3ed84c90ffd 0xfc402080eb0342) (w 0xa4498896709de 0x7400a82610cc6 0xfe03b803f12d2 0x1ec419e82991055)))) (q (q (q (w 0x1ffc0cc819b0fb6 0x23d41b889890a66 0x198c014893110b2 0x161c2c8806110fe) (w 0x22e44b3801500ee 0x3ac17785dc8083 0x66c0cc80fd121e 0x24c44a28abf0ffe)) (q (w 0x161c44e86630052 0x22e4030887f046e 0x11c423680c280ab 0xf8420e8b2d08d6) (w 0x24c459084f1121e 0xa643d882610052 0x24842be8bc700aa 0x1044b4895b0ca6))) (q (q (w 0x21fc00a801d00ee 0x142a048c66300c2 0x1ec404884cd0342 0x24845e380550532) (w 0x25a4329857d12b6 0x21fc33180290082 0x1dc01f801d00c2 0x26244b3403f802a)) (q (w 0xa4498837f0a66 0x17f434040418cc6 0x15a423580eb1952 0x1be40fa8a1117aa) (w 0x259c19e83a71522 0xa449888f7128a 0x6643ed801d0736 0xa640af89ed0106))))))) (q (q (q (q (q (q (w 0x1043ff819b0f62 0xfc03b865512d2 0x98400a8587113a 0x56331806110fe) (w 0x7611b8bcd12e1 0x1ec424184d512cd 0x544b080291262 0xfe331806110fe)) (q (w 0xd4402885cf0c9d 0x2394030887f055a 0x1b343ad801d1172 0x175433c867f078a) (w 0xbc410d825b1c42 0xe9c1d285f1065a 0x1cdc4cc86d7150a 0x250c59a85690e7a))) (q (q (w 0x24c42c3889d10b2 0xab413086630052 0x18443f801512c2 0x256c2e78968803b) (w 0x10600a89610caa 0x17bc028c21b0b05 0xcb417882190082 0x18443f82ad10b2)) (q (w 0x24c42c8801d08fe 0x10600a89610052 0x36c428284c11241 0x161c44e80291262) (w 0x24604189c680ab 0x9844a2821304f6 0x7423a890f055a 0x21fc00a89610b22)))) (q (q (q (w 0x30e014893100c2 0x30c2c183790c9d 0x164400e847f10b2 0x24c4331801512c2) (w 0x198432740cb8052 0x94470d874481cf 0x17bc06180cb0b6e 0x1be4508856501ce)) (q (w 0x198c2c380410eaa 0x11fc030887f055a 0xa44988591003a 0x152020c01512c2) (w 0x9ec13b8083045e 0x1594196832903ea 0x1d9c4cc8a11074e 0x98433180410ed2))) (q (q (w 0x11ac030887f055a 0x164400e8475121e 0x544b080291262 0x1062c3889d06d2) (w 0x36ec10d824d0b05 0x39c19682f10bde 0x1bc43af8565074e 0x10436a89a11422)) (q (w 0x161c44e8859128a 0x21fc15682610cc6 0x164400e847f00c2 0x544b080291262) (w 0x2dd40cd88248083 0x248416988b912b6 0xe9c1968653064a 0x1b444d08a270de2))))) (q (q (q (q (w 0x9843318587113a 0x21fc00a8961055a 0x279201fc03f00c2 0x251401f895b0122) (w 0x18443f82ad04c2 0x164400e8475121e 0x544b080291262 0x22e41b8896914de)) (q (w 0x388200ec6630082 0x8442f403f84c6 0xe34553804f01be 0x23d41e4835906aa) (w 0x1b8c156858710b2 0x25843318e070de2 0x106030887f002a 0x13c06f8021179d))) (q (q (w 0xd541c68aa70e86 0x1040ed83c906b2 0xab42c3885911ea 0x381c37886e31342) (w 0x21fc00a89610cc6 0x1484148402180c2 0x8445c865512d2 0xa4498801d0cda)) (q (w 0x544b082ad0cc6 0x762c8806110fe 0x1f92010c1f51521 0x24c400e839708ea) (w 0x544b086630052 0x243a00ec06110fe 0x24c41d784751676 0x18443f86630052)))) (q (q (q (w 0x13cc00a896104c2 0xe9200ac967003a 0x764cc83a70096 0xa64cc86d71d4d) (w 0x2f7a00ac01500ed 0x3c5d540418156 0x13e23a8a468097 0x143202ac37f1c0d)) (q (w 0x30e423440618a42 0x30e23b81928123 0x65a065c1ff0b4d 0x34425540df86ca) (w 0x24b46fe881881cf 0x2bc03540eb8f4e 0x1ae2138b2702f2 0xcca07ec13f1491))) (q (q (w 0x5c00c413d968e 0x2bfc4f141418026 0x11ac22a415f82a6 0x1acc28d87150aea) (w 0x5e620e818d1eae 0x64e1f585c91155 0x17c20edc11f18cd 0x26643b841fb8556)) (q (w 0x84403686bc8407 0x3242f882f106f6 0x1543aa83a504f6 0x266436b86910ebe) (w 0x132a02ac71914ae 0x25c60b406d80f6 0xa1203dc29b0eaa 0x1442103c2870412)))))) (q (q (q (q (q (w 0xaac03a42098a46 0x8365b8846680eb 0x84e1c483871985 0x9ec13e81f31911) (w 0x86e4ec88c48433 0x35c0c5869b0265 0x822099c4af01ba 0x196415f42098292)) (q (w 0x4940968756849b 0x86e10d88aa84a3 0x96e48f8153116d 0x2b7c2fc8069050d) (w 0x2ac0958c6d17da 0x98e14d827684c3 0xa9a136c4110955 0x3cbc2e8427786d6))) (q (q (w 0x24d465d89128523 0xaac4c58b86855b 0xb0e15880c0857f 0x3d616c80f5050a) (w 0x3d204ac4790129 0xdfc2a840f58486 0xbbe145802285b3 0x380a17bcd231031)) (q (w 0x24ba189ce0d14be 0x154a199ccd51b06 0x3fc3fa433b8a42 0x245449689351206) (w 0x236207fca87115a 0x83c0c643458c5a 0x11e422b420f82a6 0x12c0688b268693)))) (q (q (q (w 0x330c0fc876c8097 0xef41df846886ab 0x11a421e846686cb 0xe0611b890a86f7) (w 0xe1e01b803503c1 0x65a017c02f1eb5 0x49c0cb43898166 0x298a1c9c16d0162)) (q (w 0x14043ac4397889a 0x87e004821e8737 0x1021cec0090dd9 0x190462840418482) (w 0xe0e0048382875f 0x5520f9c35103e5 0x1b9457841558a52 0xf263208b50878b))) (q (q (w 0xb121e5c1870bed 0x4c02542c58a72 0xe5e00383968097 0x2521f5c57b1641) (w 0xfc41f540958116 0xe0a9800287d7 0x21c14c898b0319 0x8b614c822c8807)) (q (w 0x10461468a390045 0x1c0a218c28d1c6d 0x312a219c54107ee 0x27241d7443d939e) (w 0x31fc64e83f1000e 0x5243fa44579902 0x3b540a18b0e88f7 0x144c3058d8e88ff))))) (q (q (q (q (w 0x248c5c7895c8903 0x257224cc96b1002 0x1ecc4918da50a8e 0x2512250c96b1002) (w 0x194c5e244ab8ca2 0x9161228828897f 0x2692260c08b0f5d 0x11d41c844c98cae)) (q (w 0x137e31c892a8997 0x13de096812503c5 0x231c461831b0ad9 0xd0445e44fb918a) (w 0x244c414895f124a 0x1f0c19e88ba8a0b 0x151e31b87c08a73 0x30143d245518fba))) (q (q (w 0x154e3cd879d0f6a 0x205448081531151 0x15ee0a98d8c8adb 0x16066e88b0f1ba5) (w 0x5d22c1c21d16c1 0x10740af417580be 0x249445e895f0b27 0x2ea2cbc9131052)) (q (w 0x24922cec009001e 0x259415685b59a6a 0x39fc03f42ad9226 0x2d522dbc1531212) (w 0x2e6a2decd1f0d5a 0x240c49787a71b06 0x14842b545c99032 0x3a2c7468a330322)))) (q (q (q (w 0x24b420e85c88ad7 0x17122e4c9151206 0x3a2c5198191083a 0x1e9c66a85528b8b) (w 0x17561b88e3e8aa7 0x363a2edc7850ea5 0xb2400e45dd9d6a 0xf2c04b8109031a)) (q (w 0x80c3c542c98d6e 0x1cf41bc82c88407 0x3cbc290871f1312 0x20cc45288af0f86) (w 0x1e4a164c8ab1152 0x177e40788230556 0x2eda2f0c5211225 0x1c945c745e3895a))) (q (q (w 0xdfc45e45e79622 0x6122f5ca6b0fd2 0x24020bac05702ea 0xadc16145e18bc2) (w 0x17de14c87a48587 0xaa300c3711821 0xf12015c0d3035a 0x59c41b43c59796)) (q (w 0xa6c011416782d6 0x233c23a88c28c17 0x15a4238823c8c23 0xcf441346218aca) (w 0x4ac6d946238f72 0x95e20282568c53 0xfa443e85b11581 0x2a145d683a0880b))))))))) (q (q (q (q (q (q (q (q (w 0x16c63c587871332 0x193e3348ac506b1 0x12ec13782210b5d 0x1fa22d7c62b05c6) (w 0x15120a2c1451aca 0x15162a687f70fde 0x5166e881451155 0x15363f8836f1185)) (q (w 0x1f32330c1b50f49 0x38243ee4663931e 0x3abc447467791a6 0x17c634185f08d17) (w 0x1c5a0fdc47903f5 0x2714517846700c6 0x159c12b85648d07 0x1bc439883a50746))) (q (q (w 0xdbc35789830d4e 0x1a4632b803c84af 0x33b234dcced00ed 0x18dc3d9469d8012) (w 0x5234fc03b0f32 0x1a9e31d86a38cb2 0x1e743d986451621 0x28844cc87810cce)) (q (w 0x14a40a48d170e5a 0x1a7e34f879d06fe 0x13b22cac59500a1 0x2cb2356c4b30a06) (w 0x8dc18846b188ea 0x1aee5c283588623 0x234a35ecb2705fd 0x196452546cd8c66)))) (q (q (q (w 0x1b5625b8bba8da3 0xe2236fc1530a25 0x21c00e46e5824e 0x21c41146eb8532) (w 0x19642be46ed8f5e 0x2e444c2898e8deb 0x1c960048d528e3b 0x1e82344c02d0d11)) (q (w 0x21c1394727825a 0x1c24f42739356 0x1cfe14d8b34893f 0x1d0e00380af1011) (w 0x1fe23a2c0ab0045 0x8ac6be47478c72 0x304c40745a38b46 0x42419f47599046))) (q (q (w 0x27ac33d86e10c66 0x36c17581df0d72 0xcfe4e3897e83bf 0x2c2c0418089111a) (w 0x2254449823b03be 0xa940828889105e 0x20c19f429f853e 0x1a145c3818d111a)) (q (w 0xdc414f83590dd2 0x1a5214fc105112a 0x36c0ef86750672 0x1b8c0c68357010a) (w 0x1bc411d82351306 0xdc414f83a5183e 0x77e444882f1126 0x225460789c71869))))) (q (q (q (q (w 0xd644468083045e 0x260c3718b87031a 0xdc420180230de2 0x77c1d1423b820a) (w 0x26020efc3710476 0x195c447423b8c0a 0x191433285c10a26 0x5416b80e3113e)) (q (w 0xa9433c86d90476 0x2f341d1823505d6 0x28dc378835906ae 0x1abc4c18a2714b6) (w 0x224c41781df0316 0x18f40c541df86e2 0x77e1b881df1c8e 0x8d609481230ec9))) (q (q (w 0x18ec14fc6570029 0x29e05389c6854b 0x22ec4ae8eb51ca1 0x5cc0cf8b32867f) (w 0x13c45e384b30d4e 0x242a083f70866 0x25fc31d8015000e 0x1d92219c30f054a)) (q (w 0x19da31ec15d02b6 0x69c0d088d306de 0x1cc42b384770f66 0x8243968a211332) (w 0x18dc4ae841d0a46 0x1a1618782a51d16 0x4f46d2814d0fc5 0x6ac0d28e8d11a6)))) (q (q (q (w 0x3a543428a4f0ca2 0x10cc09c88bb0c7a 0x18ec00a8197027e 0x25244bf89c71222) (w 0xa94745863712ba 0x19447464139861e 0x18f65098b908867 0x293c3288e8d1e82)) (q (w 0x67c0cd88d3027a 0x18ec00a8801033a 0x22ec08d82a51d16 0x1ae618784510c6e) (w 0x4f46d2814d1621 0x19440d58e8d11a6 0x5dc0a48685149e 0x3a2c31d80150d72))) (q (q (w 0xc3c08d895d054a 0x53631b88bb0272 0x31b46a482611a55 0x5de0948bed1902) (w 0x5dc48886590299 0xc3c4bf8139046a 0x4e631d80150c6e 0x234c09e863d1e65)) (q (w 0x20040ce81990336 0x18dc18789110d0a 0x20040ce8676829b 0x144410485cb06a6) (w 0x1cc44cc8a211516 0x106423585670e7a 0x271c56f84670236 0x3a2c4a4814d07e2)))))) (q (q (q (q (q (w 0x3a3409c857712ba 0x544bf865104ba 0x18dc152830f0c76 0x46c32c88ba8237) (w 0x46e31d80150c6e 0x1bc437981491cad 0x1964588837f1176 0x234c09e8e951b4a)) (q (w 0x293c0d581a5033e 0x543288e8d0236 0xc3c1528e8b0c76 0x5208dc63712ba) (w 0x53631d81398ca2 0x2b411a8c2b0ec9 0x185c5dd41778166 0x18ec00a811b193a))) (q (q (w 0x30a1a9c30f12fe 0x5fc5c8463d84ba 0x4f474a8da51176 0x6940cf865911a6) (w 0x20c31e8a4f0356 0x46c0bb8911083a 0x257431d801512fe 0x3a341528e8b0c6e)) (q (w 0x4da0bfc30f029a 0x12ec27984f107c2 0x8d43b2825d0ac6 0x1ecc0d48099149e) (w 0x1074041835302fe 0x25fc08d81771222 0x18dc4ae863b002a 0xc3c0a682a51d16)))) (q (q (q (w 0x4de31b88270237 0x77a0a6c6511269 0x195c7468e8b02a6 0x18ec00a830f0ca2) (w 0xaf415d87b311a6 0x5de08d8637104e 0xc4452682cb0709 0x194432b8e8d1d16)) (q (w 0xd4418780231d6a 0x2574146811b104e 0x5dc31b863b002a 0x8320bbc63712ba) (w 0xfc45f68c7f0bf2 0x8361b88e4682ff 0x128419d81b7149d 0x2e1c1068a4d12ba))) (q (q (w 0x209c74581530f66 0xc3c746811b0c6e 0x18dc0d98498846b 0xc6471282868367) (w 0x1a1c4f1898f0106 0x5dc0d9872d0d6e 0x209c1878e8b02a6 0x9a20d9c11b0c6e)) (q (w 0x8344c78319062a 0x8d40d988d306e2 0x18dc4138e8b02a6 0x6ce1878e8d0236) (w 0x8d631d80150ca2 0x20040db856b149d 0xd444ae8eb502aa 0x209c0118e8b02a6))))) (q (q (q (q (w 0x3a3431b89110236 0x8344f14269861e 0x18dc469882702a6 0x25c3288e8d04d2) (w 0x5448882350046 0x209c1878e8b0c76 0x303a11ac11b0c6e 0x31fc6408bfd0066)) (q (w 0x41421b8a4e84d3 0x119c4e3846b0922 0x18dc4a4811b104e 0x3b92165c30f07e2) (w 0x1cc438f8a4f0ae6 0x278c38b898309e6 0x23ec1658083015e 0x18dc413830f1d16))) (q (q (w 0xf7a165c11b02ee 0xb2c219431186f6 0x2fb42dd82690402 0x252431d8015046a) (w 0x5432b830f0c6e 0x6cc2ee42358c76 0x18dc4ae857706a2 0xc3c11a82a51d16)) (q (w 0x124438f8a4e8367 0x24445c18ee509e6 0x260c56787310366 0xa9474586370d5e) (w 0x543288e8d02ee 0x14220d9c30f0c76 0x13b43ee859913f2 0x23ec082810b09e2)))) (q (q (q (w 0x6cc0c542cb9292 0xb2c1528e8b02a6 0x46c4138177046a 0x2e820d9c637061e) (w 0x2b243d985c50936 0x15ec0af87290112 0x23ec4138451083a 0x18dc4ae85771292)) (q (w 0x5dc11a82a51d16 0x6cc25984ad0236 0x5de31d8015061e 0x119c20c808302bd) (w 0x24441f8887d0b5a 0x6cc25684b302ee 0x5418782a51d16 0x23ec08d88270c76))) (q (q (w 0xf20bbc6371292 0x25ec5c641b38ec6 0x8d601e81b310fa 0x25fa165c4090791) (w 0x263a0bbc30f02ee 0xc3c4bf43158216 0x75c0918b208633 0x185c27843538c2e)) (q (w 0x2b41a943858b32 0xd4e2c489c90166 0x1e9a1e4cc8b08ad 0x10260cd83331826) (w 0xc461f88c8b0621 0x1e42219cb830966 0x207224cc7a50d3e 0x32ba250c0830502))))))) (q (q (q (q (q (q (w 0x19644c0456b8e22 0x16ee09b889e8b33 0x63c0c58085029d 0x1d340718356810b) (w 0xf8c2938525144e 0x16dc7ab815f0d5e 0x54c228841d13c6 0x16bc057876481c7)) (q (w 0x248c1b880e287c7 0x194432b88bb12d6 0x234c4a388270cb2 0x20c4ae89550076) (w 0x38e4b383e31222 0x2ac095869d0ec9 0x38e4b383e301c6 0x244425685931245))) (q (q (w 0x336436a88271176 0x38c058802f016a 0xbe4ae89670106 0x7f409681e11555) (w 0xbc14340e3800e 0xe941178abd051a 0x260c51386f106b2 0xec469895d0d5e)) (q (w 0x15ec491402f86a2 0x317c39584ad096e 0x25c01180e305da 0xec41388d31222) (w 0x2c9a071c08312ba 0x381c1398963092a 0xa3403287611102 0x78601d88d3074a)))) (q (q (q (w 0x24cc2f68c8f15e5 0x1b8c37881e1019e 0x20c4a488fb06ae 0xc92139c10509da) (w 0x13b413982d3091e 0xd3c1924273820a 0xd641178abd1596 0xba461386f10dc6)) (q (w 0x1b6c08882d70262 0xb4c06d80050d2e 0x234c18788f910ba 0x11c08283510076) (w 0x144c2f68bfa800b 0x9cc06784ad1266 0x1bc40f086571246 0xd5c37486e30e56))) (q (q (w 0x252447d8765000a 0x41400f80830c0a 0x41407185af181e 0xbc0c6818b0106) (w 0x209c11089490c0a 0x6e2002c07712ba 0xdc429b402f82a6 0x234c413802f000a)) (q (w 0x28a476a40058076 0xbf451a402f86c2 0x11a4034809081c7 0x6e63be86728263) (w 0x1ce20f0c1ff17a9 0xec36842738112 0x32bc2d484a086c3 0x34241158d6a87c7))))) (q (q (q (q (w 0x7fc01d86c3050a 0x78c08a8af8891f 0x292a08ac03b0492 0x15ac1a441e38076) (w 0x149632888d48943 0x20da293c6571189 0x78c05a80af0b5e 0x1faa29bc03b10d2)) (q (w 0x235446281751d36 0xc1c32886570d22 0xac432c801117f2 0x203c2ce80bb1a76) (w 0xec01688c31192 0x164e01d8d788ad7 0xbf41618619091d 0x2324115856b146a))) (q (q (w 0x78c2c98537119a 0x8ae01d886903fe 0x13840ba8d1509f5 0x139c27486910cae) (w 0x2fe41848307146a 0xac432c801105ba 0xc405d80f71a76 0x2324460822b14ce)) (q (w 0x78c2c9859d101e 0xec29b886903fe 0x1b0c16e82c28177 0x232405d822b9b72) (w 0x2ee01d81e310d2 0x14942e38a930bad 0xc42bb8a670b52 0x34ec11788371a12)))) (q (q (q (w 0x233443481ff050a 0xac601d88cf03c6 0x295c675896d1189 0x32bc250875f07c2) (w 0x233c23c85a91a36 0x2b7429242fd8f3a 0xf841a48a570ebe 0x233414682fd14ce)) (q (w 0x233c23c886903c6 0x1e7429b88c30176 0x164c2ce82b10076 0x11e443481ff03c6) (w 0x14dc46180bb119e 0x149a158c03b0f3a 0x23542e787971eaa 0x1d7446788cd0ca2))) (q (q (w 0x2ec46784790562 0x78c46085371186 0x1c1205dc03b0f3a 0x78c1688297044a) (w 0x2ec1448a6904be 0xac601d886903fe 0xec4f686910d9d 0x2fe4032805b0eee)) (q (w 0x23241158343060e 0x97c15882b71996 0x7fc05d828914d2 0x167c01d886903c6) (w 0xac415b8ccb05ba 0x2ec534828904be 0x78c43481ff1182 0x224461405b8076)))))) (q (q (q (q (q (w 0x4ac533880f07e2 0xa2401d8583044e 0x203a05dc1ff0106 0x1ddc09588c30112) (w 0x332c16e8a350b3e 0x29a4144825f0176 0x23043ce805b0106 0x78c01d886903fe)) (q (w 0x230c2ed8d8e80b7 0x1a432b8adf118a 0x26c4518a69045e 0x4ac0c48659101e) (w 0x15dc51a8105119a 0xb746dc81ff0b46 0xabc15a8ccb03c6 0x16c01d8869057a))) (q (q (w 0x20dc171859e8177 0x2ec1428d3b0aae 0x21a40ff81e300b6 0x20da02dc03b1182) (w 0x2ee01d812d024a 0x8c3dc8eb10f1d 0x1ef424f8ca9087a 0x196413787c50f86)) (q (w 0x1f5c3e487d30076 0x542a387cd0f96 0x28bc212842309ae 0x5c43ee8af30206) (w 0x14043e987c90f96 0x97e319801483c7 0xac63ee82af8cb2 0x1f7415ac633053d)))) (q (q (q (w 0xbf60da878e856f 0x8dc0aa8e750f6e 0xc261b887d703c6 0x1edc3dc80891d35) (w 0x6fc0db81ab0f1e 0x17fc4cc8b968687 0x52428885cd0e5a 0x108e1b885291716)) (q (w 0x77c139832d0455 0x67c3dc82fd02a6 0xc2401184230f6e 0x1f0c32e83430f8a) (w 0xadc3e6841d0562 0x9c43ef87d703c6 0x1f4c3e48501026a 0x16c45b985f085fb))) (q (q (w 0x1f0402d83710556 0x1e3c16084790c6e 0x173c5c587b7036a 0x9c43ef82fd0fb2) (w 0x1f0c15b87cd083a 0x78c3eb87dd0562 0x1914101866483c7 0x1f740f189928407)) (q (w 0x345425982ca83c7 0x1012158c70f0aea 0xfc434142b787aa 0x8d2165c4910583) (w 0xb145e2423592da 0x15d427584cf046a 0x2b840d98e70846b 0x1f4c2ba823507da))))) (q (q (q (q (w 0x6ce3e481e30206 0x18a211ac2d31b71 0x1c643e086b70ba6 0x195c3e68ce90c6e) (w 0xf8408287cb0fae 0x12cc3ee84ed09d6 0x128c09a878f1ce2 0x40c16581b308d6)) (q (w 0x6ce0f187c90fa6 0x1ef2162c9a50fa9 0x12a2165c1e116ee 0x1ef462d8393070e) (w 0x13b427781b30fa6 0x4ac0d48a4303c6 0x18ac4d242fd8f82 0x290c16587d505fa))) (q (q (w 0x1a9c0f187c10256 0x378c1c384ee8597 0x1ef42a087d5134a 0xbf620581e302ca) (w 0x28fc05e8a7b043d 0x1dec2c34309849e 0xbf40cb83090f82 0x78c165840b018a)) (q (w 0xd0e12787bc8613 0x78c17e81970612 0x1f7a17ecdc70816 0x1d7c56e83098ca2) (w 0x2d3400a8a5700aa 0x1f443dd87c10c76 0x1f2c23c87c50536 0xa438c8b4c80ab)))) (q (q (q (w 0x1f2c23c8055070f 0xa6c0418195015a 0x1f0202ac1690f8a 0x1edc02a8d4b0d4e) (w 0x1c0d4878f033e 0x78c16587bf05fa 0x1f0202ac1b30fb2 0x17043eb42cb8236)) (q (w 0x146c2ba846b10b6 0x315451085130886 0xaac601836f0de2 0x1e3c25687cd0f6e) (w 0x13b409f816b02ba 0xb2c09589ed0352 0x1f6402a87c30f8a 0xe1a165c1e30366))) (q (q (w 0x1cd43eb42fd8256 0xbf43e082a50f9a 0x1f2c3df89f508f2 0x2b4055805f0f1e) (w 0x78c16580830132 0x1f0c3e281b30fb2 0x6a405e42a580aa 0x13bc27686090bd2)) (q (w 0x5431d87c1049e 0x102c02a81e30f92 0xd0a127c275054a 0x295c5a642cb8ef6) (w 0x11e43db8c030de2 0x29243c787cb033e 0xb2c12780230352 0x1f140d987d903c6)))))))) (q (q (q (q (q (w 0xa9420580550f86 0x15043bd87bc849f 0x1f0431d8319002a 0x1f64155824f13da) (w 0x78c15287c50366 0x369c162424f9b8e 0x3c43de81730a82 0xa94205819f09da)) (q (w 0x15612781e300aa 0x54c4c7820d0611 0x2dbc3e687c1020a 0x1f5a106cda716ee) (w 0x2a1414685ef0b9e 0x7fc3de86f71a76 0xdc42a8862b0ee2 0x16a43ec87c50f92))) (q (q (w 0x39c40d9820d0612 0x1f1402a87b90f86 0x112c1f7420d83c6 0x15dc54587d70f96) (w 0x7fc50486f1192a 0x1f7c1b885510ee2 0x1f143e4820d04e2 0x6cc3ec8e710f86)) (q (w 0x1f340828a1e841b 0x198a127cd1f1c1a 0x2cec5c18105096e 0x1bc44c1824f0f96) (w 0xa6c13887df179a 0x1ee43e2820d0f7e 0x1f6473887c300aa 0x196408181e30366)))) (q (q (q (w 0x40e2c387c080ab 0x1f3202ac0551ce1 0xec081420d8bc6 0x832081c65900aa) (w 0xf8452d84eb12da 0x50c5c38a610d5e 0x1edc3ef878f0f72 0x6dc32881bf0356)) (q (w 0x40c3e1805503c6 0x1f7a106c46b0f96 0x298401783e1097e 0x34c43dc81430112) (w 0x6fc0d587b70f1e 0x6cc3e581e3036e 0x83400a82d508d6 0x1f0c02a803b0f82))) (q (q (w 0x1a442c3402f8206 0x1f040f1802f0aea 0x378a017c0550076 0xec0f187c90582) (w 0x378a081c02f00aa 0x161a106c0550076 0x5c41068b830966 0x1f243e9802f0206)) (q (w 0x15401d87c103c6 0x147428f8a3a805f 0x1e64044888c8207 0x1ecc044891083c7) (w 0x93e62e8196841b 0x1192138c08708fd 0x6ac40542a58922 0xb2e32c89a4858b))))) (q (q (q (w 0x168423385f91a55 0x1964534807685ab 0xc26057859905fb 0x2d40ff847d0ec9) (w 0x166432c82fd00ee 0x29a42cc43098612 0x1a6a1a1c74900be 0xb846798765024a)) (q (w 0x1c9a170c97f00ee 0x7fc23e87650062 0xc241a182e114d2 0x1bfc3b243438b32) (w 0x166432c81ff08fa 0x5ea1c3c30905c2 0xf8a0bdc1ff0b06 0x63c3598a850e2a))) (q (q (w 0x258c23c817b020a 0x20c0ff894901ea 0x209c04d87b3051a 0x47c1a740f58156) (w 0x36e451a8bf906be 0x7fc14280f506ce 0x244401d865905fa 0x16641c383430612)) (w 0xf58e92 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,4036862325767564787853464871448049601174822926),(2,8966153548353055424571),(5,1026919682631073959),(8,1026919682631073931),(10,1982578),(12,657604719695413264),(14,8782530966338704686193726175043598),(16,6161505285384316510222),(17,1425454),(20,130872972157190267312922638),(21,515043206896254627164032450700),(23,15100739608),(29,1581239),(30,133605495619790),(31,411078048925822023393198867443441444667426),(32,1085463729074856075),(33,1135039062525976672),(36,8929061901823307538601),(37,932341340536184971),(38,927820696128970767),(39,4169401058206027399182),(40,297137347494716231541116469282),(41,1022662088029662530512739385375),(42,123707944271896),(45,127005874454574),(48,12765709902292852555850),(53,8080610766818475344011),(54,554663031657915674109654851598),(55,11142189240628413808657),(57,1090003066722992335),(58,111225787599529899735916561),(59,1982694),(60,72845898136035275971076235),(61,34155069282441685553725471),(62,102816686727315),(63,1884266),(64,8458787380978076171463203540525082),(66,963203791195364248658964037649),(72,981898531508961418),(74,4169432591649756012561),(79,824246152782291087),(83,8523422696578978332817),(93,100615448510528),(95,4612095886679368613917),(96,1026919683100868776),(97,3579082724901046591502),(99,126456320933946),(101,1040455772025577647),(103,1035928529945018465),(111,6899870504772298784910),(112,932352336927637648),(113,8523229028602338467990),(114,1771099123350428106766),(115,8855446076609772716209),(116,1080990366688133217),(117,554644895482819829831525859375),(121,116010826260627),(122,102816082641016),(123,1085468127255666827),(124,85837127803408787347546131),(125,873791246241448070),(126,932341340804661275),(127,623989487689438337708596133935),(128,10067058771),(129,117269494288334069109948482),(138,480376957119459186940205678726),(141,1302583),(152,981898531509198990),(153,6855736722962689128352630461120537),(154,8892357587952331268290),(155,450590),(156,2072690),(158,105565331324985),(160,107212048482320),(162,8043618172539943247899),(166,133605696176224),(167,117570471193471488694116358),(170,37782879876059936313393181),(171,37782879822009044203593745),(175,3357676757270472679438),(177,8117553796212875042955),(179,8080538682834816122944),(183,32341680553021941620269073),(184,8412728724089973891266),(186,36558191914900458220800452084559372427),(187,16173719607),(188,557138303620693416452764680206),(191,8892371099300633428145),(192,1008925627301560472),(193,86446239720610822038478870),(196,124806851911818),(200,1491050),(201,10552519497145680912406),(217,132506251886616),(220,136129065463146919049809389030130734678022),(222,132503030833198),(225,120411020255379),(230,3579082724901046837265),(231,194621209362531),(232,873790146729820294),(233,873792345753075846),(234,873796743799586950),(235,124804368777350),(236,299613830707999702000601530415),(237,1040432681274695833),(238,1441253593973268539),(239,450647957179637375412287520785),(240,8523238035801190350995),(241,7600878292668978028559),(242,873797843311214726),(244,91280762353413122446049294),(249,8855085706165807865899),(251,10847144912192706764806),(253,13577312604387052888081),(256,127008761045127),(257,38385393618876392029092844380728295481),(258,8523413684433464967302),(259,8486322025807343861928),(260,12765583798203610259485),(261,1035927981531652230),(262,927820696128839695),(263,2312459644815663473045342135771150),(265,68915745429563624255717533),(268,91282754655808581957632014),(269,96722109214379864847237176),(271,1035930730914758803),(272,1884387),(276,126456119107681),(277,73451135912689120964960431),(278,2398288421856552861713),(280,1884379),(281,2170465435547780508135207559380998),(282,1040432681274695731),(285,1491059),(286,123315045737123898500644930),(290,9297870661063897899023),(291,95669055742090),(292,102266125508746),(293,102266259726474),(294,16107659376),(295,8486448143088510779542),(296,1080964526017429616),(298,11585361481450796834863),(299,47688082829932397457944366957449158682),(301,8855419042361449373723),(302,1135026960918650973),(303,1982585),(304,596756922740496699993739157643),(305,11142342363015744405542),(306,3394610782212584628246),(307,103915594293390),(308,69823878815969773849264296),(310,8855446081008154804368),(311,1094501716937072787),(312,18136064221712409658892305),(313,309512515798619631599745228817),(315,1012669107979486760398422941730),(328,106392334999492059604836410),(330,15436824666),(331,1040455771018895529),(335,1794162),(338,1085491219147604110),(339,123616834470152191827386402),(340,3579082724898160984081),(342,827020117424715826828330106894),(343,1532025),(344,601711705359855813340008480962),(345,123708011118608),(346,1794169),(347,8892357578055988297867),(351,34155069282443883503108113),(352,1040450275138724034),(353,8892357563211104788655),(354,1013416031244697630),(355,34155733468797385222266894),(356,296760455348854359558339797077963468824607),(357,1532007),(359,131956831314032),(362,69823804943420137953099918),(363,11289920813158069854226),(364,37783101309053562094215197),(368,8486430118245714444408),(370,837769598330101906),(371,8043618171438351753274),(374,129361814882671981649944602),(375,93469629595694),(377,123708346933398),(378,14020966716625669070901),(379,9298167939323516395550),(380,34156102444244244965580829),(381,128150416794022560659816468),(383,932332544376094859),(384,1771099123350428139534),(385,981871590654828571),(386,103916131229846),(388,932347938948333688),(389,1950091627960090650),(390,8892267494516890919078),(392,69823288434587174737920102),(393,2914918868504595914774),(394,10551947470167238500377),(396,1884215),(397,8043645193034236928064),(398,11806479219254303875119),(408,3529448790201314456593888015032379),(409,1080987069696835665),(413,37782879903088132489469969),(415,460566287314947657520665559066),(416,2312459644815663563120083932143647),(418,13960241230),(419,8929174493463661822102),(420,12322933991431280402446),(421,104881067035475740862144538),(422,1441187618644942865),(425,73450766959787202829738143),(426,68915634731086982579347628),(430,34458075608697675058839570),(432,12550856768),(434,13893132430),(442,569518309140674933807521472571),(445,113813212414094),(448,927784408151613483),(449,8486344547653704138899),(450,1094502818059673750),(452,932332544376094855),(453,7637740263871517638790),(454,2398346971951317467174),(455,41874454786647334155798229902417960974),(456,37783101309056311880015901),(458,309519165923766794971609792538),(459,7674777888649368551563),(460,932341339932188702),(461,123709622419576),(462,1035948324644380819),(463,126458468417626),(468,37783396483989135304392752),(469,8486484144393913065499),(470,7158178974346951868550),(471,118760544723082),(472,777458686794466667999950790679),(482,8892393619499001807056),(483,16979525722),(484,69823804965943084227870822),(485,86446239810705904330072086),(494,1080969473349263407),(498,1080950780377014302),(499,1837524727892598790),(501,601711403165244848336144744598),(508,95662813470735),(513,2398346971400487780369),(516,326708294806552993308968402850947722125371),(518,29319845736435871566487583),(519,100617260425262),(520,932338592024764462),(522,1135030811692597264),(528,2535581007247792759327058047754287),(529,596749967690269139898234003485),(532,15033966688),(533,113263389532298),(534,119860459298954),(536,96218407903247),(537,601708682528703353365388705894),(538,52174511276858908223245567086349860904),(539,37782510941179011878084630),(540,307042076882487431396084695084),(541,14094090329),(546,8855419053355559501905),(547,986388934379659398),(548,824254949747802251),(550,936862535235281035),(551,299613830671079185656737644569),(555,69823878815972524306120878),(557,1135039612752502985),(558,111232981865750740874043440),(559,1040451924338589843),(573,8264843959346414444571),(574,102816619479187),(576,60154584807748857885839356254906302490),(581,1035913680564756539),(582,1135039611141693582),(587,1085487920612253835),(588,539789010548616072404778049552),(589,8892357580805304238225),(590,129361814882671981582589978),(591,932347389729431687),(594,8412692695292820635790),(597,16980418674),(599,1522279351851835410),(606,1089990970819895442),(608,8855085735304879267855),(610,27808651491859996669722653),(611,2398342468350616248334),(612,1794151),(613,37783101309056311812907037),(616,10552519497145680912398),(618,4464621025927287545903),(621,856720401243413320762238025787),(622,1085463728604979342),(623,126458870521952),(635,873798944634888330),(637,554663031657942695707821727758),(639,1884389),(642,41875103942605963126540732739694805039),(644,1026940025743884441),(651,9664618512),(666,4612231007314788229179),(668,837753097937174585),(669,9335079443522806939842),(670,8412710713539151020189),(671,8855301932278463569979),(674,1139534415615557660),(676,10551947467966604615705),(677,86444911428943329501315163),(678,7600923335263932358715),(679,133057014980815),(681,41875550200192758055314381945004490768),(682,8855477611151603654824),(683,1040428282691068039),(684,3023201),(688,1135009369000632363),(689,65287528696793287098974222),(694,8043708259925788049435),(695,1876023),(696,34155069282441684479819793),(700,6752310067928769839134),(701,104576031409769848825667615),(702,1982691),(704,65892212823396703455666190),(706,8892366591303026860230),(714,297137346387844030374816833570),(715,623987673857896970607947038734),(716,1532086),(717,9298244507115460067496),(718,927828394523099279),(719,58639654561377445085495434),(721,1080990919330046118),(725,599232500034115663481835536518),(726,72846193301955953345216706),(727,133604555808915),(729,91277847339953085844078623),(730,1135026961186938955),(732,571983612963129057768741756954),(733,12214796318),(734,2292179709580933188941698881151007),(735,1585320401255915597),(740,594278926746589195717049057306),(744,1585329197751664719),(746,37781330205429360616488985),(747,13577366650333239771216),(748,96218408640561),(751,8855301933380122583070),(752,9298140911124588765262),(754,76170591614823062465085490),(755,309517351944683001578791362589),(756,8523368653385798639754),(757,1135009371148263485),(758,73450656270311162935525526),(762,138553901154425),(763,8043428983966091583535),(766,8523422696578978332811),(768,4612172457769041354800),(773,95665095450673),(775,16913318012),(776,8855365002463449587776),(778,8412728721340858810515),(784,1010265462141132823407404638274),(785,711652308370792478),(790,13960339651),(791,118761148833927),(792,138554908508340),(799,1837534626316075062),(800,1769667),(806,124523824041332732282282032),(807,37782916774041237999403034),(816,1013429773462618128),(821,117570471175457090184601610),(822,3579082729848245289008),(824,14351864145614343323654),(825,123314123386405014953541657),(826,14499438098204019736582),(828,14315123789751604543522),(829,14942159955973048975366),(830,15089733908562725388294),(831,15089887040847405711394),(832,58639986625279972223303814),(833,8523368653936427319490),(835,3547451),(836,114363102060679),(837,8043618185727237677083),(838,8855477611151603597358),(839,3481873),(841,3712052368799887024581642130251802),(842,14462490561363849658374),(844,3318039),(846,1094501167113879699),(848,1734183115005848895502),(849,1532018),(850,3318043),(851,1531959),(852,3514653),(853,1292601819042373720),(854,133604958216342),(856,4169401058206027432006),(858,36269877760486248263516184),(859,3547423),(861,37783211921946417352228890),(862,936862532618076299),(863,9298244507117607805128),(864,11585037196439035723823),(865,1040432681274704047),(866,3186983),(868,58035302363560320171294872),(869,3350823),(870,12885844032),(871,4462605538603796465946735408185484),(872,12886433856),(873,3481903),(875,3547439),(879,12765556771658043711519),(881,3383611),(882,932345738851205255),(883,1040432681274703918),(885,1072086299601892661338254336017),(886,8855148803294063091727),(887,80273610948675),(890,1859771),(893,4169432579004432842800),(894,3187043),(896,4169256925423617753102),(897,1080990919330308294),(899,14942313105852063088706),(900,15052993570294320398402),(901,127007687368839),(902,8929264587446643253417),(903,1085491220020134095),(906,3481935),(907,8523368653385798598790),(909,3187027),(910,37782289463144991978414102),(911,1585335794821455960),(913,4422025845073779622935226843930641),(914,8929061901823173116039),(917,3514715),(919,711649014735487006),(922,264946674421302480245042307086),(924,37782289463144991978414094),(925,1035908187906162790),(927,34155991763778153507987503),(928,68917073739271363154796738),(929,8486434621845811880075),(930,87420772114478),(931,126454307119132),(932,1884347),(933,8412728727938801459403),(934,34458075586179676921987090),(935,32342381650910976496189482),(938,1441214007528063023),(939,1080944184179867760),(940,4868253721608668530498325914566673),(944,932341891634380939),(946,80273610948728),(949,3383667),(950,837766299459616934),(951,37783101309046415268732945),(952,96722588838731328396992572),(954,1040432130646196270),(959,1040445326933483655),(961,4612208489316651565116),(964,72544072590559982507868294),(966,9298244482376448442537),(970,1288112511857713169),(976,108864201736338),(980,1040451924338524299),(995,8855279415932480438384),(1009,1441187618846343197),(1027,11806461178467112427545),(1046,13355924648406880313355),(1048,819735405792378934),(1050,837749804301860922),(1051,864771402066083904),(1053,133056410730662),(1057,981864992377716826),(1059,1008886590141939808),(1061,37783101309053012942479389),(1073,1135006073687965820),(1079,133056410804390),(1081,1040455772629557383),(1082,1089990971155439762),(1086,8892357580805304344770),(1099,15436529779),(1143,2951834876848101343246),(1156,15436726350),(1207,8264925050529462878257),(1209,864786795631353905),(1210,12322934001327489499206),(1212,16108011632),(1213,1026942225639678146),(1214,113813011112078),(1215,1884342),(1216,1982646),(1217,3383583),(1220,4612231007314788229180),(1223,1288079525166702614),(1224,10552519497145815859222),(1226,15436873824),(1227,932357836364963985),(1228,3547457),(1229,157784281120816),(1230,8264979067335235330075),(1231,1008925627771396248),(1232,3383599),(1237,15436333086),(1238,3579064711049407315982),(1241,8855148803293056737310),(1245,3579064711049407315990),(1246,126458870571104),(1248,8855477612254001168582),(1251,1040456872140914830),(1252,8523422702080093708430),(1254,8929061901822569136274),(1255,8412670175645416308881),(1256,68916594069877852527411339),(1257,8855419025868775497821),(1261,15436562490),(1265,1288079525166702606),(1266,11142315338119512449038),(1270,100615985512590),(1272,1040451374650351820),(1274,1080959577744744497),(1279,2914918868503522131982),(1283,1771099121151404851214),(1284,1044962122311065775),(1285,2398346971950243561486),(1287,8929264565456209174663),(1288,3514721),(1290,176478126571600),(1296,3383643),(1299,3416379),(1302,1134987379708313724),(1303,127007553347786),(1304,94907429095759373452927002),(1305,13825917006),(1306,1040432131183337622),(1307,3416445),(1308,932341891634380959),(1309,14315123807345938333762),(1311,824241204979908742),(1312,788217356300238987),(1314,1597590),(1316,932341340804694166),(1318,12886392896),(1319,15033876576),(1322,2398346971951317434382),(1323,3383631),(1325,3416411),(1328,2951834874649078087697),(1329,62871780463815627174445190),(1332,1040432130981970062),(1337,15503745190),(1338,2398328957551734079502),(1340,932347939015483531),(1343,8486340030308973068315),(1344,132505715417264),(1345,72543814295617704243101838),(1346,3481969),(1347,1135030266030686301),(1348,1080987070167130256),(1349,3383659),(1354,7084382987553988771984),(1355,4612208486566060326968),(1358,2398346977999235465242),(1362,11142315338119445266446),(1363,2398346971951317467150),(1364,8265127720761850642528),(1365,837765749099577482),(1366,981899081869263046),(1373,76171218835662161023672476),(1379,107215269077047),(1380,3481963),(1381,932341341543014539),(1383,3416427),(1384,1080943079768596527),(1385,14020088508102268911676),(1388,118761148981398),(1390,13577366650333239574576),(1391,127007486197902),(1392,8412728729038447247554),(1393,123709756711120),(1394,7084252354570109820987),(1396,1026942225169875094),(1398,936862535503896711),(1401,1026944424662892738),(1403,100615380688935),(1404,105565532823704),(1405,932356186829086879),(1406,1085491219147604166),(1407,1292583126337929242),(1408,8486326530506415587462),(1409,127558852329543),(1410,1008922878857642134),(1414,127007620407462),(1415,1292566082363932698),(1420,13356005721448725102666),(1422,16107069552),(1424,127007687565462),(1425,12765709902292852490266),(1426,62871780463815627778539664),(1428,1585335794821431325),(1431,1585386373430124623),(1432,13577312604388730871887),(1435,1085494518957400233),(1436,1585333595798102089),(1437,127008090218646),(1439,1558330689396105298),(1444,123617277192009961460531234),(1446,100953275647418391828496463),(1447,68009161700279998645338271),(1449,1585329197751697487),(1453,190771777732688),(1461,226505905635416),(1466,94904624852840169098043423),(1467,127008090022023),(1468,157240296464398),(1469,12765561280205473407007),(1470,8265096223605025980599),(1473,127008090243279),(1477,4612172457219889520669),(1479,104576695564619044209549341),(1480,1441220604597854264),(1481,3579082725447916797974),(1482,7711175920355039723542),(1484,1657452763560935472),(1485,2951834876848101343249),(1486,981886983818403975),(1487,4169319985712931749905),(1491,2398346976348290105366),(1500,14094090311),(1501,14094033031),(1506,1089990971088339142),(1507,132506655146185),(1510,1441220604597854256),(1514,842273746773524627),(1515,116009685147786),(1516,127008761110663),(1518,1558361475654434842),(1521,3579082731498653745226),(1523,1441220604597829685),(1524,1945599024791339022),(1526,127558852821199),(1527,932325396946477102),(1532,103916131229862),(1535,13893165238),(1537,1441187618846277661),(1538,37782510941179012280967216),(1539,65894168840374084862853258),(1543,1026934524561440903),(1545,37783101309046965024546833),(1548,123615100291544634567647238),(1549,1441220608355999797),(1550,117269494144196338226946082),(1551,4611978784841981575194),(1553,8412728729037172129949),(1556,122105197422654854925770786),(1560,309514329630133965006056054801),(1561,932356186829086859),(1562,8486322025257252274310),(1564,8043712772873949134986),(1565,6899902026121131114550),(1570,1288079523287638030),(1573,114363102011527),(1574,68916852369334729495330955),(1578,2398346977998698528794),(1583,1035943376841785478),(1585,1008925627771322553),(1586,66499000698578074529382538),(1587,1040432681274695830),(1588,7158124910807975280774),(1589,113812541137055),(1592,32340979549718945017839630),(1593,1008859097048932395),(1594,117111881121927),(1595,67707557569739948162424879),(1596,1008926719497068587),(1599,127008761307302),(1600,8523413689381267292294),(1603,309519165923789295375412863002),(1605,15369625702),(1606,1026940026213752974),(1609,1630414672719790122),(1610,127558852665510),(1617,11806479192865622056977),(1622,927828394320977935),(1623,13577312602188029493265),(1624,131956831862896),(1627,126456052301854),(1628,138553901629564),(1634,810742502202261534),(1637,864790096045736000),(1638,7084337941660231131200),(1639,842260551761551502),(1641,102266997956777),(1647,981868288160776281),(1652,12322906976431257542726),(1653,12322906976431257542670),(1655,96217939001479),(1656,824246152782233734),(1657,100617260753031),(1658,1585320401054588945),(1660,109412078534791),(1662,510083890325488161882828259462),(1668,1040455770549117063),(1670,8892141388779454971934),(1672,932325396946477086),(1673,100066162270238),(1675,12765628834750780792858),(1678,1271288134118283426971757827006145081196797986),(1679,10551947481162623344671),(1681,9298140884736309698590),(1682,8043694749126906568850),(1683,1013423729169260689),(1687,5829855740962542395422),(1693,96768768655499),(1703,8855364996965891448886),(1706,4612208486566060294173),(1707,7121262955002826727478),(1710,9298086833846011830353),(1718,16175112368),(1721,37783101309056312685486140),(1723,1094475325906346131),(1728,58639691477383589835980938),(1732,9298140900131283918875),(1733,13087727775),(1737,62266173752288553118916752),(1742,8486204904174586142811),(1744,8412557571359201657000),(1746,981870489063325789),(1748,1012654900665982928595003260938),(1749,1085463728873414798),(1755,101167352135827),(1756,1040432681274720431),(1760,10604142622),(1762,1040432681274695839),(1767,1035927979652366470),(1770,126456320385082),(1771,8265123242997524987979),(1773,15435980906),(1775,32342160285471893740576790),(1779,837769589873303595),(1780,15033327712),(1782,14630674522),(1785,810742502202146832),(1787,12483190842),(1793,12322780866295170981919),(1795,1441214007528095791),(1797,2914801762269296582678),(1798,1288072927291629590),(1799,2398328957001978265617),(1804,122408351372412926619615298),(1806,8855477611151066710158),(1811,1040445877024596103),(1815,13577312602188029632529),(1816,7708172341677700124820318760296474),(1817,34458075608697675394416658),(1821,12987070839973862924305),(1823,2398346975798534291481),(1824,12765583798204147130397),(1825,11584825526706189361181),(1831,4612231007314721120316),(1834,63145348290970494991996903881989120026),(1838,11142306355109513519118),(1839,309514329630174494103362068497),(1840,1771099121151404851217),(1841,2398288419657529606161),(1843,96768164479022),(1844,66497856824778177679360139),(1845,2398346971400487747601),(1850,2914878330610391531537),(1852,7158165463545855164550),(1853,7600923328665922953231),(1857,104576695564622343550132250),(1858,9298140877039728304144),(1859,9298239962829606625341),(1860,8855419025868774957083),(1861,14631223386),(1862,16912924796),(1865,123314123386407213708361757),(1866,12215091228),(1869,37782879876059934434238478),(1873,8043708243427744768027),(1876,76167713706561583562072155),(1880,32342123274879160088256529),(1882,102266259308587),(1884,127006680727726),(1885,133602945179801),(1887,1022417731935420554),(1891,539769061058762446553242501160),(1892,1135026959979126877),(1896,1026919682966642856),(1898,1288061931101593614),(1905,106394327545113236149641304),(1906,8892371094902654230704),(1907,102262634831915),(1917,1080966172666880043),(1921,7600896314764337471503),(1928,12483739706),(1934,16107618416),(1938,133056343687246),(1942,981886981401468955),(1946,126456723038272),(1947,15436611648),(1949,1134992876058189917),(1951,1288055334031769617),(1954,16242032718),(1962,864741161536413760),(1963,32342160285471891861487630)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577827 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x48432c8a3500ed 0x2ac058876505be 0x1d920bdc1870b76 0x3422050c0a10136) (w 0x1dc12181d304fe 0x9fe2be88fb01ea 0xb410083850b49 0x74c14182e10062)) (q (w 0x23ec07a827f0486 0xc60bd80c50b3a 0xa0c32c847d1301 0x1ecc05080f5018b) (w 0x1a7400a40318062 0x1d9406283088143 0xc601880af016a 0x20a43c987591019))) (q (q (w 0x1e94391891e818b 0x1ce207ac8c5124a 0xdc41ab417b8106 0xdc41ac427f82a6) (w 0x109c29e816285c3 0xbf41c887f885fb 0x194c4598957129e 0x11ac4e784b10cb6)) (q (w 0x349c495846512fa 0x109c04e893911d6 0x253a184c49712a2 0x196c4598951190e) (w 0x2b8a1a1c65312ae 0x125c1a1892b0926 0x2432184c3090046 0x25c46c43438982)))) (q (q (q (w 0x34bc413435f9026 0xe1e25b8014870b 0x5216ec2dd0029 0x18142be43938c3e) (w 0xf8e309801487ab 0x521f7c61d0029 0x186400a44058c2e 0x10f630284bc8817)) (q (w 0x52221c4b30029 0x186c00a444b8976 0xb8e171801488ff 0x283a247c6051789) (w 0x18144e644978c0a 0x12a675d80148943 0x1ca03bc60500ed 0x181479240738c0a))) (q (q (w 0x12de3028f448967 0xd1a25dc6050b55 0xfac00a43478c0a 0x12f62f6801487d7) (w 0x5225fc6050e19 0x1814024403d807a 0x130630288748093 0x5226bc60510dd)) (q (w 0x16bc00a426f84de 0xd4e1a9801489c3 0x520a6c14d0029 0x18143924005800a) (w 0x10ce21980148a23 0x52292c6ad0029 0x18142a745279aee 0x8ae11580148a6f))))) (q (q (q (q (w 0x5212fc60504bd 0x181441d40158562 0x14fe29f88b68563 0x3be19580ef032d) (w 0x271a2a0c4e10141 0xdc3d04547816e 0x37e094800901be 0x142c27184170071)) (q (w 0x2c406f4039960a 0x105e20e848081bf 0x30ea0f3c1e70f19 0x5940b48cf10d4e) (w 0x33c4418448181be 0x84c6ce850c89c7 0x24e44ab8a21083a 0x376c25986f11236))) (q (q (w 0x19541b483a30c72 0xa0414184ad06ce 0x7e41ce832d049e 0x78416f8bd50d46) (w 0x29242cc807d06c2 0x1a9c2718123032e 0x166206fc48101be 0x37e24080df0892)) (q (w 0x52429483771ca9 0x84e0ae8a4083c3 0x2b7c1c580691471 0x98429b424f816e) (w 0x9862c88c8b0bfa 0x1faa140c0651cd1 0xa0e46688c302aa 0x4e21cec4ad0af5)))) (q (q (q (w 0x120617c86531bda 0x4f20c0c3d30301 0x5c2259c1a50356 0x13ac341854f8886) (w 0x57c35188848aa3 0x226a2b5c083095a 0x29d414682ab1dca 0x223c2b584f1020a)) (q (w 0x28bc40584190e96 0x27242428083033e 0x4f42a88af30a02 0x8ec5ff81b7110e) (w 0x1e64445889512fe 0x22c39a4551836a 0x54c14f888e8ad7 0x77c09c88a08afb))) (q (q (w 0x202c0db88870afa 0x6d43cc823b033e 0x15422bec8851132 0x1a8c2be45518362) (w 0xb044bf457d8476 0x5de0bb8f108b07 0x1d822a2c5450cdd 0x11ec48a45878482)) (q (w 0x20040a4892288f7 0x47608e88468b27 0xf2631c83c9112d 0x974499459987aa) (w 0x17ac57288d484bb 0xabe15789488b43 0xdc41b785451299 0x16342c783d706d2)))))) (q (q (q (q (q (w 0x288451b81e08a8b 0x180c2518df28b1f 0x7ac0f8828d0532 0x16ae2c6858b03de) (w 0x13fc5048b4f1ad9 0x162c0f781eb0b12 0x173c1018d1c8b5f 0x18cc2558863127a)) (q (w 0x239c47188491292 0x332c4588545061e 0xabc0f781f103d6 0x8c2c885af1282) (w 0x182c2c4858b1412 0x16bc4a084ff0aaa 0x7c40f58ccb0b12 0x16ac4a0420383de))) (q (q (w 0x31c449e44ab8536 0x22c404b854502a6 0x18cc5f686a3120e 0x24642c585891292) (w 0x162450480230956 0x80c6628ccb0b16 0x13fc0f881ef03d6 0x12ae2b788948407)) (q (w 0x80e4a482b50406 0x2522068c0d10599 0x132464542b58c66 0xaf42538c051232) (w 0x17ec6b6846b051a 0x16342c583db07ae 0x218c10189291996 0x22c40f881ef03d6)))) (q (q (q (w 0x3446b643d7855e 0x7ac2c6858b0bf6 0x4e2068c3d703de 0x34606882b5856a) (w 0xf5e074812d0a21 0x162427f8a090955 0x218c49e83310b16 0x238c2bf88b1056a)) (q (w 0x7bc0f881eb1996 0x3444a082031252 0xec25540d1855e 0xb044d540d181a2) (w 0x3441e084e502e2 0x7be6e0844283d7 0xec0e281eb83d6 0x27442d641f1823e))) (q (q (w 0x1132101c0d1056e 0x312157c0d1139e 0x1a8c15789b30272 0x2064213843d1042) (w 0x7bc101803b03d6 0x3b4272862f0e5e 0x118a062c3c109d2 0x7c40f5c09d139e)) (q (w 0x13a439781ef018a 0x3b41e084e50c5e 0xc7451640c581a2 0x20d42d6813904a2) (w 0x18e437886a30886 0x1c5c39d818f1306 0x20c04e8bef106e 0x3b41e0810508d2))))) (q (q (q (q (w 0x344272862f0076 0x276c4f2807e83df 0x63c35986d315a2 0xb4414241f18106) (w 0x2f5c0e980fb09ee 0xec07683c1015e 0x1582157c4e50c5e 0x231445184370272)) (q (w 0x5c40f880e5118e 0x20c01d810508d6 0x118406886a30b5a 0x25e4011803b12e6) (w 0x32520f8c0d10b5a 0x3bec54282b59732 0x281c07286b303ea 0x7c4160846b031e))) (q (q (w 0x20c08286a3070e 0xabc01183dd09ca 0x16b406281ef0076 0x376a072c0d10782) (w 0x7c631c88b3046e 0x281c0fa82b100ed 0xabc01183dd01ca 0xec1e081050b5a)) (q (w 0x34404180c503de 0x282c1b486ce81cb 0x414062811f0076 0x233c15a88ca855f) (w 0x2a1401d8afd055e 0x281c0fa818f0d66 0x17c02b86390046 0x7bc26984cf1866)))) (q (q (q (w 0x110c0828083018a 0xec23581c501ca 0x118406281ef023e 0xf7457e81c480af) (w 0xec619802300ae 0x15e06281ef023e 0xcb4072c28d14e9 0x20dc05c8e79050a)) (q (w 0x15c0e2cbd703a6 0x3b41e081050106 0x7bc272862f0076 0xb2c4514057818a) (w 0x15e02b846883df 0x60c157c15315fd 0xb2c158c7a50f36 0x106400c87ab084e))) (q (q (w 0x18e44f288b28033 0x11742ca42b59bb6 0x21f41fd8efb0be6 0xf0415a844307be) (w 0x1d2406881cb08d6 0x383c178822d1cc2 0x260c37886d3150a 0x1acc34780c904b2)) (q (w 0xa6423580871e7e 0x6625680191cd6 0x21c462815f03dd 0x20dc3ce88cb084e) (w 0x106401d84ad0032 0x57c36888a28033 0x12b43ce88c5010e 0x6438b84270832))))))) (q (q (q (q (q (q (w 0x314233837b0076 0x18bc1e0810501da 0x10ca064c05709ca 0x7be2c884d7161a) (w 0x398c15885170d45 0x109c06481ef03ea 0x12b41e080190e2e 0x15c1bd84670832)) (q (w 0x3b406284e50c5e 0xabc4c74019820a 0x8b625689db0193 0x110c43e813901e9) (w 0x247448d86390d46 0x344235803b0782 0x33c3878de881eb 0x123c13384cf05a2))) (q (q (w 0x3d411686a306ce 0xa2c19084671596 0x1a40338a69050e 0x18bc1e08c69084e) (w 0x6401180ed09ca 0x31402b84190076 0x18c0e24019820a 0xf0408280190106)) (q (w 0x18bc062803b01da 0xd3a00cc05709ca 0x3b41e080fb03ca 0x47c272862f0076) (w 0x7bc03b8442818b 0x13941e08467139e 0x31400c809d063e 0x33c26f40c581a2)))) (q (q (q (w 0xf54272862f00e6 0x124c4e784950886 0x6404e83c108ce 0x39e4068805700ce) (w 0xf04272862f018a 0x3440f5401981da 0x66274801880af 0x19e2d085eb1145)) (q (w 0x21c14c832f14e9 0x1f7c45087b511aa 0x159c13288ac810f 0x33e63f8896818b) (w 0xf5400c80f597ae 0x30cc1e440fb870e 0x12c4274801901f6 0x3d207dc38707aa))) (q (q (w 0xe1c1ea80fb084e 0x6465b40f58032 0x17a4586831081f7 0x1394341859117ae) (w 0x2fb20e2c3c109d2 0x16441888413080a 0x32020f2c3c10886 0x1c0f28399080a)) (q (w 0x640768443038a 0x3ec27484e50d06 0x3ee00c8d130782 0x18ec44780c91109) (w 0x30cc53c841903cb 0x225c1ea8c8102fe 0x3204105417f875e 0x7ac039874283d7))))) (q (q (q (q (w 0x11a420c81e50066 0x2ab40bf8a89013a 0x12b408283af0066 0xf641ea80fb0032) (w 0x3d427284e9091e 0xce00c83d5019e 0x9941cf40cf8d46 0x106461940c7818e)) (q (w 0x28840c1850d0046 0x31439e87310d6e 0xa8c1b98678818b 0x2b745698085042e) (w 0x1adc5428a370bae 0x1cf439b87331b12 0x247c2b38b930272 0x247448a87a51156))) (q (q (w 0x31446d8841122e 0x31c341846b139e 0xf042218203095a 0x6bc462408581a2) (w 0x2a1c4928e851826 0x247c3418139139e 0x247448a88ab073e 0x2141e084430406)) (q (w 0x33c0768007025e 0x13a407a80fb0066 0x344082801909ca 0x24bc4b780ea818b) (w 0xd6c18b8798818f 0x5fe2f981f3053a 0x226c4ac831716e9 0x7d464a85a902fe)))) (q (q (q (w 0x54c56f80830432 0x5fc09c8cb882ff 0x30cc01180c70a42 0x10645138a850da6) (w 0x263c06486af0d66 0x148409c88bc818f 0x106402b417f915a 0x3140bf80c9018e)) (q (w 0xf042218203095a 0x3ec01980cf010a 0x6427284e901ea 0x148465c4057820a) (w 0xe7c18c81391122 0x21402b846b0582 0x3ec01980cf0782 0x6427284e901ea))) (q (q (w 0xb40484057820a 0x13a400c80ed1b9e 0x110c02b81c501ea 0x1d04233402d8066) (w 0x110a019c0d10782 0xf040b880578476 0x641e0858301a2 0x30d200cc4e5005a)) (q (w 0x2bec03483d504c2 0x3b409484e918d2 0x110c00c80b70782 0xb606883c102e2) (w 0x21606883c10a9d 0x4a41ea8c8112fd 0xb6042802d0032 0x10f421f81390ab5)))))) (q (q (q (q (q (w 0x65426784630066 0x13942748575033e 0xb6016801901da 0xb2019c12b0031) (w 0x93a016c0190256 0x2fb4640841301ce 0x2b742ac8e3a810b 0x109c0e28896818b)) (q (w 0x31e01983870962 0x119c43e808512fd 0x3b41e0819506f6 0x10140948033005a) (w 0x6427284e9091e 0xcc02b80c701a2 0x13a40ca8468805b 0x31200cc019005a))) (q (q (w 0x140c252402d8906 0xf7a019c0d109ce 0x344284405781a2 0x316068853a810b) (w 0x2bca063c0d102e1 0x3444e040c981a2 0x39e0688134819f 0x42076c0d10949)) (q (w 0x3444bd401181a2 0x3ee068853c81eb 0x303a09ac0d11899 0x3444e3417181a2) (w 0x30606880c082ff 0x21f20c1c0d11919 0x3446d0419581a2 0x7960688ae8838b)))) (q (q (q (w 0x12f20f5c0d10bf9 0x34430a41ef81a2 0x82e0688ae083e7 0x126a10bc0d11845) (w 0x344768421981a2 0x93e06889ce845b 0x2a12cc0d106a9 0x34422b400b81a2)) (q (w 0x99606882c284c3 0x29a133c0d104d1 0x34400a40a781a2 0x8ae068822a802b) (w 0x151a134c0d105f9 0x79c2cd40d181a2 0xabe5a483a28547 0x212158c63311f1))) (q (q (w 0xb0451785ff0882 0x2e0c00c8b3a856b 0xee41db86de856f 0xee41db80608583) (w 0x144c07e881080c3 0x3f61dc83b70582 0x1e7a161c13911f9 0x67c3f642cb8352)) (q (w 0x2044188c14905fb 0x23e218bc2c10a26 0xdbc62a431d8c6e 0xc8631a88f8863f) (w 0x1c5422984790595 0xee41db8be28597 0xcbc29082c2865f 0xecc07388df065f))))) (q (q (q (q (w 0x39e235829f11b6 0xcbe14f832f11b5 0xcc61db83b508a5 0xc5a17ec2fd1021) (w 0x2294198871314b6 0x237c24888d70d46 0x236c1dc83b7065e 0x236a18bc46b053e)) (q (w 0x22fc1b8829f1c9e 0xcc618e88890076 0x116c10b84230fd9 0x23f419888df0aea) (w 0xedc35188a50272 0x222401d88bf0766 0x23e414f88db063a 0xb044524317862e))) (q (q (w 0x1cac0cf86a31022 0x14a43a888df0fda 0xedc3a785cb0a42 0x236c47e83b90776) (w 0xd3a198c8ed053e 0x8dc19843558276 0x1a8c45288ed10d6 0xb0417e88de8663)) (q (w 0x288451b806103c2 0xe8437886f30dc6 0x8ac186832d051a 0x22941b8833103fe) (w 0x222401d88bf0d46 0xa7c46d88fd063a 0x140446f42fd91da 0x39c2358317065e)))) (q (q (q (w 0x23a2073c13905fa 0x39e07382fd8642 0x20c056815f1021 0x1cac24e87ec862f) (w 0x112407e8213027e 0x229401d88bf0256 0x235c14f88db0d46 0xb0a07ec31d1112)) (q (w 0xeec1db88ed1632 0x1ca456480e711e2 0x229407e88110582 0x3f614f88db0d46) (w 0x1cac09582c11021 0x172c474875102fe 0xeec1db82370c6a 0x1a8c452831d1112))) (q (q (w 0x23e446b829f11b6 0xc5c07e88ed10d6 0xa7c46d83b9076e 0x3f646b86a3114a) (w 0x236c1dc83b702bd 0xc5e35188a5053e 0x1bbc171826f1601 0x204409580b70166)) (q (w 0xc744448083062e 0x1c0a18bc0fd11ae 0xadc1f8817f0312 0x3f418b863511d2) (w 0xc7444488d711f2 0x8bc17040fd81ce 0x22fc09c8a6911fa 0x1cb434381530076)))))))) (q (q (q (q (q (q (q (w 0x1ca438a8e0310d6 0x229414f88db0582 0xedc1da80fd0d46 0xb8617e831d1112) (w 0x296c289813f13d9 0xed446f89750e26 0xa7c46d83b9076e 0x204407388f101fa)) (q (w 0xbf618e888905c2 0x229414f831111b5 0xbf417088110d46 0x144c1658728862f) (w 0xb8440882fd062e 0x236c1dc83b7076a 0x39c47880fd053e 0xee4188851281cf))) (q (q (w 0x1c4c52d82c11022 0x3f4073808308b2 0xa7c46d83b7076a 0xb0a160c6a3114a) (w 0x296c16088df00c2 0x39c04184590e26 0xed414f88db01fa 0x390a030c2b1076e)) (q (w 0x20c0bf40e786de 0x3d451740fd820a 0x10c40c742b1856e 0xb064cc86b7074e) (w 0xfc415b850101d9 0xb0e0ff8c7e81db 0x54604781510319 0x41e03081071b51)))) (q (q (q (w 0x732165c13911a9 0xa0c16541cd8a42 0x632141c451046e 0x93445b42cb9336) (w 0xbf624a8c4a85c3 0xc460a98b0f0315 0x33f218bc12508bd 0x56c00780090336)) (q (w 0x4e44b2431d8242 0x274064826c8643 0x9b6234846109d6 0x8a197cc3915bd) (w 0x18ec44d4331946a 0xdee58e829e86e7 0xe941d182150869 0x3a210ac9990d0e))) (q (q (w 0x6944974399946a 0xebe08d889a8743 0x4ec336807d0a7d 0xdec4e988cf09e6) (w 0x4ec59d80e88277 0x29244fa892f0012 0x68408981a3119e 0x4ee1d781a50332)) (q (w 0x14fc0a482d30615 0x93417083990e7a 0x4ec19980bd0ace 0x65c49787fd13a6) (w 0xebc0d281990342 0x247c00780090346 0x1a4a09dc11306f6 0x233c45b89d30876))))) (q (q (q (q (w 0x44c1d0803b0a7e 0x243e380f1027e 0xebc09d815b06f6 0x44e0ff852681e3) (w 0x4ee2908a151721 0x82068c0d1059d 0x27d40418021865a 0x29c0bf80f3068e)) (q (w 0x34401182cf1642 0xd441b9803b119e 0x2c842708cb0814f 0x29e09180a70896) (w 0x2c7409081130141 0x29c08d889b063a 0x3b8c0808e40814f 0x3463fe891f125e))) (q (q (w 0x256401189f51a39 0x2c7419e86350226 0xc3c42a896312f2 0xec46783510a7e) (w 0x18407880a70fb2 0x1cac50880d10352 0x484467853f05da 0x1ff40a483510076)) (q (w 0xebc1bd891f014e 0x141c27640a785c2 0x3c608b844b01a3 0x247c13984e11219) (w 0xc84053882306f6 0x6dc46786a3116e 0x56e19681b50f5e 0x1a8c45b825b0ba9)))) (q (q (q (w 0xb8644d813912ca 0x29c411837b02b6 0x6dc46781b10fb2 0x233c17082e31b6e) (w 0xdec0d881b70fb2 0x8a0adc0a71046 0x100c01142e19b72 0x9440da85b90f5e)) (q (w 0x29c411800f059e 0xdc401d88cf02b6 0x29c41188b704b6 0x93401d88cf06f6) (w 0x27d437682ca849b 0xd3a185c8230046 0xc2c51a82db19a6 0x96c01d88cf065a))) (q (q (w 0x9441bd80a71046 0xcf44b142db801e 0x233c16d8c670616 0x29c411825b0076) (w 0x3c12887d906f6 0x259432a815b059e 0x9360d881b5049a 0x93444d863b02b5)) (q (w 0x3c658e80f082b7 0xc82126c03b1e39 0x56c41187fd171e 0x247c58e8959014e) (w 0xcc2128c90d06f6 0x226c04b810505c6 0x1adc2a48c450316 0x1ff448f82510e5a)))))) (q (q (q (q (q (w 0x2c741bd88231d12 0x2434053815b0fb2 0x2840928cb08317 0x62e58e80f10316) (w 0x226c71f81391d0d 0x25e413788cf1d12 0x3c43ec824d0316 0xdec053882302b6)) (q (w 0x18411940f1963a 0x62e030867a82b7 0x1c1a119c0610cf9 0x18451d424d80c2) (w 0xb6e030870884a3 0x19d2185c0610ce1 0x18460c437380c2 0xe660308d1c86f7))) (q (q (w 0x7621d0c0611c31 0x18411e41d980c2 0xebe0308420847b 0x53a1d9c0610cd5) (w 0x18421c414f80c2 0xede0308e92876b 0x19ca00ec0610039 0x18402943b980c2)) (q (w 0xeee030862080a7 0x1baa12bc06104ad 0x18408143c980c2 0x18603081b88207) (w 0x5da0a2c1870289 0xec6ab4177861e 0xf6e01d86808373 0x2c820bac00f02e9)))) (q (q (q (w 0x23321efc2b70982 0xfee41087ad0806 0xadc10184cd0269 0x7a209ac01307e2) (w 0x8c40787930532 0x4d609a823083d3 0x80e62a8adf03e1 0xec213880f101a)) (q (w 0x5ac02f813f053e 0x100c101879a8827 0x17c09f829f084e 0x80e01d83dd0826) (w 0x1fac13882371199 0x104c10188a30f3a 0xec033813507ba 0x1eac60989568407))) (q (q (w 0x375416786391bb6 0x29a4035846b1e6a 0x4d414f82030046 0x16402f80650076) (w 0x1d1c31c830880b3 0x265c534897d00ae 0x4fc14f84270026 0x307a035c05f00ca)) (q (w 0x7c445989570536 0x109c31c8adf059e 0x4d414f805f027e 0x16602c806b0046) (w 0x1ae31c8adf1195 0xec14f842700b2 0x131c400405980be 0xec36686331176))))) (q (q (q (q (w 0x8c1ee8dc1053e 0x20c04e80ad015e 0x27601d8135053e 0x1eac40f8a7f0805) (w 0x1ac31c8adf13da 0x3872035c03b00ce 0x12416841f183fe 0x7c403b40498076)) (q (w 0x8a0f8c29f07aa 0xa7c21381f100d6 0x16602c809d026a 0x137a035c09d0f51) (w 0x1ac232849301d2 0x4d414f8427000e 0x1da02cc059013a 0x9a400c834703fe))) (q (q (w 0x109c00980af12fa 0x9b2035c059053e 0x4c13483d307d2 0x6425d409d884e) (w 0x14dc14f8007013a 0x4d414f805900d6 0xa7a02cc6530cb6 0x109c56f806b912e)) (q (w 0x1e6204ec059015e 0x221c44288a11826 0x225a09ac89b1132 0x12c42cc41f18562) (w 0x27614f809d00b2 0xa7c04e81f10a31 0x27602c84270026 0x1aa0f3c1e71575)))) (q (q (q (w 0x27402f8adf00b2 0xfbc3854059884e 0x2eec555405f8442 0x33cc0fe847f000e) (w 0x12b40af409d9d1a 0x12b41c3859683e3 0x16d46c489fe8407 0x5a40ae80668443)) (q (w 0x2ac534860e84d3 0x46c450406580ca 0xaf4186406580ca 0x141401140ab83fe) (w 0x1a8c18784a30156 0x4cc3ef40ab8b22 0x13cc283832d0e36 0x130c0bc822b04a2))) (q (q (w 0x57c239846f0046 0x9145cd85051eae 0x257c2da80ab0f6a 0x22f4187894b0b22) (w 0x20a43518d89124a 0x4842a040ab9226 0x48636080228237 0x20b2099c12d02e1)) (q (w 0x18c41c94171883e 0x4e412481ed05ca 0x74c1e883c103ae 0x1cbc082831082f3) (w 0x92a0f6cd8b147e 0x18ec44582458196 0x9260e983bd03ae 0x75c124824502f1))))))) (q (q (q (q (q (q (w 0x1a820bcc1d3077a 0x2c840fa8083020a 0xefc1e08c7f15be 0x9161de80cb0046) (w 0xd7c35081051489 0x1cbc539824503ea 0x32c011822f1b16 0x9160eb81d3077a)) (q (w 0x5e2124c63311f5 0x5e612288310d4e 0x28fc0f683710175 0x28b442183191116) (w 0x8bc41a8139053e 0x18e435181d302f2 0x23ea0bcc1790e76 0x5e20e9c73b0c6a))) (q (q (w 0x7b62cf8cf3002e 0x1744178840700a1 0x1bc439883a5074e 0x38e0718c66848b) (w 0x92e1468c290dcd 0x228a136c3c90e79 0x1a52138c8c502a6 0x263c04982b186e6)) (q (w 0x472167c15113c6 0xbc3e7411d822e 0xf3c1cd864085cb 0x5fc01982b68613) (w 0x13bc26084f08067 0xc4674287a6861b 0x8a18cc4790e69 0x894116435f9556)))) (q (q (q (w 0x1462112c2890516 0x23320b0c4b902c2 0x64275422d8506 0xa2605480228033) (w 0x60e277818309e1 0x1c71383f5180d 0x87411385a48517 0x89e08b81d6843b)) (q (w 0xe4e25c812309d9 0x8a1cdc03b0321 0xdb41d2423f847e 0x101e2d4873e87eb) (w 0x1552209c99d1229 0x6b43cd441f897e 0x109e0d887fa8843 0x72e0e581c904f9))) (q (q (w 0x28d2218c22518cd 0x226a219c11505c6 0x22143f388990996 0x16e40114435911a) (w 0x95c4c88d1f020a 0x22ec400836f0a46 0x251c42e89231266 0x61c31986cd0476)) (q (w 0x38c2184439828a 0x20c036443183fe 0x2e9c08284310b72 0x51402d822b065a) (w 0x262444f443b84ea 0x10ec5278a4d1142 0x4e40bb8a8700ce 0x95a21dc43908a2))))) (q (q (q (q (w 0x24ec3fd892d0a46 0x51403684fb0006 0x72c3578acf144e 0x164426886b30da6) (w 0x92c1d240038046 0xcb41758531049a 0x2ce4296836f01ce 0x223c3f9821b04ae)) (q (w 0x245445588c51246 0x1cc40e58003122e 0x260c51386d30de2 0x25c26886af0d66) (w 0x11440bb843b0046 0x832001c439028a 0x27fa036c08309ba 0x2574065841d07c2))) (q (q (w 0x11440ff806d07aa 0x2dd20e5c15301cf 0x54c4ae8eb5082e 0x296c56780231176) (w 0x8c68f86af144e 0x248c45d81cb0437 0x7b20e5c6330476 0xa1408a8a3f05c6)) (q (w 0x1e6c15e85571a76 0x7fc11588b50676 0x54c3458d89114e 0x1372125c1770826) (w 0x22d43cd8f570106 0x22f40ff85210552 0x293a126c8ad1e22 0x227c74683711c9e)))) (q (q (q (w 0x4545dc42a9949a 0x80c1108d3b050a 0xb2c39c828d013a 0x80e1968451030e) (w 0x4143d683111bbd 0x20c044843109ba 0x16c1158a730406 0x92c12682a903fe)) (q (w 0x5dc0e582750272 0x8860e581388407 0xb2445a833b0841 0x9c40a98d891176) (w 0x22d2125c4510826 0x14d2126c8ad1d06 0x24b4466895d1d92 0x296c282824d0682))) (q (q (w 0x884125818d0d5e 0x5dc1018023012e 0xc2288591030e 0x34ec0ea40038396) (w 0x28d407182e304ca 0x6c049818f020a 0x36c5d3401b83fe 0x6c1bd830b06ae)) (q (w 0x8f437e81cf02e2 0x2a2c5088b3904a2 0x1bc437c89830dc6 0x8ac196891d0746) (w 0x237448b88410b22 0x14ac45583711246 0xd6200dc9250a5e 0xf2c5528025029e)))))) (q (q (q (q (q (w 0x1bc44c189a10dc6 0x2ce41288ec71836 0xa4c14782150e7a 0x25c48e8237154e) (w 0x14ac297801b0046 0x4e449283711312 0x210422881771d16 0x231449188ab122e)) (q (w 0xe0e58003122a 0x86c11d863301cd 0x6e6fb81530c66 0x49450585d90ec9) (w 0x16e40368105025a 0x414072409383fe 0x1e6c071876d0112 0x6c40da834f15f2))) (q (q (w 0x334c19681ff1146 0x3942f387e881cb 0x22d4451822b065a 0x14c1fe83e681cb) (w 0x1bc40848e0319d6 0xd3414c8e0f0e32 0x1f0c29c879b0792 0x3a6c3f481b1036a)) (q (w 0x22f40728023012e 0x22d4788841d0272 0x164445788331146 0x16e2029c0030036) (w 0xdc438e80e5820a 0x16c11580ab065a 0x2ae13a8153030e 0x1e6474a84a30845)))) (q (q (q (w 0x6440ef857d083a 0x4e40558a4d1d1a 0xba055c15308a2 0x1ce41fd833d0376) (w 0x257409c850506e2 0x8c04b8341119a 0x5dc02981530156 0x6c2288591030e)) (q (w 0x1b24115401b8006 0x3940c9402f83fe 0x1e540714053828a 0x6c40da834f0f4a) (w 0x2e44378898300a6 0xdc4115832d19a6 0x18cc7458139124a 0x231445580031246))) (q (q (w 0x39d433040ab8036 0x8c04b82370b02 0x4e449283710156 0x18cc48e88c51156) (w 0xe00d80031246 0x8d200dc59d0941 0x289c38e827f065a 0xdc4072898f0d5e)) (q (w 0x10cc0bc40ab82a6 0x34ec2ab828514e6 0x39615e81ff0456 0xb52073c003096d) (w 0x12541f88ee5019a 0x18cc4ae8eb10a2e 0x37dc366802307aa 0xf5407382c3166e))))) (q (q (q (q (w 0x3b940668b2481cf 0x12440768c7f07e2 0x39e073823a829f 0x26ec042810b0fb9) (w 0x5c6279893311f6 0x31fa0c9c0e70271 0x125407041cb83a2 0x17844c441cf8c5a)) (q (w 0x113c02a42039226 0x6d40dd890b0fe2 0x100c3d182031206 0xdc448880ab0046) (w 0x15b451988c31226 0x64c00181871152 0x2bc0988a68842b 0x86e24f88350263))) (q (q (w 0x125417e844d1069 0x87457c82cc8443 0x2c940c4805f064e 0x141c772839714c6) (w 0x1c7c4568491029e 0x8843cd83c90e7a 0x9bc279821b0046 0x22bc0c382b707e2)) (q (w 0x85445e88a31066 0x75a10dc0e70326 0x4c624f80cb0262 0x106404181f116f9) (w 0x28bc23383d307b2 0x3aa0f8c3f113e2 0x2c8408289bb18ee 0x11ac24a81950886)))) (q (q (q (w 0x13cc0a9818703e2 0x17c1934221856e 0xb3405c818915f2 0xe5c75f821d019a) (w 0x3b40a785071dca 0x9bc1f882b70922 0x1e7472f88c6843b 0x7c4110849511aa)) (q (w 0x13cc0988023043a 0x61c15b83f104de 0x86c0738193042a 0xef406581ce8437) (w 0x61c10d82218786 0x3aa45bd421b842a 0x2c8452d8117023a 0x57c4f184ad0d5e))) (q (q (w 0x109420c8083016a 0x27c451784670302 0x24d205ac3f1056e 0x2c8408289bb0e3a) (w 0x6540428443027a 0x13cc05a846b090e 0xb2a05ac153056e 0x3b94041813d051a)) (q (w 0x2d424880ed0a0e 0x3c445268153056e 0x86c10a819301ce 0x5140338ba6816b) (w 0x2c845dd8226822f 0x20c130815f095a 0x119c1ec81810832 0x61c4f88a2f072e))))))))) (q (q (q (q (q (q (q (q (w 0x231a08ec3f1056e 0x414043871d086e 0x214221813d1642 0x11ac24a8487032a) (w 0x21e15b8023023a 0x10140668bbb0171 0x3b40a78ee5072e 0xfc478880870922)) (q (w 0x2d410a819301ce 0x5ea043c21b030e 0xd9444588ff158e 0x86c04388c1114e) (w 0x37b4043c193042a 0x9bc09840b58272 0x24046f680b987e2 0x2a9c17e85f681cf))) (q (q (w 0x119c1cb80831086 0x9b43d241318046 0x4c423584950ad2 0x9bc10e84f3122a) (w 0x21040c382b707e2 0x8dc01188c5122e 0x37b448e80e70046 0x240405a892506e2)) (q (w 0x21c46288ab0006 0x107a001c0871d16 0x94c122408787aa 0x2a1436985f304f2) (w 0x217423a829b0b7a 0x18cc58e86b31306 0x21c01180971a3e 0x37b46f484b70b22)))) (q (q (q (w 0x21e11d80031bee 0x2a14717840100a1 0x1acc165836d06d6 0xaac23c8a61057e) (w 0x54c10687b313c6 0x14c011405190ba 0x1dc437889831a3e 0x6d447d880106de)) (q (w 0x18cc2c8896300a2 0x21c0018df7096e 0x26b2029cded0476 0x1ecc54184830106) (w 0x14da043c4f31266 0x512029c0530006 0x14c36640b5836a 0x8c055832080a7))) (q (q (w 0x164478e86370682 0x22dc48f895912c6 0x39e0298003121a 0xa44098c2c10e79) (w 0x102c2d1414f8a72 0x7fc0bdcc67146a 0x41408f814e8327 0x135401181ff0326)) (q (w 0x22a445d88ad08ea 0x11d412285f2829f 0x64c153863e8327 0x1bc43b8836d06d6) (w 0x263c3598983150a 0x10c2106c30f0b22 0xd0447780230106 0x54c1878591083a))))) (q (q (q (q (w 0x86e2188022842b 0x834082821512b9 0x23ec488893308ea 0x852106c94710ba) (w 0xed41428d3b022a 0x2ddc59881ff0d86 0x8c14682a10c82 0x193428e84f30c8e)) (q (w 0x174459c84d5086e 0x1acc542847516a6 0x4564c789830e62 0x23843b883710299) (w 0x263c4c186f1022a 0x34ea08ac14f041a 0x17c0ea866f04d6 0x334c17183e30182))) (q (q (w 0x28d44af83690b46 0x2ac2dc8c6701c6 0x135410a802303fe 0x536522815308ea) (w 0xb8c02f809b03a9 0x319c51a84310b46 0x17241a0802303fe 0x414522814d125a)) (q (w 0xc3c2c88187022a 0x53c106803d02a6 0x53609c8912822b 0x1bc43b8821586e2) (w 0x62c36e422791b2 0x2dd40ec80db05ae 0x10c4011829b011a 0x20c00f81051216)))) (q (q (q (w 0x260c37189e3131e 0x83408a883d044e 0x972046c30f029e 0x293c08acb930272) (w 0x17420a7cf1102a6 0x1c543988ce907fe 0x12bc2bd87291442 0xecc11981030e42)) (q (w 0x1034477851d011e 0x43c086895d083a 0x251c42e889f029e 0x54c5198a4f08ea) (w 0x9dc16d408f9e22 0x192c27c864d174e 0x26ec4c1851d0a3e 0x40e0a9898f1726))) (q (q (w 0x174459c80dd06b9 0x260c52d87310af6 0x1c5417d40dd8d5e 0x354153897506d6) (w 0xb3c16d83e101b6 0x13f427c84ef0df6 0x13cc32386430c96 0x147408181050c6e)) (q (w 0x35623a840d0a3e 0xf84510839d09e1 0x3542e886b10e62 0x1074206851f01ba) (w 0x20bc08181051132 0x11d404786371126 0x2345278a331e22 0xcf409885d0811b)))))) (q (q (q (q (q (w 0x23e49187cd19be 0x17c0ea85d914e9 0x20c19685a305c6 0x47c2188c67146a) (w 0x23e46e81ff011e 0x7fc047810502f5 0x3a2c22284d50046 0x2344808923122a)) (q (w 0x23607380530006 0x23e19681db0a71 0x15c43cd81b5022d 0x2340738139011e) (w 0x47c179408f80a6 0xc4c53a83e10a72 0x23c0118f030536 0x22d420e80e7030e))) (q (q (w 0x3441a7408f811a 0x28d42d18cd307de 0x3460ff8c6701c6 0x1e6c27880b517b9) (w 0x1154701847907c2 0xa6c00e87190e5a 0x41406880231e06 0x20cc45a841d011e)) (q (w 0xc0738187115e 0x19a047c053011a 0x16d43b88b9f082a 0x7fc055813914e6) (w 0x54c029808d01ce 0x109c3eb40ab811e 0x381c4ae833d06de 0x2ac01183410eaa)))) (q (q (q (w 0x39c2c889830de2 0x23c1878053011a 0x20c08284308157 0x347c4f1898f0046) (w 0x8a047c08f0156 0x41411b80ab81a2 0x260c371898f06b2 0x242c10a87710de2)) (q (w 0x23c46c88a90ada 0x2340738003030e 0xa341d4408f80a6 0x210c1b885cf1a76) (w 0x4e4092812d124a 0x248c45581ff01a2 0x32bc33040b5923a 0x1ec3b481450c92))) (q (q (w 0x25c11b801d0602 0x247405a80230536 0x245c48088ab1246 0xc073808f1082) (w 0x200203dc053011a 0x6ec0da813d0fc6 0x1f72047c9830de2 0x14404783150376)) (q (w 0x2282028ca33113e 0x15f43f381391096 0x3c4420e80510c6e 0x1ec0c88e8b1466) (w 0x14c2c880e7011a 0x20c082818280a3 0x8c235820f1376 0x13cc4ac80b903e2))))) (q (q (q (q (w 0x96c49782b707e2 0x1ee1878591116e 0xe5c3cd80a31069 0x1354235848308ce) (w 0xfc413780b90046 0x1d52046c8bb115a 0x8c75a829b007e 0x1dc41b6836b0172)) (q (w 0x1acc4c186d30de2 0x21744a3830f0b22 0x3f44f1403f91f6 0x1ec046803f1322) (w 0x61c001805300a2 0x1740c287f4807f 0xcbc1b4836f1a4a 0x13640418c5515be))) (q (q (w 0x24b4127820f046e 0xa6c26a80f501d6 0x1c0c011846b0786 0xfc413780b903e2) (w 0x2340a9803f056e 0xc2c8818700f6 0xfe028830f00a6 0x20c03dc20f0045)) (q (w 0x22dc4ac80ed0172 0xfaa046c30f0b22 0xa6c53a81f5020a 0x20c01185390e02) (w 0xadc07680b90a0e 0x2d609c896a811f 0x10c475a40d186e2 0x263c1ac8083020a)))) (q (q (q (w 0x1bc44c186e313c6 0x54c47d80d10ee2 0xa6c19e82ca81a3 0x141c041802300aa) (w 0x34415b80ed0172 0xfc046808f02a6 0xfe02880530006 0x119c3d280a31085)) (q (w 0x13542358483072e 0x1d4c64940558046 0x20c063801d145e 0x15448a80ed0a02) (w 0x2e4011829b046e 0x9bc3818577123a 0x248c48f82b707e2 0x210448b88dd1156))) (q (q (w 0x14c0018187007e 0x3c097401d80a2 0xa2c0bf8033065e 0xb1c3cc40338152) (w 0x21c54186370106 0x293c2798bff1e3a 0x13540b8889e807f 0x8c08e846b0912)) (q (w 0x61c527803f0066 0x54c15b8bff1e3a 0x4e4746403f9d16 0x20c09e873900ab) (w 0xadc01f80ed0a0e 0x14c0018e8b1e22 0x2332001c01d00a2 0x1644187805b0682))))))) (q (q (q (q (q (q (w 0x230c52688a3118a 0x2e5200ec00300a6 0x5fc23388c7020a 0x2334107808301da) (w 0x164415b83f109e6 0x2314029805b061e 0x7400188a304e2 0x10c2001c003149a)) (q (w 0x159a00dc1ff0036 0xeea00ec46d0a5e 0xcd433f803f8772 0x30a452a4051803a) (w 0x14e19c833503ee 0x284400e80610775 0x1b1c0298b910df2 0x42408383730316))) (q (q (w 0x14435a405386e2 0x1b0c0ee896a80c3 0x64a046c2bd0ca6 0x107c011408f8ebe) (w 0x1bc41fa808e8147 0xf545e380c4811f 0x24c75a86ba8153 0x20042f281430c0e)) (q (w 0x31e0c3863312d6 0xc6fb80a900ce 0x194c2ae40a98a36 0xfe2068c3d1079e) (w 0x50c12b8ed50196 0x2174499880107da 0x35631984b7128e 0x11d4062839112d5)))) (q (q (q (w 0x354499895d1002 0x37dc31984b7163a 0x34428d83d50152 0x2572054c23b0006) (w 0x2f1a062c9110b66 0x14d447f40d187aa 0x35645388fb11c2 0xebc06ec0cb0045)) (q (w 0x24cc4ae896b07da 0xf543198b1d128e 0x3ec068823b1bee 0xc054854301aa) (w 0x194c00140a98a36 0x31c79d893281a3 0x37dc06880670c66 0xaf404d802a818f))) (q (q (w 0xae0388b370196 0x383402880250561 0x1b5c35b8b91018a 0x193c3c5814b1332) (w 0xa3c2ff85cd0cd2 0x25c553828d0526 0x11c01580231d6a 0x70c5bb85170eca)) (q (w 0x159c279846b08ee 0x251c25b830f0aca 0x18cc4b5837110ba 0x482012c3d50ca6) (w 0xcb414686070d86 0x28dc5c88bcd0cce 0x1cf439989990d0e 0x25ac1b8895d004a))))) (q (q (q (q (w 0xd1a012c6530c66 0x41400d402b89d2 0x266435b808d031e 0x146420c84590e32) (w 0x4fc1f0806d0056 0x61c04980cb03fe 0x1cc40288b9080db 0x11ac22a8a570de2)) (q (w 0x6b43ee804501a6 0x58c031805d0832 0x602022c85d128e 0x5840e1842b035a) (w 0x14c0c7405d8eca 0x26b439e814b0d6e 0x6b43ee83b90ad2 0x30a433f83a108e2))) (q (q (w 0x86403c801105d2 0x114258851500ae 0xa3c5ec805d008e 0x2a9c28b828d0526) (w 0x8c75a80971cea 0xdc4012852f00da 0x251c42e893312d6 0xc3c2c88633096e)) (q (w 0x37dc1ea8b370ca6 0x29a40348aaa804b 0x2a401280c6808b 0xf545e382490006) (w 0x268413c40258476 0x3ad404b829b011e 0x244445d893312c6 0x107c319802310ba)))) (q (q (q (w 0x8ec01283d50b22 0xb6c27a83ba804b 0x1b32023c01d1672 0xc5c3b24025804a) (w 0xc02c83d510e6 0xc5c0e840538476 0x176439805918fe 0x96012863300a5)) (q (w 0x96012829f0005 0xe1c02e81891641 0x394011405380b2 0x6d41c7880080b3) (w 0x3ad404b8e750a2e 0x25ac1b8806d0046 0x61c5e3820b0ca6 0x22ec47d84b707aa))) (q (q (w 0x194c4b540638c66 0x25c14d8aa706e2 0x258c20f80231d6a 0x18cc25b88bb00c6) (w 0x1b34012800307aa 0x172012c003053e 0xf5400181870442 0xa7c0128537004a)) (q (w 0xc14f823b0006 0x9629184c48007 0x276a031c00300ed 0x54c14a406d8006) (w 0xca416e822480e3 0x8c09681fd19e6 0x23603180b480f3 0x2342fa80630271)))))) (q (q (q (q (q (w 0x61c002408d8006 0x24e24f8022800b 0x26f204dc063053d 0xa92054c3711c9e) (w 0x9cc3d540b58d7e 0xb943fc833d036a 0x5428385730846 0x6d43fc40c591d6)) (q (w 0x173c15f8b8b0f56 0x107401e80c512f2 0x18d448d837108a2 0x20c057807a818b) (w 0xfa41f980b50e76 0x1ee48d84910b0a 0x349c143806918d1 0x1eac0118bef093e))) (q (q (w 0xea414682ab0536 0x138403d89790b9e 0x2a472780c51212 0x1431a88eb1236) (w 0xdc4187865f00fe 0x234001806d00e2 0x123405a400580c6 0x144bf40638922)) (q (w 0x1c7a002c09b0006 0x296c398850f0202 0x1a629086af1306 0x1b60428ad900ad) (w 0xca416e81f90181 0x1479b4071864a 0x49405040038006 0x1ee01d823a800b)))) (q (q (q (w 0x10747968b9f0565 0x18dc5198f1d1d16 0x23601d81770322 0x228474d81bf03c5) (w 0x15f444c87e70272 0x1ec046888f111a 0x1ec14f408d8076 0x1fc2046c08d0137)) (q (w 0x452050c90b03c2 0x3a52054c42908ea 0x25743ee82f9035e 0x3c7479680a90216) (w 0x18dc5198f111d16 0x23401d842902ee 0x2be29080548153 0x22441cd803b1bbe))) (q (q (w 0xec442888d111e 0x8cc06d835a816b 0x1cc41438047045e 0x20c00f82b90d0e) (w 0x5443cc872d1442 0x1a419d8b231eae 0x8c09c88a10a42 0x227c44c8341083a)) (q (w 0x22442c880b5020a 0x1a2c446888f011a 0x2a441788851126 0x7e04d807b0076) (w 0x30cc023c1d70395 0x83c20c80230efe 0x20c256844b02be 0x5fc590888f1132))))) (q (q (q (q (w 0x164408283f1053e 0x2214445807b003e 0x2bc2b2408d8076 0x2a615b84f30076) (w 0x226402ac1e100a9 0x2a421485510fce 0x289c52d8a370e62 0x223c4c786af1306)) (q (w 0x1ec00f808d053e 0x263a046c03b110a 0x1adc34380230762 0x2a4043873d0066) (w 0xfc415b81870abe 0x64431b89631d16 0x28dc02a40338076 0x152c3578a2714b6))) (q (q (w 0x10a40db85071d2a 0x5dc79681910066 0x61c01d86371d16 0x1ec04d82b7011a) (w 0x7e01d8f11003e 0x13340ca82b50a15 0xadc5408b21148a 0xf341de80ce8067)) (q (w 0x289c05040558786 0x2c0a043ca3714b6 0x32bc1a481f50b52 0x7c4bf408d84f6) (w 0x64036401f8076 0x6602b83e9010a 0x15e48080871225 0x1e6c45e8e3b116d)))) (q (q (q (w 0x15c454406d9156 0xa740458e5c80af 0x7c09b4085812a 0x2560f0891a810f) (w 0xaec01d81e7040d 0x28611782370046 0x8a054c1d70f11 0x9d405e40af8162)) (q (w 0x2d613a82468163 0x8a05ec2430045 0x29401140c183fe 0x2de05b8022814b) (w 0x298a062c2410045 0x9d454a40c784ea 0x33e13a8b248197 0x8a068c2751601))) (q (q (w 0x9d410240d398d2 0x36e13a8c8081ab 0x8a072cc6b0045 0x333401140e79a1a) (w 0x3d6669802281d7 0x8a07dcd270045 0x360401140fd9a76 0x40e6d580228203)) (q (w 0x8a085cdc50045 0x9d410f410d8af2 0x45613a8382821f 0x8a08bc4490045) (w 0x80401140f781ee 0x4860f68022823b 0x8a020c0410045 0x964011404b8096)))))))) (q (q (q (q (q (q (w 0x4c613a8396825f 0xcfa09ec27504cd 0x33bc011414584ea 0xc601880228297) (w 0x3820a7c22b0045 0x161c01140e184ea 0x54e1c5802282a3 0x8a06fc0df0045)) (q (w 0x9d418e415f8426 0x44e089802282c3 0x8a024c0490045 0x9d40f4406580ca) (w 0x27604e802282c7 0x8a071c0e30045 0x9d410e402f805e 0x5de1eb802282e3))) (q (q (w 0x3ae20bdc275039d 0x6c011418384ea 0x11602280228037 0x8a0c2cd930045) (w 0x2e4011407180e2 0xec04388988047 0xec11d81388173 0x1f9c0dc8390830f)) (q (w 0x159a0c4c03b033a 0x3e47208b291c66 0x1ba4354872b1422 0x28405f83590836) (w 0x68c3e08893112e 0x1f9c0a4853306ee 0x22840c4889b033a 0x7c40588910172)))) (q (q (q (w 0x286043803b110a 0x163a05fc4f3056d 0x1cf439887330d0e 0x223c05080bf1652) (w 0x22140c388a10136 0x202c0ce87e71122 0x2e401d8087003e 0x148c5ad8d168143)) (q (w 0x11dc04d888f0292 0x1e6405c80a1111a 0x22440ce81a70fce 0xec04388851016) (w 0x14a41ca409b803e 0x21c16240a18292 0x7e01d801f0136 0x62043c22f0821))) (q (q (w 0xd4c15b40198a4a 0x7c00181368137 0x2fe00f80028173 0x35cc07cc29f05ed) (w 0x61e0cf8282826f 0x62600f80031355 0x25fc04980e91329 0x62e095821a81d3)) (q (w 0x3a41ea80a30475 0x2e4029880a8323 0x64402a880b0046 0x2e400f800301d2) (w 0xa7c154888e8327 0x64444281958272 0x2dc0c580b9003e 0x4ba074c0e90326))))) (q (q (q (q (w 0x1d43d2412f82a2 0x30426b4075923a 0x1e64241813482a3 0x4d605c889b003e) (w 0x3ea011c29f0045 0xe7c5c587990832 0x22842e781df00d6 0x15f43f381430272)) (q (w 0x221444d8899112e 0x2e4074801f110e 0xaac2e7860080d7 0x223c3cc88a10a52) (w 0x202c14f81a90272 0x22643f3889700d6 0x221c442889b0afa 0x1ae07480b9003e))) (q (q (w 0x4ac0a981ef0d79 0x1dc0c480e509c2 0x1ae074806b0126 0x2e400f80031015) (w 0x193c043860081cb 0x223c2e781490a52 0x8ec09c829f1142 0x1f9c1b7889901ca)) (q (w 0x221c442889b0afa 0x21e07480b9003e 0x399a0a1c3d50145 0xea414685df0512) (w 0x4e441483e506e2 0x209c40688230286 0x16c060801f0006 0xb820a9c06b010e)))) (q (q (q (w 0xb4414b80f50816 0x11406280fb0092 0x2dc177835f1cce 0x7c04380c102a6) (w 0xaa2022c06b01d2 0x12605c8885003e 0xa943f384190845 0x228402484910afa)) (q (w 0x2dc14f8139111e 0x221c442823b01ca 0x12602280b9003e 0x1ae00f80031b81) (w 0x3dc00881bd025d 0x13840694011808a 0x12c0e3408786ca 0x4ac4f684a902be))) (q (q (w 0x18c0438011016e 0x11409c801f0126 0x12403b8189016e 0x440a880488023) (w 0x4602480110046 0xa2011c01f1e6d 0x122c62a40458232 0x138c17f813f02ba)) (q (w 0xa6c11b84e10256 0x62405c897913b6 0x25fc011807f00ee 0x10b457640238022) (w 0x67c0c0899f0072 0x31d414f81730332 0x49c05983890c5e 0x1dc01180070012)))))) (q (q (q (w 0x71a011c97f0312 0x18c24a84870032 0xbfc05686bd02ba 0x13840958a4509c6) (w 0x2e400f80770272 0x660c4897f0046 0x25fc00c80b30265 0x4c402340198312)) (q (w 0x135423589b31c4e 0x8e1f888231026 0x33c063868907d5 0x3b40648d11090a) (w 0xadc27080231032 0x204c413863307e2 0x348c29a40239016 0x18cc02981391052))) (q (w 0x203c40988271016 0x7c0018019101a 0x14c0b840398172 0x8c01c88190c66) (w 0x2e440580190022 0xc409880f104e 0x23803e 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,12886425631),(2,1035941176275001458),(5,98967590600871),(8,13893058606),(10,72846267147486191104311410),(12,15436734650),(13,4685746705961524276667521967218734),(14,1585335794821357645),(15,1581242),(16,6826047444147654483982),(17,13893058718),(18,29319808766378283138105373),(20,130872972157190267312922638),(21,7785422317698141175923),(22,37783101309056312618123281),(23,4888632700813504772411410327945262),(24,102813934747694),(25,8892371098201121751190),(29,1581239),(30,121510666289266),(31,1010265462141132823406800633881),(32,1085462628623540270),(33,1135039062525976672),(34,1072111388244140389267358998542),(38,927820696128970767),(39,4169401058206027399182),(40,479138343840596640478417246265181223534617),(42,16108019907),(43,126039814835736222025089102),(44,72846303865313607325466670),(45,127005874454574),(46,8523413695980014944439),(47,1022417732740636786),(48,32154429981206925804014531940548238101941433204770),(50,9297875170711846223918),(51,1135012671697158205),(52,10589106706979375243290),(53,12483543155),(54,871585958838962477530587340858),(55,11142189240628413808657),(56,6789226072424991047726),(57,1080990919330226291),(58,911189760684434184926466359361),(59,1884275),(60,824236806195003438),(61,1581171),(62,102816686727315),(63,1884266),(64,8458787380978076171463203540525082),(66,11142342383908612857873),(70,61151262878699353175269125449089949710),(71,68457675951880885720917222854052151330),(72,981898531508961418),(74,63145348291002233390087599847960436765),(77,8523418195731351330930),(78,9297996756905662234670),(79,824246152782291087),(80,309519165923762284773637578781),(81,72544072590555586944196654),(82,87420906364974),(83,131952066846832),(84,8855477593556934279302),(85,4868350301183712488251685321195566),(87,87420772081710),(88,7600707155339020124207),(90,94569476735023),(92,1523767),(93,100615448510528),(94,102815813951534),(95,1523743),(96,127005875298350),(97,3579082724901046591502),(100,123709622419650),(101,7084382987553854324783),(103,62871780463811778883747887),(104,8486326530504804843567),(106,8523413684433464639535),(109,8523413689381266964527),(110,1040455772025577518),(111,12550660142),(112,932352335853781039),(113,1040432131384459310),(114,12483739806),(115,8892141388778313203742),(117,7084265876919165648942),(118,127008694198414),(119,6752256015937081335950),(120,131956496031856),(121,116010826260627),(124,9298167906335214772254),(126,96768164454446),(127,623989487689438337708596133935),(128,58639691477374792870477870),(129,1085460978416599086),(131,15089589791725851959306),(133,1040432681274564654),(134,6752310054733757136926),(135,1035930730914537519),(137,8523220008206661992494),(138,8486344547652093501487),(139,824246153319112750),(141,1035928530280669298),(142,127008760717358),(144,6752310065730753216558),(154,9298239979326979309665),(155,343041847445118185660863488057382273515550),(156,2072690),(157,37782510941179012280967224),(158,8523413689381267243055),(160,107212048482320),(161,8855477589161370607662),(162,460549965783360681701099823130),(165,87421510279214),(166,113258020094030),(167,8892371076209278074926),(170,37782879876059936313393181),(171,37782879822009044203593745),(173,264949393471234821048244518918),(175,716158662482157614),(176,7600882804521855770671),(177,747773819030611631568526229518),(179,8080538682834816122944),(183,32341680553021941620269073),(186,4462669911486872341406305186078859),(187,72544035516921800599281710),(188,94018043199622),(189,1085481322737287215),(191,127007485771918),(192,123159866613912),(193,127006680727599),(194,62266173711751757956251694),(195,37388431997794050872764018566971744303),(196,15436562590),(202,8265006136213543280694),(217,132506251886616),(226,842273747646120104),(230,37782510941178463129034769),(232,873790146729820294),(233,1035935126477947014),(234,873796743799586950),(242,121510129402006),(245,1040445324047597707),(249,1013423729303273619),(251,10847144912192706764806),(253,13577312604387052888081),(257,623987673857604203093976162364),(260,12765583798203610259485),(267,1013431425616593053),(269,1040432129304018990),(276,126456119107681),(278,475416127398818515905950474287),(280,1884379),(285,1491059),(287,102815948431406),(298,11585361481450796834863),(302,1135030266030391389),(303,991347),(305,11142342363015744405542),(308,9298023791699646570557),(320,8117414163180929843339),(321,3894608915651711632163347192307759),(331,1040455771018895529),(335,1794162),(337,9298244507116064080044),(340,76170591641857850006265910),(342,827020117424715826828330106894),(343,1012731670813146649329471389730),(347,15503917263),(364,37783101309053562094215197),(366,100617462112370),(371,8043618171438351753274),(374,129361814882671981649944602),(378,14020966716625669070901),(383,932332544376094859),(385,981871590654828571),(386,103916131229846),(388,15101091960),(390,981893580485443699),(393,2914918868504595914774),(396,2292177231887023076820097089806350),(397,8043645193034236928064),(399,2398342468351354445850),(408,1040432131183132718),(409,1080987069696835665),(417,8855364976076176875535),(418,13960241230),(419,7785363769252576936051),(421,104881067035475740862144538),(422,1441187618644942865),(426,977386684672278696),(430,34458075608697675058839570),(432,12550856768),(442,569518309140674933807521472571),(448,927784408151613483),(450,711652310518538270),(452,932332544376094855),(454,2398346971951317467174),(457,120411020058771),(460,155186539809358292502740654338078587346978),(468,37783396483989135304392752),(469,8486484144393913065499),(470,7158178974346951868550),(471,309519165923802827066224107567),(475,15052993577442286829597),(477,123323420671525002857349199),(482,8892393619499001807056),(483,16979525722),(484,130869909614858166656557073),(490,1859699),(493,7158160946752088260742),(494,1080969473349263407),(495,8523377660582100615283),(498,1080950780377014302),(515,70424098393610355521101871),(516,326708294806552993308968402850947722125371),(519,100617260425262),(538,594273485399701221676507996214),(547,986388934379659398),(557,1135039612752502985),(573,8265123215508995792923),(574,102816619479187),(576,76468727536724445403504669),(581,1035913680564756539),(587,8523233532200489115763),(588,539789010548616072404778049552),(592,6863013045421294633075),(601,123707273240633),(603,13825368142),(618,4464621025927287545903),(621,856720401243413320762238025787),(624,113811735601266),(625,716152614362857526),(651,9664618512),(667,131956899176563),(668,837753097937174585),(671,8855301948774091194429),(678,7600923335263932358715),(681,41875550200192758055314381945004490768),(688,1135009369000632363),(689,65287528696793287098974222),(693,264946674421302480245042307089),(702,123707273224246),(713,981870488727281691),(718,927828394523099279),(721,1080990919330046118),(730,1135026961186938955),(735,1585320401255915597),(768,4612172457769041354800),(775,16913318012),(776,8855365002463449587776),(785,711652308370792478),(800,1769667),(822,3579082729848245289008),(831,15089887040847405711394),(838,8855477611151603597358),(844,3318039),(849,1532018),(850,3318043),(852,3514653),(853,1292601819042373720),(859,3547423),(866,3186983),(869,3350823),(870,12885844032),(875,3547439),(881,3383611),(882,932345738851205255),(883,1040432681274703918),(890,1859771),(911,1585335794821455960),(917,3514715),(922,264946674421302480245042307086),(930,87420772114478),(934,34458075586179676921987090),(939,1080944184179867760),(949,3383667),(951,37783101309046415268732945),(954,1040432130646196270),(961,4612208489316651565116),(976,108864201736338),(1009,1441187618846343197),(1027,11806461178467112427545),(1099,15436529779),(1156,15436726350),(1212,16108011632),(1215,1884342),(1217,3383583),(1220,4612231007314788229180),(1226,15436873824),(1228,3547457),(1232,3383599),(1261,15436562490),(1270,100615985512590),(1272,1040451374650351820),(1285,2398346971950243561486),(1288,3514721),(1296,3383643),(1303,127007553347786),(1304,94907429095759373452927002),(1307,3416445),(1311,824241204979908742),(1314,1597590),(1322,2398346971951317434382),(1323,3383631),(1338,2398328957551734079502),(1346,3481969),(1347,1135030266030686301),(1355,4612208486566060326968),(1358,2398346977999235465242),(1363,2398346971951317467150),(1364,8265127720761850642528),(1403,100615380688935),(1404,105565532823704),(1422,16107069552),(1431,1585386373430124623),(1435,1085494518957400233),(1436,1585333595798102089),(1439,1558330689396105298),(1446,100953275647418391828496463),(1449,1585329197751697487),(1461,226505905635416),(1468,157240296464398),(1470,8265096223605025980599),(1477,4612172457219889520669),(1480,1441220604597854264),(1486,981886983818403975),(1507,132506655146185),(1510,1441220604597854256),(1514,842273746773524627),(1523,1441220604597829685),(1524,1945599024791339022),(1526,127558852821199),(1532,103916131229862),(1537,1441187618846277661),(1538,37782510941179012280967216),(1550,117269494144196338226946082),(1556,122105197422654854925770786),(1560,309514329630133965006056054801),(1578,2398346977998698528794),(1583,1035943376841785478),(1585,1008925627771322553),(1586,66499000698578074529382538),(1593,1008859097048932395),(1596,1008926719497068587),(1599,127008761307302),(1617,11806479192865622056977),(1622,927828394320977935),(1639,842260551761551502),(1653,12322906976431257542670),(1656,824246152782233734),(1658,1585320401054588945),(1660,109412078534791),(1703,8855364996965891448886),(1706,4612208486566060294173),(1710,9298086833846011830353),(1733,13087727775),(1746,981870489063325789),(1760,10604142622),(1771,8265123242997524987979),(1779,837769589873303595),(1780,15033327712),(1793,12322780866295170981919),(1795,1441214007528095791),(1797,2914801762269296582678),(1798,1288072927291629590),(1816,7708172341677700124820318760296474),(1824,12765583798204147130397),(1840,1771099121151404851217),(1850,2914878330610391531537),(1853,7600923328665922953231),(1858,9298140877039728304144),(1869,37782879876059934434238478),(1873,8043708243427744768027),(1892,1135026959979126877),(1906,8892371094902654230704),(1907,102262634831915),(1917,1080966172666880043),(1947,15436611648),(1949,1134992876058189917),(1962,864741161536413760)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577827 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x65201cc1390551 0x2e400f88850476 0x3cc25a8c62808f 0x2f1c02e84f107be) (w 0xfc415b812b00e6 0x641ea863311f6 0x28fa024c023008e 0x13840f5817f0166)) (q (w 0x11c024804b8256 0x36a023c0230032 0x1404059809b0096 0x4431982b701da) (w 0x12602380230032 0xc7a029c5370095 0x3b944008593051a 0x23ec1ea805d033e))) (q (q (w 0x3b9c029804b0922 0x12445d889f11a6 0x4405c801f008e 0xd12008c0230032) (w 0x6622880e10926 0x8e00f8003101d 0xf5441380a30451 0x39400f80031032)) (q (w 0x11c26a8826808f 0x2054411881908ea 0x4400f80230006 0x11e14f88168047) (w 0x4e44148371026d 0x205441188191042 0x7c05f880d101e 0x12da011c0230022)))) (q (q (q (w 0x29c27983e1009e 0x128404184ed09e2 0x4ac060821b068e 0x8c11d801102ee) (w 0x4d40cd84348093 0x8c00880b91142 0x1260248de88097 0x1e640cd84810fcd)) (q (w 0x379c44c804b00de 0x221431c808f1342 0xa6c4468023105e 0x440248d4f09aa) (w 0x2e444d801f110e 0x20c07784a0809f 0x3b9c131827903ea 0x217414d808f1342))) (q (q (w 0x18cc36686391176 0x44024801f096e 0x13e02780230256 0x14e00883811151) (w 0x3a8c029854d18a9 0x14e008801f1152 0x2fa2031cb2f1699 0x136c454406f8052)) (q (w 0x28442768b53095a 0x1bc437c84f31442 0x2a1c0338e070cda 0x21e14d8011003e) (w 0x20c04f83dd0051 0x13c58e408f8256 0xdc463c8aa6809f 0x27b40418653126a))))) (q (q (q (q (w 0x7c46388ad1552 0x1ba049c0b91122 0x240c19987a70116 0x315204dc92f0536) (w 0x1fd423d836f18e6 0xc341f0809a8147 0x24c05181610336 0x4ac31c892b092e)) (q (w 0x2e44488011115a 0x7c463829b0046 0x126024804f125e 0x3ac0af807919e1) (w 0x4ac008805b000a 0x13e05c801f110e 0x3ac4f6807902cd 0x4402d8049000a))) (q (q (w 0x8c05c801f110e 0x1cc45108e408127 0xc6c62f8b53095a 0x1fac04988c5173a) (w 0x1407589ed009e 0x230c45180230256 0x7c443805b0022 0xe2002c0490172)) (q (w 0xa7c4478885003e 0x12409c804a8073 0x13e05780788097 0x28fc2568b3f022d) (w 0x13c03cc12b18be 0x14845a987311442 0x4445488bd1156 0x2d4c48040938236)))) (q (q (q (w 0xbb43958a1100f2 0x57c134813f150e 0x4400f8a3f022e 0xcb454e409b8256) (w 0x40409f82d306e2 0x1c0a5840f013a 0xa7c09c80930136 0x12c6c580050236)) (q (w 0x28fa002c0230092 0x44c10d80af0e8a 0x124025812b000a 0x1d140ea40058046) (w 0x24e10d8331015e 0x66c1ee8e7b0e69 0xa7c462809b8506 0x228c4618611119a))) (q (q (w 0x53204ec011003e 0x22a4482890b075e 0x301403a40a38022 0x1cf43b482ad00da) (w 0x154c04580290e32 0x11d409c80870336 0x12c095829f0146 0x8c00f809d0536)) (q (w 0x160248011000a 0x228a025c099032d 0x7c00888c30136 0x4ac049406d919a) (w 0x2884003807880eb 0x159c19687310202 0x82203cc5210276 0x27b43fe813f0696)))))) (q (q (q (q (q (w 0x1e419980a50336 0x4e420e896506e2 0x23cc095829f123e 0x7c467890d014e) (w 0x2e444d8023116e 0x144ac80110092 0x8c05388f300ea 0x1e605c80051136)) (q (w 0xccc1ee83430e69 0x107401287fd0336 0xa7c48f89591df6 0x243445b801f119e) (w 0x8c00280490022 0x5ac025400580f2 0x2e2c20487f48097 0x24d449680431bae))) (q (q (w 0xa7c49789150272 0x4400f88c7115a 0x1602480050046 0x7d437182550645) (w 0xe641c686f1065a 0x8e11b829b1c0e 0x362c1ed81730295 0x1263b784988087)) (q (w 0x45c024813900c9 0x6a40cf807f0086 0x3cdc4bc89db0236 0x4400f897f1212) (w 0x8c40c48077000a 0x4c00b81d28093 0x67c29f4065801a 0x140cf818880f3)))) (q (q (q (w 0x18d404287b2810f 0xd5c57b8a54810b 0x2143d583ab0116 0x381c37889a10dc6) (w 0xa6c0d480870916 0x25e44ed812b053e 0x7c03b89091e6e 0x6240248011000a)) (q (w 0x1c6422a404992fe 0x1e6c23c808b0052 0x21614d80111152 0xa341b883e50751) (w 0x4e405480fd1052 0x2ac092812d0182 0x208c406880f0c66 0x1405c88271016))) (q (q (w 0x21e024801f0006 0x226444780a11141 0x1f9c14f813906de 0x22142be888d0476) (w 0x4405c801f110e 0x2660a180488127 0x26404dc11300e9 0x21c02480050126)) (q (w 0x226c07880748127 0x1405c80870126 0xdbc1cc40758092 0x6ec0da86230fc2) (w 0xc643c94087900a 0x208440b8087195a 0x2054319829f0536 0x209c411880d101e))))) (q (q (q (q (w 0x164400280110172 0x1d400f80030092 0x379c0a48c54810f 0x1f9c14f836f111e) (w 0x22142be823b0536 0x24e05c801f110e 0x11e414f806d1189 0x230c36681a90f3a)) (q (w 0x1d40438011003e 0x134046406d800a 0x295c54281a90a2e 0x2f3437886f71342) (w 0x4425b829b12d6 0xf1a046c6331176 0x145c02684790e6a 0x22ec04681a912ba))) (q (q (w 0xa6c0088633096e 0x10740d48084811b 0xa7c09588ab116a 0x21604980111152) (w 0x26600281a9010d 0x295437181f51461 0x300c0a4808b0de2 0x1fec3d6891d06de)) (q (w 0x8c0e4838c813b 0x15aa011c2370536 0xdbc3c887f308f2 0x2e4029809d0046) (w 0xa7c095819f0536 0x2640248591000a 0x24c036808d010a 0x21c03a8049000a)))) (q (q (q (w 0x3bec03c8aa68047 0x233c0d483dd0686 0x7c03a80870046 0x204a002c0050022) (w 0x222c00f80031b16 0x1605c80050047 0x20a41b880f91311 0x2064407880d104e)) (q (w 0x12609c801f0006 0x122029c63300b1 0xc0da88270c66 0x17c08e4049803e) (w 0x39c2ce80fd03aa 0x38c10d83310036 0x3040028011023e 0x12402cc0b91016))) (q (q (w 0x17e0c4801f0006 0x20a40c2801b0271 0x441d38b91051a 0x30400f880f101a) (w 0x33d200dc0b91016 0x5d43ba406d870a 0x2fe4183810d0502 0x39c10b80e305ba)) (q (w 0x4e414f802f08b6 0x1b440c806b029e 0x188c00d86f91422 0x203c00280c100be) (w 0x1243c98011102a 0xc0c480b91016 0x1cd4023401b803e 0x206423b86331042))))))) (q (q (q (q (q (q (w 0x205440688270362 0x6c14c8011195a 0xc0248793101e 0x26840b1402f803e) (w 0xbc311834d0de2 0x1243c9801b195a 0x4400f8003101e 0xbe02980048037)) (q (w 0x2e4405882700b2 0x11e00f80030312 0x202c413802f0381 0x6c02381890172) (w 0xc0a017c01f0006 0x19fc1db4047853e 0xe8c32583370aca 0xa4c50886f11672))) (q (q (w 0x315437486e3051e 0x6ec40c804706b2 0x208411b8e750f26 0x206c40288270c66) (w 0x1f841b78011102a 0x7c001880d101e 0x8dc02383588093 0x1bc431986e31042)) (q (w 0xbc02486230fc6 0x209c00d87e106de 0x7c001880f101a 0x7c02d88868007) (w 0x7401f401b8172 0x13b40718354803b 0x169c095810b0056 0x8ec06083d5166e)))) (q (q (q (w 0x1403b8003003e 0xbe00f86cc8057 0x12e40c081e518c9 0x111c02583db0726) (w 0xc0d080110256 0x1dc001823b092e 0x11e14c87ac807f 0xdc4024cee71ce9)) (q (w 0x22ec488896b0f66 0x194c01780110c66 0x51201fc02b007e 0x164c400836f0a46) (w 0x18cc25b88bb1246 0xac017804b8022 0x37a4001819b007e 0xa6423b806e80a7))) (q (q (w 0xf8403740598116 0xa6423b8161061a 0x145c025804d0256 0x440178633096e) (w 0xc11d803f0056 0xa017cde900a6 0xa01fc02f0352 0xdbc024404b833e)) (q (w 0x12c01740499002 0x1e6c29c834c805f 0x22c14c80448097 0x44454879b0096) (w 0x1ecc0178048808b 0x18cc45d88d31222 0xfc008801f0056 0xa017c29f0057))))) (q (q (q (q (w 0xac09c403f8336 0x57c02783da8093 0x12e001812b0056 0x13631a837512ad) (w 0x1ecc4b58c311245 0x444848049009a 0x66c4ed801f1e6e 0xc017811b0096)) (q (w 0xd72027c97f0056 0x159c38f80d708e2 0x28440be8e410b7e 0x164c17686a90e56) (w 0x251c4b588011246 0x122c0248a87009a 0x276c0958995009e 0x7c01789091e6e))) (q (q (w 0xc4bf802b0022 0x18d404a87f88093 0x1bcc6d286e3146e 0x2e44300872b0de2) (w 0x4fc196828d05da 0x45c2e680710546 0x1fc02183c50082 0x276c245812b0236)) (q (w 0x4e4307801f1e6e 0xf40cf80150ae6 0xbc01580030022 0x5bc4bf80050092) (w 0x122c09c860f0932 0x276c0d4802f033e 0x12403f89091e6e 0xac0018011003e)))) (q (q (q (w 0xf614c856a802b 0xe601580b90071 0x5401581130095 0x30a020c0390006) (w 0x1e7473d85211eaa 0x230c46388c511aa 0xac09c8011003e 0x10e020802f007e)) (q (w 0x1164cc8ca30089 0x244448983710405 0x732024c0111152 0x22d445e879b083a) (w 0x357401e404b9156 0xf6492895f0f6a 0x136764816f1d09 0x26244918c310f65))) (q (q (w 0x12c01e8371009a 0x24b201ec0110092 0x240c49a87a702ae 0x104021803d115a) (w 0xac09c8011007e 0xac04d403d805e 0x2312020c003007f 0x7c45188c3045a)) (q (w 0x22f2021c02b0022 0x92025c8bb1312 0x200c49285b50ac2 0x248c2c98144804b) (w 0x12402580251312 0x2a1c020804301fe 0x4e4017803d00ce 0xac008801f0072)))))) (q (q (q (q (q (w 0x2040aa4025802a 0x228437886f30a52 0x52425981390746 0xdbc017888f1132) (w 0x2214446857d0fce 0x4405c801f110e 0xbe012802b0006 0x6c46281871199)) (q (w 0x4400f88a31186 0xac00a8025053e 0x67c012401b8006 0xfc00a40398006) (w 0x1d3200ac003005e 0x14340a3842f08e6 0x1e2c71880c919d6 0x189c2b187190e5a))) (q (q (w 0x107404580451cea 0xb9c3cd85391aaa 0x22ac3f488b5117a 0x6c45788bb1152) (w 0x7c09c803900ce 0x69409581a9002a 0xac017829f0022 0x201a01ec0250006)) (q (w 0x24443f880570de6 0x11c04e40118022 0x39d424c87b4807f 0xf4008803f046e) (w 0x6a409581a50366 0x19c00d8025053e 0x1401581390072 0x5400f8003005e)))) (q (q (q (w 0xc05c80228007 0x160d480b08007 0xa008c3510005 0xd8c00140158caa) (w 0x7e0b680028037 0xa011c1690005 0xd9c001402582ca 0x4600881588057)) (q (w 0xa017c65b0005 0x8fc00140398d46 0xfe05e8002807b 0xa020c2df0005) (w 0x333c00140438f42 0x11e5ea8002808b 0xa024c1c50005 0x43c001404b8dea))) (q (q (w 0x13e03e8002809b 0xa029c1150005 0xd84001405788fa 0xc6018800280b7) (w 0xa02fc0df0005 0x1dc01c4003875a 0x1ae11d803880cf 0x1b9a036c52116d5)) (q (w 0x30434685a3052e 0xc6319803080df 0x19c035804b00dd 0x2cdc024812080df) (w 0x30401e803f07aa 0xf6033806b00de 0x1ac01e80310ee9 0x9f2018c03900ce))))) (q (q (q (q (w 0x88c09e403d82b6 0x1b3201fcc7f17da 0x8402740678076 0xa2010c125008e) (w 0xaba023c6b716f2 0x74147829300a2 0x9f2028c6f10e62 0x1b2c08381f70472)) (q (w 0x7dc01e406f8212 0xf61498c1d0d8a 0x266401e833517cd 0xa4c037801d0e7a) (w 0x63470680d90212 0x268404b80511306 0x844030401d80a2 0x248a01ec2f106fa))) (q (q (w 0xc4c20e8051805e 0xeec27984ef07c2 0x1cc44a3885d0cfe 0x18604b818f1306) (w 0x18417a81ad1e75 0x1abc51b896b1266 0x25c0c789830de2 0x142030c7dd0062)) (q (w 0x47c030406980d2 0xa4c00e85170fba 0x1644187828f0532 0x251c42e803b0d9a) (w 0x257400a896b1266 0x186018823b0c66 0x382c505803d14e9 0x63c4c1873100c2)))) (q (q (q (w 0x1b340188097061e 0x24cc4a3885d0076 0x8ec00a863312d6 0x14842998010807b) (w 0x295c279806c8023 0x25c20e8e030ac6 0x9c008805180a2 0x1a6435281110002)) (q (w 0x164400e81051852 0x25744a3885d12d6 0x606c8031061e 0x380a008c02f04b9) (w 0xf8413e860d0b86 0x13b427781f5095a 0x1b5c52b876b0652 0x1e0419682eb09e6))) (q (q (w 0x199c54b87830f16 0x431283790022 0x25ac4998031012e 0x632000c10512ba) (w 0xc404b800100d2 0x6082896b1266 0x13cc27783e100a1 0x25ac49980110aca)) (q (w 0x404b80470e7a 0x1b344ae803d020a 0x8ec00a803b0c66 0x19c11d40018062) (w 0x4140fa8e608023 0x380c1f080430b4e 0xf2414c87190042 0x3a6c40081b50f66)))))))) (q (q (q (q (q (w 0x25ac4ae8923083a 0x44319885d128e 0x25c000802f07aa 0x12dc11d80150062) (w 0x14dc000cdc100ee 0x1c7c4b5401180ee 0x2df200ec9331246 0x10641ec850d095a)) (q (w 0x145c24a8a2f13e2 0x1cf439883c91442 0x1b3400a801d04ba 0xfc44a3885d0076) (w 0xadc27983d5178e 0x33a00ec6331246 0x12440768ee5019a 0xfc402e8c7f003a))) (q (q (w 0x4411d803107aa 0x66e080770002 0xb62008c3f70619 0x228444d88990a66) (w 0x18ec44888870fce 0x5400080310336 0x2264016888e803b 0x2244450889b0f32)) (q (w 0xf7400a802f0c76 0x29a00ec01d0062 0x4ac014808f0536 0xbc04840278106) (w 0x68405880448053 0x11d4031402d801e 0x12dc38c873d1266 0x4ac4f680270c66)))) (q (q (q (w 0x7436680010062 0x14dc03b403b963a 0x4403b403b8076 0xf6c093801f004a) (w 0xec00e8023004a 0x33e418640118002 0xbc0048129003b 0x12dc02c85168077)) (q (w 0xc3404f83e11bd2 0xaa01ec05b0256 0x2cdc05a800b060a 0x13402b804f15f2) (w 0xf40078041005a 0x4018812b13da 0x4411d802f07aa 0x24093801c8017))) (q (q (w 0x411d802f0016 0xc406d88968013 0xa2005c3d50012 0x1c0598389006a) (w 0x1e00480010016 0x2e003812b0001 0x16c019828d0041 0xc406881970106)) (q (w 0xbfc001832b03a2 0x1c00880010016 0x2400386e50012 0x6c19540038002) (w 0x138c00f830d006e 0x4ac012830f0046 0x8ec0018001000f 0xfc44b400380f6))))) (q (q (q (q (w 0x65a004c03107aa 0x160078123000a 0x1ecc4b185cf03f5 0x97c4ae896b1222) (w 0x122005c0270ed2 0x2cdc195832915f2 0xdfc52a807703ea 0x145c4b588010532)) (q (w 0x27c00a800b0c66 0x16c002819f0106 0x8ec1ea812b13da 0x1601880010006) (w 0x32c77240098012 0x13c242807315f2 0xbfc51f81f300a6 0x6a41ea80310256))) (q (q (w 0x2401780010006 0x694000803b000a 0x2002c0030002 0xe00280030356) (w 0x400180070475 0x1aac0c740018072 0x1600680008007 0x2003c3cd0001)) (q (w 0xef400040098782 0x361e880008017 0x2007c0130001 0xefc0004011802e) (w 0x1400881788027 0x1540004017801e 0x7631c80388037 0x6e000801b00c9)))) (q (q (q (w 0x2c0008b7d0305 0x1e004800d000e 0x192004c1030281 0xa003c001000e) (w 0x291447f84f3020a 0x238440980150c82 0xe000802f11ba 0x236404180890011)) (q (w 0x5c00280010036 0x440980070006 0xc2431980388007 0x23aa001c0010006) (w 0xc00e8d8b01aa 0x4005804b000a 0x2001c00300be 0x2ea003c00302f6))) (q (q (w 0xfc5f6846b080e 0x291447584f3145e 0x1d5c470801d0c82 0x12c001800f000e) (w 0x1400880010026 0x1e00180010032 0x1c678803f00c9 0x12c00280010006)) (w 0x1aa001c00f0022 0xc00e88eb01ba 0x804b0016 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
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
  intro h59 h80 h107 h117 h124 h125
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u123 := (R u59 Z3018 59)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577827 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3959 u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,Z962,(R u34 Z1802 34),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R Z299 u66 66),(R Z4032 u124 124),(R Z299 u66 66),(R Z299 u66 66)⟩,Z1161,Z2029,Z3331⟩,⟨⟨(R Z509 u66 66),Z4104,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1322 82),(R u107 Z2250 107),Z3633⟩,⟨(R u80 Z700 80),Z1525,(R u34 (R u18 Z2551 18) 34),Z3873⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3976 u117 117),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z999 82),Z1874,Z2965⟩,⟨⟨Z332,Z4049,Z332,Z332⟩,Z1197,Z2056,Z3445⟩,⟨⟨Z550,Z4130,Z550,Z550⟩,Z1381,Z2332,Z3706⟩,⟨(R u80 Z808 80),(R (R Z1628 u31 31) u64 64),(R (R Z2641 u119 119) u123 123),Z3905⟩⟩,⟨⟨⟨Z184,Z3997,Z184,Z184⟩,Z1052,(R u98 Z1937 98),(R u59 Z3073 59)⟩,⟨⟨Z351,Z4066,Z351,Z351⟩,Z1223,(R u34 Z2119 34),Z3495⟩,⟨⟨Z620,Z4146,Z620,Z620⟩,Z1421,Z2364,Z3773⟩,⟨(R u80 Z824 80),(R u98 (R u65 Z1694 65) 98),Z2710,Z3923⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4015,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1107 82),(R (R Z2005 u111 111) u119 119),Z3197⟩,⟨⟨(R u1 Z424 1),Z4086,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1274,Z2166,Z3582⟩,⟨⟨Z651,Z4162,Z651,Z651⟩,Z1490,Z2446,Z3827⟩,⟨(R u82 Z901 82),Z1746,Z2794,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3963,(R u65 Z25 65),(R u65 Z25 65)⟩,Z967,(R u98 Z1826 98),Z2922⟩,⟨⟨Z309,Z4036,Z309,Z309⟩,(R (R Z1180 u95 95) u119 119),Z2041,Z3341⟩,⟨⟨Z517,Z4108,Z517,Z517⟩,(R u82 Z1329 82),(R u107 Z2258 107),Z3641⟩,⟨Z735,Z1534,(R u98 (R u82 Z2577 82) 98),Z3878⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3980,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1010 82),(R Z1899 u117 117),Z2978⟩,⟨⟨Z336,Z4053,Z336,Z336⟩,Z1201,Z2060,Z3456⟩,⟨⟨(R u107 Z556 107),Z4134,(R u107 Z556 107),(R u107 Z556 107)⟩,(R (R Z1392 u95 95) u123 123),Z2339,Z3738⟩,⟨(R u80 Z812 80),(R (R Z1632 u16 16) u64 64),Z2647,Z3911⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4002,(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1074 u117 117),(R u98 Z1948 98),(R u59 Z3080 59)⟩,⟨⟨(R Z377 u16 16),Z4072,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1227,(R u34 Z2132 34),Z3505⟩,⟨⟨Z628,(R Z4150 u124 124),Z628,Z628⟩,Z1428,Z2369,Z3800⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1723 34),(R (R Z2724 u55 55) u61 61),Z3927⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4019,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1114 82),(R (R Z2010 u111 111) u119 119),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4091,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1288,(R u107 Z2211 107),Z3595⟩,⟨⟨Z658,Z4166,Z658,Z658⟩,Z1500,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3832⟩,⟨(R u82 Z907 82),(R u107 Z1777 107),(R Z2804 u117 117),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3967,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z972 18),(R u98 Z1836 98),(R u125 Z2945 125)⟩,⟨⟨Z317,Z4041,Z317,Z317⟩,Z1185,Z2045,Z3399⟩,⟨⟨(R Z536 u43 43),(R Z4112 u124 124),(R Z536 u43 43),(R Z536 u43 43)⟩,(R u59 Z1345 59),(R (R Z2300 u47 47) u61 61),Z3680⟩,⟨(R u80 Z751 80),Z1541,Z2594,Z3896⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3984,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1025,(R u34 Z1906 34),(R Z3017 u124 124)⟩,⟨⟨Z343,Z4058,Z343,Z343⟩,Z1212,(R u107 Z2091 107),Z3463⟩,⟨⟨Z565,Z4138,Z565,Z565⟩,Z1401,Z2344,Z3758⟩,⟨(R u80 Z816 80),(R (R Z1654 u95 95) u128 128),Z2664,Z3915⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4007 u117 117),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1081 18),Z1958,(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨(R u80 Z399 80),Z4076,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1234,(R u98 Z2151 98),Z3538⟩,⟨⟨Z633,Z4154,Z633,Z633⟩,Z1447,Z2375,Z3808⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1732 98),Z2761,Z3932⟩⟩,⟨⟨⟨Z275,Z4024,Z275,Z275⟩,(R u82 Z1121 82),Z2016,Z3317⟩,⟨⟨(R u65 Z450 65),Z4095,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1299 18),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3614⟩,⟨Z668,Z1504,(R u80 Z2476 80),Z3854⟩,⟨(R u82 Z914 82),(R u107 Z1789 107),(R (R Z2883 u55 55) u64 64),Z3949⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3972,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z984 18),Z1852,(R u125 Z2956 125)⟩,⟨⟨Z328,(R Z4045 u117 117),Z328,Z328⟩,Z1190,Z2052,Z3428⟩,⟨⟨Z544,Z4126,Z544,Z544⟩,(R u59 Z1357 59),(R Z2324 u111 111),Z3688⟩,⟨(R u80 Z804 80),Z1551,Z2623,Z3901⟩⟩,⟨⟨⟨Z139,Z3991,Z139,Z139⟩,Z1039,(R u34 Z1922 34),(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z347,Z4062,Z347,Z347⟩,Z1216,(R u107 Z2103 107),Z3488⟩,⟨⟨Z607,Z4142,Z607,Z607⟩,Z1411,Z2358,Z3762⟩,⟨(R u80 Z820 80),(R u34 (R u1 Z1668 1) 34),Z2679,Z3919⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4011,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1093 18),(R (R Z1984 u47 47) u55 55),(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨(R u1 Z417 1),Z4080,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1262,(R u98 Z2158 98),Z3553⟩,⟨⟨Z643,(R Z4158 u117 117),Z643,Z643⟩,(R (R Z1471 u31 31) u61 61),Z2379,Z3816⟩,⟨(R u18 Z887 18),(R u98 Z1739 98),Z2776,Z3936⟩⟩,⟨⟨⟨Z283,Z4028,Z283,Z283⟩,(R (R Z1153 u31 31) u55 55),Z2021,Z3323⟩,⟨⟨Z460,(R Z4099 u124 124),Z460,Z460⟩,(R u18 Z1308 18),Z2240,Z3618⟩,⟨Z679,Z1513,Z2512,Z3860⟩,⟨Z948,Z1795,Z2904,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3960,(R u1 Z9 1),(R u1 Z9 1)⟩,Z963,(R u34 Z1803 34),(R Z2911 u128 128)⟩,⟨⟨Z300,Z4033,Z300,Z300⟩,Z1167,Z2031,Z3335⟩,⟨⟨(R Z510 u66 66),Z4105,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1323 82),(R u107 Z2253 107),Z3635⟩,⟨(R u80 Z711 80),Z1528,(R u34 (R u18 Z2557 18) 34),Z3874⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3977,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1000 82),Z1880,Z2966⟩,⟨⟨Z333,Z4050,Z333,Z333⟩,Z1198,Z2057,Z3446⟩,⟨⟨(R u107 Z551 107),(R Z4131 u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,(R (R Z1389 u95 95) u123 123),Z2333,Z3726⟩,⟨(R u80 Z809 80),(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R Z2642 u119 119) u123 123),Z3906⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3998,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1063,(R u98 Z1938 98),(R u59 Z3074 59)⟩,⟨⟨Z352,Z4067,Z352,Z352⟩,Z1224,(R u34 Z2122 34),Z3496⟩,⟨⟨Z621,Z4147,Z621,Z621⟩,Z1423,Z2365,Z3774⟩,⟨(R u80 Z825 80),(R u98 (R u65 Z1695 65) 98),Z2719,Z3924⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4016,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1108 82),(R Z2006 u111 111),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u1 Z426 1),Z4088,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1277,(R u107 Z2198 107),Z3589⟩,⟨⟨Z653,(R Z4163 u124 124),Z653,Z653⟩,(R u125 Z1492 125),(R (R Z2456 u47 47) u64 64),Z3829⟩,⟨(R u82 Z902 82),Z1752,Z2795,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3964,(R u65 Z26 65),(R u65 Z26 65)⟩,Z969,(R u98 Z1827 98),Z2932⟩,⟨⟨Z310,Z4037,Z310,Z310⟩,(R (R Z1181 u95 95) u119 119),Z2042,Z3351⟩,⟨⟨Z518,(R Z4109 u117 117),Z518,Z518⟩,(R u82 Z1332 82),(R Z2275 u124 124),Z3644⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1538,(R u98 (R u82 Z2583 82) 98),Z3879⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3981,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1011 82),(R Z1901 u117 117),Z2989⟩,⟨⟨Z340,Z4055,Z340,Z340⟩,Z1202,Z2063,Z3458⟩,⟨⟨(R u107 Z557 107),Z4135,(R u107 Z557 107),(R u107 Z557 107)⟩,(R (R Z1393 u95 95) u123 123),Z2341,Z3739⟩,⟨(R u80 Z813 80),(R u80 Z1644 80),Z2652,Z3912⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4003,(R u1 Z199 1),(R u1 Z199 1)⟩,(R Z1075 u117 117),(R u98 Z1949 98),(R u59 Z3081 59)⟩,⟨⟨(R Z378 u16 16),Z4073,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1228,(R u34 Z2137 34),Z3506⟩,⟨⟨Z630,Z4151,Z630,Z630⟩,(R Z1443 u124 124),Z2370,Z3801⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R Z1729 u2 2) 34),(R (R Z2726 u55 55) u61 61),Z3928⟩⟩,⟨⟨⟨Z244,Z4020,Z244,Z244⟩,(R u82 Z1115 82),Z2011,(R u125 Z3212 125)⟩,⟨⟨(R u65 Z446 65),Z4092,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1290 18),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3596⟩,⟨⟨Z659,(R Z4167 u124 124),Z659,Z659⟩,Z1501,(R (R Z2461 u16 16) u64 64),Z3833⟩,⟨(R u82 Z909 82),Z1778,Z2859,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3968,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z974 18),(R u98 Z1837 98),Z2947⟩,⟨⟨Z318,Z4042,Z318,Z318⟩,Z1187,Z2046,Z3422⟩,⟨⟨Z539,Z4113,Z539,Z539⟩,(R u59 Z1350 59),(R (R Z2302 u47 47) u61 61),Z3682⟩,⟨(R u80 Z752 80),Z1546,(R u59 Z2596 59),Z3897⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3985,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1027,(R u34 Z1910 34),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z344,Z4059,Z344,Z344⟩,Z1213,(R u107 Z2093 107),Z3464⟩,⟨⟨(R Z588 u16 16),(R Z4139 u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,Z1404,Z2345,Z3759⟩,⟨(R u80 Z817 80),Z1659,Z2665,(R Z3916 u124 124)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4008 u117 117),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1083 18),(R (R Z1979 u47 47) u55 55),(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨Z402,(R Z4077 u124 124),Z402,Z402⟩,Z1235,(R u98 Z2152 98),Z3540⟩,⟨⟨Z634,Z4155,Z634,Z634⟩,Z1455,Z2376,Z3809⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1735 98),Z2762,Z3933⟩⟩,⟨⟨⟨Z276,Z4025,Z276,Z276⟩,Z1126,Z2018,Z3318⟩,⟨⟨(R u65 Z452 65),Z4096,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1302 18),Z2223,Z3615⟩,⟨Z669,Z1507,(R u80 Z2479 80),Z3855⟩,⟨(R u82 (R Z916 u66 66) 82),(R u107 Z1790 107),(R (R Z2884 u55 55) u64 64),Z3951⟩⟩⟩,⟨⟨⟨⟨Z88,Z3973,Z88,Z88⟩,(R u18 Z985 18),Z1860,(R u125 Z2957 125)⟩,⟨⟨Z329,Z4046,Z329,Z329⟩,Z1191,Z2053,Z3432⟩,⟨⟨(R u107 Z545 107),Z4127,(R u107 Z545 107),(R u107 Z545 107)⟩,Z1369,Z2329,Z3697⟩,⟨(R u80 Z805 80),Z1606,Z2624,Z3902⟩⟩,⟨⟨⟨Z146,Z3992,Z146,Z146⟩,Z1043,(R u34 Z1924 34),(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z348,(R Z4063 u124 124),Z348,Z348⟩,Z1217,(R u107 Z2106 107),Z3489⟩,⟨⟨(R u80 Z610 80),(R Z4143 u117 117),(R u80 Z610 80),(R u80 Z610 80)⟩,Z1412,Z2361,Z3763⟩,⟨(R u80 Z821 80),(R u34 (R u1 Z1669 1) 34),Z2680,Z3920⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4012,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1094 18),Z1985,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨(R u1 Z420 1),Z4083,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1264,(R u98 Z2160 98),Z3559⟩,⟨⟨Z645,(R Z4159 u117 117),Z645,Z645⟩,(R (R Z1473 u31 31) u61 61),Z2380,Z3817⟩,⟨(R u18 Z891 18),(R u98 Z1740 98),Z2778,Z3937⟩⟩,⟨⟨⟨Z293,(R Z4029 u117 117),Z293,Z293⟩,(R (R Z1154 u31 31) u55 55),Z2026,Z3325⟩,⟨⟨Z472,(R Z4100 u124 124),Z472,Z472⟩,Z1311,Z2241,Z3619⟩,⟨Z680,Z1514,(R Z2537 u117 117),Z3861⟩,⟨Z952,Z1799,(R (R Z2906 u119 119) u128 128),(R Z3956 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3961,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z964,(R u34 Z1810 34),Z2912⟩,⟨⟨Z305,Z4034,Z305,Z305⟩,(R (R Z1177 u95 95) u119 119),Z2039,Z3337⟩,⟨⟨Z512,Z4106,Z512,Z512⟩,(R u82 Z1325 82),(R u107 Z2254 107),Z3637⟩,⟨Z722,Z1529,(R u34 (R u18 Z2560 18) 34),Z3875⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3978,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1007 82),Z1882,Z2972⟩,⟨⟨Z334,Z4051,Z334,Z334⟩,Z1199,Z2058,Z3447⟩,⟨⟨(R u107 Z554 107),Z4132,(R u107 Z554 107),(R u107 Z554 107)⟩,(R (R Z1390 u95 95) u123 123),Z2335,Z3733⟩,⟨(R u80 Z810 80),(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R Z2645 u119 119) u123 123),Z3908⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3999,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1071 u117 117),(R u98 Z1942 98),(R u59 Z3075 59)⟩,⟨⟨Z353,Z4069,Z353,Z353⟩,Z1225,(R u34 Z2125 34),Z3498⟩,⟨⟨Z622,Z4148,Z622,Z622⟩,Z1425,Z2367,Z3793⟩,⟨(R u80 Z828 80),(R u34 Z1719 34),(R (R Z2721 u55 55) u61 61),Z3925⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4017,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1109 82),(R (R Z2008 u111 111) u119 119),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4089,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1282,(R u107 Z2200 107),Z3591⟩,⟨⟨Z656,Z4164,Z656,Z656⟩,(R u125 Z1493 125),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3830⟩,⟨(R u82 Z903 82),Z1753,(R Z2800 u117 117),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3965,(R u65 Z27 65),(R u65 Z27 65)⟩,Z970,(R u98 Z1828 98),(R Z2937 u61 61)⟩,⟨⟨Z314,Z4038,Z314,Z314⟩,Z1182,Z2043,Z3375⟩,⟨⟨Z524,Z4110,Z524,Z524⟩,Z1337,(R (R Z2297 u47 47) u61 61),Z3651⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z1539,(R u98 (R u82 Z2586 82) 98),Z3881⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3982,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1021,(R Z1903 u117 117),(R Z3013 u124 124)⟩,⟨⟨Z341,Z4056,Z341,Z341⟩,Z1210,Z2064,Z3460⟩,⟨⟨(R u107 Z558 107),(R Z4136 u117 117),(R u107 Z558 107),(R u107 Z558 107)⟩,Z1394,Z2342,Z3741⟩,⟨(R u80 Z814 80),(R u80 Z1646 80),Z2653,(R Z3913 u117 117)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4005,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1076,(R u98 Z1950 98),Z3091⟩,⟨⟨(R u80 Z387 80),(R Z4074 u117 117),(R u80 Z387 80),(R u80 Z387 80)⟩,Z1229,(R u98 Z2145 98),Z3517⟩,⟨⟨Z631,Z4152,Z631,Z631⟩,(R Z1445 u124 124),Z2371,Z3803⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1730 98),Z2753,Z3930⟩⟩,⟨⟨⟨Z262,Z4021,Z262,Z262⟩,(R u82 Z1119 82),Z2013,Z3222⟩,⟨⟨(R u65 Z447 65),(R Z4093 u117 117),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1293 18),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3602⟩,⟨Z660,Z1502,Z2472,Z3848⟩,⟨(R u82 Z910 82),(R u107 Z1780 107),(R (R Z2880 u55 55) u64 64),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3969,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z981 18),(R u98 Z1839 98),Z2948⟩,⟨⟨Z319,Z4043,Z319,Z319⟩,Z1188,Z2047,Z3424⟩,⟨⟨Z541,Z4124,Z541,Z541⟩,(R u59 Z1351 59),(R u125 Z2319 125),Z3684⟩,⟨(R u80 Z755 80),Z1549,(R u59 Z2603 59),Z3899⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3986,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1032,(R u34 Z1917 34),(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨Z345,(R Z4060 u117 117),Z345,Z345⟩,Z1214,(R u107 Z2094 107),Z3465⟩,⟨⟨(R Z590 u16 16),Z4140,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1406,Z2356,Z3760⟩,⟨(R u80 Z818 80),(R u34 (R u1 Z1663 1) 34),Z2670,Z3917⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4009,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1087 18),(R (R Z1982 u47 47) u55 55),(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨(R u1 Z408 1),Z4078,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1248,(R u98 Z2154 98),Z3542⟩,⟨⟨Z637,(R Z4156 u124 124),Z637,Z637⟩,(R (R Z1469 u31 31) u61 61),Z2377,Z3813⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1736 98),Z2767,Z3934⟩⟩,⟨⟨⟨Z281,Z4026,Z281,Z281⟩,Z1129,Z2019,Z3319⟩,⟨⟨Z455,Z4097,Z455,Z455⟩,(R u18 Z1303 18),Z2235,Z3616⟩,⟨Z670,Z1509,(R (R Z2482 u111 111) u128 128),Z3856⟩,⟨Z917,Z1791,Z2897,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3974,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u82 Z997 82),Z1866,Z2958⟩,⟨⟨Z330,Z4047,Z330,Z330⟩,Z1192,Z2054,Z3434⟩,⟨⟨(R u107 Z547 107),(R Z4128 u117 117),(R u107 Z547 107),(R u107 Z547 107)⟩,Z1370,Z2330,Z3703⟩,⟨(R u80 Z806 80),Z1617,Z2630,Z3903⟩⟩,⟨⟨⟨Z159,Z3993,Z159,Z159⟩,Z1048,(R u98 Z1932 98),(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨Z349,Z4064,Z349,Z349⟩,Z1218,Z2115,Z3491⟩,⟨⟨Z615,(R Z4144 u117 117),Z615,Z615⟩,Z1413,Z2362,Z3764⟩,⟨(R u80 Z822 80),(R u98 (R u65 Z1689 65) 98),(R Z2697 u124 124),Z3921⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4013 u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1095 18),Z1991,(R u125 (R Z3175 u117 117) 125)⟩,⟨⟨(R u1 Z421 1),Z4084,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1265,(R u98 Z2161 98),Z3560⟩,⟨⟨Z646,(R (R Z4160 u117 117) u124 124),Z646,Z646⟩,(R u125 Z1480 125),Z2381,Z3823⟩,⟨(R u18 Z894 18),(R u98 Z1742 98),Z2779,(R Z3938 u124 124)⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4030,(R Z295 u66 66),(R Z295 u66 66)⟩,(R (R Z1155 u31 31) u55 55),Z2027,Z3327⟩,⟨⟨Z504,Z4101,Z504,Z504⟩,(R u82 Z1316 82),Z2242,Z3620⟩,⟨(R Z694 u16 16),Z1515,(R Z2539 u117 117),Z3866⟩,⟨Z960,(R u34 Z1800 34),(R (R Z2907 u119 119) u128 128),Z3957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3962,(R u65 Z24 65),(R u65 Z24 65)⟩,Z966,(R u34 Z1813 34),(R u59 Z2916 59)⟩,⟨⟨Z308,Z4035,Z308,Z308⟩,(R (R Z1179 u95 95) u119 119),Z2040,Z3339⟩,⟨⟨Z513,Z4107,Z513,Z513⟩,(R u82 Z1328 82),(R u107 Z2256 107),Z3639⟩,⟨Z724,Z1532,(R u34 (R u18 Z2561 18) 34),Z3877⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3979 u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1009 82),Z1893,Z2977⟩,⟨⟨Z335,Z4052,Z335,Z335⟩,Z1200,Z2059,Z3452⟩,⟨⟨Z555,Z4133,Z555,Z555⟩,(R Z1391 u123 123),Z2337,Z3735⟩,⟨(R u80 Z811 80),(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R Z2646 u119 119) u123 123),Z3909⟩⟩,⟨⟨⟨Z194,Z4000,Z194,Z194⟩,(R Z1072 u117 117),(R u98 Z1943 98),(R u59 Z3079 59)⟩,⟨⟨Z357,Z4070,Z357,Z357⟩,Z1226,(R u34 Z2131 34),Z3500⟩,⟨⟨Z625,(R Z4149 u124 124),Z625,Z625⟩,Z1426,Z2368,Z3799⟩,⟨(R u80 Z829 80),(R u34 Z1720 34),(R (R Z2722 u55 55) u61 61),Z3926⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4018,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1113 82),(R (R Z2009 u111 111) u119 119),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u65 Z441 65),Z4090,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1286,(R u107 Z2205 107),Z3594⟩,⟨⟨Z657,(R Z4165 u124 124),Z657,Z657⟩,(R Z1494 u95 95),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3831⟩,⟨(R u82 Z906 82),(R Z1770 u43 43),(R Z2802 u117 117),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3966,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z971 18),(R u98 Z1829 98),(R u125 Z2943 125)⟩,⟨⟨Z315,Z4040,Z315,Z315⟩,Z1184,Z2044,Z3395⟩,⟨⟨Z529,Z4111,Z529,Z529⟩,Z1341,(R (R Z2299 u47 47) u61 61),Z3661⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z1540,(R u98 (R u82 Z2587 82) 98),Z3895⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3983,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1023,Z1905,(R Z3015 u124 124)⟩,⟨⟨Z342,Z4057,Z342,Z342⟩,Z1211,(R Z2088 u43 43),Z3462⟩,⟨⟨Z559,Z4137,Z559,Z559⟩,Z1400,Z2343,Z3756⟩,⟨(R u80 Z815 80),(R u80 Z1649 80),Z2654,Z3914⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4006,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1077 18),Z1955,(R Z3097 u64 64)⟩,⟨⟨(R u80 Z388 80),Z4075,(R u80 Z388 80),(R u80 Z388 80)⟩,Z1231,(R u98 Z2148 98),Z3536⟩,⟨⟨Z632,(R Z4153 u117 117),Z632,Z632⟩,(R Z1446 u124 124),Z2374,Z3806⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1731 98),Z2755,Z3931⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4022,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z1120 82),Z2015,(R Z3229 u128 128)⟩,⟨⟨(R u65 Z449 65),(R Z4094 u117 117),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1297 18),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3613⟩,⟨Z667,Z1503,(R u80 Z2474 80),Z3849⟩,⟨(R u82 Z912 82),(R u107 Z1781 107),(R (R Z2881 u55 55) u64 64),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3971,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z983 18),(R u98 Z1840 98),(R u125 Z2955 125)⟩,⟨⟨Z320,Z4044,Z320,Z320⟩,Z1189,Z2051,Z3427⟩,⟨⟨(R u107 Z542 107),Z4125,(R u107 Z542 107),(R u107 Z542 107)⟩,(R u59 Z1356 59),(R u125 Z2321 125),Z3686⟩,⟨(R (R Z776 u95 95) u111 111),Z1550,(R u59 Z2614 59),Z3900⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3988,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1038,(R u34 Z1918 34),(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z346,Z4061,Z346,Z346⟩,Z1215,(R u107 Z2102 107),Z3467⟩,⟨⟨(R Z591 u16 16),Z4141,(R Z591 u16 16),(R Z591 u16 16)⟩,Z1407,Z2357,Z3761⟩,⟨(R u80 Z819 80),(R u34 (R u1 Z1666 1) 34),Z2671,Z3918⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4010,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1088 18),(R (R Z1983 u47 47) u55 55),(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨(R u1 Z415 1),Z4079,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1259,(R u98 Z2157 98),Z3543⟩,⟨⟨Z638,Z4157,Z638,Z638⟩,(R (R Z1470 u31 31) u61 61),Z2378,Z3814⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1737 98),Z2768,(R Z3935 u117 117)⟩⟩,⟨⟨⟨Z282,Z4027,Z282,Z282⟩,(R (R Z1151 u31 31) u55 55),Z2020,Z3321⟩,⟨⟨Z459,Z4098,Z459,Z459⟩,(R u18 Z1305 18),Z2236,Z3617⟩,⟨Z671,Z1510,Z2488,Z3857⟩,⟨Z941,(R u107 Z1792 107),Z2898,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3975,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z998 82),Z1868,(R Z2962 u123 123)⟩,⟨⟨Z331,(R Z4048 u124 124),Z331,Z331⟩,Z1196,Z2055,Z3439⟩,⟨⟨(R u107 Z548 107),Z4129,(R u107 Z548 107),(R u107 Z548 107)⟩,Z1375,Z2331,Z3704⟩,⟨(R u80 Z807 80),(R (R Z1627 u16 16) u31 31),Z2636,Z3904⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3994,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1051,(R u98 Z1936 98),(R u59 (R Z3042 u43 43) 59)⟩,⟨⟨Z350,Z4065,Z350,Z350⟩,Z1222,Z2117,Z3493⟩,⟨⟨Z618,Z4145,Z618,Z618⟩,Z1418,Z2363,Z3765⟩,⟨(R u80 Z823 80),(R u98 (R u65 Z1692 65) 98),(R Z2699 u124 124),Z3922⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4014 u124 124),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1103 82),Z1997,Z3177⟩,⟨⟨(R u1 Z423 1),Z4085,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1273,(R u98 Z2163 98),Z3568⟩,⟨⟨Z647,(R Z4161 u117 117),Z647,Z647⟩,(R u125 Z1482 125),Z2435,Z3826⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 (R Z1745 u66 66) 98),Z2793,Z3939⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4031,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1158,Z2028,Z3328⟩,⟨⟨(R Z507 u66 66),Z4102,(R Z507 u66 66),(R Z507 u66 66)⟩,(R u82 Z1319 82),(R Z2247 u43 43),Z3632⟩,⟨(R Z695 u16 16),Z1516,Z2541,Z3868⟩,⟨Z961,(R u34 Z1801 34),(R (R Z2909 u119 119) u128 128),Z3958⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
