import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s2546962 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3285391) (lf 90119) (lf 90119)) (lf 1368103) (lf 98531217821732469624815622) (lf 66528037642313)) (node (node (lf 43432789811215) (lf 16912449560) (lf 43432789811215) (lf 43432789811215)) (lf 12684992653) (lf 15906611405) (lf 132506722107568)) (node (node (lf 1237015) (lf 16912449571) (lf 1237015) (lf 1237015)) (lf 1089973376418857106) (lf 1089990970954113170) (lf 139104597278908)) (node (node (lf 8117414155484147122316) (lf 16912449603) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 68723570860077) (lf 53332555767837) (lf 3391803))) (node (node (node (lf 9597689991) (lf 3449251) (lf 9597689991) (lf 9597689991)) (lf 7046766631) (lf 7047094345) (lf 1630362445917470794)) (node (node (lf 113811198697607) (lf 131951865233436) (lf 113811198697607) (lf 113811198697607)) (lf 11879702671) (lf 1712209) (lf 133605831098546)) (node (node (lf 117657878806662) (lf 138550143057966) (lf 117657878806662) (lf 117657878806662)) (lf 12685058197) (lf 14832803989) (lf 3178765)) (node (node (lf 18144022470681) (lf 131955757547606) (lf 18144022470681) (lf 18144022470681)) (lf 106115557138589) (lf 139103322218653) (lf 3342661))) (node (node (node (lf 5033287691) (lf 102264245534736) (lf 5033287691) (lf 5033287691)) (lf 58827026571307) (lf 58829979607051) (lf 68727060930605)) (node (node (lf 7674566190327676371080) (lf 128653464518686) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35737416605713) (lf 114912858284177) (lf 991347)) (node (node (lf 50031738740763) (lf 12482797626) (lf 50031738740763) (lf 50031738740763)) (lf 66524279136281) (lf 16711950549) (lf 3408159)) (node (node (lf 35736342700049) (lf 133055940280416) (lf 35736342700049) (lf 35736342700049)) (lf 1581121) (lf 15101305041) (lf 3342675))) (node (node (node (lf 9887797121270329483274) (lf 1335320) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 8633913990596238000266) (lf 1053962173263995018) (lf 1135037413930401964)) (node (node (lf 12013707411) (lf 14362001443) (lf 12013707411) (lf 12013707411)) (lf 7084346957107568115856) (lf 1728595) (lf 16712114409)) (node (node (lf 120409073868947) (lf 123158187999296) (lf 120409073868947) (lf 120409073868947)) (lf 1414162721943142426) (lf 121510733373595) (lf 3309867)) (node (node (lf 417827) (lf 133057014022256) (lf 417827) (lf 417827)) (lf 811075) (lf 7047274567) (lf 3195235)))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 1138823) (lf 1138823)) (lf 56628540203047) (lf 127008023060679) (lf 132506789404873)) (node (node (lf 25840603750407) (lf 95667980976156) (lf 25840603750407) (lf 25840603750407)) (lf 1433647) (lf 1695823) (lf 7852679219)) (node (node (lf 47830836387863) (lf 105564793733166) (lf 47830836387863) (lf 47830836387863)) (lf 7852171315) (lf 5704933397) (lf 3162371)) (node (node (lf 17044242358287) (lf 13825253454) (lf 17044242358287) (lf 17044242358287)) (lf 35738221912093) (lf 123709890977997) (lf 3277117))) (node (node (node (lf 10134610055) (lf 3375485) (lf 10134610055) (lf 10134610055)) (lf 7046897705) (lf 14027399367) (lf 130307900334283)) (node (node (lf 7600842271574514024582) (lf 10603487262) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 11745419407) (lf 44535523123217) (lf 112434528969722038816768052)) (node (node (lf 10330428900450345598996) (lf 13825065014) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 3825655859) (lf 5839052823) (lf 3490065)) (node (node (lf 18144022437905) (lf 123159932829786) (lf 18144022437905) (lf 18144022437905)) (lf 139101174472861) (lf 8265136760400524181660) (lf 3342663))) (node (node (node (lf 9597722763) (lf 117657408552976) (lf 9597722763) (lf 9597722763)) (lf 58827831861259) (lf 129206509478091) (lf 132507057873101)) (node (node (lf 7674638256168252833928) (lf 138549069316126) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446929) (lf 132506252353741) (lf 942183)) (node (node (lf 87421711769747) (lf 123157785346106) (lf 87421711769747) (lf 87421711769747)) (lf 66524816023593) (lf 136353804878024) (lf 3522847)) (node (node (lf 88521357631633) (lf 16107044965) (lf 88521357631633) (lf 88521357631633)) (lf 1441187618913386528) (lf 1859683) (lf 3391835))) (node (node (node (lf 112709673787531) (lf 12885426200) (lf 112709673787531) (lf 112709673787531)) (lf 4094009387) (lf 6241755211) (lf 1657386792527921232)) (node (node (lf 14161207443) (lf 15033172003) (lf 14161207443) (lf 14161207443)) (lf 1466419) (lf 120410953392339) (lf 136905574121656)) (node (node (lf 1286173) (lf 133053792796736) (lf 1286173) (lf 1286173)) (lf 103916399648939) (lf 120960977617050) (lf 3408175)) (node (node (lf 1466531) (lf 138554706460786) (lf 1466531) (lf 1466531)) (lf 696393) (lf 6912794663) (lf 3178857)))) (node (node (node (node (lf 1335435) (lf 3309941) (lf 1335435) (lf 1335435)) (lf 127004935774343) (lf 127007486173319) (lf 136905372803273)) (node (node (lf 113809185431691) (lf 10469531676) (lf 113809185431691) (lf 113809185431691)) (lf 1360113478899417102) (lf 1504246261309030414) (lf 134706483716307)) (node (node (lf 30238650327047) (lf 119858445107246) (lf 30238650327047) (lf 30238650327047)) (lf 7852236853) (lf 1745107) (lf 3260675)) (node (node (lf 1288046537603203086) (lf 133054732320846) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 95509714830349899516968988) (lf 121510733455517) (lf 3440961))) (node (node (node (lf 13355901063) (lf 3506557) (lf 13355901063) (lf 13355901063)) (lf 15637749927) (lf 1712329) (lf 1062978719843958954)) (node (node (lf 82209907429036952849072140) (lf 102265185058846) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 26941189365777) (lf 62128917192777) (lf 139104664576213)) (node (node (lf 50029859676187) (lf 827446) (lf 50029859676187) (lf 50029859676187)) (lf 3691405335) (lf 14430036119) (lf 3424537)) (node (node (lf 53328528793617) (lf 131956025983066) (lf 53328528793617) (lf 53328528793617)) (lf 9298023808194401697964) (lf 9298167940976408625308) (lf 3359055))) (node (node (node (lf 10403045515) (lf 128652524994576) (lf 10403045515) (lf 10403045515)) (lf 129204361732267) (lf 129206375243915) (lf 130307900154029)) (node (node (lf 5570207763) (lf 1335350) (lf 5570207763) (lf 5570207763)) (lf 132503030849681) (lf 123709085524113) (lf 843831)) (node (node (lf 102814874558611) (lf 131953878499386) (lf 102814874558611) (lf 102814874558611)) (lf 136902151184553) (lf 51133398278219) (lf 3260709)) (node (node (lf 123705863938193) (lf 128658296356966) (lf 123705863938193) (lf 123705863938193)) (lf 12953559201) (lf 133056343859362) (lf 3318163))) (node (node (node (lf 112711552966797) (lf 14630469656) (lf 112711552966797) (lf 112711552966797)) (lf 7315234829) (lf 7315496973) (lf 132507057856721)) (node (node (lf 7748434236364146507923) (lf 15704342563) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 92487031301390908245950482) (lf 133604958691475) (lf 1711436585663037500)) (node (node (lf 85837127663781805736280084) (lf 14362001475) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 846779546229620890) (lf 53332555817045) (lf 3162419)) (node (lf 10773348927599370633250) (lf 1745101) (lf 127558852821158) (lf 3359083)))) (node (node (node (node (lf 2617319431) (lf 3252619) (lf 2617319431) (lf 2617319431)) (lf 1384489) (lf 1035945575462789254) (lf 1117020816129196200)) (node (node (lf 113811198713999) (lf 123155772080156) (lf 113811198713999) (lf 113811198713999)) (lf 11879702699) (lf 936862535504150670) (lf 134156727894226)) (node (node (lf 118208171532435) (lf 128654538260526) (lf 118208171532435) (lf 118208171532435)) (lf 16443154611) (lf 1810645) (lf 3482023)) (node (node (lf 10671579279) (lf 123159664394326) (lf 10671579279) (lf 10671579279)) (lf 139100906021045) (lf 139103322218709) (lf 3547567))) (node (node (node (lf 1138699) (lf 85771570872336) (lf 1138699) (lf 1138699)) (lf 12416524425) (lf 1646729) (lf 1941613)) (node (node (lf 97317584773263) (lf 117658348077086) (lf 97317584773263) (lf 97317584773263)) (lf 62125695688745) (lf 132505178595533) (lf 139104664330421)) (node (node (lf 32437673615379) (lf 16241279030) (lf 32437673615379) (lf 32437673615379)) (lf 35737953558581) (lf 16711868629) (lf 3375389)) (node (node (lf 53328528777241) (lf 15033213024) (lf 53328528777241) (lf 53328528777241)) (lf 1532079) (lf 193520556802080) (lf 3539279))) (node (node (node (lf 13624369291) (lf 138548129792016) (lf 13624369291) (lf 13624369291)) (lf 129204361715851) (lf 129207314768011) (lf 139104127393965)) (node (node (lf 3422773267) (lf 12886237248) (lf 3422773267) (lf 3422773267)) (lf 106114751733905) (lf 8855378520966094717072) (lf 8121131113)) (node (node (lf 120409073885339) (lf 12885450816) (lf 120409073885339) (lf 120409073885339)) (lf 33539064422427) (lf 1558296054712582170) (lf 3211559)) (node (node (lf 1008911880453079196) (lf 138553901154406) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 869298094524989600) (lf 893029) (lf 3490145))) (node (node (node (lf 17043571204107) (lf 15704342552) (lf 17043571204107) (lf 17043571204107)) (lf 15906218155) (lf 13758980237) (lf 132506990739664)) (node (node (lf 99516339626131) (lf 16241279011) (lf 99516339626131) (lf 99516339626131)) (lf 133603213598867) (lf 133605361344659) (lf 139104664527037)) (node (node (lf 6936696433977169445004) (lf 15704342595) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 35738222026781) (lf 51133398294557) (lf 3408183)) (node (lf 1417385) (lf 56630151028807) (lf 1908841) (lf 3539307))))) (node (node (node (node (node (lf 155655) (lf 3375473) (lf 155655) (lf 155655)) (lf 30239724216359) (lf 118211393167559) (lf 66528037642281)) (node (node (lf 43433863553039) (lf 86871887822876) (lf 43433863553039) (lf 43433863553039)) (lf 15906349229) (lf 14832738445) (lf 1085497268139327664)) (node (node (lf 17044108140563) (lf 16912769148) (lf 17044108140563) (lf 17044108140563)) (lf 1482805) (lf 1744981) (lf 139104060407996)) (node (node (lf 8117414157133615890572) (lf 117661569302606) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 68723570860061) (lf 68725987057741) (lf 3473723))) (node (node (node (lf 10134560903) (lf 3539321) (lf 10134560903) (lf 10134560903)) (lf 3825606697) (lf 5436416009) (lf 1630362445917470762)) (node (node (lf 113811198828687) (lf 133051376877596) (lf 113811198828687) (lf 113811198828687)) (lf 11745452199) (lf 53331750412365) (lf 2007157)) (node (node (lf 117658348609670) (lf 12482723894) (lf 117658348609670) (lf 117658348609670)) (lf 16443220149) (lf 1761367) (lf 3195149)) (node (node (lf 18144022470673) (lf 133055269191766) (lf 18144022470673) (lf 18144022470673)) (lf 139101174472885) (lf 139103053717661) (lf 3162439))) (node (node (node (lf 2885902347) (lf 105562780467216) (lf 2885902347) (lf 2885902347)) (lf 58827831877675) (lf 99739700883462732043010058) (lf 110016824868412175078228012)) (node (node (lf 7674638247921714299016) (lf 131951999451166) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62126769446957) (lf 132506252353743) (lf 991335)) (node (node (lf 50031738707987) (lf 113262180548666) (lf 50031738707987) (lf 50031738707987)) (lf 35737953542169) (lf 16711950537) (lf 3440927)) (node (node (lf 53328528744465) (lf 136354475212896) (lf 53328528744465) (lf 53328528744465)) (lf 35738221944865) (lf 15101304993) (lf 3359063))) (node (node (node (lf 9887797121271134789642) (lf 11677319192) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 8633913991695749628042) (lf 1053962173398212746) (lf 1135039063399170220)) (node (node (lf 14161191059) (lf 14362632278) (lf 14161191059) (lf 14161191059)) (lf 8855301943827497320616) (lf 63228026216531) (lf 136905641238713)) (node (node (lf 120409073868939) (lf 126456722931776) (lf 120409073868939) (lf 120409073868939)) (lf 12685107379) (lf 120410684874907) (lf 3326251)) (node (node (lf 811043) (lf 136355548954736) (lf 811043) (lf 811043)) (lf 598083) (lf 7047274535) (lf 3228003)))) (node (node (node (node (lf 1204359) (lf 3506545) (lf 1204359) (lf 1204359)) (lf 56628003266567) (lf 118210990497927) (lf 132506789404841)) (node (node (lf 43432789794823) (lf 10469425180) (lf 43432789794823) (lf 43432789794823)) (lf 26941189349391) (lf 44535523139599) (lf 7718330451)) (node (node (lf 47832447000599) (lf 11677491246) (lf 47832447000599) (lf 47832447000599)) (lf 4094107701) (lf 7852499029) (lf 3187075)) (node (node (lf 1288047087694594070) (lf 126457662455886) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 68723839311917) (lf 139103322218715) (lf 3350935))) (node (node (node (lf 11208351879) (lf 3391869) (lf 11208351879) (lf 11208351879)) (lf 11879653543) (lf 1646791) (lf 130307900137643)) (node (node (lf 1187857) (lf 10940039198) (lf 1187857) (lf 1187857)) (lf 792729753094504590) (lf 62128917192783) (lf 139104933028083)) (node (node (lf 10330428900450345598984) (lf 14362001462) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 3825655847) (lf 1540278906820018198) (lf 3522833)) (node (node (lf 35736342749209) (lf 14630559834) (lf 35736342749209) (lf 35736342749209)) (lf 139100905971869) (lf 9298167940976811344028) (lf 3375433))) (node (node (node (lf 10403029131) (lf 119856431841296) (lf 10403029131) (lf 10403029131)) (lf 90067113590792198824411146) (lf 113813212455051) (lf 132507057873069)) (node (node (lf 1204243) (lf 11677319203) (lf 1204243) (lf 1204243)) (lf 132503030849709) (lf 123709085556881) (lf 942167)) (node (node (lf 87421711769739) (lf 12483076154) (lf 87421711769739) (lf 87421711769739)) (lf 66524816023577) (lf 136354475983048) (lf 3178789)) (node (node (lf 123705863954589) (lf 16241279077) (lf 123705863954589) (lf 123705863954589)) (lf 1441187618644951072) (lf 106994141352965631956762658) (lf 3473755))) (node (node (node (lf 112710479093899) (lf 548888) (lf 112710479093899) (lf 112710479093899)) (lf 4094042157) (lf 6241787981) (lf 1657386792527921200)) (node (node (lf 12013756563) (lf 15033720928) (lf 12013756563) (lf 12013756563)) (lf 32439284441139) (lf 133605092925651) (lf 2072701)) (node (node (lf 33537051025429) (lf 136352327729216) (lf 33537051025429) (lf 33537051025429)) (lf 103916399648923) (lf 120960977551514) (lf 3457327)) (node (node (lf 1859747) (lf 138555109113976) (lf 1859747) (lf 1859747)) (lf 11953940565911115726914) (lf 128108608643271) (lf 3211625)))) (node (node (node (node (lf 1335443) (lf 3342709) (lf 1335443) (lf 1335443)) (lf 127005338427527) (lf 127008023044231) (lf 136905372803241)) (node (node (lf 87420906365063) (lf 113260167282716) (lf 87420906365063) (lf 87420906365063)) (lf 1360113478899384334) (lf 1504245711217672206) (lf 134706483716275)) (node (node (lf 47830836371463) (lf 123156980039726) (lf 47830836371463) (lf 47830836371463)) (lf 12416622771) (lf 14832804051) (lf 3293443)) (node (node (lf 88521357582479) (lf 136353267253326) (lf 88521357582479) (lf 88521357582479)) (lf 106115557187741) (lf 139103053766861) (lf 3473729))) (node (node (node (lf 13356032135) (lf 3539325) (lf 13356032135) (lf 13356032135)) (lf 12416589993) (lf 15638077641) (lf 129758144315562)) (node (node (lf 82209907429036952849072136) (lf 105563719991326) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 62125695688749) (lf 62128917192721) (lf 139104664576181)) (node (node (lf 32437539397651) (lf 15435874358) (lf 32437539397651) (lf 32437539397651)) (lf 3691307031) (lf 118211661586583) (lf 3490073)) (node (node (lf 53330676293663) (lf 133055537627226) (lf 53330676293663) (lf 53330676293663)) (lf 1581243) (lf 1843297) (lf 3408207))) (node (node (node (lf 11476787339) (lf 131951059927056) (lf 11476787339) (lf 11476787339)) (lf 129205167038635) (lf 129207314800843) (lf 139104396091597)) (node (node (lf 1812127763) (lf 12482723875) (lf 1812127763) (lf 1812127763)) (lf 106114751766673) (lf 132505178546321) (lf 712759)) (node (node (lf 120407060603027) (lf 133053390143546) (lf 120407060603027) (lf 120407060603027)) (lf 105565532881064) (lf 51133398212635) (lf 3309861)) (node (node (lf 123708011454621) (lf 131956831289446) (lf 123708011454621) (lf 123708011454621)) (lf 12953526449) (lf 133056612294818) (lf 3375457))) (node (node (node (lf 918828891648401546) (lf 15033171992) (lf 918828891648401546) (lf 918828891648401546)) (lf 90673421238059478307651596) (lf 14027432139) (lf 132507057856689)) (node (node (lf 1220629) (lf 15704809578) (lf 1220629) (lf 1220629)) (lf 92487031319405306755432466) (lf 133605361377491) (lf 1711436585662906428)) (node (node (lf 85837127663781805736280076) (lf 14630469699) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1548349) (lf 53332555817037) (lf 3309875)) (node (lf 1384611) (lf 14228750536) (lf 1044962122311188646) (lf 3391851)))) (node (node (node (node (lf 2617368583) (lf 3277175) (lf 2617368583) (lf 2617368583)) (lf 3288670247) (lf 1646665) (lf 1117024664621220008)) (node (node (lf 113810124955787) (lf 10469810204) (lf 113810124955787) (lf 113810124955787)) (lf 97318524510351) (lf 114363102478478) (lf 134156727894194)) (node (node (lf 118208171532423) (lf 131953073193006) (lf 118208171532423) (lf 118208171532423)) (lf 12685090997) (lf 2007253) (lf 3514795)) (node (node (lf 10671546511) (lf 14362124374) (lf 10671546511) (lf 10671546511)) (lf 103916399599773) (lf 123709890928797) (lf 3178821))) (node (node (node (lf 1812045835) (lf 86871082516496) (lf 1812045835) (lf 1812045835)) (lf 15637881001) (lf 15638012041) (lf 68727060930667)) (node (node (lf 114910844559501) (lf 119857371365406) (lf 114910844559501) (lf 114910844559501)) (lf 35737416622097) (lf 114912858316945) (lf 1117027414004367540)) (node (node (lf 50029859659795) (lf 16643981366) (lf 50029859659795) (lf 50029859659795)) (lf 35737953558569) (lf 15101255881) (lf 3391773)) (node (node (lf 35736342732817) (lf 126458870415456) (lf 35736342732817) (lf 35736342732817)) (lf 1532063) (lf 1585320401323032608) (lf 3342673))) (node (node (node (lf 13624500363) (lf 10469212184) (lf 13624500363) (lf 13624500363)) (lf 129205167022219) (lf 1053962173398221003) (lf 1135039063399416012)) (node (node (lf 5570256915) (lf 548899) (lf 5570256915) (lf 5570256915)) (lf 132504104607913) (lf 8855446076609906966672) (lf 8121131065)) (node (node (lf 120407194820755) (lf 113262583201856) (lf 120407194820755) (lf 120407194820755)) (lf 1414163272303001642) (lf 1558295504352788506) (lf 3309863)) (node (node (lf 1008911880453079184) (lf 131957099724906) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 581699) (lf 958565) (lf 3514795))) (node (node (node (lf 17043571204103) (lf 16107044888) (lf 17043571204103) (lf 17043571204103)) (lf 12685025453) (lf 14832771277) (lf 132506990739632)) (node (node (lf 117108525670547) (lf 16241680498) (lf 117108525670547) (lf 117108525670547)) (lf 837768498751226002) (lf 981902380739747986) (lf 139104127525053)) (node (node (lf 8117288054694580748428) (lf 16107044931) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 68723839311931) (lf 51133398229021) (lf 3522871)) (node (lf 1482921) (lf 56630687948871) (lf 66528037642343) (lf 3178861))))) (node (node (node (node (node (lf 548871) (lf 3408241) (lf 548871) (lf 548871)) (lf 56628003282983) (lf 127007486189767) (lf 108807751456828358694338600)) (node (node (lf 25840603750411) (lf 10469269532) (lf 25840603750411) (lf 25840603750411)) (lf 15906218125) (lf 15906480269) (lf 1990771)) (node (node (lf 17044108140551) (lf 11677384750) (lf 17044108140551) (lf 17044108140551)) (lf 3825639475) (lf 6241820755) (lf 1139544861982818492)) (node (node (lf 1302559) (lf 119860592590926) (lf 1302559) (lf 1302559)) (lf 35738221977629) (lf 68725987057693) (lf 3506491))) (node (node (node (lf 11208302727) (lf 3187075) (lf 11208302727) (lf 11208302727)) (lf 3288670217) (lf 7047028745) (lf 1630362445917274154)) (node (node (lf 6420178585566483398790) (lf 136349911810076) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 96218744414351) (lf 53331750412361) (lf 68727597867123)) (node (node (lf 31337759301653) (lf 12885426230) (lf 31337759301653) (lf 31337759301653)) (lf 16443154581) (lf 5839151175) (lf 3293453)) (node (node (lf 35736342749213) (lf 136353804124246) (lf 35736342749213) (lf 35736342749213)) (lf 106115557073053) (lf 139103053652125) (lf 3211591))) (node (node (node (lf 5033385995) (lf 9664225296) (lf 5033385995) (lf 5033385995)) (lf 58827831894059) (lf 99740291233316286277107722) (lf 110016824881924623227781164)) (node (node (lf 7674638256168252850316) (lf 133051511095326) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416572945) (lf 123709085573265) (lf 991319)) (node (node (lf 50031738707979) (lf 117660227125306) (lf 50031738707979) (lf 50031738707979)) (lf 66524816023605) (lf 123159665344712) (lf 3473695)) (node (node (lf 53330676293657) (lf 138553498501216) (lf 53330676293657) (lf 53330676293657)) (lf 1441187618913452080) (lf 15101206689) (lf 3539287))) (node (node (node (lf 86321394720907) (lf 442392) (lf 86321394720907) (lf 86321394720907)) (lf 1417261) (lf 1679437) (lf 1974385)) (node (node (lf 10403111059) (lf 14630469667) (lf 10403111059) (lf 10403111059)) (lf 8855234388183685070992) (lf 63228026183699) (lf 16712114361)) (node (node (lf 6862900449933387776138) (lf 128655746220096) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 12685107371) (lf 120960977617098) (lf 3375405)) (node (node (lf 1368227) (lf 138554572243056) (lf 1368227) (lf 1368227)) (lf 630851) (lf 6913024071) (lf 3309923)))) (node (node (node (node (lf 1335431) (lf 3539313) (lf 1335431) (lf 1335431)) (lf 88859811120682653817520134) (lf 127008023109831) (lf 136904835915977)) (node (node (lf 43433863667727) (lf 102265050841116) (lf 43433863667727) (lf 43433863667727)) (lf 26941189316623) (lf 1504246261309063238) (lf 7718330419)) (node (node (lf 30238650327059) (lf 113261375242286) (lf 30238650327059) (lf 30238650327059)) (lf 7852204085) (lf 6241820693) (lf 3195139)) (node (node (lf 1288047087694594062) (lf 128656685744206) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 68723839311901) (lf 123709890977949) (lf 3375425))) (node (node (node (lf 13355835527) (lf 3416479) (lf 13355835527) (lf 13355835527)) (lf 12416524455) (lf 15638012103) (lf 129758144512202)) (node (node (lf 44532435656719) (lf 95668115193886) (lf 44532435656719) (lf 44532435656719)) (lf 1450033) (lf 53331750412305) (lf 136905641320661)) (node (node (lf 1269787) (lf 14630469686) (lf 1269787) (lf 1269787)) (lf 3825655831) (lf 14430134471) (lf 3211543)) (node (node (lf 53328528793625) (lf 126458467762266) (lf 53328528793625) (lf 53328528793625)) (lf 139100905906333) (lf 9298167940976811278492) (lf 3162443))) (node (node (node (lf 11476770955) (lf 123154966773776) (lf 11476770955) (lf 11476770955)) (lf 90068884478223274941366282) (lf 129207314784459) (lf 139104127639757)) (node (node (lf 1812111379) (lf 11678277678) (lf 1812111379) (lf 1812111379)) (lf 132503030849705) (lf 132505178579089) (lf 942135)) (node (node (lf 102815008792731) (lf 126456320278586) (lf 102815008792731) (lf 102815008792731)) (lf 94300641405253634983526424) (lf 136354475966664) (lf 3195173)) (node (node (lf 123705863954577) (lf 16643981413) (lf 123705863954577) (lf 123705863954577)) (lf 12953559225) (lf 133606435250403) (lf 3490139))) (node (node (node (lf 95118293082253) (lf 13825064984) (lf 95118293082253) (lf 95118293082253)) (lf 7315267629) (lf 7315529805) (lf 1657386792527724592)) (node (node (lf 14161240211) (lf 15435874339) (lf 14161240211) (lf 14161240211)) (lf 32439284424723) (lf 118211795902611) (lf 68727329366109)) (node (node (lf 51131384569877) (lf 138551351017536) (lf 51131384569877) (lf 51131384569877)) (lf 12550824107) (lf 120410617757850) (lf 3506479)) (node (lf 368681) (lf 1679561) (lf 128108608413863) (lf 3309929)))) (node (node (node (node (lf 89070240874630) (lf 3162487) (lf 89070240874630) (lf 89070240874630)) (lf 783718705347707014) (lf 963883583378350214) (lf 136904835670185)) (node (node (lf 113809185431687) (lf 117658213859356) (lf 113809185431687) (lf 113809185431687)) (lf 1360112928808026126) (lf 114912858267791) (lf 134706483585203)) (node (node (lf 47832447049751) (lf 11677769774) (lf 47832447049751) (lf 47832447049751)) (lf 12685058227) (lf 16443416787) (lf 3326211)) (node (node (lf 10805829775) (lf 138552290541646) (lf 10805829775) (lf 10805829775)) (lf 139101174472891) (lf 121510733389981) (lf 3506497))) (node (node (node (lf 7305658333200028598407) (lf 3383707) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879653513) (lf 14027399305) (lf 1062978719843958954)) (node (node (lf 97316511015053) (lf 10603749406) (lf 97316511015053) (lf 97316511015053)) (lf 35737416622121) (lf 101553310987325458780586000) (lf 139104933028053)) (node (node (lf 32437539397643) (lf 15704342582) (lf 32437539397643) (lf 32437539397643)) (lf 11437233557518980268054) (lf 118211594469526) (lf 3522841)) (node (node (lf 18143888220177) (lf 136354072559706) (lf 18143888220177) (lf 18143888220177)) (lf 1581231) (lf 53332555735073) (lf 3457359))) (node (node (node (lf 13624270987) (lf 133050571571216) (lf 13624270987) (lf 13624270987)) (lf 129204227498123) (lf 120410416439435) (lf 139104396091565)) (node (node (lf 3422740499) (lf 12483584058) (lf 3422740499) (lf 3422740499)) (lf 132504104607917) (lf 132506252353681) (lf 13798705061769037660214)) (node (node (lf 102814874558603) (lf 136351925076026) (lf 102814874558603) (lf 102814874558603)) (lf 1531963) (lf 1558296054712647754) (lf 3326245)) (node (node (lf 123708011454609) (lf 133056342933606) (lf 123708011454609) (lf 123708011454609)) (lf 12953526433) (lf 827491) (lf 3408225))) (node (node (node (lf 918828892453707914) (lf 827416) (lf 918828892453707914) (lf 918828892453707914)) (lf 11879686315) (lf 14832738507) (lf 132507057660081)) (node (node (lf 29139004497941) (lf 16107044899) (lf 29139004497941) (lf 29139004497941)) (lf 133603213615283) (lf 120410953375891) (lf 1711436585126035516)) (node (node (lf 121506840682651) (lf 15033172035) (lf 121506840682651) (lf 121506840682651)) (lf 35738222026805) (lf 68725987057755) (lf 3326259)) (node (lf 1417379) (lf 1630279) (lf 127558852591782) (lf 3457387)))) (node (node (node (node (lf 4764852231) (lf 3342711) (lf 4764852231) (lf 4764852231)) (lf 3825541159) (lf 5436416071) (lf 1925227)) (node (node (lf 113811198697611) (lf 126454307012636) (lf 113811198697611) (lf 113811198697611)) (lf 11879702695) (lf 114363102445710) (lf 134156727763122)) (node (node (lf 86871553228934) (lf 133052584837166) (lf 86871553228934) (lf 86871553228934)) (lf 12416622741) (lf 1745045) (lf 3547567)) (node (node (lf 720663361889681550) (lf 126458199326806) (lf 720663361889681550) (lf 720663361889681550)) (lf 139100906021037) (lf 139103322218701) (lf 3195205))) (node (node (node (lf 5033271307) (lf 95667175669776) (lf 5033271307) (lf 5033271307)) (lf 15637749897) (lf 1663051) (lf 68726792478765)) (node (node (lf 114910844690577) (lf 123155906297886) (lf 114910844690577) (lf 114910844690577)) (lf 62126769446959) (lf 123709085573321) (lf 1135041812513849524)) (node (node (lf 32437673615371) (lf 16912449590) (lf 32437673615371) (lf 32437673615371)) (lf 35737953558553) (lf 16711950551) (lf 3522845)) (node (node (lf 53328528777233) (lf 128657893703776) (lf 53328528777233) (lf 53328528777233)) (lf 1433759) (lf 193520556703776) (lf 3162451))) (node (node (node (lf 7453250302387237781643) (lf 10603446296) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 6862972516324592599178) (lf 981897982156300426) (lf 1135039063399415980)) (node (node (lf 5570453523) (lf 13825064995) (lf 5570453523) (lf 5570453523)) (lf 132503030800529) (lf 8855446076609906933904) (lf 8121032761)) (node (node (lf 120407194820747) (lf 117660629778496) (lf 120407194820747) (lf 120407194820747)) (lf 1414163272303001626) (lf 121510733439179) (lf 3326247)) (node (node (lf 319523) (lf 136355146301546) (lf 319523) (lf 319523)) (lf 614467) (lf 1892455) (lf 3539297))) (node (node (node (lf 43431850270727) (lf 16241279000) (lf 43431850270727) (lf 43431850270727)) (lf 11879686285) (lf 15906513101) (lf 1085497268139327664)) (node (node (lf 117110136348821) (lf 16643981347) (lf 117110136348821) (lf 117110136348821)) (lf 1089973376486105250) (lf 1089988771796639890) (lf 139104597410012)) (node (node (lf 8117414157133615939732) (lf 16241279043) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33539064504349) (lf 68725718605853) (lf 3211577)) (node (lf 1482925) (lf 47834057990151) (lf 62129454243913) (lf 3244397))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3457393) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 30239724199943) (lf 113812943986823) (lf 136905372803303)) (node (node (lf 43432789794827) (lf 10940022812) (lf 43432789794827) (lf 43432789794827)) (lf 8707709976289488486540) (lf 8707854109071898132620) (lf 7852679267)) (node (node (lf 30238650343447) (lf 102266258800686) (lf 30238650343447) (lf 30238650343447)) (lf 4094074931) (lf 7852433491) (lf 1139544861982818492)) (node (node (lf 18144022454287) (lf 123159127523406) (lf 18144022454287) (lf 18144022454287)) (lf 68723839311925) (lf 123709890978005) (lf 3522875))) (node (node (node (lf 13355786375) (lf 3219847) (lf 13355786375) (lf 13355786375)) (lf 7046832169) (lf 12101532530700077023240) (lf 1630361895557480490)) (node (node (lf 7600842263877932630150) (lf 138548935098396) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 11745452175) (lf 62127843434569) (lf 68727329415221)) (node (node (lf 31337759285257) (lf 548918) (lf 31337759285257) (lf 31337759285257)) (lf 9002857885867424759956) (lf 5839151127) (lf 3457297)) (node (node (lf 53328528793629) (lf 138552827412566) (lf 53328528793629) (lf 53328528793629)) (lf 139101174472877) (lf 9298167940976811344076) (lf 3293511))) (node (node (node (lf 5033517067) (lf 113259361976336) (lf 5033517067) (lf 5033517067)) (lf 58827026554891) (lf 120410416455883) (lf 139104396091627)) (node (node (lf 7674638256168252850312) (lf 136350046027806) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62126769446953) (lf 132505178595473) (lf 991287)) (node (node (lf 85231410240267290920763402) (lf 119859250413626) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 35737953443865) (lf 136354475983060) (lf 3490079)) (node (node (lf 53330676293649) (lf 15435874405) (lf 53330676293649) (lf 53330676293649)) (lf 1441187618913452064) (lf 123709823778976) (lf 3359067))) (node (node (node (lf 95117487743115) (lf 12482723864) (lf 95117487743115) (lf 95117487743115)) (lf 3288703019) (lf 5436448843) (lf 62129722695761)) (node (node (lf 12013723795) (lf 14631067738) (lf 12013723795) (lf 12013723795)) (lf 8855301943827363070096) (lf 102158438002440724053245970) (lf 16712016057)) (node (node (lf 8043618172539877081226) (lf 131954281152576) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 12685107355) (lf 990912328639266970) (lf 3359023)) (node (node (lf 1400995) (lf 136355683172466) (lf 1400995) (lf 1400995)) (lf 696387) (lf 6913024039) (lf 3342691)))) (node (node (node (node (lf 1204363) (lf 3277173) (lf 1204363) (lf 1204363)) (lf 127005338443943) (lf 118211393151111) (lf 136904835915945)) (node (node (lf 87420906365067) (lf 105563585773596) (lf 87420906365067) (lf 87420906365067)) (lf 1360113478899417126) (lf 1504246261309063182) (lf 7718199347)) (node (node (lf 47830836371475) (lf 117659421818926) (lf 47830836371475) (lf 47830836371475)) (lf 4094074901) (lf 7852433429) (lf 3227907)) (node (node (lf 1288047087694561294) (lf 131955220676686) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 95509714816837451367415836) (lf 139103053766869) (lf 3408193))) (node (node (node (lf 11208417415) (lf 3473789) (lf 11208417415) (lf 11208417415)) (lf 11342766217) (lf 13490512009) (lf 129758144512170)) (node (node (lf 44533509398537) (lf 10603642910) (lf 44533509398537) (lf 44533509398537)) (lf 35737416622125) (lf 62127843434513) (lf 136905641320629)) (node (node (lf 32437673631771) (lf 15033172022) (lf 32437673631771) (lf 32437673631771)) (lf 3691405351) (lf 14430134423) (lf 3375385)) (node (node (lf 35736342749201) (lf 128657491050586) (lf 35736342749201) (lf 35736342749201)) (lf 7084401006900703232156) (lf 9298154428528259072156) (lf 3293515))) (node (node (node (lf 13624254603) (lf 126453501706256) (lf 13624254603) (lf 13624254603)) (lf 90068884532266470469812234) (lf 120410282221707) (lf 139104127639725)) (node (node (lf 3422724115) (lf 442403) (lf 3422724115) (lf 3422724115)) (lf 132504104607919) (lf 132506252353737) (lf 843863)) (node (node (lf 120407194837147) (lf 128655343566906) (lf 120407194837147) (lf 120407194837147)) (lf 136902151184565) (lf 1794139) (lf 3227941)) (node (node (lf 106113677893777) (lf 16912449637) (lf 106113677893777) (lf 106113677893777)) (lf 12953559217) (lf 128658297348258) (lf 3539291))) (node (node (node (lf 112710479126669) (lf 14362001432) (lf 112710479126669) (lf 112710479126669)) (lf 7315365933) (lf 6241755149) (lf 1657386792259289136)) (node (node (lf 14161436819) (lf 15436374118) (lf 14161436819) (lf 14161436819)) (lf 63225878470707) (lf 133605361361107) (lf 1711436585663037532)) (node (node (lf 85835946946058649289785356) (lf 13825065027) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 12550824091) (lf 1810525) (lf 3522863)) (node (lf 434217) (lf 1745097) (lf 127558852821190) (lf 3342697)))) (node (node (node (node (lf 1006706695) (lf 3211639) (lf 1006706695) (lf 1006706695)) (lf 1035920284480454790) (lf 1035941177416278150) (lf 1080992019110232232)) (node (node (lf 113810124972175) (lf 119857237147676) (lf 113810124972175) (lf 113810124972175)) (lf 97318524510375) (lf 114363102478534) (lf 133605898215603)) (node (node (lf 84023517546404981246148614) (lf 126455514972206) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 12148170901) (lf 14295916693) (lf 3350935)) (node (node (lf 10671579287) (lf 119861129461846) (lf 10671579287) (lf 10671579287)) (lf 103916399665309) (lf 139103053766813) (lf 3522881))) (node (node (node (lf 109962438189190) (lf 9663873040) (lf 109962438189190) (lf 109962438189190)) (lf 15637815465) (lf 1908937) (lf 129207784521898)) (node (node (lf 114908697059469) (lf 113260301500446) (lf 114908697059469) (lf 114908697059469)) (lf 26941189333009) (lf 123709085573325) (lf 139104933028021)) (node (node (lf 50031738724379) (lf 16107044918) (lf 50031738724379) (lf 50031738724379)) (lf 1515577) (lf 15101255893) (lf 3244315)) (node (node (lf 35736342732825) (lf 138553095848026) (lf 35736342732825) (lf 35736342732825)) (lf 1581215) (lf 193520556802128) (lf 3490127))) (node (node (node (lf 11476885643) (lf 136349106503696) (lf 11476885643) (lf 11476885643)) (lf 129205167055019) (lf 129206509461643) (lf 132507057627309)) (node (node (lf 5570224147) (lf 12885426211) (lf 5570224147) (lf 5570224147)) (lf 132503030833297) (lf 8265082710607389065360) (lf 2039929)) (node (node (lf 120407060603019) (lf 138550948364346) (lf 120407060603019) (lf 120407060603019)) (lf 33539064487963) (lf 1558296054712647706) (lf 3162407)) (node (node (lf 864779649745649808) (lf 136354877866086) (lf 864779649745649808) (lf 864779649745649808)) (lf 12953460897) (lf 860261) (lf 3473761))) (node (node (node (lf 1171471) (lf 15435874328) (lf 1171471) (lf 1171471)) (lf 12684992683) (lf 15906480331) (lf 132506789224625)) (node (node (lf 46731190542357) (lf 16107462768) (lf 46731190542357) (lf 46731190542357)) (lf 133602810945683) (lf 133605092909203) (lf 139104664527069)) (node (node (lf 103914386186381) (lf 15435874371) (lf 103914386186381) (lf 103914386186381)) (lf 35738222026797) (lf 53332555816989) (lf 3359031)) (node (lf 1482915) (lf 47834058006599) (lf 127008761233574) (lf 3506539)))) (node (node (node (node (lf 2617434119) (lf 3424633) (lf 2617434119) (lf 2617434119)) (lf 2751782921) (lf 7047028807) (lf 59930564976683)) (node (node (lf 113810124955783) (lf 128653330300956) (lf 113810124955783) (lf 113810124955783)) (lf 97318524477583) (lf 113813011087502) (lf 1099011914909499570)) (node (node (lf 117658348609682) (lf 136351119769646) (lf 117658348609682) (lf 117658348609682)) (lf 16443187381) (lf 16443482325) (lf 3383707)) (node (node (lf 1318945) (lf 128657222615126) (lf 1318945) (lf 1318945)) (lf 139100906021021) (lf 123709890863261) (lf 3293509))) (node (node (node (lf 1812062219) (lf 9664118800) (lf 1812062219) (lf 1812062219)) (lf 1400875) (lf 58829979639883) (lf 68727060930637)) (node (node (lf 6493974569610265067656) (lf 126454441230366) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62125695688721) (lf 132505178595529) (lf 1135043461982617780)) (node (node (lf 50029859659787) (lf 105565599039546) (lf 50029859659787) (lf 50029859659787)) (lf 66524816023607) (lf 16711868617) (lf 3359007)) (node (node (lf 53330676293661) (lf 131956428636256) (lf 53330676293661) (lf 53330676293661)) (lf 105565599940766) (lf 1585320401323032608) (lf 3277139))) (node (node (node (lf 1155085) (lf 286744) (lf 1155085) (lf 1155085)) (lf 8633859947400709554314) (lf 1053955576194228362) (lf 1080994218401956012)) (node (node (lf 10403094675) (lf 13825761358) (lf 10403094675) (lf 10403094675)) (lf 132504104607889) (lf 8855446076609772716176) (lf 1693419988130267192)) (node (node (lf 120409073901723) (lf 119859653066816) (lf 120409073901723) (lf 120409073901723)) (lf 1414163272302936090) (lf 121510733439131) (lf 3244331)) (node (node (lf 352291) (lf 138554169589866) (lf 352291) (lf 352291)) (lf 680003) (lf 7047274595) (lf 3162467))) (node (node (node (lf 25840603766799) (lf 16643981336) (lf 25840603766799) (lf 25840603766799)) (lf 15906250925) (lf 14027432077) (lf 132506990543024)) (node (node (lf 116560313360530) (lf 16644333688) (lf 116560313360530) (lf 116560313360530)) (lf 8929061900174174208146) (lf 1089990970819895442) (lf 139104597409980)) (node (node (lf 8117414157133615939724) (lf 16643981379) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 68723570860085) (lf 68725987057749) (lf 3359035)) (node (lf 98967590600866) (lf 56630151012359) (lf 62129454243881) (lf 3342701))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2422321c5d90c85 0x210a4f6c2bf0592 0x27b64f6883d057a 0xfca4f7c4ab0919) (w 0x10a424d49f18862 0x1b3c4d249f3893e 0x27de03f829093eb 0x1e3439fc8350e7d)) (q (w 0x1e324fdc18b13f3 0x27e41e449fd906a 0x28060a0818a93ff 0x1e5a501c4bb0935) (w 0x28161e587978e3a 0x1d1c1e5871b0f29 0x207e410881e940f 0x17ba504c1411291))) (q (q (w 0x20d43b34a0b8b9a 0x283e0d985bc941b 0x63c508c73f0fa5 0x285641a877e9427) (w 0x12cc41d4a178fa6 0x71c2de4a199186 0x28764fe87669437 0x186a50fc4530ac9)) (q (w 0x11cc4f84a218462 0x200a512c49d1447 0x13041f94a27906a 0x1c743a44a298976) (w 0x1ca63ed87288e93 0xf2a515ca0d1005 0x15dc4504a2d857a 0x20243a24a2f9362)))) (q (q (q (w 0x70c2de4a318ed6 0x1b144ce4a338966 0x27d44eb4a358d86 0x5040c649f5946a) (w 0x243a51bc1b3146b 0x24ea51cc91f0d8a 0x24aa51dc6c50da6 0x28f651d89a50d8e)) (q (w 0x24ca512ca25093d 0x275a51fc6c30d8e 0x275e51f893b0da2 0x213251fc2450521) (w 0x52520c1b3035e 0x1dc2521c1e905f2 0xbc43a58771904a 0xdec1e24a4583e2))) (q (q (w 0xc7e18f86be948f 0x29261478a1d148d 0xfca525c025006d 0x293621484170972) (w 0x63a527ca310319 0xbea528c1ad020e 0x9e437f4a538626 0x28543c64a5584ee)) (q (w 0x2966323867894af 0x171c52dc5111445 0x1a7252ec56b0ad2 0x27e40c74a5f8d56) (w 0x20b43ea4a618792 0xed44564a639056 0x238c00a4a65876e 0x22cc1d488c894cf))))) (q (q (q (q (w 0x29ae3ed87d894d3 0x29be2dd8a6d8f2a 0x20243da4a718792 0x1ede3ed87b68f6b) (w 0x28442dd4a738eda 0x20ac416878e94eb 0x29e641a87c694ef 0x1c6c3c24a7b8fa6)) (q (w 0x29fe416878094fb 0x29f43e64a818e82 0x239e473801494fb 0x52541ca791051) (w 0x236400a49039206 0x23ae475801491b3 0x1e8246ac8d50029 0x2a163aa83eb0e2e))) (q (q (w 0x125a543c4bd07e5 0x16245434a89881a 0x16742cc83f2950f 0x2a36223856a9517) (w 0x29b41e44a8f8b26 0x1dae38c876a9523 0xa4a549c7930526 0xfca3b3c71f0ece)) (q (w 0x20d43bb4a95896e 0x2a5e174835c8eef 0x24a23e1c8350f85 0x249254cc9930d8e) (w 0x2a764ae8a9b8da6 0x2a7e45786d31171 0x1dba468c8d10029 0x1b4c49e476f8e3a)))) (q (q (q (w 0x2a8e2c983f29543 0x20aa3e1c7c30fa5 0x1c6c3a3482b905a 0x1d1e47181fe8e37) (w 0x231a471c79b07d5 0x1d52552c8af0d8e 0x15aa38bc1f10e2e 0x28343e9475588aa)) (q (w 0x95e12b8632954f 0x2aa649286c712d5 0x2aae49786c71385 0x1a6a3bcca7f0ef1) (w 0x17343174aad8d56 0x2ac654983c8955f 0x1f4c559c8350f61 0x2ade41687c8956b))) (q (q (w 0x279255cc4030939 0x1d1255dc921059e 0x2afe2488abd8f6a 0x2b064d086071339) (w 0x17d2561c6530cfd 0x292562c20f0c16 0x2b1e24e849700aa 0x171c24b847507e5)) (q (w 0x2b2e22a85649593 0x2b361bd8379114d 0x52567ca07031d 0x237c00a4ad1919a) (w 0xa4c518818e91bf 0x944328863095a7 0x195c33c46318892 0x1a02526c3f3149a)))))) (q (q (q (q (q (w 0x1a0256ac22b0462 0x137a56bc431086e 0x127424f843108e6 0x2b6e38c880695b3) (w 0x15f44d44add8cde 0x18ca56fc899138a 0x198a570c2770506 0x20d43f84ae388fa)) (q (w 0x2b9e208849c95cb 0x2ba61c1824506bd 0xf2a575c2bb0795 0x11cc2304a939526) (w 0x19ac51387f095db 0x27f43f84aef8c46 0x117a578c3c70fe3 0x2bce2b4856d08ea))) (q (q (w 0x127257acae51051 0x295c1ae4af78942 0x7144374af9878e 0x2bf6412870895f7) (w 0x2bfe0f880070e96 0x19fa580c241048e 0x91414a4b03855a 0x2c1e19e886e960b)) (q (w 0x2c261488a1d0791 0x1c263858709000d 0x2012385c4290831 0xc424e48059056) (w 0x2c3635186f09617 0x126a587c15b11d5 0x1da2385c49f0e16 0x1e063c08b11905a)))) (q (q (q (w 0xcfe19e833f10fd 0xd7a589ca57078d 0x91448f4b1594ae 0xcf44914b1792aa) (w 0x2c6e0af85689633 0x1e1a58ec4bf07e5 0x7ac2e8471d8e3a 0x1e1e50a88288ba3)) (q (w 0x127a58fc6390de1 0x15431b4b2188a6 0x191c3174b2380a6 0x1ec651387b0964b) (w 0x1c6640387190f25 0x21ca403c6470df9 0x163c5514a27867a 0x15a2593c5651547))) (q (q (w 0x20243fa4b2982c2 0x1c0c19186fc9657 0x2cbe1228624965b 0x1c0a598c82d0fe5) (w 0x19e2599c3730c72 0x28ac1484b358c12 0x1fce58887f29457 0x1ef63cd88250f79)) (q (w 0x1e6c3d6c8250f59 0x2a1a588c3eb0886 0x28c5684a878b0e 0x114c2b64b37813e) (w 0x2cee1ca87009673 0x214a59ec6b50e01 0xaf459fc91b0576 0x27b459f4b418512))))) (q (q (q (q (w 0x2d0e31d86f4967f 0x105a1a0c34112d5 0x2d1e29a8b458856 0x15b25a4c51107e5) (w 0x18ec3364b4b89e6 0x2d3e206849e969b 0xfca5a8c0510935 0x16242b24b538b12)) (q (w 0x2d5e1c1888e96ab 0x2d6601780330a69 0x10c45adc51907e5 0x28c24d4b5d88f6) (w 0x2d86201849696bf 0xfca5b1c4750ad1 0x8dc30c4b65888e 0xfca30cc6790cfe))) (q (q (w 0x14ec1f94b678a36 0x103c29a4b698a6e 0x2db60e585c696d7 0x2dbe1f985190ad1) (w 0xfca5b8c54307e5 0x18e45814b738856 0x2dde28983f296eb 0x2a522c3c58716a5)) (q (w 0x218400a4a95897a 0x1c7c41486f490c3 0x1c57e879a8e3f 0xbb457f4afd87d6) (w 0xc8c35f4b5385d6 0x7ce0f9801496f3 0x1522267c4cf07e5 0x1ba25bdc3ed07e2)))) (q (q (q (w 0x2a140f84b7d8bf2 0x2dfe21885c6950b 0x1bf25c0c3730e05 0x3a40904b838a36) (w 0x2e1e2158414970b 0x16b25c4ca910b71 0x16f22d5c5ab07e2 0x1f6c40545ad8966)) (q (w 0x164c226856a9717 0x2e3e28f8698971b 0x125a5c8c4ef0ad2 0x16342b44b9388a6) (w 0x2e5e2158534972b 0x24145ccc07f107d 0x11ec24180c29737 0xa0c314865e973b))) (q (q (w 0x1c0437e869908ee 0x2e8650885b8973f 0x2d8c2b64ba38316 0x2e96084818a96c7) (w 0x6325d3c82d0e81 0xdec0d7835d1502 0x75426585c69753 0x10cc21485f49757)) (q (w 0x2ebe2e68698975b 0x2e945d8ca8106bd 0x16422f4ba5825e 0xf1a5d9c5690aca) (w 0x12043304bb5871a 0x155438f87c6976f 0x2ee616d867a8e3f 0x12ac2478ab50b6d))))))) (q (q (q (q (q (q (w 0x2ef631d86209777 0x10be013842f006d 0x63a5dfc6070d01 0x2e9c3e44bc19736) (w 0x5042ac8a010f93 0x2dc62a08b70974f 0x1562267c4c9099d 0x2eda5e1c43f0262)) (q (w 0x2ede340867904fe 0x1fd63fa88090f95 0x2f1621f86270aaa 0x2b5c33d865707e5) (w 0x2f2650885bc978f 0x2042568bcb831a 0x2f3e097818a979b 0x2f4641b81a310b5))) (q (q (w 0x3240628021006d 0x2f4e20685348043 0x2d425eac5750ab1 0x29ec2dc4b5180b2) (w 0x18b25ecc55717af 0x25c24e4bdb8c9a 0x1f665c587d897bb 0x12325c5c4f31221)) (q (w 0x62a5efc5bd156a 0x12ac3344be19792 0x2f96255891a97c7 0x22225f3c7d50b71) (w 0x15dc4908be9873e 0x1e841f54beb8aea 0x2fb6361891e8f43 0x1bd25f7c6c71209)))) (q (q (q (w 0x29944844bf194ee 0x2414368891697e7 0x2fde368890497eb 0x2fb648b853917d9) (w 0x2fe6484837b120d 0x245c5f686cf121d 0x2fee367891697db 0x9725fec25b1485)) (q (w 0x62a5ffc2fb001e 0x1e5c5da4c019422 0x1e643bd4c038fba 0x126c01684968ef7) (w 0x103c014849e980b 0xeec5fc4c0796d6 0xd725fcc8ad14ca 0x2fec4874c098706))) (q (q (w 0x19a43ec85b697f7 0x30362618c049817 0x247a607c19f0b8d 0x1a643568c1197de) (w 0x10625f6cbed0b9a 0x632609c497180a 0x12ac3364c159422 0xcc5fe8bfe982f)) (q (w 0x1afc30785ef0be2 0x1a8431b831903fe 0x19445fa85cd0d32 0x2fb41f984770c9a) (w 0x29ec2dd4bff919a 0x1f7c412879a9833 0x14b42f7479b87d6 0x24342558c0b0bf2))))) (q (q (q (q (w 0x11f44908a890aea 0xfcc48884770c9a 0x2ffc31c84eb09e6 0x241260dcbf50b9a) (w 0x306c60ec90f0da6 0x14f460e4c1b9236 0x105260dcc1b1226 0x17bc60fc5f10066)) (q (w 0x308e20885f69843 0x28862f78a210bed 0x288451c852d17fd 0x306e60d8bf50b9a) (w 0x2ffc60d86491691 0x306e0a08bf897ff 0x1bf2612c35b06c2 0x10f43194c278d56))) (q (q (w 0x5041b04c29847e 0x30b60e3883c9857 0x2d52617c4491825 0x5042ac4b55889a) (w 0x1e7e3cf83ea9863 0x1a62619c44d0ac9 0xc6435f4c358b92 0xf2261bc6990d42)) (q (w 0x7145f94c398e32 0x2ad42dd4bf3835a 0x30f60408c3b891e 0x5040988be9120d) (w 0x1ef63de83ea97d3 0x8fc1b68c25120d 0x1f6c3e64c2585d2 0xf1c4fe87c6987f)))) (q (q (q (w 0x27f65f988628f8f 0x1172601cc030b71 0x3106317862d00b6 0x1ac4621c5990df9) (w 0x15d437e8920988b 0x14642e34c478ade 0x312e54586fc9893 0x31361b4827704b9)) (q (w 0x3082627c51b0d31 0x1c0c61b853d0dc2 0x313c1f984750892 0x18b402d8c4d0d32) (w 0x2fd455785cd0d42 0x2f52627c8cd17fe 0x20a43e686f31836 0x1dfc3c288350fb6))) (q (q (w 0x15d41b68c25120e 0x1e1c379477f9242 0x2444381877e8f9b 0x2fb41f9844d08ea) (w 0x1a643518c4f1226 0x18b402d8c4d087a 0x2fd455785cd0d42 0x19e23bfc8cd17fe)) (q (w 0x2040c648358c0e 0x241e19e83ca919b 0x2afe0408abf0319 0x173a525c22f1495) (w 0x7a417f45cf83d6 0x8560f2821485ff 0x9722e9c1eb0ba5 0x79c130425d83ce)))))) (q (q (q (q (q (w 0x97e0f3825e84c3 0xc0210bc1e5042d 0x7a417e430183d2 0xbee0f482fa85fb) (w 0x294a131c1e704c5 0xf0459f4a5383d2 0x2cde04d8b36967f 0x9325f6c1e91899)) (q (w 0xf6c200424d83be 0x11161ee84448803 0x93a221c3dd0885 0x175c302424f83be) (w 0x1aa62ed86a88c0b 0xbc2179c1e105e5 0x176432242f183c2 0x139e1ef84e68c8b))) (q (q (w 0x832125c1df0495 0x78c2e5420d83ba 0x172e0f08a4483c7 0x1a522c1df1601) (w 0x1c5400347138e26 0x1c3638680068e2b 0x1a387c70f000d 0x1d2c0f840078e22)) (q (w 0x1d2e3a681f08e23 0x7c23a6c74f03e1 0x1d4c0f8474f8ea2 0x9ce3b2827283e3) (w 0x109a1f5c79d07d5 0x206c36a44278f56 0x1d4e40b86d48ea3 0x1b523b2c81d0da9)))) (q (q (q (w 0x20b439d46d5902a 0x1cc641087308e77 0x1cca393c8090e4d 0x1e6439547338fb6) (w 0x1cd63cc87348e57 0x1f7a39ec7990e79 0x20943d14799904a 0x1d5e41287568f3b)) (q (w 0x1f8236ac8250da9 0x209c39147a3904e 0x1c36413870c8e47 0xfaa3a5c8270e95) (w 0x20643f143eb904e 0x1c3e40c870e8f57 0x1a3a6c8190e99 0x20043a740079002))) (q (q (w 0x1c963e887248e9f 0x1eba3d3c7d10f4d 0x1f4438947af8fa2 0x1e7e3e8879e8e27) (w 0x1d8a3aec78b0eb9 0x1e2c3ba47638f16 0x1c563c587148eeb 0x520f2c1e50029)) (q (w 0x7ac00a41f783ee 0x79e0f3801483d7 0x520f4c1e90029 0x22ac00a41f583ea) (w 0x1f4647780148f17 0x523edc8fb0029 0x221c00a47df91ee 0x1f8e47f80148fc3))))) (q (q (q (q (w 0x7fa00ac8f30029 0x440ff400d801a 0x4e00981fe8023 0x78e2ea83e103c5) (w 0x2f320ffc1a11749 0x7f417d48018362 0x2026077836d04ba 0x3bc0f4841309f5)) (q (w 0x205e53f835c902b 0x7a240cc1371811 0x171a40dc011001a 0xde41e3481d8ade) (w 0x13ec077869a9043 0x209e240867e904b 0x1862416c6531895 0xd6431248878ca6))) (q (q (w 0xf2438c866c9157 0x23ce3e4818c91df 0x1d0247bc4471825 0x144c5c74817902e) (w 0x1a6c28a86a091f7 0x23fe55e818c8a2b 0x6344564b018926 0x2e9602a8460971f)) (q (w 0x19825e6c49d092e 0x302633c868104fe 0x197a60dc7c90ab5 0x310c612c7010506) (w 0x31361c587169887 0x4dc37a8a830ab1 0x2bf2627c3830afa 0x30e21fbc3fd07ee)))) (q (q (q (w 0x15f45e14c3986f6 0x30d62708c3498a3 0x19b2629cb2b1779 0x17243104c5595b6) (w 0x31662708bd298af 0x13ea62dcbf10791 0x17243504c5d81d2 0x132c0e885c698bf)) (q (w 0x14c12f4c618b3e 0x319629e8c1098c7 0x10f421f8a891219 0x31a6096817e98cf) (w 0x2b42632cc651839 0x31ae0088013001a 0xba4636c4e10d39 0x17e410085f498df))) (q (q (w 0x23fe47f848e98e3 0x12bc47f4c738102 0x138462f4c758102 0x181c5db4c5f85d2) (w 0x18e41568c5a98ef 0x316e30386790d02 0xb8263cc3950e05 0x19fc381860b04f6)) (q (w 0x1bca63dc6530cf2 0x10fc38f4c7d9056 0x1b34482471f8c76 0x18e433f4c7f923a) (w 0x320e4fc83c69903 0x198a642c39f0e01 0x322631b8c8784f2 0xac0f24c8b8c5a)))))))) (q (q (q (q (q (q (q (w 0x323e3238c40991b 0x2b42648c4530ad5 0x158e2b18b51180a 0x2a16320863f1509) (w 0x2062649c63b0cd1 0x309437e4c958e3a 0x15aa64bc6b5184b 0x243a64cc43d025a)) (q (w 0x10f42b24c9b8d96 0x322e2298c8a993b 0x327e1e587190cdd 0x3286098857d0aad) (w 0x1aea651c3230e05 0x37c07f46bb8646 0x14d2652c18302fe 0x1aec3814ca7805a))) (q (q (w 0x11d431646bb8dfa 0x133461683c89953 0x30b633d8679055a 0x286a62bc63918ad) (w 0x13343ca883d14d6 0x19e42508679185a 0xeb44848c6b0c16 0x1c0c35983730752)) (q (w 0x22242b78653188e 0x6fc5c44a1b8aee 0x1ef63de84e6985b 0x2fae2b78beb0e05) (w 0x2bf2655c01d0801 0x29ac2db4cad8116 0x168c2d283f2995f 0x2fa444487031963)))) (q (q (q (w 0x10f42aa4be98262 0x1dfc2e684e10c5a 0x32d63cb87b89967 0x1ffa65bc3f10a99) (w 0x8fc55747ff8e2e 0x2e0e28c8b829973 0xf1a578caf10c41 0x20ac3774cbb838a)) (q (w 0x102430485ee997b 0x33062708556997f 0x32fa661c4090bdd 0x10cc33d4cc58b9a) (w 0x32ac2464cc78cfe 0xb7c3404cab891e 0x332e2e68c369993 0x1e9427383e91955))) (q (q (w 0x36c003870d0f7e 0x15642aa803f003a 0x2acc53c848d091e 0x18b2666c5b70fa6) (w 0x13ac34c4ccf8b9a 0x10242fa4cd18d62 0x3356359869a99a7 0x335e32386531765)) (q (w 0x55c66cc4590ad5 0x1924226862c99b7 0x13d40ab8ad099bb 0x111266fc5650ad6) (w 0x106248848d0082 0x1532222c4790181 0xb7c1ec4ce18856 0x339638b87ee99c7))))) (q (q (q (q (w 0x16e2673c02f0429 0x16e2674c6f314c6 0x33b61e38ceb94da 0x1dfc20484371415) (w 0x33c613b825c99df 0x17c2679c1571695 0x1c0a67ac5f7085a 0xde46164cf786ce)) (q (w 0x33ee4fe85b899f3 0x173466784751881 0x33fe080853499fb 0x62a65bc3ed196d) (w 0x10dc52c4d0194ea 0x1bdc33c4d038862 0x1acc17a869a8def 0x15ac07684fc9a0b))) (q (q (w 0x342626785c69a0f 0x15a434e812d152d 0x117400784fa9a17 0x343e29b8d089a1b) (w 0x34461f686091811 0x1aea689c43d0ad5 0x1c5c4094d158ca6 0x346619b83c69a2f)) (q (w 0xfca68dc23f06b5 0x321a68ec5950b22 0x321e31686370902 0xcdc68fc6a30dd1) (w 0x1e5c41583c70de6 0x12842dd87dd0faa 0x1d7c1264c5b98b6 0x181c62d4d218e9a)))) (q (q (q (w 0x16ec53186f498b7 0x852531c5850706 0x194c37e4d238066 0x17c469185ee9a4b) (w 0x349e19b83ca9a47 0xfca694c6490c59 0x14e41f94d2b8c22 0x18342f74d2d8a7e)) (q (w 0x330e3068cc29a5f 0x34c62f7842b1841 0x32b2693c7971a4d 0x192433c4cad810e) (w 0x341e68385649a67 0x34d63278ae10e05 0x15a269bc37b078d 0xdec1e44d3982a6))) (q (q (w 0x14b464e8bde9a77 0x11345ed4c9d87ea 0x1adc1cc870097b7 0x2e343268cf69a7b) (w 0x34fe2fc85ee99ef 0x193c6a0c3ad0e05 0x351613a82e09a87 0x31aa61ccc390cdd)) (q (w 0x22b26a3c3ab075a 0xdec5c44d4997d2 0x22246a387009a97 0x22226a3c56f0aee) (w 0x35362b785771a86 0x34ca6a7c4a10d01 0x1f542db4d33899e 0x32cc48d8ab70956)))))) (q (q (q (q (q (w 0x35465fa8bff0c0e 0x245a6a9c4370aea 0x113448786cf199e 0xfcc6a9891109e6) (w 0x10dc3bf8bff0a22 0x34c4296877e9aa7 0x2fd450585cd0856 0x31fc6088d530eff)) (q (w 0x33bc5fa4d538912 0x13e43504cef89e6 0x244c6a989209aab 0x2ffc6238d509aa7) (w 0x1aac244877f086e 0x2a8c613477f9226 0x2fea6a8cbff188f 0x10ac21b853f1416))) (q (q (w 0x354c3bf89111aa2 0x2f923bfcc1118fe 0x242c48b8ccd0c0e 0x18ec6054be59196) (w 0x2fdc5f24c0b8956 0x10fc63f86850a46 0x354660889190aea 0x246c6a8860717f5)) (q (w 0x246460885f91816 0x349c3744bfb8aea 0x31ac2dc86af0fba 0xab416b82dd038a) (w 0x20f466486811212 0x128425584ad1236 0x1a14465890b199a 0x2fdc666cc1118fe)))) (q (q (q (w 0x10fc2ba852310c6 0x1f1e1bd87c69a4f 0x354632b82d70d05 0x2fee5fd8d271231) (w 0x3442693c37b18b5 0x2fec60e4d538862 0x2fee489877f1242 0x245c5f2860f1a8d)) (q (w 0xf1c53685bc97cb 0xea42558909038a 0x1c04444891b06e6 0xcdc2b785771436) (w 0x245c5f286e9199a 0x148c696886317ee 0x1aac48c843f0d0a 0x1c02484cc7f1822))) (q (q (w 0x242460e4be58506 0x24263bf891317f6 0x173a5fbc7d90b75 0x302c34c891b0c0e) (w 0x2fee48c85f90dc2 0xfa635483e90c09 0xc4c075836f05f5 0x62a666c6e90d3a)) (q (w 0x1bcc5fc8d47820e 0x1f743ea87491056 0x2fce5f989050b72 0x2fe624084770ac9) (w 0x20f416e8d5118d5 0x20f625084ad0d06 0x2fec66686a317e5 0x34b45b1812d10c6))))) (q (q (q (q (w 0x2fce63f84f31822 0x24845fdc593184d 0x13cc6968bf917e6 0x244c60e8c7f1822) (w 0x2fce48489110efe 0x246c08084ab17c1 0x173c2f586070a6a 0x218c0d686e10d32)) (q (w 0x327467f8be09aa3 0x20f264ec569025a 0x12ac48d8ccd0d5e 0x22b40d68d51193a) (w 0x2fe4431812d029e 0x20f62798d2d0ad2 0x30723cdc79b03c5 0x20f62c28889107a))) (q (q (w 0x151264eca6b0fed 0x35461f68ccd87e2 0x2fcc2b7883d1241 0x244c3bf89091222) (w 0x34b23bfcc1118fe 0x307441ec4f317f2 0x2fcc2b7877f184e 0x31fc48489111822)) (q (w 0x242623d83f28eff 0x1a725f9c4ab1925 0x2fea649c6af05ea 0x1bfa41ecd2d107a) (w 0x194c6134bfb8caa 0x13bc5518d5787e6 0x209641286989ab3 0x1dfa661c5cd1985)))) (q (q (q (w 0x2408e477f98ca 0x357611b86169ab7 0x17ba6afc64907e5 0x11c5884d61881a) (w 0x125c2158c12808f 0x35962888a1e9ac7 0x2e3e03b8b37171d 0xfca6b3c4471a0d)) (q (w 0x9e412e4d698892 0x2540488ad09ad7 0x35be32786fe9adb 0x359a64bcc9707e5) (w 0x63c4564d6787e2 0x35ce0968b8e9ae3 0x16ec6bac7d90cd9 0x35e668e856a9aef))) (q (q (w 0x1dc080819b1ae1 0xfcc32686ba9ae3 0x35ee029849a8d77 0x35926bec4570c6e) (w 0x101424b4d658a32 0x34a62248d289aff 0x287c2b584f51ae5 0x3b42b14d7388a6)) (q (w 0x158e2298a1f0ad6 0x12746c0c02b0429 0x1bca6c1c231081a 0xfbc2d44d858d4a) (w 0xb0c16387169b0f 0x362e08a818e9b13 0x32ce6618bff1965 0x2fd26c6c3050b95))))))) (q (q (q (q (q (q (w 0x24443e98a791966 0x32ce60e8c7f19de 0x33ea677c43d0935 0x1552659c9131966) (w 0xfa261acbbd186a 0x9ac38b87ef1026 0xc44334866d044e 0x30d42238910844f)) (q (w 0x1284544843d1a5a 0x232c48a85dd044e 0x2b9453c891f0d0a 0x1bd43eb8adb0fa6) (w 0x1f5441586ef0d46 0x307448c8bf50c76 0x89e490877f121a 0xc463cf88110d51))) (q (q (w 0x244c659822719f5 0x89e48f891b18fe 0x2ffc1f98449199d 0xfa62e68cc319a2) (w 0x1dfc4868bf5183a 0x35c462c85548fdf 0x1f743a4849d18ce 0x204620687d314f2)) (q (w 0x2f4c29c8d711449 0x11f45f448cb881a 0x10c426f88ad122b 0x10f424f8d6d166e) (w 0x29e440885550aae 0x13dc5c5840d0fa6 0x1f743a488cb09c2 0x24345fa891313fa)))) (q (q (q (w 0x89c3f789190efe 0x244c67d8c7f123e 0x1fbe23a8b5a844f 0x89e5f782271839) (w 0x282c408c4371441 0x17d2465c40d0b9a 0x1dc24d4b8b8bf2 0x30d668b86a897d3)) (q (w 0x1a6262cc4570935 0x32ce2758c678d5a 0x33ee27c81610ad9 0x19e2501c4491405) (w 0x181c5448d1788ee 0x34b45fa8d6d8972 0x89c60e877f121a 0x2fd62248496844f))) (q (q (w 0x302258ec4b91639 0xfcc25f8d8f8c22 0x364e5d08a349b23 0x30ba6cac4bf16c1) (w 0x89c48f4c2f87da 0x340c5c183f2844f 0x28143ee4d978c8e 0x36661198680940b)) (q (w 0x10345448ba50939 0x89e5f78226974b 0xbea5f7c4031799 0x345c6044d9b862a) (w 0x2ee63058bb89a2f 0x5042ac87c90321 0x2dde23a8b769b3b 0x173434c85111049))))) (q (q (q (q (w 0x28e436786ab122e 0x1f642de4a39921e 0x12846d0c6691b3f 0x35842fb85f91b06) (w 0x181c6b04d83881a 0x1b04364891f122e 0x127c3a48d729b47 0x337c2de840f0fba)) (q (w 0x15bc2b184530942 0x15d448885851112 0x1dfc4868913044e 0x18ec6c1891699bf) (w 0x337c48c85d30d92 0x2474489877f121a 0x127a48cc9211236 0x246464d491b8822))) (q (q (w 0x13a464d4919923a 0x287c25c84bf07e6 0x15d4488856f0ac6 0x243448e8913044e) (w 0x368c48745638efe 0x174c365877f121a 0x248448e89190ac6 0x40457b8be08ac7)) (q (w 0x2b442078b6b0052 0x4b40a78153115a 0x15bc2798acb0ad2 0x1dfc48685851112) (w 0x24842ba89110ac6 0x158e60e8913044e 0x17d2444c4f91a71 0x3945e949198822)))) (q (q (q (w 0x115c12e492181da 0x35345f5862d0c5e 0x20442f74ad18c8e 0x2bde1f88d149023) (w 0x34ba5f5cb590429 0x8ac10a4c9b880a 0x345623e83f299bf 0x2b4451c83e91195)) (q (w 0x89c3bf890d0b9a 0x158c63f89131222 0x309c29f8bfe87d3 0x15bc51c86c3123e) (w 0x158c63f83e9122e 0x1ac45cf43e9844e 0x2f4c6b8849f144a 0x2cdc6a448cb881a))) (q (q (w 0x12741f68477171e 0x10344888ba51512 0x1b1c29f891e9473 0x13ac23983f3120a) (w 0x22b448a83f295a3 0x127c5c78b370862 0x13ac27b8a3915a2 0x232e20689111196)) (q (w 0xfc423b8c270a99 0x12845d28a8907da 0x232c39f87d30b7a 0x15bc489877f121a) (w 0x158c63f83e9044e 0x286c6968c109197 0x89c4898c1d1196 0x232e488856318fe)))))) (q (q (q (q (q (w 0x14b423e8477092d 0x309c34c853f07e6 0x243c48f8cd10d56 0x173c2b786cf0d86) (w 0x1dfc48688cb122e 0xfa4113856318fe 0x31fc41e8c10844f 0x89e60e82270ac6)) (q (w 0x16b41f4c7d90cdd 0x101c24e45638966 0x244c4fe8226880f 0x1dfe0a4819c844f) (w 0x89a465ca7d06bd 0x2a2c35d422798ca 0x10ac6818bcc8d77 0x41c5d3491387da))) (q (q (w 0x245e28d86e8922b 0x2a2a4fecb5d0df9 0x28e62e38a1b8a86 0x1c02568c6e10df9) (w 0x120433c4b378d66 0x2b4433c4b8f87e6 0x12dc5b84ad18ca6 0x1af628d86bc973f)) (q (w 0x35d42d64bff8dd2 0x11e40394c118966 0x31fe09b8556983b 0x352a510c5cd1441) (w 0x10344eb4d2f8aea 0x28142de4d39947a 0x352e0a488d09a93 0x300a6a6c1c110c9)))) (q (q (q (w 0x1a7449c4c038b0a 0xe342c28b889ae3 0x35d60e188649ae7 0x34ea6c1c34b1275) (w 0x18da6d1c57514de 0xe3449e4da58b9a 0x127c25d84609b4f 0x103c2888a249b53)) (q (w 0x180c5424dab96d6 0x52c6a54a858c02 0x1a8c3528d709a97 0x35c638c8b4c8d4b) (w 0x1c526d6c34b19d9 0xf1a6d7c139027a 0xc343794db1870e 0x1c426d9c387078e))) (q (q (w 0x34ea6dac2af056a 0x1c4a6dbc37b162a 0xfca6dcc13b027e 0x33e26ddc59f0b36) (w 0xd0c1e34dbd8aee 0x168c59e4dbf86ea 0x2b0e2668ac2967b 0x370615782b503e1)) (q (w 0x370e009801111a1 0x167c2ce8da71115 0x371614e85f49b4f 0xa7e015829f19bd) (w 0x370a6e3c57717b1 0x6b44324dc3801a 0x34fe2e48d3e9b93 0x372e28d85110d31))))) (q (q (q (q (w 0x222a6e6c3bd115d 0x4244324dcf834e 0x374e1da89249ba3 0x37560e382bb1b45) (w 0x372a6ebc3bd1209 0x27424f4dd98b9a 0x377628884fa9bb7 0x1c026efc47d0c65)) (q (w 0xedc4924de1862a 0xf226f2c8af1bc7 0x15925bac6f516ea 0x1c026f3c56b01da) (w 0xedc4574de98756 0x15046998b709bd7 0x37b610785f09a67 0x31726f7c0a30939))) (q (q (w 0x2dfc2a44c5d8a22 0x16e453d85549be3 0x37d655a848e9be7 0x151e2a383ef0a95) (w 0x10ba2a5c4c50b8d 0x37de06080c5046a 0x37e61d283a11b85 0x37e0bf80df0305)) (q (w 0x32411e843b0041 0x9ec13f87029bf7 0x37fe11882169bfb 0x380604a809111a1) (w 0x322666785cd1911 0x34c4701c43707e5 0x3552702c5cd1bb2 0x1a6a6aac8d11486)))) (q (q (q (w 0x482703c2f50d5e 0x25c4944e09801e 0x382e25984ab107e 0x632706c13715d1) (w 0x10141f94e0f8262 0x18ca709ca8f1c23 0x6f44414e158902 0x3866052849a9c2f)) (q (w 0xe0c57487871685 0x103c04a849c9c37 0x387e55185689c3b 0x125a710c2010525) (w 0x85c1554e23897e 0x38961d781f904f6 0x28ae5a682451455 0xf22713c47309ad))) (q (q (w 0x46c4754e29962a 0x38b607381e89c57 0x15b42b585131211 0x1a6418c82fa9213) (w 0x2bb424e4e2f8d42 0x296e52d849c95db 0x1a82718c4f30d41 0x38ce27986990632)) (q (w 0x1a8271ac26915fd 0x38de2798e3305f6 0x34ea5b7cb6316dd 0x239a6b8c2c91ae2) (w 0x85271cc11b0232 0x38ee2f785f70462 0x24ba71ec1c510e1 0x14445b54a27944e))))))))) (q (q (q (q (q (q (q (q (w 0x2c3e0ae8b0e9c7f 0x2dba720c42f0939 0x102471d4e43972e 0x1e063c0835a9c8b) (w 0x35ae31b8d6b0c59 0x17d2723c3b712c1 0x4644304e49886e 0x10342fb4e4b90de)) (q (w 0x126c21489089c9b 0x8045d64429893e 0x39462068e3a9c9f 0x816105820515fd) (w 0x16a2105cbf71699 0x394e38086ff0902 0x137a72ac2bf1081 0xaf448344df88f6))) (q (q (w 0x2d3c52d8bd29caf 0x14b45124a5b881a 0x28741474e598a22 0x397621e86269cb7) (w 0x2d1272fc40d0be9 0x17da5a2c535005a 0x2dba016c02b005a 0x2fba5b7c5350812)) (q (w 0x15aa5f7c3ed0862 0x3822730c14f0b2e 0x12846774e098012 0x13f628984fc99df) (w 0x245a731c6070be1 0x245e2f88d23045a 0xbae175837f06b5 0x28e2732c4051c91)))) (q (q (q (w 0x10145454e67973e 0x39ae56b8d5e9cd3 0x184433c4e6d8cfe 0x157469688249cdf) (w 0xdb41b186370e02 0x39c635586990d36 0x380e5298e030dd1 0x1a6c34c80ef1ce2)) (q (w 0xda417d4e718d56 0x1bfc23a83150c6a 0x39c231ac64d0dfa 0x1a6407786351b96) (w 0x198a31ac6ab0d36 0xd4c0fc82330d02 0xfcc51184370dd2 0x381c1d9862f0c6e))) (q (q (w 0x3bc31a8e0306da 0x380e6e5869b0d32 0x39c631784770c6d 0x259c4f280811751) (w 0x263c42989511186 0x2afc61c88c89ce7 0x212261cc4af0592 0x36da73acc390da6)) (q (w 0x39d442389950592 0x22c42578abe9ceb 0x20fa73bc9431082 0x2a7473a89291872) (w 0x4b40cf8e731cee 0x15142b580c30b8e 0xfd42098815085e 0xb410983bd0bee))))) (q (q (q (q (w 0xba40f3825d180a 0xbec0fe81fb047e 0x1052217c0ef06da 0x9646be8e3b0a5a) (w 0xa6421748158012 0xdb417d81fd04ba 0x205412e83b501de 0x11dc24286490c2e)) (q (w 0x7ec1f6848108fa 0x39c41b682fb03fa 0x185a217c5f901de 0xa64151867f0bee) (w 0x11cc412825d0a5a 0x10bc316844d08a2 0x294c0fd81fd0dd2 0xfb4738836d05f6))) (q (q (w 0x1a6407786351c06 0x20ea217cdcb0d36 0x211a228c083011a 0x205622888b700fe) (w 0x368261cc4af0cdd 0x37d42de4da18956 0x6c44214df58956 0x16e2701c9611166)) (q (w 0x41c5674e738b0a 0x24b436989969ceb 0x39e6255848e9cef 0x39ee4ad808d1165) (w 0x39f6008800d0fb5 0x1284257867f126d 0x34008878a9cff 0x4c46c4e818026)))) (q (q (q (w 0xc7a741c00d0022 0x198218fc69b0a2a 0x19ec340866188fa 0x3a1e2e685f69d0b) (w 0x1bf2744c5cd0be1 0x193c3174be597ca 0x12b4259898e9d17 0x15d42bb88a69d1b)) (q (w 0x3a4626786809d1f 0x19ea749cab3091d 0x10fc2464e958c8e 0x3a6621f848e9d2f) (w 0x26da74dc4f7168d 0x3a3e74788970b0a 0x197a74ec6ab0dfd 0x17e42f84e9f8902))) (q (q (w 0x31b63518c6c9d43 0x3a8256fce8f15bd 0x18ec4604e8f8b92 0x1bfc74f87009d43) (w 0x132c26883f29d3f 0x3a8e13c8e808997 0x11ec5458aa30b51 0x1372752c51f1962)) (q (w 0x135a26dc4db07da 0x2543c544dd87e2 0x12ac2dd4ea78122 0xfbc2678d109d53) (w 0x191c65188069d57 0x3ab635589fc9947 0x3a9637f8ea50e05 0x2172757c6070cf5)))))) (q (q (q (q (q (w 0x592758c8af067a 0xe6437f4eb380b2 0x14642d44eb58d6e 0x3ade0b485b30a9e) (w 0x220c75b8a8b1179 0x18445518cb11176 0x3ad469e84810d02 0x71450285b89d6f)) (q (w 0xcdc1a7885d1166 0x28162b786b70dd2 0x19cc5028a1b1179 0x3ad45ae8eb7055a) (w 0x8cc3414eb79a7a 0x2d743098d989d73 0x366437b86e89b33 0x217237bc61316ba))) (q (q (w 0x353c2de4d99838a 0x7141e3879514d6 0x8cc1b988b310ba 0x1ba4380833706a2) (w 0x1b344574d4f8c26 0x1aac75ec8c51d77 0x2b426a7c6f71a9e 0x353c45e8b710992)) (q (w 0x3adc6a7ce810dee 0x20b64168b709d6f 0x194c69686cf1171 0x181c45f86e10dfa) (w 0x22cc5818dbc9d7f 0xfcc32986ff0746 0x2d7428c88bb1106 0x22f475f8aa31962)))) (q (q (q (w 0x18443708e81105a 0x20b675b88b10c26 0x22f434082ad1409 0x19e45ae865316e2) (w 0x1bdc7404a0596ba 0x1ba237bc82d140a 0xc6c3744a0586a2 0x1bdc6a786b70e02)) (q (w 0x10fc45d46f7905a 0x2c0e21f8558905b 0x15a26a7c4d307e5 0x34b46ee4eb782b2) (w 0x3b0621b861a9d7f 0xbc211dc6e70476 0x1d6c3b9820d03de 0xd7c00d80d90e26))) (q (q (w 0x2854147829106b6 0x9141e2878d141a 0xa4401f835e9d87 0x1e34762ca0d142a) (w 0x3b0e12283c51d86 0x188a762c2451d89 0x15d445d4ec7848a 0x220c0dc885c9d93)) (q (w 0x10dc2158a0a9d97 0xbec0078d6a9d9b 0x1abc5fe8e81041e 0x3b3e2e686990d42) (w 0x2a7a768c6d3115d 0x183c2f84ed3881a 0x3b5e1b981809dab 0x3b6620a800b09f5))))) (q (q (q (q (w 0x3b6e20984f70f15 0x3b761f9844d1db1 0x343427c84590f15 0x205415680c29a1b) (w 0x230a76fc295051e 0x114424884af0d02 0x3a8a228c0c31076 0x30847388ccf0c1e)) (q (w 0x3b6c21583f31dba 0x1abc3568ed30b9a 0xcc7674ea3954a 0x9e4740860f0be2) (w 0x3b3e55285cd199e 0xcc1078bfd04b9 0x1734740860f0be2 0x32543dc4edb954a))) (q (q (w 0x22f40c089ef1106 0x1e2c29e80eb01c2 0xba445b83f5082a 0x325400582fa992b) (w 0x3b6c13b82531162 0x11e445d88351186 0x1134239847508ee 0xfcc7388ecf087a)) (q (w 0x2a9435786ad1da6 0x2a7a64ac5cd0d42 0x23247518c950812 0x3a8e07782fa992b) (w 0x2a942e68c95085d 0x3b3e2e68634992b 0xbec5fe8e7116e5 0x242e686ad0d5e)))) (q (q (q (w 0x2a947678c95001e 0x3b6e55285cd085e 0x8bc2288a731dbd 0x3a0457188ad0456) (w 0x8fc13c8259009a 0x3432228c201116e 0x18dc73883f30812 0x3b3c64a80091da6)) (q (w 0x3b6c28a86a1154a 0xfd422848ad8b9a 0x16c6678b231da6 0x954740860f0be2) (w 0x1abc7678c95115a 0x17345528edb0d36 0x183c2f8822b1cd6 0x16c12a8ccf1d02))) (q (q (w 0x1a6c28a86af115a 0x2a947678c951db6 0x18241f942558b9a 0x96471d44518c92) (w 0x22b612a85cd0012 0x97407782130f15 0x1abc70386990d36 0x17342fb81fd154a)) (q (w 0x38ea3c5c8ad04aa 0x1dbc3e748ad8016 0x145437086be992b 0x1bac1298ea30d36) (w 0x17dc118878b1d02 0x343612a8a0b0b9a 0x2a92456c8ad05f5 0x1a8468688c90d56))))))) (q (q (q (q (q (q (w 0x94412988ad0d36 0x17dc118878b1d02 0x1e2e12a8a0b0b9a 0x18341f986ad085d) (w 0x1e2c73882551416 0x59a12acaa50b9a 0x114c24d478b80b2 0x131404c849a915b)) (q (w 0x32c41d687069a1b 0x10ce219861a8e0f 0xc6434a80ef05fd 0x3b4e21f89de85ff) (w 0x3b6e2c4844f0acd 0x30fe2708c3f18fd 0x3b761d283a11d01 0x3a02542ca850cd9))) (q (q (w 0x231276fc351069e 0x3b8e45f8ee184aa 0x3a14374851b1cd5 0x42e085885c9cd7) (w 0x3b961f6846113e5 0x351a773c6131d09 0x141064d478342 0x1fa43f5875707d6)) (q (w 0x162eb82210c0a 0x290441d81c71179 0xb6c16a8dc28fd3 0x24a423c849a9483) (w 0x1dc0468b9b0182 0x19343814ee9920a 0x161449a893d1dd7 0xa442dc82450ade)))) (q (q (q (w 0x1d1439f876b0fa6 0x3bb60d3812f031a 0x3ba449482d91c81 0xf5c03b808d1736) (w 0xedc45783b5120a 0x171c3f78e149c83 0x91449a8eed125e 0x1d143b58291047e)) (q (w 0xab409781a1031a 0xed448283cf07ae 0xecc49183b7115e 0x385672083ed10ca) (w 0x24b2774c59f0b8d 0x364e2b78d1d1b26 0x3bbe49b84ab1251 0x55c0f58649180a))) (q (q (w 0x11342b58de70c66 0x15d44964ef19ce2 0x24f42de85b91de2 0x8fc12289351dd6) (w 0x1cfc3b587d30522 0x11e40bf4ef18e8a 0x28d4096892d0ad6 0x6b46c98ef1031a)) (q (w 0x38544458ee9125e 0xf5c15683ed1c82 0x22bc1da8905079e 0x21941d98923076e) (w 0x364e557893888f3 0xb7c36586630c2e 0x8dc025827d00e6 0x1474374817d0306))))) (q (q (q (q (w 0xf5c1f9851b167a 0x34b449583cf07a6 0x24141228935047e 0x2cf61d98923076a) (w 0x17d470ac6cf1265 0xa4459e84370856 0x2b4c3a282010ed6 0xed448282ad031e)) (q (w 0x6b4696892b0212 0x219423c8b71125e 0x7a259ec3b7115e 0xc9c30b80eb15ce) (w 0x146c28e86e902fa 0x10ac6fb804f07e6 0xb6424e849b1b86 0x2e6c49482df05a6))) (q (q (w 0xf5c59e8077011a 0xed448283cf07a6 0x2cf623c83b7115e 0x1dc0468a251251) (w 0xedc45783b5120a 0x3bc63e985b89c83 0x10ac7208ba1031d 0x22bc2b7851907e6)) (q (w 0x38544954ef3876e 0x3bde739893c9deb 0x2dca77cc6e10e02 0x3be437485f50a36) (w 0x241456982011dea 0x1cfc3e98ef3076a 0x6b41d98923179e 0x24ac0848b71125e)))) (q (q (q (w 0x3bd61db88af1a5a 0x126c6fb804f00e9 0x2e6c49482d3093a 0x222c77a8077011a) (w 0x4240d68ef3167a 0x34b45b8892b125e 0xf4c1eb82ad08f2 0x22bc1da8905079e)) (q (w 0x18ca03ac865076e 0xa4449a8479847e 0x1d1456d876b169a 0x1c0c0d48bc1127a) (w 0x11f441f8109126e 0x219440a84c908e6 0x24145cf8b711756 0x12841db88af076a))) (q (q (w 0x10c46664b3d96ba 0x1d1456e89369783 0x1ba40c785f90cee 0x219428d8109035a) (w 0x12841e98bc107e6 0x24ac59e892f0862 0xf3c1db88af00ea 0x4bc4454add855a)) (q (w 0x4240d6818317c2 0x12ec1f988650a3a 0x2345cd89290176 0x24ac59e892f15ba) (w 0x24141e783d7055a 0x12841d98923076a 0x22bc03a843116ba 0x12ec4944add876e)))))) (q (q (q (q (q (w 0x2cf6482808d1736 0x3bb40c68c691115 0x16f43ee8749167a 0x219423f892f035a) (w 0x2d7456e8d2d0a7a 0xf5c15680750942 0x22bc1da8905079e 0x1d61d98923076e)) (q (w 0x4bc56ec17f1115 0x1d240c68b3d825a 0x12cc13e866f101a 0x2e6c41f82e50362) (w 0x19ba13ec937055a 0x2f06259856f17ee 0x24b44458d1d02f9 0x63451a812d025e))) (q (q (w 0x20fc5e0827c97ef 0x24dc1568dc305a6 0x29ac2d6427d9482 0xb642b1883e9783) (w 0x290449b82ad04fa 0x4bc2b78adc84fb 0x6342dd805f025a 0x1ca438d8a6b0162)) (q (w 0x2b76360893880bf 0x91431c8935155e 0x202c148866d047e 0x20fc259805f0eda) (w 0x370a634c9051736 0x24ca666c2d305b2 0xab413e8c690bf6 0x9f66668a41126e)))) (q (q (q (w 0x222c634c58d14b9 0x28d4096812f125a 0x18e46c94eed831a 0xe0c37a8d8513ae) (w 0x162c2c6893d1116 0x275a6c2c56f1276 0x156449c843d1b4a 0x361449681410d82)) (q (w 0xfaa6c2c93b0ade 0x18cc3ac8a230a06 0x11c400c8639041a 0x19b430086030bf6) (w 0x128433780b10166 0x91449a8d850b8e 0x1dac1488293047e 0x2adc4158adb0e4e))) (q (q (w 0x24bc77687410e8a 0xab4498892704fa 0xecc49183cf07ae 0x24ec5208937120a) (w 0xedc4578b9b00ea 0x66666883f076a 0x6413ec1a910c9 0x333441f83b7115e)) (q (w 0x171c29b8a948033 0x14ec69c8ac887d7 0x11c61eb851900ea 0x4bc2fdce1b126d) (w 0x222c49e89351812 0x24b42c6858b1726 0x390424b843d1b3a 0x219421584370212))))) (q (q (q (q (w 0x11c44958b7b07e6 0xecc49183b5120a 0x15bc1db88af00ea 0x2da451e44718a32) (w 0x1a92301c5890c03 0x155c37982e909c2 0x29fc55b882b1032 0xe0c0d08eed0e82)) (q (w 0x2a2c774893d1116 0x28ec495853b16d2 0x24b40a0856f1276 0x24a404688650c06) (w 0x248c1da890508e2 0xedc45780750766 0x19ba238cb5d07ae 0x2e6c16f8937150a))) (q (q (w 0x1f5c3a48adb17ee 0x249c0d685bf0fba 0x21941568931119e 0x15bc1f785030a42) (w 0x23449445038942 0x24f428189f08b7f 0xecc49183b5079e 0x22bc00c83031276)) (q (w 0x11c449783d7076e 0x35da281c47b00ea 0x19d44458937034e 0x10c47528cb10c72) (w 0xf3c15684a10a06 0x24bc2b783b7115e 0x126c494450388e2 0xed44828077011a)))) (q (q (q (w 0xc9a301c3b7115e 0x1bcc07982e90d46 0x29fc415817106ba 0x3052352c3830e76) (w 0x22bc3f785b90c06 0x11c4497856f076e 0x15bc2dc46038a06 0x2a16238892f13e3)) (q (w 0x100c564cdd11255 0x1dc0468929093a 0x1f743a4818b031a 0xed44828603150a) (w 0x140e28183b7115e 0x13cc77981011c85 0x16543608a3d1272 0x504097892d1116))) (q (q (w 0xecc4918503025a 0x24bc1db88af1276 0x24bc6e4807508e2 0x11c61db88af08e2) (w 0xedc1da8c051c31 0x3f45b2878a8a07 0x140c60e818301be 0x20fc400892916a2)) (q (w 0x7f41db88af0766 0x3f609685c7125e 0x1532281c5cd1269 0x37644eb46038a3a) (w 0x59c1808e1d1766 0x144419380eb03d2 0x1bc2a3854d0a36 0x5f40c180fd0096)))))))) (q (q (q (q (q (q (q (w 0xecc1e783d30c06 0x11c42e383b70032 0x2f9a07ec07507ae 0x24f4180c5850d4a) (w 0xf3c1e983250e02 0xecc491812f0032 0x24bc1db88af034e 0xc9e1eb84710b8e)) (q (w 0xc060d3812f0601 0x24f438086b315b9 0x3f444583018602 0xecc49183cf07a6) (w 0xedc45780191276 0xf5c23885c7125e 0xf4c18040fd80ea 0x24ec1d98923079e))) (q (q (w 0x24bc1db88af0032 0x1d41eb84710b8e 0xf4e69c849c8603 0x24a404684ab1795) (w 0x24dc43281ad07a6 0x12c03982df016a 0x222c0be8183025a 0xed448283cf0602)) (q (w 0xedc457801903fa 0xf5c23885c7125e 0x12e07e83ed00ea 0x24dc180c4ab0b79) (w 0x1cfc16f87d30a8f 0x234400818d107e 0x18245058d108c07 0x1b044eb8d391272)))) (q (q (q (w 0x24a41e98e0105ca 0x7ec1da89050c06 0x1c0407c80fd03fa 0x1d449d83cf064a) (w 0xc9c4458865035a 0x171c497804b0032 0xedc45783d708e2 0xf4e0468df4864b)) (q (w 0x2d449b84071252 0x13c0fb807305be 0x5fc496856b087a 0x6b4192812d0282) (w 0xc9c44580f910ca 0x24bc07e83ed0096 0xed448283cf0b8e 0x640fe83b31246))) (q (q (w 0x11c41eb83b7115e 0x1c0435c83f28097 0x13e0fe8ae308fa 0x28ac49c85031a45) (w 0x1c0c49e86c113ae 0x24dc2198431009e 0x248c1e782ad05be 0x7ec03a893b0766)) (q (w 0x12c25084710032 0x22bc1da8905011a 0x9f445740fd876e 0x24e2192c3b704fb) (w 0xfd436089d71416 0x1ca193c93b157e 0x2cf4496847f19b2 0x1284193812d0282))))) (q (q (q (q (w 0x3bb44974073907e 0xa443b6871b00be 0xc940398935048a 0x3f441f82e50cee) (w 0x24141e782ad011a 0x1d41d98923076a 0x22bc00c81fd03f6 0x128423883d7076e)) (q (w 0x34e42fa40738096 0x1db4149820113ae 0x130c33b892f00be 0xab441f82e5064a) (w 0x248c1da8905079e 0x7f40fd80750766 0xf5c1db88af0032 0x1cc494804b0942))) (q (q (w 0x34e4510893880bf 0x28ac49a86c113ae 0x24dc0278703127a 0xab402f82df0982) (w 0x248c1da8905079e 0x6403a893b0766 0x24a402584a108e2 0x339c2fa404f80e6)) (q (w 0x275c51e8d3914b6 0x1dc5cd82df0866 0x12c0398929009e 0x22bc03a801903f6) (w 0x2d9a00cc3b5076e 0x2d74752870108fa 0x6fc538404b8862 0x14ec2c3404f86f2)))) (q (q (q (w 0x1ce2978c5c80bf 0x3a9a03ac7e91c05 0x4c40d40fd812e 0xc9e25f8e6e864b) (w 0x1ef2238c4311225 0x176c188450387be 0x180e0df8d728623 0x23da352c1f91dcd)) (q (w 0x77410246b987da 0x47c0058122840b 0x48e0e28dac823f 0x1a6a3c5c59319ed) (w 0x329a3dec5150d7e 0x2c0b247e98052 0x41c433481b8012 0x244e1688e9091ef))) (q (q (w 0x29c650585cd183d 0x37fa542c4530851 0x16e2019c0330bda 0x12b442c45ed94d6) (w 0x10fc6274add932a 0x2cf64158b4295c7 0x18ec3114b658faa 0x2fde0dc888e96f7)) (q (w 0x30562f88cf50c35 0x18bc316805b04b9 0x16c13a825c983b 0x181260fcaaf199e) (w 0xc8c3744c5d99ca 0x21342578986994f 0x33960e1885c99b3 0x339e3178e710cc5)))))) (q (q (q (q (q (w 0x1f8a67bc3af0e01 0x344600680110026 0x35ce00484570e15 0x189a6bbc43f0ab5) (w 0x12146044d85887e 0x39408e4d938cf2 0x328454186f29b3b 0x10ee21d80369b5b)) (q (w 0x7aa6e4c59f16d1 0x374600680110026 0x26d26ffc01303c9 0x1e22700c8a50afa) (w 0x28448d4e038e9e 0x386627986989237 0x1c525b2cb651d51 0x5642b54e1b820a))) (q (q (w 0x1f542c28b3c9c83 0x2d0c4028b4c9cdf 0x14d42158b5a900b 0x173c20985f49d4f) (w 0x3ba632b867e9dcf 0x1bca776c2bf1075 0x304a636c55718da 0x9544604c1388a6)) (q (w 0x183c5ff4ef3918a 0xd3c6e84bff86a2 0x2dca502c6e9140a 0x392a48bc607122e) (w 0x21825b9c5230236 0x392e00680110026 0x4c008800d0029 0xa4450e83c4802b)))) (q (q (q (w 0x4c00681e6943b 0x4400688de9deb 0x1be433d4ef98026 0x12c3404efb8dd2) (w 0x3bfe16d86131dfb 0xfcc3298ea50cfd 0x194c5ad46b58d6a 0x184435a86ff0e02)) (q (w 0x19cc37446b59dfa 0x4bc44b46ff8dfe 0x1bfe37f86b496b7 0x6277ec6071a45) (w 0x4c73e8f018d9a 0x3bfc37f86ab0d6e 0x31aa35ac6b505aa 0x1b3473e46ff876a))) (q (q (w 0x4c6e88325155a 0x1ad41d183a718d7 0x1ad41d183a71b86 0x3bfe35586e89cfb) (w 0x3c0e4c3843f1351 0x3bea5adc14116b5 0x1ad473e82db0c26 0x39f621f8ba68d6b)) (q (w 0x370a3edc6cd0fb5 0xd441a7865518d6 0x1b443e84c6b8d6a 0x1ad41a783511b86) (w 0x1ad41a8834f001a 0x1ad41a783510022 0x1ad41a8834f0026 0xd446e882891dfa))))) (q (q (q (q (w 0xd3c37f86b5069e 0x2fea37fc6b506a2 0xb5435a867b0dc6 0x1ad663586ff074e) (w 0x21ba37fc6d113a9 0xd824eac115020e 0x91449a47798ef2 0x344754bfb9246)) (q (w 0x20da635c0110026 0x220a0dec1bd0372 0x2b2277dc1370282 0x3a644944ac993aa) (w 0x6b44264f05926a 0x28c451a4f078352 0x2a9c1484f098522 0x4c00687d0954f))) (q (q (w 0x29cc2474f0b8022 0x1fc7844f0d8522 0x3c4626386809e1f 0x1fba789c4f31c85) (w 0x13cc2b48b4b086e 0x3aa40468a129e2b 0x3c5e54a8b509427 0x3a2a78cc12f1a8d)) (q (w 0xaf41e44e8b84a6 0x3c760d588729e37 0x3c7e19e81ab078d 0x1812790c4850cc5) (w 0x356a110c5e30442 0x2344c34f23801e 0x3c9e0468ad29e4b 0x3ca615d807f159d)))) (q (q (q (w 0xbc435487751025 0x165c38047758612 0x204e4d38997112a 0x3cae36686d31345) (w 0x27b65a089ed12cd 0x28fc49a820913a1 0x291c4b24b418526 0x2fc45234f2d93be)) (q (w 0x3cbe11982e297e3 0xbea798c63b1d8d 0xda45f68f33801e 0x1a8454586b30e06) (w 0x15f46d64369986e 0xfec2484dad871a 0x3cde46585589e6b 0x312397c73f0e5d))) (q (q (w 0x212279cc28504fe 0x67c25080ad018a 0x3cee2b7817e815b 0x50479ec07f0319) (w 0x3d061228f0e9e7f 0x32ea7a1c07f1171 0x15fc3cf4f458f2e 0x31361c38c4c9e8f)) (q (w 0xc4257dcafb1a75 0xf1c2c1857f061a 0xc4631d8b430de2 0x3d262c1857f0f41) (w 0x3d1a7a5c4590c6d 0x1e041474f478b06 0x3d363f281e28f03 0x1f9a611c2131845))))))) (q (q (q (q (q (q (w 0x6c1064f4f9b12 0x1e6a7a8c28f0522 0x160c2bf86870962 0x2b6c5a186f1169a) (w 0xf243c787931056 0x1e6e25885bc8d0f 0x22e2343c63b0d0d 0x12ac5884f539592)) (q (w 0x1e6c2ba85830afe 0x2b6c5358b43169a 0x1e3c3c987951056 0x5445334b118792) (w 0x2b603b80ac9eab 0x21ba648c1591921 0x1d5c7a84f578356 0x2b240c74f518e22))) (q (q (w 0x3cac2e6899c9eb3 0x13e45944f5b8da2 0x25604a8ae69ebb 0x225265cc6391971) (w 0x15d42c289971112 0x15d42dd4f5f8ade 0x3d8e2298de69ec3 0x3d9638a87a90801)) (q (w 0x348a7b3cc0514cd 0x114c6024f698456 0x33a436d8cec9ed7 0xd7c64c86269edb) (w 0x21ba64cca1515ca 0x28543c68f6f9e3e 0x3dce09e87089ee3 0xd6a7bac6070dd1)))) (q (q (q (w 0x25741bd8f719ee2 0xbbc7b84f779256 0x3d6c34d4f719346 0x3b527bcc99f1256) (w 0x3dee2e68ed5841e 0x3dec7bec6d11339 0x3de451e86af0e8e 0x9464cf82511256)) (q (w 0x9444d182ef1eed 0x94611f88b91256 0x2b0475782791d09 0x12727bbc5dd1342) (w 0x3de626186810bd6 0xc427bfc4d50cfd 0x1e5c53588290f36 0x188c3fc87f715ca))) (q (q (w 0xa647bb43118c76 0x3e0e3cb8f6e9f03 0x3e0431d86230ff2 0x1a6c2e485cf147a) (w 0x25741bd86eb1256 0x94430e823f1172 0xb2c3a34f81928a 0x3dde4d08f77059a)) (q (w 0xca40f18f4f148d 0x2b941ad82eb0c46 0x20cc41487970e3a 0x26747bb863b0de2) (w 0x1a8c51e86d10d5e 0x24ac470899b1f02 0x8fc4ae837b0dd6 0x1a144a282510c3a))))) (q (q (q (q (w 0xdec495823f1ee2 0x94645c894512ba 0x114c4cb814117a9 0x55c7b34f4f887a) (w 0x265c2b78f5f0ad6 0x11243194f678aea 0xfca7bbc6491ee3 0x39c428a8f819d9a)) (q (w 0x24ac3688f5b133a 0x3cac4954f85933e 0x126a7c2cf851f0f 0x24aa7c4c4770542) (w 0x11dc6044f8b9efa 0x181c3758f67106a 0x283a7b3c585112a 0x316c7b38f8d8942))) (q (q (w 0x15d40234f678366 0xc443cd85830afe 0x3d9c4d08b43177a 0x18744cd89710912) (w 0x283a023c1b30d0a 0x1a041688849095a 0x283a188cf8d0c0e 0xc4618889a10956)) (q (w 0x172431d8b0d0d35 0x260c7b380471342 0x2b944158a6b0622 0x1b1c3c6878f0f2a) (w 0x26640d983c7147a 0x299a3cdc61d1256 0x15bc2b58c051e2e 0x20ac5de8b43087a)))) (q (q (q (w 0x2a543c6878f15ca 0x172427784f91ede 0x20ca78bc69b0d3a 0x3dbe35186f11f06) (w 0xfcc7488f890cf1 0x3aac30385410986 0x15bc6078a009f07 0x29e41ae85570662)) (q (w 0x303e0a0873f142a 0xf1c5a1819f1039 0xdec607878d1052 0x21240d78d70903b) (w 0x265a607c4a1098a 0x1a7478b84e1103a 0x18ec7b78c0f06f6 0x1bac4958f831342))) (q (q (w 0x303e51e861d06f6 0x6bc040873f1eb1 0xb4452388490f1a 0x181c2a08e91055a) (w 0x4b4564818a9e2f 0x2d0c21e856f0ad6 0x1cfc572882b177a 0x3d5c1e3878d0f1e)) (q (w 0xdec495881d132e 0x21242a084ca903b 0x20747ab84a11ae2 0x1a742e484e1147a) (w 0x268431d8f6f0d36 0x28f460789831e2e 0x22e41bd892b0f36 0x25744958f8b160e)))))) (q (q (q (q (q (w 0x25141288f871f0a 0x1e6e1648c3884a3 0x2076350851509f5 0x303e37a861f0ab1) (w 0x133a128c3bd04a1 0x2adc6364c398a82 0xbb41b04c6d9056 0x16340e98a5c9e2f)) (q (w 0x2976096812f112a 0x6427acc4c3177d 0x3dbe1af8a819502 0x29760a08a5d132d) (w 0x9427b0c4b31ec1 0x5d450f4251876a 0x114c31b86971672 0x1b44188899c9673))) (q (q (w 0x11c34389a08623 0x260c59c899f1ece 0x28f4368899d0622 0x266c4b889990d8e) (w 0x20ac3c68ae51256 0xf243ca8a6b0f1e 0xb9a023c19f055a 0x26740fd81fd1eea)) (q (w 0x1b4417d8a5305fe 0x7444448569147a 0x265c44a80470b1a 0x4b40a0812f047e) (w 0x1e3450a835d06b6 0xba449582ad0792 0x22e44ae837b04a2 0x1c22023c19f128a)))) (q (q (q (w 0xbfc7ba42e78222 0x15bc7af856914a6 0xaaa17fc9451a4e 0xd6c03b8201047e) (w 0x1ddc50a818f066a 0xcf478f878d0e7e 0x2ce6495886f1592 0x67c0238f5f86f6)) (q (w 0x22e44ae825105d2 0x1a1c5de4047928a 0x10a421e8453133e 0x260c17f82a11342) (w 0x28f43688311133a 0x2b94495899b12e2 0x265c096879514d6 0x1e3450a835d0282))) (q (q (w 0xba41bd82ad0792 0x266217fc94504a2 0x265c44a82ff18d2 0xd740968141025e) (w 0xab41e4878d142a 0x25141bd825105d2 0x11c43781ab1ebe 0x257412882e9128a)) (q (w 0x11e4958f2b1172 0x11a128c2ad0791 0x17b43c24047877a 0xe0c097858506ba) (w 0x5042ba8d0085ff 0x11e1da80468623 0x1a1e1d583ad0e8d 0x3bfc4d2c6c71349))))) (q (q (q (q (w 0x269c34382370466 0x331e6638aa28d0f 0x1c044d2c6ab1349 0x28044cb85970d0e) (w 0x269c1e5878d0e7e 0x28f2343c2ad067a 0x18844cf4f5f8d56 0x18e42e4843d0c52)) (q (w 0x5042b589969ecf 0x1a1c45c4f83825a 0x3d9c37e46879256 0x62c7c189a50d36) (w 0x26963c6873f15ca 0xdcc7afcf5f0e01 0x21bc56489a51e3e 0x11c45c89a71256))) (q (q (w 0x2e8450049a5928a 0x16844cb89991ecf 0x26947c1c56f0b2e 0x22e44ae89451592) (w 0x31fa4d2c047134e 0x12c2e34f858aee 0x4bc39f8d469f0f 0x3e243c68f1e9f13)) (q (w 0x22e444a886f06f2 0x24ac4a289a512ba 0x251417482ef1346 0x1a1c79549a59256) (w 0x24ac43788b91592 0x3c62343c8b91672 0x225440bc12f102e 0x24ac43788b90d0e)))) (q (q (q (w 0xdcc7af89a68d0f 0x11c4d2895d0d0e 0x84c1554687928a 0x24ac3438f2a9673) (w 0x22541bc88168d0f 0x1a1c4378ac91f06 0x269c4958945134a 0x3d5c45c895d008e)) (q (w 0x3422023c95d1172 0x14740c146878a82 0x26963558700902f 0x3c661e3832906b9) (w 0x126a023c3bd008d 0x1d1a26fc9f309be 0xed40234f5f874e 0x3e0e197835a808f))) (q (q (w 0x146c5e34f89851e 0x2b047578f751cd6 0x2c325e3c99d1342 0x2c36557842f0c72) (w 0x21ba7c6c047077d 0x34a448b4f8f9976 0x3b1a48bc5cd1416 0x32e43784f918c72)) (q (w 0x283450a882b1f12 0x2bec1bd878d0f1e 0x2f1a57dcf2b1efa 0x2bec15682bd0dca) (w 0x17747ad842f0d46 0x243c4d38f2b1efa 0x28547c446e59256 0xcac3c04afb941a)))))))))) (q (q (q (w 0x2bec3c68a470652 0x7f41a9478186f6 0x268456086a51d0a 0x1e0415682bd178e) (w 0x1774372899f048a 0x25144cc8a3d1efa 0x269c023890f1256 0x312473646e592ba)) (q (w 0x268442481cd09aa 0x2f1e15682bd0576 0xfca65cc5f91a45 0x39b633f8ad70902) (w 0x1f9431e81e31d8d 0xbb438487130e22 0x3b141ad82eb05de 0x81c1018a1515ca))) (q (q (w 0xdec5238a490f1a 0x183c3a34f7d848a 0x10bc2f882650d5e 0x268c38985cd03e2) (w 0x81c10182ef05da 0xbac1af803f0402 0x25c450e8a4906b6 0xdec49588e11336)) (q (w 0xbb6523878d142a 0x8fc79585cd1619 0x291c3c7882b05da 0x2c1c4ce837b1256) (w 0x269c4958bc70da2 0x5db 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,297137347494770285183347638311),(3,14794586003383372562438),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,1053941280395296874),(12,12953460790),(16,62871522110316105037914252),(22,127008760782983),(25,15637995687),(32,827043686533867342118183862342),(35,117660227854422),(37,16980254908),(39,29319845686888028321480733),(47,123709890978007),(57,14631461015),(58,1008911880251637793),(74,1040445877024596103),(86,64684025233847838876901391),(111,8117414157133615882380),(126,932325396946477086),(133,711616573571579927),(143,14362591383),(145,4464548965583463874585),(222,79171347030045),(241,194621209362531),(242,91819019944070),(243,94018043199622),(244,98416089710726),(245,124804368777350),(248,14905419600110310195234),(249,92918531571846),(250,95117554827398),(251,99515601338502),(255,26296350451642499535708185),(258,2089335797133173826439968242941962),(261,309519165923789313519569469472),(262,10847144912192706764806),(266,95668787273862),(267,126455112851590),(272,1621361843598065703),(275,1425454),(285,16108036281),(293,10994520702001000833034),(294,10994736874783114616842),(295,10994736881380184383498),(296,1441249191900184608),(298,1094503917570736158),(299,1062978718233223343),(302,837765199746654346),(303,1053937981860438154),(304,1053944578930204810),(305,1053944579064422538),(313,124523344187269095199424524),(318,86865042743313),(335,11879637135),(371,963137299869344482792256454666),(373,11585118260682304167978),(374,41875732769115987699810120529869234223),(376,11289920813158069854226),(377,11289920815357093109778),(381,102266662445202),(382,133053390684339),(383,37782510797047329315872797),(384,1585329197751590944),(392,309514329630138465305336471574),(399,9298276039463032791218),(402,98968060395688),(403,1121528814205788361),(415,136343804387383),(416,9150449786876590481433),(436,337600820522151778502784700110770416238763),(489,34155733428288629485338655),(500,1589832797848731696),(501,1013430876867518624),(507,16617114724944771795730637837180223498),(512,12027736550504451858438),(515,936862535436583047),(531,15200585535083281694728),(532,986402131404865678),(535,1121530463943221474),(537,1117024664621293736),(541,128104380047494),(545,12175256455500821782538),(546,62871706699349633019265160),(552,8892398125847945208020),(568,1139543211507310793),(572,129758144315435),(613,123709286916241),(615,132506252378321),(621,1080987069898670224),(622,8265100726655300206736),(623,72543814313632103021019278),(627,12470512451469814947858),(638,1089992620221554834),(641,282280555275775397087943393298),(650,133605831123122),(675,12987588745133709246496),(677,1013430876330262673),(689,4169432588349140631569),(707,123709890977992),(725,1135030266232520860),(726,1585329197751205905),(735,927771213206642703),(741,282280554095039643588122443794),(743,15705358563),(744,16242229475),(745,16242262243),(758,235851754471456),(765,4868087822228382388159026053750810),(768,16644841676),(769,563003284097728541),(770,13282196222757367775272),(780,9150670557827942711496),(792,8670987641972487217325),(794,1139547611231772898),(801,13429788191944845393964),(802,13429788193594314162220),(816,1135037413930442924),(835,1121528813467697312),(850,9298280541963685331113),(852,13724918087124272185396),(858,139104932995265),(860,8486488679886492393677),(861,76473708765686172778922184),(862,138554908754100),(874,14352107383980324208694),(882,9298167937126775603286),(891,9335174030106943537182),(895,133056342933559),(899,9335151509361906786461),(900,14351864145614343323654),(901,8486466158039661658246),(902,14499438098204019736582),(903,14647012050793696149510),(904,14315123789751604543522),(905,14942159955973048975366),(906,15089733908562725388294),(907,15089887040847405711394),(908,3023169),(909,3514655),(910,3547451),(911,309519165923766794971811274812),(913,3219725),(914,3318029),(915,3481873),(916,3514641),(917,3547409),(919,2351385),(920,3449113),(921,3514649),(922,3547417),(925,3416349),(926,3547421),(927,3383583),(931,963869287847886934),(932,3547423),(933,14499591230488700059682),(934,14647165183078376472610),(935,14794739135668052885538),(936,14757935753601934344246),(937,14462787848422581518390),(938,990912328437547147),(939,3186983),(942,3350823),(945,3350827),(946,15053083658781287170102),(947,1860013037537509390),(949,3481903),(951,3547439),(952,3186995),(954,36272091640008663909163026),(955,3383607),(956,1400651923061030938),(957,3547447),(959,5903674262249538740366),(960,37781330205429361757511722),(963,3121467),(965,1139539913039519931),(971,3547457),(972,3187043),(973,13577312602188029632529),(974,3187015),(975,14942313105852063088706),(976,15052993570294320398402),(977,3219811),(979,3318087),(981,3252579),(982,3187019),(983,3318091),(984,3023183),(986,3481935),(987,3514703),(990,9298276039463032750258),(993,2892119),(995,12802603372845937917984),(996,2842911),(998,1418702609883824188),(1000,1035908187906162790),(1004,3023201),(1005,1089951383434608695),(1007,1080944184179867760),(1008,702641815480746012),(1009,1116972981198831736),(1012,118211594018951),(1015,14832722120),(1016,2974017),(1017,2973999),(1018,2974043),(1023,13466573562360965169186),(1024,436892596644823057),(1026,37783101309053563100954672),(1027,1139544862318485724),(1028,950357939344203914),(1032,1117024664487215302),(1033,73752371049700833052246044),(1034,927828394320977935),(1035,8117526762517664342156),(1036,11585118278274758623261),(1037,837756402579759239),(1038,8966135553199758000274),(1039,3449209),(1040,11806208973589243494429),(1042,9003105606939157643476),(1043,1085489020191482032),(1045,3416445),(1046,8043492043707663343646),(1050,1121528814205984976),(1054,1139547611231641815),(1072,80273610948632),(1091,76473708761179823231574216),(1092,1094495670428213395),(1109,109411771653769707727052827),(1110,1058466322915647630),(1125,1562782060006162458),(1126,10551893412126692425745),(1128,80273610948662),(1130,837749804301860922),(1132,864771402066083904),(1135,927821796849270862),(1137,14315123807345938333762),(1139,981864992377716826),(1141,1008886590141939808),(1143,34156139261156903793066016),(1145,1562766664964194318),(1147,837701420219359255),(1149,133605831188693),(1151,24181431311140196295327758),(1153,1134987379708313724),(1155,11806208971389683367961),(1156,986403230916870298),(1161,8892375602350840471697),(1162,227808473021290068920909422617),(1163,616567590700050082621415874734),(1164,1044962121035858055),(1165,1040445326933483655),(1168,1040449725315375251),(1234,1139547611231649980),(1258,117651435413527),(1259,2031846),(1270,8855301942176215605295),(1271,12322934001327489499206),(1272,193528878342176),(1273,113813011112078),(1274,16644882646),(1275,11142049619144025038865),(1276,2629919),(1277,1445673074652561430),(1278,139104597410001),(1279,1292568831210160160),(1280,10551947470165694996502),(1281,1058459725644046478),(1282,9187577554575019221164),(1283,1292568830941724704),(1284,8264979067335235330075),(1285,1094503917638443206),(1286,3383599),(1287,1585320400517603359),(1288,2892063),(1289,279803768724178316658479456278),(1290,3383611),(1291,2892091),(1292,8855148803293056737310),(1293,139104932864221),(1295,1058466873409683663),(1296,74962367014719950362837190),(1297,14228791499),(1298,116562125701262),(1299,123151745294393),(1300,116562259992721),(1301,309519165923712734181814820878),(1302,11806425149669892284448),(1303,8855419025868775497821),(1304,2482463),(1305,1585329197751148561),(1306,10551947470165694996494),(1307,86441775180659589822799886),(1308,1139547610023592096),(1309,2031703),(1310,2031830),(1311,11142315338119512449038),(1312,1085473625149415478),(1313,1094477525801844870),(1314,2170465435547780508135207559380998),(1315,11806479192865622130736),(1316,309504657042881835117163397158),(1317,13423141001),(1318,596757225119548087985425981574),(1319,1364608281359892494),(1320,10551974489564368805902),(1321,102266997989522),(1322,139104596893867),(1323,2629947),(1324,1139543212648366288),(1325,1040449725315334286),(1326,68009973429028449807491099),(1327,1139547611231568050),(1328,19647258394216945615552526),(1329,37782916796570231252451357),(1330,12952387614),(1331,963850593868234838),(1332,6973580914923319853086),(1333,3514721),(1334,2892097),(1335,1445708812874547232),(1336,73450914556265487358607560),(1337,2744623),(1338,1292586425543950368),(1339,3121473),(1340,3383643),(1341,2892123),(1342,2842939),(1343,3416379),(1344,1418650926796947470),(1345,3121499),(1346,1058466322848104590),(1347,1013431426891784399),(1348,1040449725382910154),(1349,139103322218696),(1350,990912328437964954),(1351,1139531116141191322),(1352,1589806406616612896),(1353,19647110820272602746191886),(1354,123709286916303),(1355,1414228693312036890),(1356,16644685902),(1357,12885614656),(1358,14362869824),(1359,14362591262),(1360,16912449623),(1361,139103053766856),(1362,16644292638),(1363,1589797059895312398),(1364,16644571200),(1365,16644833376),(1366,1139547611231699122),(1367,1094504467595583658),(1368,19647258394225192422604814),(1369,3383631),(1370,2892111),(1371,3416411),(1372,968388282987126926),(1373,9298028305192797995054),(1374,2744607),(1375,24181431293125797785845777),(1376,9187528005075795230806),(1377,1139543210634641553),(1378,1085494517078286505),(1379,62871780463815627174445190),(1380,14361550871),(1381,990912328639307915),(1382,1134992872366907451),(1383,19647110820264355939139598),(1384,9335174030110165172429),(1385,14508844000472858901004302),(1386,132505111175335),(1387,16174882992),(1388,8855446075509857976462),(1389,3481969),(1390,9298086833846011830353),(1391,1135030266030686301),(1392,129206173802669),(1393,37782916841612276182507549),(1394,3383659),(1395,1040445877024571527),(1396,94905289007684416478355482),(1397,11806208971939372072977),(1398,70730204160228680669446282),(1399,34156139382775536758947882),(1400,267427390867211971266286649376),(1401,8634062630277010899082),(1402,3121515),(1403,9335169527061703000269),(1404,19647258443769736931311642),(1405,124823804750241925240840234),(1406,2028448957264014187361744988487686),(1407,2028404384168011861222355525255174),(1408,23879015370781403396653070),(1409,12765628834750780792858),(1410,11142315338119445266446),(1411,963817603619823671),(1412,19647258394225192691040270),(1413,936862532081139847),(1415,8265127720761850642528),(1416,1393950400318465135298120220238428231199621130),(1417,1418669620776599584),(1418,1445688469694529562),(1419,9150422825756194070571),(1420,837705268711596057),(1421,990912328639144095),(1422,132505379938511),(1423,1711498158918238268),(1424,1058466322848465038),(1425,129207784038539),(1426,1139543212648317098),(1427,1139531116342493384),(1428,990912328639144083),(1429,3481963),(1430,139104060407989),(1431,13355929156954310008879),(1432,3416427),(1433,139102985756733),(1434,1085497268072218825),(1435,1139544311153000629),(1436,8523188491806907154567),(1437,1139544860908855483),(1438,15385147569556775731260),(1439,1080959577744744497),(1440,91282533492991351870316558),(1441,14020088508102268911676),(1442,8486470663288824971407),(1443,8486470663288824971398),(1444,14161641672),(1445,1094495120404332698),(1446,13577366650333239574576),(1447,1040449725315760270),(1448,114363102093451),(1449,16616688732438838669006218255830958086),(1450,1058469622188753101),(1451,7084252354570109820987),(1452,118211594215559),(1453,981870484633411611),(1454,1810641),(1455,936862535503962271),(1456,968388282987135177),(1457,120410617782426),(1458,309519165923789313519502458912),(1459,16443343048),(1460,15101255884),(1461,968389382498336903),(1462,1013430876397363357),(1463,8523382168583801094294),(1464,16711950540),(1465,968361341193633816),(1466,7708108003858232444792497196466208),(1467,121510196502728),(1468,1135043461982617789),(1469,13356005721448725102634),(1470,136905573728361),(1471,123709823721632),(1472,139104060407869),(1473,16980476117),(1474,117661905379462),(1475,117661570228358),(1476,3579082717203525926944),(1477,127006881923177),(1478,1139539913039519898),(1479,8892375600151817486536),(1480,1094498968963555482),(1481,1058466322915647686),(1482,1013430326775750810),(1483,118211594494102),(1484,648548036309671951),(1485,783705503623798799),(1486,8154384215269987958920),(1487,136904298864847),(1488,157786428899360),(1489,3579082699059637731350),(1490,70730683825120790760251596),(1491,27808651491856696322809878),(1492,309504657042854804172140847118),(1493,1013430876196315281),(1494,127007620407462),(1495,1099011915513651410),(1496,1292566082363932698),(1497,8634067138824709456076),(1498,11806479192865420607517),(1499,9298244509318241820880),(1500,1085497268072095913),(1501,4169401060405050687502),(1502,13356005721448725102666),(1503,1121528813870252208),(1504,1932106369058734097),(1505,104576031414278396255133725),(1506,32342381650910976496230442),(1508,157786428801056),(1509,3579028655864109285390),(1510,8634058125577939419334),(1511,10551803340134145040406),(1512,702640708921843736),(1513,1040449725517127830),(1514,12765709902292852490266),(1515,190771777732640),(1516,3579082731498653351962),(1517,1139539913509396685),(1518,936862535235395729),(1519,3579028681705518579744),(1520,3579028655864109285398),(1521,13577312604388730871887),(1522,139104597278893),(1523,228704928890912),(1524,114363102478351),(1525,968389380283891879),(1526,851278747542053002),(1527,1053962174002225353),(1528,309517654212968340240143417392),(1529,111225787599529900205940815),(1530,1058460275534569670),(1531,7084252339176946802713),(1532,130306826453197),(1533,1053944571010342955),(1534,8966176068551625236614),(1535,76171514204268461733347497),(1536,1589788262728417302),(1537,4612122903329129103389),(1538,114363102478471),(1539,968389382498762887),(1540,9298244509318241714380),(1541,37783101309060161311834191),(1542,1085491219147604103),(1543,7708172341677700124820318760296474),(1544,4169450602747650113553),(1545,71032878391039350506381512),(1546,9150666051479267508390),(1547,13577312604388260962352),(1548,1562802403186180128),(1549,1292583126337929242),(1550,8707921672960638042284),(1551,73450951463264431780536494),(1552,8560329705974331457736),(1553,1040455772629491847),(1554,9335151511563212128460),(1555,1139547611231781084),(1556,129758143275051),(1557,11584965138294637936671),(1558,3579082717203525926941),(1559,8671005660219488985293),(1560,12765561280205473407007),(1561,1058466873409683661),(1562,2434178864865468816020628893401122),(1563,9298276039463033012434),(1564,136905372737745),(1565,29319845686895725909377038),(1566,240188175867049786649616834577),(1567,15828256725347812728861),(1568,8707921672962785788108),(1569,626471413208890032881827225804),(1570,1139544312227045589),(1571,9335174031210750632136),(1572,123709354016928),(1573,1139544861982859464),(1574,123617277192009961460531234),(1575,4612172457219889520669),(1576,104576695564619044209549341),(1577,15680295474736128606282),(1578,1914091971287842864),(1579,1630433372470599754),(1580,1058460275534053515),(1581,5050916748228279694518374927663136),(1582,2434149150677748454006948261855266),(1583,133597307232307),(1584,123708816728209),(1585,1053937981860438159),(1586,15100919854),(1587,1121529913046376658),(1588,1013430323420307610),(1589,1008905284121591904),(1590,1032515441575152628765896966170),(1591,134156726722611),(1592,127006881423399),(1593,24181431311140196295327761),(1594,34155069322960886986653713),(1595,76171514199766513923891408),(1596,1139540462862344379),(1597,5132046386646391757549858316468368),(1598,1878069771875614780),(1599,12765561280206010277917),(1600,132505111232621),(1601,1292568831210225696),(1602,1139544860908806301),(1603,9298240006267967611082),(1604,76171292834334579537576138),(1605,76171182131347190535807180),(1606,91819019985034),(1607,76473450479738995181469900),(1608,8670960626971927077021),(1609,1121529911972421813),(1610,2842927),(1611,76473745650166570851860680),(1612,1022604971449958754996294475818),(1613,1121523315976560841),(1614,2974049),(1615,34155991687204313848217632),(1616,12765709898993713274909),(1617,1139543212648267957),(1618,66498742345067554189582476),(1619,1121523863249158325),(1620,1062978719844114637),(1621,827042477460455760500823244872),(1622,16617053865335653605904364094353457167),(1623,235851754471504),(1624,139103053611165),(1625,1121529913046393045),(1626,2744641),(1627,16644833485),(1628,1040455770414841961),(1629,11806353092076122865689),(1630,1878069771875745884),(1631,1085494518957662409),(1632,1558361475721682970),(1633,9187573052624927908041),(1634,8966203116541158547657),(1635,9335137998564434337968),(1636,1085495067505336465),(1637,76171477315286115515269330),(1638,869293696008462390),(1639,1094504467595583690),(1640,1139544311555875029),(1641,1044962121573015718),(1642,1139544311555596466),(1643,76473450488742895968469198),(1644,8265069165717538734161),(1645,1058466873409249419),(1646,1085496717980950733),(1647,97318457368710),(1648,136354475966663),(1649,8892199941622528737425),(1650,711622069653323793),(1651,9298240006267967209642),(1652,4612208489316651335712),(1653,176478126571552),(1654,3579082717203525992480),(1655,113808983597131),(1656,851282595832750218),(1657,8966104026352293486731),(1658,127008761258150),(1659,626471412470831097305934168220),(1660,3579082717203458818077),(1661,1094495119531794579),(1662,73450951463264434129682638),(1663,118211594469399),(1664,29319845686869884500394006),(1665,139104396075209),(1666,1139544311555645621),(1667,8929215044004330766538),(1668,1085491220020101280),(1669,777500098112323837167787278395),(1670,1013423729169260689),(1671,1085491220020125856),(1672,1116991675178483832),(1673,120960977158219),(1674,130306356682952),(1675,9298244509318241714379),(1676,1441253589946695712),(1677,1414224295265525810),(1678,121510733349021),(1679,136904768422005),(1680,2150183021712667094620374800023562),(1681,1044962122310992040),(1682,1139544862318362829),(1683,5050916748228279694518374927654944),(1684,1085496717980852429),(1685,1121528814004502732),(1686,16711868620),(1687,37782510941170765541015584),(1688,1044962122311319758),(1689,1121528814138884321),(1690,1139539913106604205),(1691,11806479192865622130720),(1692,16644694215),(1693,11806479192865622065184),(1694,1139547609687875765),(1695,127006881423459),(1696,1139540462862180509),(1697,1139539913106366621),(1698,7084346957107501006992),(1699,10551785325185745502233),(1700,3579028674007729045536),(1701,716158662817660982),(1702,35737752051729),(1703,1085484072456257681),(1704,15034138829),(1705,1135039612953878729),(1706,73450582456301171074187318),(1707,76473745663681218024734920),(1708,76473745663681217957617864),(1709,86871553228939),(1710,1080992019110232241),(1711,1085497818096500936),(1712,1044962122311327951),(1713,1035945575999725770),(1714,129207314849999),(1715,8929215044004330725581),(1716,1058462474557808840),(1717,8670987639222433071242),(1718,9187564043225576104141),(1719,1139544861915447469),(1720,309519165923712737481087778833),(1721,8671005660219421343883),(1722,53329938096145),(1723,12765628834200420999194),(1724,986399382491603098),(1725,936862535503929483),(1726,1058470171206344843),(1727,1040445877025063113),(1728,95668787273871),(1729,1116928445541433369),(1730,13355924648408021327914),(1731,8265136760399987286172),(1732,123616834470152191827386402),(1733,10551929453568162258958),(1734,282280554205729115229634494482),(1735,76171514199766512380248265),(1736,76171514199766512648708300),(1737,9298244509318241714317),(1738,1085485721589465289),(1739,139104396075212),(1740,711622071800832030),(1741,103916332540050),(1742,86871821705350),(1743,202866405539872),(1744,4169450606599229530144),(1745,309514329630138468605683433504),(1746,1094503917571096746),(1747,8302030241391251529782),(1748,579421832554398342737652990090),(1749,968387729405624455),(1750,37783211917454912755327005),(1751,123615100291544634567647238),(1752,11806479192865420779552),(1753,114859759342597481028821024),(1754,117269494144196338226946082),(1755,37781330205425513064038426),(1756,122407096840658888262115334),(1757,123709890822301),(1758,3579078213603831447581),(1759,11806208973589042167833),(1760,122105197422654854925770786),(1761,98967590600758),(1762,1044962120431968431),(1763,3579078222947868188698),(1764,123709890945181),(1765,16309305557),(1766,11744493598),(1767,702614871807893535),(1768,124806650757288),(1769,11744575542),(1770,309514329630138468605683425297),(1771,10670751790),(1772,133606435250389),(1773,932356186829086859),(1774,119861130453138),(1775,1058460825156141226),(1776,1139544860908757171),(1777,10670833718),(1778,4295409694),(1779,120960977551507),(1780,1139544860908757149),(1781,12952453150),(1782,1044962122311000233),(1783,936862535235526815),(1784,9150598491436738052256),(1785,3579082731498653696032),(1786,4169401053257889218574),(1787,7674741838959682371724),(1788,869298643206905910),(1789,8597119583838905966732),(1790,139102986313901),(1791,6641602578041531351174),(1792,9150566931049000927325),(1793,11695686131284848214050),(1794,8966176092743230144716),(1795,1121529913046163637),(1796,14362534027),(1797,5866708692315268587574),(1798,94905289007702009469853725),(1799,10551947455322220896270),(1800,1040448076048335047),(1801,76473081472792229632860314),(1802,15435751478),(1803,5829873742162616893457),(1804,1099011914909573335),(1805,1012654900665982928595003260938),(1806,968388282986668167),(1807,1139531116342476954),(1808,1360178899908419598),(1809,1085481323207401670),(1810,38219199569457789008807764962986541190),(1811,8265082710607321956496),(1812,19647258443765338347929626),(1813,67707778714526292569571424),(1814,98416425255046),(1815,1094498968359354514),(1816,1094498968963571890),(1817,1094498968963571893),(1818,16616688737389691836617105506075492358),(1819,8966135553749580988562),(1820,8043748777478558138458),(1821,1040455772025503878),(1822,981838051121045537),(1823,968391031765778567),(1824,990912328102273181),(1825,986406529988247702),(1826,8523413693780588871814),(1827,123155973406784),(1828,127007083511974),(1829,98967590600728),(1830,1040455773166624934),(1831,127007620407335),(1832,8523413693780991524998),(1833,76473561110659443088392348),(1834,6862837375892594237487),(1835,96718234826095207838384153),(1836,118211661652110),(1837,1445681871819456550),(1838,1630414672719790122),(1839,1044962121573064870),(1840,1139531115805270173),(1841,1121528813870399654),(1842,127007486189734),(1843,1139547610023583904),(1844,9335092956520846581959),(1845,623997044324500793410673049772),(1846,1085489020459942064),(1847,106692315775975040330727453),(1848,129207784546474),(1849,1585335794820972573),(1850,160949132097932079029763121166),(1851,14631485530),(1852,12322934001327489499150),(1853,7600923336362504347663),(1854,264946977058585753522872246294),(1855,8707655880860848537617),(1856,810742502202261534),(1857,864790096045736000),(1858,9298244509318241452204),(1859,1094503917571063974),(1860,1094503917638443174),(1861,1139539913509134509),(1862,1080977166776803345),(1863,127004733939811),(1864,1085495068646342832),(1865,1860030631871332366),(1866,1139543212648366256),(1867,12322906976431257542726),(1868,12322906976431257542670),(1869,73450730012249808406995078),(1870,1139547611231781052),(1871,9335151511563211866284),(1872,8633787863964255625246),(1873,116010960453811),(1874,1139540462124204220),(1875,995413729243398294),(1876,12987016787981905813536),(1877,9298244509318174744777),(1878,1139547611231781073),(1879,1121528814205984944),(1880,86865781137438),(1881,7490215850328657715346),(1882,1139547610761617589),(1883,990912328639144093),(1884,8892393620597372297385),(1885,10604142622),(1886,16241639454),(1887,1121516168144322706),(1888,136355549880488),(1889,1271288134118283426971757827006145081196797986),(1890,124825538748690652589318155),(1891,13355929156955920621615),(1892,8043492053604476100638),(1893,711654509541335070),(1894,133606435250377),(1895,1139547611231772903),(1896,10603913246),(1897,9298212923638247186507),(1898,1121523315976298665),(1899,8117274542246028476477),(1900,65894353330339971014918343),(1901,8302021236950171861131),(1902,7121294485151041167390),(1903,9187347845151808798750),(1904,1058472916629209118),(1905,1058432781501906974),(1906,8634058125027780444298),(1907,8634121186418619629703),(1908,1085481873164337325),(1909,1139539913106628796),(1910,5829819707764255350814),(1911,1080977166776803382),(1912,226505905635360),(1913,1040418382992457758),(1914,810742502403670154),(1915,12987642788327559790621),(1916,927840490828922958),(1917,711654509138894875),(1918,9187564043226314031272),(1919,1139547611231748280),(1920,12953460851),(1921,8265123242997524987979),(1922,100953939941839588544659470),(1923,1008885483583037465),(1924,225322920576877649162462814222),(1925,1035926881885814886),(1926,24181431311148993462222862),(1927,225322920576877649162462814225),(1928,1085495067438088337),(1929,1094495120403939478),(1930,1094502817254269082),(1931,11584821020907001823251),(1932,792376528217830102324822147098),(1933,11806425149670160719904),(1934,1008859097451470879),(1935,11806208974138932191257),(1936,1135039063398908045),(1937,10604437643),(1938,8265069139324829949967),(1939,23878056036510077672480790),(1940,19647110815760756311769105),(1941,16242098231),(1942,792357796103220073476047437872),(1943,8855301948225745174700),(1944,109412398870107956040917039),(1945,102266662445195),(1946,12322888959833724805134),(1947,27808651491857247890653210),(1948,8744693534779314937998),(1949,6936696433977169379421),(1950,10551749296938616569873),(1951,86441553675605619815735313),(1952,264946673646399610962649014289),(1953,7895918079570966880271),(1954,15975317252734481530905),(1955,122408351372412926619615298),(1956,123315045737123898500644930),(1957,1058470171944239243),(1958,222109000056931),(1959,57493877713855375860888194889378390047),(1960,411078048925814595148352666896638757109794),(1961,117658348077079),(1962,64684431138816591129526358),(1963,963817603619627039),(1964,9187564043226247192752),(1965,1058470721363820599),(1966,1094495670428459155),(1967,76472454166387487000559702),(1968,106390084321065885076029457),(1969,1058466873409659027),(1970,2069018727022511956627962493747206),(1971,29319845736424323875594262),(1972,8560329705971848167591),(1973,1058466322915647623),(1974,37783396411922745173442592),(1975,18136064199188363872485390),(1976,1062978718568915114),(1977,963137300016918435382201303046),(1978,1121530463808970936),(1979,1085496716705767594),(1980,72846304049984285953097870),(1981,9187573052624927580329),(1982,1393942232710891458654119670145404662045859874),(1983,1085497267669303441),(1984,1094503917571178700),(1985,11584825526706524995623),(1986,12765583798204147130397),(1987,1139534415548350624),(1988,777517620784474748602292756522),(1989,15436791894),(1990,963875885857095766),(1991,96721961212530328882085944),(1992,13356510121307851415599)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546962,get4 s2546962 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546962 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a0a177cb071491 0x120424189a39bf6 0x73426a85c716e2 0xaf415d89a11092) (w 0x2c1c7be4a1d855a 0x91450e82ef0412 0x1b9451e82ed133e 0x266c4b8895d1f1a)) (q (w 0x11c487892b11c2 0x21ba176c945134e 0x1e14177c71b14a2 0x145c47d81808dcb) (w 0x134717842909f6 0x35ac0078b2300ae 0x292602385cd1b4a 0x260a586c245133d))) (q (q (w 0x16d421e8f4f091e 0xcc431c818f199e 0x1edc1ad86f10de6 0x29fc55b882b0e36) (w 0x1b444ce87690eda 0x34740e7817e8b6b 0x225442483a500da 0x4bc15f8747132e)) (q (w 0x2b04307812d0282 0xccc67a85f11ede 0x16d414882950402 0x16d6368899d1eb6) (w 0x35ac00784fb1c5d 0xfcc25d8449115a 0x1fc4c188491936 0x1ab42da8077011a)))) (q (q (q (w 0x3d6c21786a30d5e 0x269c023890f128a 0x24ac368899d05da 0xbbe177876c8b6b) (w 0xa5419786e506b5 0x2b0478846e585de 0x1ebc22147b79342 0x11a42ba84438fca)) (q (w 0x3cc43128b4303c6 0x1e0c50a8b2b1052 0xacc15c8b5306b6 0x25c415687b70c76) (w 0x11a64c188e11336 0x11bc2ba844303c5 0x9cc37a8ec70c4a 0x3172139c8290c7a))) (q (q (w 0x2d3433583030962 0xb4c4d087470c76 0x23844cd82df05b2 0x3cc4747866a8887) (w 0x9cc22187b70c76 0x80410187831656 0x1a1436b828f1f12 0x200c368899d1306)) (q (w 0x3974214427395f6 0x36bc4cb87e703c6 0x2cc41af812d0282 0x11a4139876914fe) (w 0x23403f89831092 0x1b9403b80850112 0x23844b885b5133e 0x25144d38047121e))))) (q (q (q (q (w 0x24ac368868505da 0xf640e7884884e7 0x17c456086e3057e 0xa4414a82ad0402) (w 0x243c49582ef133a 0x11a621782ed008e 0x260c5248c9b1ad1 0x10bc3568469011a)) (q (w 0x2674023890f1eb6 0x3dca234c92b0da2 0x2a041b045b58272 0xcbc10187110b6a) (w 0x642371c2070666 0x19aa1abc3570662 0xbbc14a46e58c76 0x23844cd89710dc6))) (q (q (w 0xdfc1c0892b121e 0x16d43bc833485df 0xae4564871116a6 0xab41ec87b7066e) (w 0x23844cd8971051e 0x3cc43db47799256 0x1e0c56d8b2b0886 0x1e642da81e306c2)) (q (w 0xcbc101828d0e22 0x1b5c470899b12e2 0x2344c180890da2 0x1eda146c07f1092) (w 0x3c5a221c9a105be 0x1f943f387131b5e 0x2cc42218f3103c6 0xa343bc876914fe)))) (q (q (q (w 0x1fc4c18849039e 0xbbc0428089011a 0xdfc44a8469133e 0x9cc1b983830702) (w 0x24ac47089710da2 0x25144d38047121e 0x3e02139c68505da 0x267421786ad1ce2)) (q (w 0x9144cf86d11eb6 0x24ac4a28273047e 0x3cac4cc8047121e 0x9ce45c892b147a) (w 0xa52146c10d05cd 0x3dbc3c183330ed6 0xd5c1b042e786be 0x1da43b68a7f0e36))) (q (q (w 0xe041bf86e3052a 0x11d45b842e785ce 0x754262849b0b8e 0x23403f89831092) (w 0x266c4b882e700ee 0x22e452e892b11c2 0x3d6c7388b7085cf 0x8fc122899f1256)) (q (w 0x269c4878a3d05ce 0x251402382ed04e6 0x171c2cf8b7084e7 0xbb41db827285cf) (w 0xbb6368892a84e7 0xab415e8eaf1341 0x914311828f0c72 0xbbe2e485cd133e)))))) (q (q (q (q (q (w 0xd5e57d878d0789 0x1444221c65307e5 0xaf44d08eaf15ae 0x267c1228357055a) (w 0xca4556869d1eb6 0x18d21abc6ab05d2 0x34c2234c92b1eb6 0xaec56088490f6e)) (q (w 0xa3c17782ad057a 0xd6c3c1876b1656 0xd5c234899f048a 0x3e3a177c99d1256) (w 0x9141ad8a150f1a 0xd5c234832b133e 0x243c495894505de 0x26744cc8273008e))) (q (q (w 0xbb451e892b1e56 0x17b43fb42ef92ba 0x21bc76381c506af 0x20942e485cd133e) (w 0x18e42b785a30b2e 0x26643558e9d134a 0xdcc3688f2b133a 0xbbc51e8379112a)) (q (w 0x243c495894512ba 0x22e2177c273008e 0xe8c7af44c5876e 0x17b43078a048bdb) (w 0x2b42db46e3874e 0x1dbc53582950b72 0x9fc14287f90fee 0x120431c865f1d8e)))) (q (q (q (w 0x1b8c3808e9d0ade 0x267435a8aad0b92 0x2b64cf82450d56 0x1b8c76386391d39) (w 0x325a371c6ab0b92 0x1de61f783f111f6 0x18343d7caa30e01 0x294c17d8eff0746)) (q (w 0x1a643bc80ef104a 0xd6c3c18b2b0dc6 0x91435586b505d2 0x25141398ecf133e) (w 0x3e0a077c047121e 0x2b437187f90e3a 0x267c12280ef155a 0xbb44ce892b1d9e))) (q (q (w 0x243c139899905de 0x3cac51e8945008e 0x21438940ef9256 0x7c426280858112) (w 0xa5414782b30572 0x2684470899b12e2 0x7f475147798d6a 0x1f9632f8aad0d32)) (q (w 0x1f92456c6b10e01 0x26944cf84810dc6 0x251476786ab1d3a 0x3bc1b98047121e) (w 0x28f417782730d6a 0x3d4a371c2ed133a 0x108430247e5876e 0x9ac137866d0cd6))))) (q (q (q (q (w 0xba419780ac932f 0x32c3bc499d9e56 0x2b419a82fb0616 0x120432f81fd0ef6) (w 0x26743f28e9d134a 0x11a44cf82451332 0x3cac37187f90ede 0x9cc17686b51256)) (q (w 0xbbc0778373147a 0x2b64a28047121e 0xe4409a81330e25 0xe460f8874f0f12) (w 0xdf440981410989 0x2b410382030722 0x1c74132899d06c2 0x12043fc82450cbe))) (q (q (w 0x3a744d286e3133e 0x1ad479584690d56 0x266c4b882ed147a 0x243c495894511c2) (w 0x266413986eb008e 0x3bc1b982ef0782 0x3be323867e815b 0xbb60e684d50b8d)) (q (w 0x39b2177c1d50a95 0x130c340437d8a32 0x26942d088948723 0x24aa262c37306f2) (w 0x2bea2a5c95d160e 0xf143c68469161a 0x2514262854b1256 0x2b47c68a1d04e6)))) (q (q (q (w 0x11c487895d147a 0x2dc2023c92b1e56 0x17b43a38e9d0cb2 0xbea262c34f06a2) (w 0x2ab4412869909f2 0xe8c2f6860f0b9e 0x167462589a50c9a 0x3bfc5b885430a82)) (q (w 0x2b413986ab098a 0x24ac7958047147a 0x2b65188290808f 0x9ce2ba814118d9) (w 0x18dc59180570851 0x50454b8272898b 0x152e21f8c3084e7 0x17b613a827f0c65))) (q (q (w 0x18ec7628b110c49 0xf243c68ae5048a 0x34aa32fc37b057a 0x195e33f86810cae) (w 0x195c371c4cd1a9d 0x1dee122835a8ef3 0x1e2616e82d70e8d 0xd7c1ad80d91b19)) (q (w 0x3bfc21b8d5c81b3 0x269421b8cb08fcb 0x20c24748139dfe 0x25162698b34921f) (w 0x1a023ffc7ff0c89 0x3a7a269c60909a6 0x2cc431346b78d6e 0x287600f85b4933b))))))) (q (q (q (q (q (q (w 0x31b2524c08d1469 0x1edc4244a5d8afa 0x10fc5974a81857a 0x13462688a8a95f7) (w 0x2c362cd84cf05cd 0x2c462ba8ba11e7d 0x26d2597ce6b0cf5 0x370a5e3c9eb0aea)) (q (w 0x17d2695c3970736 0x182c7884d4f87ea 0x63c51882949abb 0x16e42938c009463) (w 0x380c1c74c0197b2 0x36362ba86f2871f 0x18ca6d7c07f14c1 0x9ec75746518ca2))) (q (q (w 0x94c3284e038506 0x36be15d8dae8ca3 0x39764998607126d 0x3a3442384ab10a5) (w 0x2e8e0988ba29cd7 0x36e2736c60f0be9 0x1b4c70a4e8d8112 0x15d425689849c2b)) (q (w 0x1512747c5b90b7a 0x3b163748519086e 0x131c30982dd0d01 0x16fe2df88ae9e2f) (w 0x360e19f8d8310c9 0xd0619f834110d1 0x42a6a7c2011a9d 0x63a085c5231592)))) (q (q (q (w 0x4260848f4f811a 0x3bd248bc607122d 0x1aac4124ef58022 0x3d7e3268f709eb7) (w 0x31aa7b8cd690c59 0xa4a7b9c39d0732 0x7c27becaeb0656 0xf241a483450712)) (q (w 0xc921a4c2bd145a 0x2e8a1c4c2d705ba 0xaf44df4ba38aee 0x3e2633689669f07) (w 0x1f5c3cb8adb0792 0x20c5844f8d8fba 0x31543a24f8f8576 0x305e15e8c1698ab))) (q (q (w 0x3e4e4ad80831085 0x3e5660b87d91d51 0x3e5e75487d917c5 0xfa625583e91d51) (w 0x212a7ccc43f17a9 0x23227cdc8590aea 0xe344f24ec99d92 0x4c44d84f9d9142)) (q (w 0x29b45164f9f9142 0x1d247074fa19d52 0x30060a08c009f47 0x20fc49e84ad1ba9) (w 0x261409b88929bab 0x1dac3c68f7c9f4b 0xd7a7bec7450e7e 0x1e543c283c90516))))) (q (q (q (q (w 0x222c36388a49f4f 0x3d560aa8f549f53 0xc927d5c2e3017d 0xe344f54fad8632) (w 0xdcc1434faf914a 0x3ec60a08922850f 0xeba7d9c06f02f5 0x2772191c6fd0646)) (q (w 0xcb47934b17962e 0xccc3b34fb58656 0x182c34047678f1a 0x29fc3c68f189f6f) (w 0x357278cc7410e7e 0x1cdc0a34d5d85ba 0x3b8a06dc0db0e1e 0x1da20a3c6d10d9a))) (q (q (w 0x80414785c9133a 0x263431d898e8e1f 0x26765ae817a8e6f 0x3e2a550caa1134d) (w 0x4c3ef4ee39c2a 0x224a7c5c011001a 0x15d44d74fb9837e 0xa040bd4fbb93be)) (q (w 0x39c41f94fbd8762 0x3f0671388349f7f 0x3f0e1f9864d1ee1 0x223a7e2c6af0dd1) (w 0x9146154fc7834e 0x3f262bb888e9857 0x2f0a7e5c6531069 0x11042ad4fcd8aee)))) (q (q (q (w 0x9d477a4fcf827e 0x4c3ed4fd1846e 0x1f6e6e1800d0022 0x1b347e9c6c91265) (w 0x3f5437f89389fab 0x3f5e7d187ce8dff 0x2347e6cfcd034e 0x10fc0988c749fb3)) (q (w 0xc94009881c9fb7 0x3f7e16a8dd09fbb 0x3f861d383a31ba1 0x3f8e4da86c71259) (w 0x20e27f0c60f1fc1 0x34427f2c1a70362 0x3a7a7f3c3a70746 0x30527f4c1fd0746))) (q (q (w 0x3bb44614feb842a 0x3fb6192881c9ddb 0x2294463812f15d1 0x276a7f7c95513d6) (w 0x27aa7f8c951048a 0x31427f9c93d0d8e 0x385c41d4c519fae 0x2344584e179fca)) (q (w 0x39544a84fd79286 0x3f960d38bce9cab 0x25527fac147115d 0x3fe64918ff78d8e) (w 0x2d0a7fdc1a31131 0x6c45884ffd9052 0x21ec0e289669623 0x6cc0d688689fff)))))) (q (q (q (q (q (w 0x24b45248922a003 0x6cc6cc50039252 0x24dc36389e29b33 0x21943688876a00b) (w 0x40261d58e82a00f 0x3fb60098dd11fd9 0x4c008800d11cd 0x6b40d3885aa017)) (q (w 0x5044aa4ecb9d96 0x70c41c500d936a 0x22820dec1bd10b6 0x3392807c9e50b0a) (w 0x6b441b4ce58362 0x2762672cce51076 0x212a808c9a70d9e 0x2652809c9850106))) (q (q (w 0x6e444950158e6e 0x6e4450501790da 0x1cdc37a501990f6 0x148407f501b932a) (w 0xf62290c17902fe 0x2ab280ec1cf05a6 0x18542a2501f864a 0x307230aceff1b96)) (q (w 0x14fc30b50218c8e 0x40761d2901ca047 0x3d9e2ba81ad1ecd 0x40964ab8141136d) (w 0x409e4a686c312a9 0x21527f7cfef13b9 0x277a814c991095a 0x15aa815c957048a)))) (q (q (q (w 0x1b044f1502d88ee 0xe4c0e783d8a05f 0x1f4c2568e928727 0x40ce12d8636a063) (w 0x36008800d1bfd 0x2347eb81411309 0x35ba008c18f0316 0x338429a4d6f874e)) (q (w 0x37fe2068a2499c3 0x7e416d860b1d09 0x40de23b8bcca06b 0x40e62068a890cfe) (w 0x40ee0188531170d 0x124281ec4ab10d9 0x1dbc55982930bd2 0x158a81fc80d1006))) (q (q (w 0x79c31b5041857e 0x293e5278290a087 0x411641c84b31141 0x2682823cb431361) (w 0x3ce2824c9d30d9e 0x196e32e865b08fa 0xda32ec15d1e25 0x10d605f80c5086a)) (q (w 0x3ce642b80831325 0x3c8211ec23d0875 0xa244f64285850a 0x27b60fd8bfe8877) (w 0x310a234c4691479 0x175c62e45998b32 0x310e0d78dae97ff 0x3f6a62ec1af1e51))))) (q (q (q (q (w 0x17643ff41a38346 0xbfe0d382fe8fff 0x2d4a0f6c1ed132d 0xda434c499783c2) (w 0x1666358859886d3 0x1de25a9c37b17e1 0x69c5d1477985ae 0x2fc60df8c029747)) (q (w 0x1372601c4ad091d 0x9e477a44dd87de 0x371e09b8dc69b5f 0x26f2790c137113d) (w 0xafc4284f298c76 0x15227edc2451fe2 0x166c40b45499892 0x31260d48838902f))) (q (q (w 0x31aa5e8cbd110b9 0x6845e7504b8742 0x2f440d08c48a09b 0x3cd62578f349893) (w 0x22f2827c4af1455 0x385e70b884d1ff6 0x215a7fdc1a11131 0x29e465050518352)) (q (w 0x3e6e2598f9aa0a7 0x126a82ac23f06bd 0x31fa14dc6330536 0x285453c835d18de) (w 0x13cc5aa8b68a0af 0x413e15f904ea0b3 0xd7282dc4f30ac9 0x100282ec383025e)))) (q (q (q (w 0x30da254c7a90952 0xc10647a991f6 0x7843a585cb0eb2 0x17542ec8ec68007) (w 0x9ac183821b0006 0x28fc615835f052a 0x29fc598876b048a 0x7860a087410e8a)) (q (w 0x2f4444181b51075 0x15dc4da41b59892 0x3aa453d8b028bab 0x2f4609b8577136b) (w 0x312604681e11491 0x21fa82fc1b10b59 0x79c6735061835a 0x40046cc88b2a0c7))) (q (q (w 0x419e0e18842a0cb 0x41a649f81c510cd 0x3a5a835c51f0d39 0xeec832506d8956) (w 0x1c1631c8704a0df 0x28b272dce5b0791 0x367c33750718f2e 0x31660488c589b3f)) (q (w 0x367c3ee86dd20e1 0x28b236ec2bd0b7a 0x419c43450718e32 0x3f1e7e388b2a0cf) (w 0x3d2a839c6c313a5 0x13ac34e4f4b84b2 0x3f267e4895ea0eb 0x3f1c0df81b31105)))))))) (q (q (q (q (q (q (q (w 0x256c0d988b69f8f 0x41e62cb8568a0ef 0x41ee4b181b3117d 0x25944af8d7712b5) (w 0x41fe18b8180a0fb 0x40453c8cc1168d 0x12ac7548d010fa6 0x330602d8d7a968f)) (q (w 0x3db2443c88707e5 0x18626bdc57506f6 0x2f3424b83ed08ee 0x2c9413b9020a103) (w 0x331e37d8cc6964b 0x125a6f0c3191bc1 0xef41135021963a 0x421618d83aea107))) (q (q (w 0x421e07580ed0d41 0x42260e381c5106d 0x422e4608b03116d 0x1f82846c4c718b1) (w 0x23ec2d3508f837e 0x29fc1bd8272a123 0x33de5f28cf6a127 0x2dc284ac2e90ef5)) (q (w 0x6dc42e5097888e 0x38fc27f8b6aa133 0x19346254e3f8016 0x1ac483a509b87da) (w 0x427602a849ca0eb 0x15aa84fc44f0ac9 0x2ca2227c44f02c6 0x427c5d94b2989ea)))) (q (q (q (w 0x42862238b68a13f 0x189a851c2c9193d 0x42c7a950a5848a 0x12dc2cc8a948217) (w 0x15746434f538986 0x32f631d8cbc8abb 0x429e54484751749 0x413a854ccc104b9)) (q (w 0x6ec41b504f8106 0x4cc09a87088377 0xfc42778bb2a157 0x6dc0e08838a15b) (w 0x6ee0dd885a9073 0x7d60f581f520c5 0x248a831c38d1685 0x2ba649a888b15d2))) (q (q (w 0x255a857c6071a61 0x22344a7895120c6 0x268483189a6a163 0x1a92859c895133e) (w 0x3bf430385f10456 0x42de230849ea16b 0x254285cc2c91081 0x1c641e250bb8776)) (q (w 0x20fc6b88922a17b 0x430623e862ca17f 0x24920ddc8390375 0x17ec44543418682) (w 0x26da2fdc93d126a 0x20e64ef89951606 0xd7a22dc47508b5 0x411c4d74b139626))))) (q (q (q (q (w 0x1efc111874ea08f 0x34ec6d982670bb6 0xf1c379850709ce 0x26bc524898c8f7f) (w 0x36dc3c682450e7e 0x18ec57150c38792 0x257c4b2895b12da 0x2202571c967111e)) (q (w 0x2b345ba50c5820e 0x1cfc3c687411056 0x431e0a0855696eb 0x3aac5db8611204d) (w 0x409e6dd859b099e 0x432649286d112c5 0x432e49a86c713b9 0x21cc78189151179))) (q (q (w 0x22f248ac92f137a 0x339667288731e0e 0x274649a86d113a1 0x2592783d077130d) (w 0x2d0a83bc9bd0366 0x22f41bd8c311506 0x26fc4d489bd1e06 0x41dc46050cd92c2)) (q (w 0x22ec0d68870a0ef 0x253463b8954a19f 0x303a868c6d10d8e 0x1e343c78a791056) (w 0xd2c7d28b131a6e 0xdec4c9886d1b76 0x26144ad853d0a76 0x15bc4c3898d132a)))) (q (q (q (w 0x2c4e53c8b028697 0x233411382d11085 0x34ec44788b31c1a 0xf22706cefb055a) (w 0x3834453896d06f2 0x1f3c3cb87490e3a 0x38361568efb1606 0x233411382d11095)) (q (w 0x2d6c1bd8b752186 0xab445d89b712be 0x89c168885096b7 0xdec5ba90c3119a) (w 0x383446089df12ca 0x36ec1568b5b1df6 0x15bc2e0853b06fa 0x21b40db889296b7))) (q (q (w 0x261c4ad853b1b76 0x20a45a1900496eb 0x3bec79b4e0d94f2 0x69444b50c3887e) (w 0x434e56690c31176 0x223c43481a11165 0x434e12290d2a1ab 0x434c46081a5113d)) (q (w 0x6d4168822721aa 0x170429d837d1b76 0x91411350d38ade 0x5041be8f3705a2) (w 0x22f403a847b06f6 0x26a44de89611e06 0x15bc86985a7138a 0x216a869cb750a32)))))) (q (q (q (q (q (w 0xe0c79b50d78356 0x436e21f90d9826e 0x432286ec1c510d9 0x257a86fd007038a) (w 0x71443c4e3d9c7a 0xd1c44050e192ca 0x20e41ac86250ffe 0x1e5c53c8ae50796)) (q (w 0x1f743e9837706ea 0x24044ef85b91712 0x29ac86e85b886b3 0x256c1bd901b1062) (w 0x259c255820aa1bb 0x18f461a420b9a5e 0x88c47a89c90a0e 0x34dc5a18d8d0dea))) (q (q (w 0x22aa283c37b1b66 0x141c4b38b430c76 0x2c0c21f85550416 0x2b9453c87dd0f2e) (w 0x16e43ea882b0fa6 0x257c1bd90468417 0x18f665788308a0f 0x141e4d885070956)) (q (w 0x257c4b2854b1165 0x1f4c3cb8a791a76 0x22ca418c5b90fba 0x10fc1058c311af6) (w 0x30d62dc87d314f2 0xdec1af80d70f7d 0x25940a08a01218e 0x20ac61a88c111e2)))) (q (q (q (w 0x1e5c3a4871d14f2 0x16e43ee87d30faa 0x12ac31e8b428f7f 0x18f61bd81b31186) (w 0x12ac6188a7b0b6d 0x10fc31e89671166 0x16cc28387bf20ee 0x10fc4558b028c7b)) (q (w 0x16e23dfcae514f2 0x23ec2d748ab956a 0x23c667e85cd0902 0x430a61ac24521b5) (w 0xccc0014caf848a 0x124c14a85e50436 0x189c0468a3f0322 0x2cac44d88831856))) (q (q (w 0x1dbc3a4871d0f6a 0x1f2c86c837f0702 0x2c0c1228caf0f9e 0x1a148658efb087e) (w 0x3c7c08389fa8437 0x26b4368892c8bcb 0x27ee54b8c6c9137 0x2a5e1f683ef0b4d)) (q (w 0x1dec3138c5f0aa9 0x29e450a843f048a 0x34bc4de4c5f95ca 0xdec69d878d18be) (w 0x32be122878098db 0x12b404190310b75 0x21cc0e0884c9af7 0x243c42c5031a112))))) (q (q (q (q (w 0x2c0a487c99515ba 0x1b4445747c98f92 0x12048485047917e 0x27ea83bccfd0b9a) (w 0x27ee3c6878f142a 0x295e1ae8a571a6d 0x42262568a751199 0x431a413c47b104d)) (q (w 0x89a848c1411196 0x1b4449750c3876a 0x11d42f68826a1b3 0x436686c89baa1c7) (w 0x1b4449450e5a0ee 0x73c4d150e79316 0x120c240847b05be 0x2764368893c9347))) (q (q (w 0x20da875d07721d3 0x43be0d790ed8356 0x152a878cfff137d 0x152e55290cb1c1a) (w 0x3aa2706c8f113ad 0x13dc17d50f38faa 0x73c844884ea1eb 0x3fc486d50f7833e)) (q (w 0x43e61aa89db1142 0x43ee5a18c5f1051 0x1efc25587d30b6d 0x259c4b289610c76) (w 0x34fa3dfc37b12b6 0x3a5c3108bf307ea 0x20bc5598ae515b6 0x2d0c31d84ab1052)))) (q (q (q (w 0x2a0c581482f887e 0x29fc1394a839686 0x3d9a69fc74104e7 0xcc46154f67820e) (w 0x6b40838a12a1fb 0x230a87fc8791427 0x74c1734ea19d42 0x274c3688936a203)) (q (w 0x4416368883ea207 0x50486c90f72112 0x30c287bc1cf033e 0xd2a883c1b31832) (w 0x4dc4fd434b96ea 0xab41bd8fa9148e 0x15bc1be8aa91b06 0x27ec31d8f2096eb))) (q (q (w 0xaf46c183c516a6 0x2dd457190f906f6 0x17042b783bd044e 0x16cc478834b0a7a) (w 0xd2c8698b5a878b 0xdec2a545c18b66 0x15bc1e285c115c6 0x16cc478834b0a7a)) (q (w 0xd2e6e4853d1fc6 0x435a1e2c53d13ad 0xd2c1e2454b834a 0x89c1db821a8697) (w 0x23c454c8fe3076a 0x275c1a5853d0ade 0x433210dc53d1b92 0x2a5c2a6434b8c7a))))))) (q (q (q (q (q (q (w 0x170610d83c58a32 0x26fa31ed0dd130d 0x43ec4de48f19e52 0x3ff47ff49fb937e) (w 0x2d4e342820b18be 0x259415e81c51b45 0x2d4c4ed88790956 0x1efe3df89fb93f6)) (q (w 0x420a283c5071351 0x18f41a585070f7e 0x41dc2e086d718ee 0x11ec342856f0a46) (w 0x141e10d85190b4e 0x22dc783909317cd 0x1efe12e86328c7b 0x89c34d871d2129))) (q (q (w 0x16e41de86a30fba 0x2d4e1bd81c519d2 0x261c4ad886d131a 0x155453e877a96b7) (w 0x1a6434d84e105d2 0x317c41486f30d46 0x25844de837b087e 0x1f4c86f85b894fb)) (q (w 0x7246fd4b7598be 0xab415d868310a2 0x2dd443c81c518da 0x43242e78a7d06f6) (w 0x173c5ad83bd044e 0x29f653e908296eb 0x15bc1bd89fb2105 0x437c10549fb8dae)))) (q (q (q (w 0x2dd453e89fb12ca 0x120423d85ab0d0a 0x1b5c28c85a70906 0x170428385cf16b6) (w 0x26ba105c56f0436 0x21c44af89a916a6 0x173c10d856f0416 0x18f44ad420b8a0e)) (q (w 0x245231ec987130a 0x258445e88730356 0x20c4156837c93f7 0x15bc31e89fb20ca) (w 0x82c31e834b1136 0x11ec342856f0a46 0x141c10d85190b4e 0xd6c19480d88417))) (q (q (w 0x1bd4111826d08f2 0x1e5c38e882b1a6e 0x33a43ee87d50bb6 0x437c1bd85b91712) (w 0x1a1486c90c90ade 0x120423a85070416 0x82e28c821b0b4e 0x31dc11388f115f5)) (q (w 0x2aac86c89bd076a 0x22f461887cb1656 0x26f421f856f076e 0x169c23d89a9130e) (w 0x18ec57d434b8a32 0x18f639187ea8a0f 0x1d240c581071251 0x6b40a085b90fba))))) (q (q (q (q (w 0x1c8e2b7886d116e 0x10fc51a8c031075 0x1f4c4e887491566 0x89c2dc88150fba) (w 0x31dc4d183b519ca 0x24da3f5c47b0ade 0x20c643d88c31ece 0x21e449a8a131181)) (q (w 0x16dc3e98ae50a0e 0xed411388310956 0x15bc1db87230fd6 0xd2c28c85a70b56) (w 0x89c36890028e47 0x1fae63b83b5135a 0x26c44968a132185 0x16e43ee87490fd6))) (q (q (w 0x21c41db88bb035a 0xd2c2e08723130a 0x169c23d83550ade 0xd2e10585190436) (w 0x17064c284ab1361 0x1c8e10d90e50695 0x8fc0a388151e11 0x18cc1568019044e)) (q (w 0x268c1be83b519ca 0x51e23a848108f6 0x20fa3f5c1ad1185 0x40408385351bee) (w 0x2d1c18884e10fd2 0x12ac0d6880117b2 0x440c803814121ee 0x120c23d81471fea)))) (q (q (q (w 0xedc44d856f21ce 0x16ac2d390770e46 0x82c1a585190436 0x82e21f8bbc828f) (w 0x86e4d48a491179 0xd2e0a3853d1fe5 0x1c8e0d98bd71861 0x1a0a418c34b0789)) (q (w 0x173c15686990dc2 0x13843328c7706b2 0x26544ef843f0aaa 0x16e43e98a79136e) (w 0xd662b78881038a 0xcf4094850909cd 0x1c5449e81010f82 0x27bc1fa801d0a6a))) (q (q (w 0x13841ac89e51776 0x10fc0a281430aaa 0x1a1429189df1072 0x26dc4ca89811202) (w 0x29e455987dd0e6a 0x22040e285b90fa6 0x25b441890eb0ade 0x14642d384650902)) (q (w 0x51c1a58b5d138a 0x30c40d68bd686b3 0x10fc2b783b71192 0x22044ca89b713be) (w 0xd2c4e2835921d6 0xde47c74147828e 0xd6687089bc8697 0x142609b83791e6d)))))) (q (q (q (q (q (w 0x22f2418c6c710fd 0x3f1c4b08899034a 0x240678e88bc9073 0x134a4d1d06512c2) (w 0x315c59a49fb85a2 0x12845958cb1197e 0x10fc58191070f96 0x5042b78aa92196)) (q (w 0x2d1e83989e294fb 0x16a25a9ce4507e5 0x33f42e6848119a2 0x2dd61f68d8696b7) (w 0x2f5e45b84ab1185 0x2aaa5f3c3450e21 0x336464f4c578b42 0x2582636c961137e))) (q (q (w 0x2a9264fd03120ce 0x432c7d48a991fb2 0x3bec1ae4d879556 0x3c7629d8a8a9c8b) (w 0x256a790cdbd1125 0x2dd42a64f299f72 0x2dd60a38f1d0a32 0x2a9262bc14718ae)) (q (w 0xef44eb8a9914fa 0xab438785f494fb 0xdf421b842b197e 0x91421f8b5d1962) (w 0x89c4eb90cb1532 0x51c62b8a7d0e1f 0x2b947634a7d96ea 0x365c53e8fe29ecf)))) (q (q (q (w 0x29f60a38b750b4a 0x227c4ed82bd1b79 0x77c3134fb992ca 0x50c3d1870d03c6) (w 0xf6c00e87a5028a 0x2b944f78cab1606 0x16dc3e98ab314f2 0x177421f84ab1776)) (q (w 0x275c8658a99200a 0x148c2a6841b0287 0x29f428c86850ade 0x315c0a38b750b42) (w 0x1e8e76689d6828b 0x16840a285190a9a 0x5167f1814716ea 0x1c3a3d2cd830795))) (q (q (w 0x5140a38b75076a 0x5143428142828b 0x148c5ba8cb10836 0x50e62b81470ade) (w 0x50c5ba87a31961 0x24520a1cfe3028e 0x89c1de83b51072 0x3c0c09b8f37048a)) (q (w 0x51629e89bd1132 0xc541d7827b06f9 0xd5441a85cf155a 0x11ec0a386ab1ca6) (w 0x14f428c85a90902 0x3e941af470f8286 0x1f743e9871d18be 0x12ac7ff4915848a))))) (q (q (q (q (w 0x29f62dc85b71e52 0x155a5bac9151f71 0x1c7477d8e4518de 0x2eee3e98a790fba) (w 0x29f45ba8227077a 0x394c1b981450e1e 0x50c29e86ab0a32 0x16e2387c56f028e)) (q (w 0x2dd64c69017122a 0x227c62bc13720ad 0x406244fc7d3122a 0x2dd42dc85b70956) (w 0x1c3c35a90c3113e 0x394c1b9856f028a 0x14f40a386ab0a32 0xcf449641458286))) (q (q (w 0x16e43ee87971976 0xdcc2b7870f92be 0x51c35585191ca6 0x26a443888970372) (w 0x227e0a1853d028a 0xd4477f860f1135 0x1ad47f483a72016 0x14647298145113e)) (q (w 0x51c0a186ab0a7a 0x50c29f81471962 0x1a7461f8784828b 0x31ac11f831506be) (w 0x2964309863315c2 0xe9e09b83730d56 0x129c1fc85fd084d 0xf1c6c481270f42)))) (q (q (q (w 0x3dc1d389bf0792 0x1e3439c817101ea 0x258409b81b720ae 0x261c43988991376) (w 0x14f44dc897511d2 0x31fa07bc3730d56 0x2e2444781371196 0x23c02b819d033e)) (q (w 0x1bdc14c82e104ba 0x1a7427080732122 0xab46e8823f062a 0x184c316863315c2) (w 0x1aac1aa8a5901de 0x7145c4407386e6 0x216c44788a1057a 0x2eec1de822718ae))) (q (q (w 0x3dc0398a7d0fa6 0x431a039c3730d56 0x29fc55b8e4518de 0x22f40d0821b0e82) (w 0x22644c38227076e 0x3be3558873076a 0x3de44e86d11115 0x3b2c2dc412798ae)) (q (w 0x3bc09387d3076e 0xdcc355853d00e6 0x6e41b9870e80e7 0x1cc4d48871112e) (w 0x119423d848108ea 0x1aac28c8e530b52 0x15bc0a3814516b6 0x5c2077c1430a7a))))))))) (q (q (q (q (q (q (q (q (w 0x10407a83ff2156 0x1fec3fe87ad0e9a 0x2f8c1f4826d0c86 0x1cf45598adb0bf2) (w 0x1f743e987d71dfe 0x12ac754821906a2 0x35bc1d189b12016 0x26b40dc80ef0d6a)) (q (w 0x26144d48871112e 0x1cc4b989ab11ca 0x11ec240847506e6 0x2d6c2d48e5308ca) (w 0x14f428c86eb0ade 0x18740a181470d56 0x50c29f8cb1028a 0x2c4c8654041828e))) (q (q (w 0x2a941e481310f1a 0x231a039ca991f52 0x264c45289dd1786 0x369c3c686c714f2) (w 0x3be2b78d830796 0x1cc6d386c71f5d 0x15bc41382ad1552 0x152c84c8fa8824f)) (q (w 0x3fe41dd812721aa 0x16ac02085190b5e 0x30dc2e4820a824f 0x1c7c41484e115ca) (w 0x24fc4a8838d2162 0x250c4a78957111a 0x1cc15e90048287 0x3e7415e80ee80e7)))) (q (q (q (w 0x15bc1dd8aa900e6 0x50c1dc8c650b5e 0x16ac093856f0082 0x21740db888280e7) (w 0x2aa42a583bb01df 0x43542a580ee828b 0x50c0a2807281df 0x14dc2b78041024e)) (q (w 0x1ce7f18e0d0b56 0xecc093c0411ff1 0x351a039c0730287 0x231c49d81458262) (w 0x24da0a3c87f114a 0x3c6a10dc87b067a 0x14f403943a794ee 0x10fc6bd40738b56))) (q (q (w 0xffe2568c3c87f3 0x41aa213c3b9128d 0x3aac1f944a78a26 0x36a2a5c59b0b3e) (w 0x1554581803f00fa 0x1f4c5598a79091e 0x1f621f84ad0b76 0x1b1c4aa88271a59)) (q (w 0xffc42082d11246 0x25242b783bd1162 0x41a44a7843f0a96 0x1cc2a589431292) (w 0x1f441d40db8082 0x166e46088b51152 0x10421383b901b5 0x6343e4885081b7))))) (q (q (q (q (w 0xfe44214427a112 0x6321fcc95b12ca 0x2d7463b45ab8f92 0x1002321c1270b5f) (w 0x36d408284a50f3a 0x1e947a7848f0926 0x1f4c3cb87491566 0x23443285b90fba)) (q (w 0xe1c200c931119e 0x10fc2918f6d0d8e 0x1c3e2b782272196 0x1c7e5d08a5110fd) (w 0x2a94046870f1276 0x89c55585dd1532 0x36c321854b0776 0x3fcc554856f00e6))) (q (q (w 0x16bc7f140db8b5e 0x41a44a440db81b6 0x25841dd89008c87 0x190c837854b0c86) (w 0x1cc06d80410a96 0x1f2387c9d701b7 0xb4442081c707fe 0x409c2d38949104e)) (q (w 0x253c4a0893f087e 0x1042b788d31286 0x173c47d807302d2 0x248a03ec3b901b6) (w 0x248a0e3c94d0da2 0x14f42d3847b21a2 0x173c47d80410f3b 0x363a3d6c70f01b6)))) (q (q (q (w 0x167e2cf8dbb099e 0x20fa3e4c3bb0f59 0x1d2440a859b14a2 0x401c34187dd0712) (w 0x1a8434c86e10b72 0x10fc6bd8df309c2 0x439c86c85cf13a2 0x5a4020856f044e)) (q (w 0x169c240847b1c0e 0x1cc38787ad0b3e 0x1f2406d85cf11f6 0x419486c407d80fa) (w 0x1c3c2cf807d0d07 0x36c2e788fb00e6 0x1f606d889b0f92 0xecc3ce40db8286))) (q (q (w 0x1042d785cf11f6 0x7aa03ec07d01b6 0x37241e240db82a2 0x12ac4ed43c580e6) (w 0x3aa41e18b4c8b3f 0x1fdc5728a6b1006 0x2c4c40143c38956 0x36241258b4d0086)) (q (w 0x18940f187e70ec6 0xe2c1c383c3177a 0x10fc417863b0956 0x255c49f89511292) (w 0x234c4a1894f1296 0x2d0a125c2890bba 0x26f44df820b15ea 0x1cdc31145af938a)))))) (q (q (q (q (q (w 0x31b2387c995131a 0x166a39bc961144e 0x83c7364427884e 0x104c10985f6841f) (w 0x15bc1dc824a8b37 0x14f403e80410d0a 0xf0c402424b878a 0x89c10582bd0956)) (q (w 0x255c49f89511292 0x395a1e1c943129e 0x21b40e2876399d6 0x261c4ad898f1252) (w 0x82c3f88a2c8f3b 0x26f44b089bf144e 0x55406d47ad938a 0x124421f859e81b7))) (q (q (w 0x3a847ca459f8926 0x23473d88c91186 0x16e43e98ab30b3e 0x14d40cf83f50f5a) (w 0x1f263ce811d0a42 0x1eb42cf8a730521 0xfd421d8075102a 0x85401b85f5173a)) (q (w 0x8fc12f827503f2 0x2a434e83710dc2 0x36c3e4800f05f2 0x15bc113879d0776) (w 0x120c64985c90a7a 0x109c3d640a99a5a 0x5d40608075102a 0x1d60b4856f025a)))) (q (q (q (w 0x2324460820b1185 0x1f4c3a48ae51e9e 0x67c3d685b90fba 0x89c3ce80750a42) (w 0x14d4080811b0046 0x2a400584130fd2 0x324c6968b5d0906 0x92c2e483c3152e)) (q (w 0x1f403983c50a7a 0x276a03ac56f0082 0x2304054c93521fe 0x16e20bacbc5137a) (w 0x2712105c9bd06b2 0x41942dc442791e2 0x82c21f8621084e 0x1f2c53c8b2b0fa6))) (q (q (w 0x82e096814d0aae 0xdc41dd823f02e9 0x1a5c113879d0416 0x17241e1807509c2) (w 0x1cc1e2853d0496 0x1d62b7804100fa 0x2a658180a92115 0x1e5c78d83bb1e0d)) (q (w 0x263c486901b1066 0x3c6c4f2417592b6 0x8b42fa420b92da 0x1a74374852d0d2f) (w 0x1e5c1058ce90d46 0xd8c83285b90fba 0x16bc30783730776 0x374411383730f3a))))) (q (q (q (q (w 0xf0c03a839b072e 0x1f4039853d0b92 0x92c1e2856f0082 0x104c10885f480eb) (w 0x18ec8348f948787 0x24fc4a88949044e 0x16be4a1894f12ae 0xfe21d3c3a71685)) (q (w 0x39d21fcc5bb1522 0x22f443982bd011a 0x258449789bf144e 0x1f260838f4e8f5b) (w 0x1f9e49b88c310f6 0xc2c137832b1ea1 0x3e847ca8f1b0bae 0x1fc60ee82bd07d2))) (q (q (w 0x1dc3d688ab0b3d 0x290c290805d033e 0x1a8417c836f06da 0xeec71d83f50a5a) (w 0x167e70382270f3a 0x22f443981ab0f59 0x29ec05447ad92c2 0x5343d690650b72)) (q (w 0x2e72054c79d025a 0x17e40128d9f055a 0x12ac2f785f7005a 0x16e43ee87490fce) (w 0x67c1dd87ad03b6 0x89c3ce80a90a42 0x15bc2cf800b0826 0x2a670384830a7a)))) (q (q (q (w 0x1f9c78d8b4312c9 0x1e5c3a4882b0416 0x41942dc87dd0faa 0x5d411383bb0f5a) (w 0x169c2d780a906e6 0x14f4125807511f6 0x1cc020856f078a 0x3e5203ac07d08b6)) (q (w 0x26a41dc89111c7a 0x26c431d8fe30a7a 0x26dc4a3895f135e 0x1042b78075130a) (w 0x2a60a1807580fa 0x219a0a1c1b107fd 0xedc4a188b11426 0x25241da82271246))) (q (q (w 0x14f42b783b312a2 0x1f402080750152 0x2a629e89d700eb 0x19a42dd85e120f5) (w 0x2b6c3da87d31d2e 0x1f2c53c863b0956 0x5d621f85552206 0x16e48818cbd0fa9)) (q (w 0x5d427086990d46 0xeec34190e913a2 0x15bc87385cf21b2 0x1d40548041038e) (w 0x1040e383b300fa 0x1d603a889b00ea 0x95a03ec6d11299 0x1ca054c48108ea))))))) (q (q (q (q (q (q (w 0x1040e340739b92 0x5d6039807520ee 0x3fd43b7808d0521 0x43646cc85b90fba) (w 0xeec11f90c921ce 0x15bc4138633055a 0x2a411384750902 0x234553420b8b4e)) (q (w 0x440c7fa85b9057a 0x432487387ad20ca 0x15bc1dd8633047e 0xcf47d0424b844e) (w 0x82c1254257838a 0x5d405484750902 0x1cc83b85190b4e 0xecc0ba407380ea))) (q (q (w 0x6b4433407380e6 0x5d678e807280eb 0x250c4588fd71f99 0xdcc19e8f448417) (w 0x16e472988670fba 0x22340df856f0a32 0x1aac49f89231292 0xf162d28d2c8497)) (q (w 0x5d40398ff90496 0xedc105424b8082 0x251c4a783b5044e 0x49c1e28041111a) (w 0x5d44a480730496 0x3b3c03e420b8082 0x104491820b024e 0xb24567404180e6)))) (q (q (q (w 0x1e42093c08100fb 0xee448f420b8e62 0x1041dd8d870d8e 0x102125cfe302ea) (w 0xee448243ff8776 0x22bc7e6808d08b7 0x24b4497888b0776 0x1041258929126a)) (q (w 0x16747c0424b82ea 0x1cc2e68b5b19a2 0x92e12589d70a43 0x1b1c463808d0e3d) (w 0x89c54c83bb1556 0x92c2d0856f0772 0x10022cfc04100e6 0x22bc32a8dc30606))) (q (q (w 0xeec4a284d305ba 0x20fc2ee8cb10a46 0x24bc1dc82271af6 0x22ba200c56f0b42) (w 0x10041dd893707a6 0x24a44978935087e 0xee4113859f125a 0x1cc12580410b42)) (q (w 0x92c65887a313ae 0x6cc46343d380e6 0x6cc45744019386 0xeec20086c7125e) (w 0x92c2d0804107a6 0x1fe2125caa900e6 0xecc12543d38e92 0x20b4460424b8082))))) (q (q (q (q (w 0x16be11987e48b3f 0x26fc42681a31179 0x68e4d48899137a 0x257a341c3b90081) (w 0x6f47358b8907f2 0x3ae477f43f98876 0x173c55683250c26 0xfe40d1471f906a)) (q (w 0x3cbc11c879d0192 0x764113860f1dfe 0x3be412b8e4a8347 0x3a0c7b98dc31f16) (w 0x2ab212bc39d0732 0x95c0d185cf06c6 0x11ec24183ff0e3e 0xdcc37d8399073a))) (q (q (w 0x15bc28c8e530b52 0x92c29e86ab0082 0x68e341822700e6 0x1cda12bcdd1203d) (w 0x259a1fcc9612062 0xfe40de8b8907d2 0x2ac20dec79d0876 0x25844dd82092062)) (q (w 0x19e2104c43b125e 0x37ec0de43f98c26 0x3e8c45941bd8bf2 0x2e243ee895f111e) (w 0x10ec40a820914fa 0x6f477f82390192 0x20e40ec83f90b5e 0x11ec2418dd107fe)))) (q (q (q (w 0xdcc37d8399073a 0x5d428c8e530b52 0x1042b783b9044e 0x68c31a85210d56) (w 0x1041d980730496 0x106039824b078a 0x279a039c5f91b41 0x24ea0bac6c70d9a)) (q (w 0x5d449c81a38d82 0x3dd432a86bc837b 0x42c45742099d5e 0x425c6b1410b9592) (w 0x3f72125c53d0986 0x19fa1e2c8250d5e 0x25321ffc64b0bda 0x92a290c89d0706))) (q (q (w 0x3d0c424424b9eb2 0x16be040818e8b53 0x2a222f6c07f031d 0x12ec6964635888e) (w 0x294235eca890d07 0x11cc69646fb9422 0x103471f8029093a 0x1c7e0ba86ff1e56)) (q (w 0x5d438f84471a59 0x41c03e471f9e56 0x37bc04c8ebd10aa 0xcf44f085d31c76) (w 0x35b42248077038a 0x27046ff8a2310fa 0x5d429e85391a5a 0x1c7c37f8f2b081a)))))) (q (q (q (q (q (w 0x174c1da8e3a8e6f 0x25a42068d2d0892 0x3cac0ba871f0e6e 0x31c4149471f8dfe) (w 0x28c48e82bf1b3e 0x1dbc3a48a51118a 0x21540e18a330fba 0x408443e84bb13c2)) (q (w 0x14f429c8d2d1382 0x2a24250840d02ea 0x1bfc38f8b4f00ee 0x1d9c567471f9e56) (w 0x3ed439bc2bd145a 0x1bca3b3c08d057a 0xcb457c47a3871a 0x1d242d747ad8662))) (q (q (w 0x2041648a608fcb 0x3cac29e81748ff7 0x1a0423e8d2c900b 0x181c156882d9d5e) (w 0x1d9c04689e1159e 0x264437f8f2b02ea 0x6ac19e81070e3e 0xb44416483990fa)) (q (w 0x89c79581750c0e 0x20b637f8ebd1072 0x3cc0b581811145 0x1cd478f812906e6) (w 0x11fc09687dd0f2e 0x34b45ae8be10b7a 0xcf40838f2b02ea 0x283a0b5c87d0356)))) (q (q (q (w 0x12ac41cc79514d6 0xc3c0668afe912f 0x294409480870116 0x16f43ee87490e6a) (w 0x225c78f810717c2 0x25f44e582c3058e 0x21f40d5833d11f2 0x264440289c10956)) (q (w 0x20e41e548978e3e 0x21f40d5833d112e 0x264440289c10956 0x3af441689e10e3e) (w 0x181c0b58680905b 0x49c56789e1055a 0x20b442a90290102 0xcf40d588051382))) (q (q (w 0x1c7c4c886ff02ea 0x5ae43e8ebd020e 0x1c7c4c884ad0b79 0x20b629e89c0900b) (w 0x63c39f87d3100a 0x3cac0ba80810352 0x21f4083871f1322 0x33242668d2c900b)) (q (w 0x5d4303880510aa 0x430a402c6ff1e56 0x16f43ee87491e9e 0x14f44e081ad0956) (w 0x1c7c4c88f2b02ea 0x20144f0887d020e 0x5ae75e816b12d2 0x264425587dd0b79))))) (q (q (q (q (w 0x395c841471f8e3e 0x25a2402c16b10fa 0x1e5c4028855876e 0x5d4416816b0e3e) (w 0x914786471f9e56 0x7144164805887e 0x21f40ba871f10aa 0x345a38fcf2b02d6)) (q (w 0x13a45118d2d089a 0x228c0a785690ad6 0x15bc2ba85851366 0x215630389e91a4e) (w 0x296415684a11a91 0x194c75748979d2a 0x174c2f8822b1a5a 0x215419e8607112e))) (q (q (w 0xeec4a9887d038a 0x1c7c4f083b712d2 0x5d479586ff02d6 0x3bf444b85d2913f) (w 0xcf40e28855113e 0xef41dd896912a6 0x5ac43e8f2b076e 0x5d438f89e10c0e)) (q (w 0x5d4795882d0dfe 0xa4c6a7849082eb 0x13247e5471f9566 0x28d44fc8d36905b) (w 0x21f64fc818c90ab 0x127244bca730921 0x5d449c489f8122 0x228e046849082eb)))) (q (q (q (w 0x22a625185730b75 0x6322b1c5f90ac5 0x2b40c748ab825e 0x2f22462c07f015b) (w 0x2bf2465cf4f0956 0x4a2286c50d019a 0x38d2105ca2d0416 0x34c021801f043a)) (q (w 0x63c0c682930522 0x23a618587490ede 0x34c00f80430e29 0x3d3c0c682930522) (w 0x23e6046873f141a 0x2efa480c6110d01 0x2ffa13fc83504fe 0x23a41e4490d8452))) (q (q (w 0x62a474c7970796 0x3360818129019a 0x3e1a05dc0bb0305 0xdcc38249118b42) (w 0x1940a5817a8e0b 0x24763a4818e922b 0x265a30dc1fb0c35 0x1dac6158295040e)) (q (w 0x1d1415882b714fe 0x1fc79f8f410e82 0x10e401b42b1848a 0x247e19e83c6856f) (w 0x24e62de8ab50921 0x1c1460b49458956 0x1f5c3cb8adb0792 0x12ac15e85bd0fba)))))))) (q (q (q (q (q (q (w 0x254e1c68f1a8e0b 0x25a6218842b1725 0x21a24bec2bf13ed 0x3a457949918352) (w 0x1ec4247499782c2 0x26b621e855a8f63 0x26ce08d811911b1 0x11724dcc6071a65)) (q (w 0x2d7c0eb49c188ea 0x27867348bcc9397 0x2c741f98835185d 0xc547f64327864e) (w 0x8b44d2869d1c06 0x181c2f785f50ba6 0x360c1a049e79eea 0x13402d84868683))) (q (q (w 0x73426585c6809b 0x1f963f287b893d3 0x89a4fbc4cf0cf1 0x4b4580428b8516) (w 0x284e2b28e1f087a 0x28d2513c6551a81 0x71a539c1411836 0x11d46024a7b9682)) (q (w 0x18b42398c4094fb 0x2a9e2b785ba9523 0x19b22f2c1ab0bc9 0x149c0c54af58592) (w 0x2bf6263867e95f3 0x632589c3b9044d 0x22e25a0c8b90b52 0x11a5adcf570776)))) (q (q (q (w 0x2d6c4ae4b5f8766 0x16e25adc04716be 0x10fc0a14b5f8aea 0x2e4e3c68a2c96eb) (w 0x24d205bc0b71339 0x17c24cec99f0da6 0x8cc11586e90d26 0x3edc0258e84933f)) (q (w 0x1ba24cfc747133e 0x7e477e869306a6 0x3b8c1b882f5133e 0x24ac3688ac11342) (w 0x11c1dc83b3147a 0xc6e18d8ca6933f 0xaec62183331561 0x1d1c6ae88490b52))) (q (q (w 0x2d6c1b98e030636 0x22e43688ac11342 0x2d0415d8f7c9563 0x2b065ad88490b52) (w 0x2d0664980ed03ed 0x131c5a880950f12 0x1b440968ac10f6e 0xecc4ae83bb1342)) (q (w 0x97a5cec3b9044e 0x1e2417a83711982 0x1edc48b84c705ae 0x28f477189a11562) (w 0xeec4958f2b0da2 0xee411383b312ba 0x10a46ee4789808e 0x97c631800f00b6))))) (q (q (q (q (w 0x1ede1dc81fd1926 0x28a435685110d39 0xa3a5d0c36d1982 0x1e5c3b783cb0656) (w 0x19ac2e48cb8978b 0x1fe44068c2f8c46 0x268431d82bd178a 0x9e474e8eaf1542)) (q (w 0x3b8c5ad81f904ea 0x25744958f2b147a 0x8fc1dc82270766 0x2a4a61ec04706ca) (w 0x23141968c3f8666 0x2e8442485a90576 0x2d6c11f8c3d04be 0x22e44958f2b147a))) (q (q (w 0x89c1d9895d0776 0x2e864ce80470772 0x18ec24d8ead134d 0x189c311843d0c72) (w 0xf2a61ec5f10b92 0x25744958b5b160e 0x269a583c0470766 0x1d1c31c863b1d6a)) (q (w 0x30f42fc860f0cd6 0x80403b85a90f12 0x1e34506828f0522 0x3cac51e8ee3160e) (w 0x20343fc899d0776 0x25741dc8227178a 0x2d6c49580470766 0x269c1ce8e9c8b53)))) (q (q (q (w 0x3b8c61786390c76 0x20343fc8f2b147a 0x25741dc8227178a 0x2d6c49580470766) (w 0x2ac44cf478983f2 0x3b8c2d48789133f 0xeec4958f2b147a 0xee411383b312ba)) (q (w 0x16a65d0899d008e 0x1e2615682bb1501 0x3cac51e899f1dc5 0xecc4ae83bb1256) (w 0x2e8402383b9044e 0x1e5c72b886e933f 0xecc4ae892b16b6 0x2a0602383b9044e))) (q (q (w 0x1bc4210838717fd 0x2034419866b169a 0x2a8410c863b1502 0x1a8c37086ab1a46) (w 0x3cac51e8ee311c2 0xee449586d10d8e 0x2ac602383b312ba 0x22542b7883320c5)) (q (w 0x2a846bc856b1502 0x2ac441287af088e 0x3b8c6e58c9b07e6 0x267c79585a90482) (w 0xee41138789133a 0x1b4402383b312ba 0x1cda3d7ca3d1256 0x1ba424d833700ee)))))) (q (q (q (q (q (w 0x2d3421e85f90942 0x1fe44068bbd0cd6 0x22e45ad863b1502 0xee411387890776) (w 0x1b4402383b312ba 0x3b12558ca3d1256 0x19640fc8b7106a6 0x269c74e89a51d3e)) (q (w 0x1ebc2e486931562 0xecc795837105ea 0x267451e892b008e 0x1a4e4cf86651742) (w 0x82c07a80cd1489 0x1cdc437810b0112 0x86430786e9066e 0x1aac1cf8747112a))) (q (q (w 0x25c44cd8399073a 0x24ac7958a3d1dc6 0x1e3439f83bb1172 0xdcc78d87910e62) (w 0x89c5ad83b312ba 0x2ac207ac0470772 0x1bc4351869b0b92 0x20ac07a8aa10c76)) (q (w 0xdcc1b18f1b0f1e 0x26742d4899f0d26 0x89c3c48f2b16b6 0x11c1d9895d0772) (w 0x3d651e892b0da2 0xe1c1c5842117fd 0x1bc4335866d0432 0x3dc473886391b5e)))) (q (q (q (w 0x1ab41f9880d1066 0x326c4d08a810d46 0x245c5508e07085e 0x3b8c47084690b9a) (w 0x89c3c48f2b0d8e 0x11c1d9895d0772 0x11a651e892b0da2 0x2254859857d1ced)) (q (w 0x2545338f5502c2 0x20cc5a684a116a2 0x1e243758a81101a 0x4b4560899d0da2) (w 0xecc4ae83b9044e 0x3d45ce86650776 0x3cac7718a3d08d2 0x37722d4c0471256))) (q (q (w 0x1aac34e80ed0abe 0xdbc2d489a7134a 0x28f423480f506ce 0x3d6023892b1e56) (w 0x266443786fb0b79 0x2efc42484a109aa 0xd9e5ad82ad0576 0x11a67da8c3f159d)) (q (w 0x2343b389a106ce 0x257411380f51306 0xeec1d983b91172 0x28f47718b5b008e) (w 0x7f417140f59256 0xd3c7e242e383f6 0x16a60858ace86cf 0x126c24e84471c21))))) (q (q (q (q (w 0x15dc2ac46939452 0x42b45bf83f28df7 0x1cde17781d51756 0x151235bc1fd0d6d) (w 0x347464847478a32 0x1ebe14f849c8f13 0x1a5634a836f0ad1 0x22ba424c475092d)) (q (w 0x28a404b85911b9e 0x2a1c4978d75107e 0x22e60c788ae912b 0x1f743b78e4f0525) (w 0x24dc49782bf0b76 0x12fc25e856f112a 0x241441f89090ad6 0x128404e809100a2))) (q (q (w 0x12f624f8077092e 0x15b45d684f91919 0x147c51448959212 0x56c07580a50d3a) (w 0x22542af8e3b03d6 0x1a72052c497093e 0xfcc40d851f06de 0x27c0158bad1a3a)) (q (w 0x127c44a855f014a 0x3952052c49708f6 0xdbe14982951fb6 0x2d2c28fc6d301e9) (w 0x127c0528051097a 0x62c3978128814b 0x34627380d701a2 0x2bfa25ec1370df5)))) (q (q (q (w 0x89400b826b061e 0x4ac1e580cd0252 0xb145f340cd831e 0x8961e483c70582) (w 0x2c42de87270fad 0x127421587ee861f 0xedc461455f8936 0x159475985688df7)) (q (w 0x6960d288208e4f 0x3cda066c0cd078d 0x5044a8472f86f6 0x40044b048959362) (w 0x24ae27986fe91c3 0x25e24aec2bd051d 0x260e1ee83e10c42 0x330413c862b04c1))) (w 0x2618556 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2312447264809442618846977190068263),(2,297137347494770285183347638311),(3,14794586003383372562438),(6,98967590600871),(8,5801308950768048777592174132060182),(9,98967590600851),(10,1053941280395296874),(12,12953460790),(16,62871522110316105037914252),(22,127008760782983),(25,15637995687),(32,1094496220117393614),(35,14362820694),(37,16980254908),(38,8707854109071897878667),(39,29319845686888028321480733),(47,123709890978007),(57,8596691704486682026016),(58,837722860897443871),(62,279794095989244148338743451662),(66,122406174417886809864421391),(74,1040445877024596103),(82,601708682713224841146840694958),(84,1058467422225785007),(86,14508844018487257410486286),(91,63172277740117775260721295),(93,544756790596415182150296567953),(102,29233222134314315883381309761762851770956257607690),(104,56162195229558589182323228187994308633),(108,52174511276858908223245567086349860904),(109,1022419930287661190),(111,8117414157133615882380),(119,105563720744993),(122,1753174),(123,15436316700),(126,932325396946477086),(132,86441406191725022686732313),(133,14362591255),(143,14362591383),(145,4464548965583463874585),(147,279798327561762279809043578897),(161,3579082724901046706193),(162,10551947467966604615705),(163,10552654589741339967579),(181,133051511095351),(186,1982578),(209,16643940406),(210,11806208973589243486237),(218,86871888756769),(221,85771571175457),(222,2031858),(227,15436562490),(240,47688366808428672603897123629693132814),(241,194621209362531),(242,91819019944070),(243,94018043199622),(244,98416089710726),(245,124804368777350),(246,111234457600773039487164461),(248,14905419600110310195234),(249,92918531571846),(250,9298240006262598221958),(251,99515601338502),(255,26296350451642499535708185),(258,2089335797133173826439968242941962),(260,616567288468577138173910843565),(261,279794095989311702883111190548),(262,10847144912192706764806),(263,1121523314097250473),(266,95668787273862),(267,126455112851590),(269,131948912058425),(272,1621361843598065703),(274,7870367244415686452791706793541649),(275,1425454),(285,16108036281),(286,15637487750),(293,9187564039927309656240),(294,10994736874783114616842),(295,10994736881380184383498),(296,1441249191900184608),(298,1094503917570736158),(299,9335174031206992150696),(302,837765199746654346),(303,1053937981860438154),(304,4807446121691189989587141919031438),(305,1053944579064422538),(313,1032515439619671655611281924127),(318,86865042743313),(319,1121528813870252205),(322,138554573168781),(323,8707655931444491026493),(325,95660800303119),(326,117570471175457090184601610),(333,71335294263840300300902575),(335,11879637135),(344,145657470237971673661908501195201980801034),(347,11275411590),(369,1080969475833340078),(371,1121520016233332893),(373,11585118260682304167978),(374,1085491220019667089),(375,1013430876330533009),(376,11289920813158069854226),(377,11289920815357093109778),(381,102266662445202),(382,133053390684339),(383,4612122900030191558685),(384,1585329197751590944),(391,29319402820896926455676940),(392,309514329630138465305336471574),(397,136904768463029),(399,9298276039463032791218),(401,626468994619191869697254850716),(402,98968060395688),(403,75264524664632913168072911),(415,136343804387383),(416,16644571193),(420,67132504457827065467285634022837059613),(421,195614173428586314130256011281),(427,199567870754848),(428,1053965470992777249),(435,1121529913448865973),(436,41210997079242090569428466103955603627),(439,747788327911460538984306098190),(446,132505983910064),(452,1085466478256726161),(455,2515266397298923014271456770277404),(456,1085495068646301872),(457,7121285486749087408273),(467,309519165923766780676683456544),(481,1044962121572753543),(482,616567590146571189319584022696),(489,2973983),(500,34155991763780352463994912),(501,1013430876867518624),(507,16617114724944771795730637837180223498),(508,1121528814205796521),(511,1085496716772851885),(512,9150593953745940783137),(515,936862535436583047),(531,9298240005718076661856),(532,986402131404865678),(535,1121530463943221474),(537,1117024664621293736),(538,53198934889708114599313542),(541,1080969473349263407),(545,1139543212782420168),(546,62871706699349633019265160),(551,990912328303599755),(552,8892398125847945208020),(557,12549799982),(564,195614173281016867888986054670),(568,1139543211507310793),(572,129758144315435),(595,133605495578802),(596,1010189902838475293044974428166),(606,12765583798203610259485),(610,8670987648569691422859),(613,123709286916241),(615,132506252378321),(616,1139534415615631505),(617,1085494517279621265),(621,1080987069898670224),(622,1008923428546789520),(623,72543814313632103021019278),(627,12470512451469814947858),(638,1089992620221554834),(641,282280555275775397087943393298),(643,896306371543924372040243961903),(644,27808651491859996669722653),(646,16617236399593237087901235419493253126),(650,133605831123122),(655,1753143),(656,8486340029207381065789),(675,12987588745133709246496),(676,9150598488137800417440),(677,76171219020334487509377181),(686,76171182131347190670123219),(687,121509995208846),(689,8596691698436079353873),(707,123709890977992),(716,76473524289237686672859340),(717,1040455773166362759),(719,8634058098081557733406),(724,529886091782346493061027323918),(725,264946977058585738679398121486),(726,1585329197751205905),(727,10551893412126692392977),(730,117570471193471488694116358),(735,927828388281180175),(736,8855419053355559501905),(741,282280554095039643588122443794),(743,15705358563),(744,16242229475),(745,16242262243),(746,9150566911255912357917),(754,2398346975798534291481),(758,10551749296938616537105),(765,5111761502066994175337067939487770),(768,16644841676),(769,563003284097728541),(770,13282196222757367775272),(778,626472924476808986263375249577),(780,9150670557827942711496),(781,1117024664621220021),(792,8670987641972487217325),(794,8523382168583667310797),(798,2957581),(801,1008911882129981473),(802,13429788193594314162220),(808,1058458625931436205),(811,9187564032779745624237),(813,76171182140358783877128334),(814,8966104026349407748235),(815,20771479611373918284407259527203119136),(816,1135037413930442924),(833,1121514518742687889),(835,1121528813467697312),(841,8523382166934332252302),(842,9039999091788108751027),(843,1044962120432033961),(850,9298280541963685331113),(852,13724918087124272185396),(858,139104932995265),(859,9335174029561348718773),(860,8486488679886492393677),(861,76473708765686172778922184),(862,9187518998432672465041),(874,14352107383980324208694),(878,36574175444396339576037408),(881,132505379938449),(882,13577366650333239771184),(891,9335174030106943537182),(893,131954348261406),(895,1982694),(898,5132053810958133362690667242184736),(899,9335151509361906786461),(900,14351864145614343323654),(901,8486466158039661658246),(902,14499438098204019736582),(903,896344759624742151614636867626),(904,14315123789751604543522),(905,14942159955973048975366),(906,15089733908562725388294),(907,15089887040847405711394),(908,3023169),(909,3514655),(910,3547451),(911,8377382952218088548518203918508046),(913,29319845736432572427624479),(914,3318029),(915,66499000698567076326113426),(916,3514641),(917,3547409),(919,309512818472836928721450778650),(920,3449113),(921,3514649),(922,3547417),(923,73450877631246095569395857),(925,3416349),(926,3547421),(927,3383583),(931,123160135123144),(932,3547423),(933,14499591230488700059682),(934,14647165183078376472610),(935,14794739135668052885538),(936,14757935753601934344246),(937,14462787848422581518390),(938,990912328437547147),(939,3186983),(942,3350823),(945,279803768724115270662749421593),(946,15053083658781287170102),(947,34155069282441135797829663),(949,3481903),(951,3547439),(952,3186995),(954,36272091640008663909163026),(955,3383607),(956,1121528812594897041),(957,11585037196439035723823),(959,5903674262249538740366),(960,37781330205429361757511722),(963,3121467),(964,8670956116774760177821),(965,1139539913039519931),(971,3547457),(972,3187043),(973,13577312602188029632529),(974,72543814246069854890737711),(975,14942313105852063088706),(976,15052993570294320398402),(977,14020088509750529499165),(978,1441288224562872352),(979,3318087),(980,9298276039463033086162),(981,3252579),(982,19647258443769185967489047),(983,936862535235543207),(984,1661872248267030542),(986,3481935),(987,5050921700898415216643760303988890),(990,9298276039463032750258),(991,71335294236807155785498762),(993,2892119),(995,12802603372845937917984),(996,86441110935733452277014553),(998,1418702609883824188),(1000,1035908187906162790),(1004,3023201),(1005,133052987965608),(1007,1080944184179867760),(1008,702641815480746012),(1009,1116972981198831736),(1010,12359674331350228451345),(1011,86447051251231685653946400),(1012,118211594018951),(1013,8855148785700870299673),(1015,14832722120),(1016,29233400312967615961000048110733443299132030902304),(1017,2973999),(1018,2974043),(1021,279798327561780294207553060881),(1023,307042983687456028022492430370),(1024,436892596644823057),(1026,264946674421302480245042307086),(1027,1139544862318485724),(1028,950357939344203914),(1032,1117024664487215302),(1033,9335174031207529119901),(1034,927828394320977935),(1035,8301994203254759858316),(1036,11585118278274758623261),(1037,837756402579759239),(1038,8966135553199758000274),(1039,3449209),(1040,11806208973589243494429),(1042,9003105606939157643476),(1043,132505983885488),(1045,3416445),(1046,9335174030110903509197),(1047,4685546137609459657245335354990652),(1048,16643448856),(1050,1121528814205984976),(1052,1445708812069117983),(1054,1139547611231641815),(1060,995409880751382726),(1066,309512515282083774287235506190),(1072,80273610948632),(1086,1445673074652561422),(1091,76473708761179823500034248),(1092,1094495670428213395),(1098,8855419042361449373723),(1099,1364634672860545038),(1101,15436824666),(1103,936862535235281035),(1105,12322785372643577421855),(1108,12986944727088460570656),(1109,10551803340134145040398),(1110,1139544311153205436),(1116,10552249208591949676558),(1122,14508844018487257410486289),(1125,34155733428273785071722518),(1126,10551893412126692425745),(1128,80273610948662),(1130,837749804301860922),(1132,864771402066083904),(1135,927821796849270862),(1136,1008911873942495263),(1137,14315123807345938333762),(1139,981864992377716826),(1140,71946493676246668789299004826024402958),(1141,1008886590141939808),(1143,34156139261156903793066016),(1144,8855491120847081283680),(1145,1562766664964194318),(1147,837701420219359255),(1148,8377647825138995449960361045000223),(1149,133605831188693),(1151,24181431311140196295327758),(1152,1121528812326690992),(1153,1134987379708313724),(1155,11806208971389683367961),(1156,986403230916870298),(1158,297137347494716231541116469282),(1159,827020116169976890161529176111),(1160,1139534413400637597),(1161,8892375602350840471697),(1162,66496823753066854013345931),(1163,75264598474127207283941550),(1164,1044962121035858055),(1165,1040445326933483655),(1166,1950076232918024206),(1167,11806208974138932199449),(1168,1040449725315375251),(1173,126458535796947),(1180,3579028681705249832974),(1186,4169401053257620783118),(1193,96718677764131256539545629),(1198,11142342363015744405542),(1204,129207314800841),(1214,11142342353119804121105),(1217,199027308986435),(1224,864726315042070545),(1227,70730241049204429214081162),(1230,15705227370),(1233,123158188507169),(1234,1139547611231649980),(1238,1558357077607989274),(1241,7932964730244871307328),(1242,279806791223253364956077490202),(1244,1121528814138876129),(1248,995415378242396298),(1253,515045625707232644543013945488),(1256,15705358442),(1258,117651435413527),(1259,2031846),(1264,5132029055486026288220689879654604),(1267,344407132494863231652106204580971032494278),(1268,1013430876665798801),(1270,9298280542513239957673),(1271,12322934001327489499206),(1272,193528878342176),(1273,113813011112078),(1274,16644882646),(1275,1085497268139466964),(1276,2629919),(1277,1085494517279613073),(1278,139104597410001),(1279,1292568831210160160),(1280,10551947470165694996502),(1281,1058459725644046478),(1282,9187577554575019221164),(1283,1292568830941724704),(1284,8264979067335235330075),(1285,1094503917638443206),(1286,3383599),(1287,1585320400517603359),(1288,2892063),(1289,42041298039091981039655947453574930446),(1290,3383611),(1291,2892091),(1292,8855148803293056737310),(1293,139104932864221),(1294,963137300016940955029874106391),(1295,1058466873409683663),(1296,74962367014719950362837190),(1297,14228791499),(1298,116562125701262),(1299,1139543211641249949),(1300,116562259992721),(1301,309519165923712734181814820878),(1302,11806425149669892284448),(1303,8855419025868775497821),(1304,14206428078128464511811598),(1305,1585329197751148561),(1306,10551947470165694996494),(1307,86441775180659589822799886),(1308,1139547610023592096),(1309,2031703),(1310,2031830),(1311,11142315338119512449038),(1312,1085473625149415478),(1313,1094477525801844870),(1314,2170465435547780508135207559380998),(1315,11806479192865622130736),(1316,86441553765684210439553055),(1317,13423141001),(1318,596757225119548087985425981574),(1319,14508844018487257410519054),(1320,10551974489564368805902),(1321,102266997989522),(1322,139104596893867),(1323,309504657079788838461712367642),(1324,1139543212648366288),(1325,1040449725315334286),(1326,1032515441575152628214060523546),(1327,1139547611231568050),(1328,19647258394216945615552526),(1329,37782916796570231252451357),(1330,12952387614),(1332,6973580914923319853086),(1333,3514721),(1334,2892097),(1335,1445708812874547232),(1336,73450914556265487358607560),(1337,27506087995559712257204238),(1338,1292586425543950368),(1339,3121473),(1340,3383643),(1341,91282533493061170858680334),(1342,995409880751382663),(1343,3416379),(1345,309519165923766794971609792538),(1346,1058466322848104590),(1347,1013431426891784399),(1348,1040449725382910154),(1349,139103322218696),(1350,990912328437964954),(1351,1139531116141191322),(1352,8707921672962785812686),(1353,19647110820272602746191886),(1354,123709286916303),(1355,1135030266232520905),(1356,16644685902),(1357,12885614656),(1358,14362869824),(1359,14362591262),(1360,16913186940),(1361,139103053766856),(1362,16644292638),(1363,1585388571379499040),(1364,16644571200),(1365,16644833376),(1366,1139547611231699122),(1367,1094504467595583658),(1369,3383631),(1370,2892111),(1371,3416411),(1372,968388282987126926),(1373,9298028305192797995054),(1374,2744607),(1375,24181431293125797785845777),(1377,1139543210634641553),(1378,1085494517078286505),(1379,62871780463815627174445190),(1380,14361550871),(1381,990912328639307915),(1382,1134992872366907451),(1383,19647110820264355939139598),(1384,9335174030110165172429),(1385,14508844000472858901004302),(1386,132505111175335),(1387,16174882992),(1388,8855446075509857976462),(1389,3481969),(1390,9298086833846011830353),(1391,1135030266030686301),(1392,129206173802669),(1393,5111761502069282085085689812615227),(1394,3383659),(1395,1040445877024571527),(1396,777497073694557694128294322202),(1397,11806208971939372072977),(1398,70730204160228680669446282),(1399,34156139382775536758947882),(1400,267427390867211971266286649376),(1401,8634062630277010899082),(1402,13577312604387119996945),(1403,9335169527061703000269),(1404,10551929468961325047834),(1405,109411771653779054783848495),(1406,1085497266461343889),(1408,23879015370781403396653070),(1409,12765628834750780792858),(1410,11142315338119445266446),(1412,19647258394225192691040270),(1413,936862532081139847),(1414,9187564039927443488925),(1415,8265127720761850642528),(1416,37782510941167466200686609),(1417,1531950),(1418,1445688469694529562),(1419,9150639005139001606187),(1420,837705268711596057),(1421,990912328639144095),(1422,132505379938511),(1423,1711498158918238268),(1424,1058466322848465038),(1425,129207784038539),(1426,76473450479738993235148974),(1427,1139531116342493384),(1428,990912328974688403),(1429,3481963),(1430,139104060407989),(1431,76171514199765411257778348),(1432,3416427),(1433,139102985756733),(1434,1085497268072218825),(1435,1139544311153000629),(1436,8523188491806907154567),(1437,1139544860908855483),(1438,15385147569556775731260),(1439,1080959577744744497),(1440,75264598230903135491145862),(1441,14020088508102268911676),(1442,8486470663288824971407),(1443,136355549855856),(1444,14161641672),(1445,1094495120404332698),(1446,13577366650333239574576),(1447,1040449725315760270),(1448,114363102093451),(1449,69823804979456633365446790),(1450,1058469622188753101),(1451,7084252354570109820987),(1452,118211594215559),(1453,14362001441),(1454,1810641),(1455,1585335794821455904),(1456,968388282987135177),(1457,120410617782426),(1458,309519165923789313519502458912),(1459,16443343048),(1460,15101255884),(1461,968389382498336903),(1462,1013430876397363357),(1463,8523382168583801094294),(1464,16711950540),(1465,968361341193633816),(1466,32342344757422828875407377),(1467,121510196502728),(1468,1135043461982617789),(1469,13356005721448725102634),(1470,136905573728361),(1471,123709823721632),(1472,139104060407869),(1473,16980476117),(1474,117661905379462),(1475,117661570228358),(1476,3579082717203525926944),(1477,127006881923177),(1478,1139539913039519898),(1479,8892375600151817486536),(1480,1094498968963555482),(1481,15200626059232449781792),(1482,1013430326775750810),(1483,118211594494102),(1484,648548036309671951),(1485,783705503623798799),(1487,136904298864847),(1489,436899193714614294),(1490,70730683825120790760251596),(1491,27808651491856696322809878),(1492,309504657042854804172140847118),(1493,1013430876196315281),(1494,127007620407462),(1495,1099011915513651410),(1496,1292566082363932698),(1497,8634067138824709456076),(1498,11806479192865420607517),(1499,9298244509318241820880),(1500,1085497268072095913),(1501,7160294778276284340555670570369083),(1502,13356005721448725102666),(1503,1121528813870252208),(1504,1932106369058734097),(1505,104576031414278396255133725),(1506,130868618297737561342558240),(1507,9298276025712023183453),(1508,157786428801056),(1509,3579028655864109285390),(1510,8634058125577939419334),(1511,10551803340134145040406),(1512,279806791223248854758038175773),(1513,1040449725517127830),(1514,12765709902292852490266),(1515,8855364983771751915550),(1516,3579082731498653351962),(1517,1139539913509396685),(1518,936862535235395729),(1519,3579028681705518579744),(1520,3579028655864109285398),(1521,13577312604388730871887),(1522,139104597278893),(1524,114363102478351),(1525,968389380283891879),(1526,851278747542053002),(1527,1053962174002225353),(1528,563003284097794077),(1529,111225787599529900205940815),(1530,1058460275534569670),(1531,7084252339176946802713),(1532,130306826453197),(1533,1053944571010342955),(1534,8966176068551625236614),(1536,29319845736439718850330655),(1537,12322861933837510909966),(1538,114363102478471),(1539,968389382498762887),(1540,9298244509318241714380),(1541,37783101309060161311834191),(1542,1085491219147604103),(1543,7708172341677700124820318760296474),(1544,4169450602747650113553),(1545,71032878391039350506381512),(1546,9150666051479267508390),(1547,111225344855148633803726895),(1548,1562802403186180128),(1549,1292583126337929242),(1550,8707921672960638042284),(1551,73450951463264431780536494),(1552,8560329705974331457736),(1553,1040455772629491847),(1554,9335151511563212128460),(1555,1139547611231781084),(1556,129758143275051),(1557,94904624852840169098043423),(1558,3579082717203525926941),(1560,12765561280205473407007),(1561,1058466873409683661),(1562,309517351981630540618521763869),(1563,9298276039463033012434),(1564,136905372737745),(1565,29319845686895725909377038),(1568,8707921672962785788108),(1569,2398346971400487747601),(1570,1139544312227045589),(1571,9335174031210750632136),(1572,18943669410329915909079727572120764447),(1573,1139544861982859464),(1574,123617277192009961460531234),(1575,4612172457219889520669),(1576,309517351944682983435171766286),(1577,15680295474736128606282),(1578,1292595222710714416),(1579,1022612225890252600466699935773),(1580,1058460275534078091),(1581,5050916748228279694518374927663136),(1582,2398328957001978265617),(1584,123708816728209),(1587,1121529913046376658),(1588,1013430323420307610),(1589,1008905284121591904),(1593,24181431311140196295327761),(1594,34155069322960886986653713),(1595,76171514199766513923891408),(1596,1139540462862344379),(1597,5132046386646391757549858316468368),(1598,1878069771875614780),(1600,132505111232621),(1601,1292568831210225696),(1602,1139544860908806301),(1603,9298240006267967611082),(1604,76171292834334579537576138),(1605,76171182131347190535807180),(1607,76473450479738995181469900),(1609,1121529911972421813),(1610,2842927),(1611,76473745650166570851860680),(1612,1022604971449958754996294475818),(1613,1121523315976560841),(1614,2974049),(1615,123158188392481),(1616,12765709898993713274909),(1617,1139543212648267957),(1618,66498742345067554189582476),(1620,1062978719844114637),(1621,827042477460455760500823244872),(1622,16617053865335653605904364094353457167),(1623,37782879758955350617096239),(1624,139103053611165),(1625,1121529913046393045),(1626,2744641),(1627,16644833485),(1629,11806353092076122865689),(1631,1085494518957662409),(1632,114363102224523),(1633,9187573052624927908041),(1634,8966203116541158547657),(1635,9335137990317962666160),(1636,1085495067505336465),(1637,76171477315286115515269330),(1638,869293696008462390),(1639,1094504467595583690),(1640,1139544311555875029),(1641,1044962121573015718),(1642,1139544311555596466),(1643,76473450488742895968469198),(1644,8265069165717538734161),(1645,1058466873409249419),(1646,1085496717980950733),(1647,97318457368710),(1648,9150593985088197378198),(1649,8892199941622528737425),(1650,123155906691105),(1651,9298240006267967209642),(1652,4612208489316651335712),(1654,3579082717203525992480),(1655,113808983597131),(1656,851282595832750218),(1657,8966104026352293486731),(1658,127008761258150),(1659,76473561092630749182853276),(1660,3579082717203458818077),(1661,1094495119531794579),(1662,73450951463264434129682638),(1663,118211594469399),(1664,29319845686869884500394006),(1665,139104396075209),(1666,1139544311555645621),(1667,8929215044004330766538),(1668,1085491220020101280),(1669,777500098112323837167787278395),(1670,1013423729169260689),(1671,1085491220020125856),(1672,1116991675178483832),(1673,120960977158219),(1674,130306356682952),(1675,9298244509318241714379),(1676,1441253589946695712),(1677,1414224295265525810),(1678,121510733349021),(1679,136904768422005),(1680,2150183021712667094620374800023562),(1681,1044962122310992040),(1682,1139544862318362829),(1683,5050916748228279694518374927654944),(1684,1085496717980852429),(1685,851283145185796150),(1686,16711868620),(1687,37782510941170765541015584),(1688,1044962122311319758),(1690,1139539913106604205),(1691,11806479192865622130720),(1692,16644694215),(1693,11806479192865622065184),(1694,1139547609687875765),(1695,710651029405472784137509625887),(1697,1139539913106366621),(1698,7084346957107501006992),(1699,10551785325185745502233),(1701,716158662817660982),(1702,35737752051729),(1704,15034138829),(1705,1135039612953878729),(1706,73450582456301171074187318),(1707,76473745663681218024734920),(1708,76473745663681217957617864),(1709,86871553228939),(1711,1085497818096500936),(1712,1044962122311327951),(1714,129207314849999),(1715,8929215044004330725581),(1716,1058462474557808840),(1717,8670987639222433071242),(1718,9187564043225576104141),(1720,309519165923712737481087778833),(1721,8671005660219421343883),(1723,12765628834200420999194),(1724,986399382491603098),(1726,1058470171206344843),(1727,1040445877025063113),(1728,95668787273871),(1729,16643530809),(1730,13355924648408021327914),(1733,10551929453568162258958),(1734,14020088509750865256508),(1736,76171514199766512648708300),(1737,9298244509318241714317),(1738,1085485721589465289),(1739,139104396075212),(1740,86867928686625),(1741,103916332540050),(1742,86871821705350),(1743,4169432588351288246304),(1744,4169450606599229530144),(1745,309514329630138468605683433504),(1746,1094503917571096746),(1748,579421832554398342737652990090),(1749,968387729405624455),(1750,37783211917454912755327005),(1751,130304208887976),(1752,11806479192865420779552),(1753,114859759342597481028821024),(1754,117269494144196338226946082),(1755,37781330205425513064038426),(1756,122407096840658888262115334),(1757,123709890822301),(1758,3579078213603831447581),(1759,11806208973589042167833),(1760,122105197422654854925770786),(1761,98967590600758),(1762,1044962120431968431),(1763,3579078222949680152605),(1764,123709890945181),(1765,16309305557),(1766,11744493598),(1768,124806650757288),(1769,11744575542),(1770,5111523776171343925250159546908719),(1771,10670751790),(1772,133606435250389),(1773,932356186829086859),(1774,119861130453138),(1775,1058460825156141226),(1776,139102986346675),(1777,10670833718),(1778,4295409694),(1779,120960977551507),(1780,1139544860908757149),(1781,12952453150),(1782,1044962122311000233),(1784,9150598491436738052256),(1785,3579082731498653696032),(1786,4169401053257889218574),(1787,7674741838959682371724),(1788,869298643206905910),(1789,8597119583838905966732),(1790,139102986313901),(1791,1040449725651345550),(1792,9150566931049000927325),(1793,1121528813870096557),(1794,8966176092743230144716),(1795,1121529913046163637),(1796,14362534027),(1797,5866708692315268587574),(1799,10551947455322220896270),(1801,76473081472792229632860314),(1802,1884247),(1803,1008893188419747873),(1804,1099011914909573335),(1805,1012654900665982928595003260938),(1806,968388282986668167),(1807,1139531116342476954),(1808,1360178899908419598),(1809,1085481323207401670),(1810,38219199569457789008807764962986541190),(1811,8265082710607321956496),(1812,19647258443765338347929626),(1813,67707778714526292569571424),(1814,98416425255046),(1815,1094498968359354514),(1816,1094498968963571890),(1817,1094498968963571893),(1819,8966135553749580988562),(1820,8043748777478558138458),(1821,1040455772025503878),(1822,981890278393331745),(1824,990912328102273181),(1825,986406529988247702),(1827,123155973406784),(1828,127007083511974),(1829,98967590600728),(1830,1040455773166624934),(1832,8523413693780991524998),(1833,76473561110659443088392348),(1835,96718234826095207838384153),(1836,118211661652110),(1837,19647258394225192691089440),(1838,1121524407836917814),(1839,1044962121573064870),(1840,1139531115805270173),(1841,1121528813870399654),(1842,127007486189734),(1843,1139547610023583904),(1845,1080977169931051089),(1847,106692315775975040330727453),(1848,129207784546474),(1849,1585335794820972573),(1850,160949132097932079029763121166),(1851,14631485530),(1852,12322934001327489499150),(1853,7600923336362504347663),(1854,264946977058585753522872246294),(1855,8707655880860848537617),(1856,810742502202261534),(1858,9298244509318241452204),(1859,1094503917571063974),(1860,1094503917638443174),(1861,1139539913509134509),(1862,1002758937318736161087940681743),(1863,106393515834313753963528209),(1864,1085495068646342832),(1865,1860030631871332366),(1868,12322906976431257542670),(1869,73450730012249808406995078),(1870,1139547611231781052),(1872,8855491084563197567006),(1873,116010960453811),(1874,1139540462124204220),(1875,995413729243398294),(1876,12987016787981905813536),(1879,1121528814205984944),(1880,86865781137438),(1882,1139547610761617589),(1883,990912328639144093),(1885,10604142622),(1887,1121516168144322706),(1888,136355549880488),(1889,1271288134118283426971757827006145081196797986),(1890,9187577550176570228920),(1891,13355929156955920621615),(1892,9298140884736309698590),(1893,86871888371745),(1894,133606435250377),(1895,1139547611231772903),(1896,10603913246),(1897,9298212923638247186507),(1898,1121523315976298665),(1899,8117274542246028476477),(1900,65894353330339971014918343),(1901,8302021236950171861131),(1902,7121294485151041167390),(1903,9187347845151808798750),(1904,1058472916629209118),(1905,1884374),(1906,8634058125027780444298),(1907,8634121186418619629703),(1908,1085481873164337325),(1909,1139539913106628796),(1910,8855148803289835233310),(1911,1080977166776803382),(1912,226505905635360),(1913,1040418382992457758),(1914,98967590625448),(1915,12987642788327559790621),(1916,927840490828922958),(1918,9187564043226314031272),(1919,1139547611231748280),(1920,12953460851),(1921,8265123242997524987979),(1922,100953939941839588544659470),(1924,225322920576877649162462814222),(1925,1035926881885814886),(1927,225322920576877649162462814225),(1928,1085495067438088337),(1929,1094495120403939478),(1930,1094502817254269082),(1931,1121528812259319953),(1932,86742825904327642453377050),(1933,11806425149670160719904),(1934,139103322218711),(1935,11806208974138932191257),(1936,510078447871619864547312492592),(1937,10604437643),(1938,8265069139324829949967),(1939,23878056036510077672480790),(1942,792357796103220073476047437872),(1944,109412398870107956040917039),(1945,102266662445195),(1946,100949475365900790123339790),(1947,27808651491857247890653210),(1948,9150512881256066572303),(1949,6936696433977169379421),(1950,10551749296938616569873),(1951,86441553675605619815735313),(1955,122408351372412926619615298),(1956,123315045737123898500644930),(1957,1058470171944280203),(1958,222109000056931),(1959,10551893420373096783894),(1960,411078048925814595148352666896638757109794),(1961,9335147004664445804751),(1965,76473745663672971553325268),(1966,1094495670428459155),(1967,1139539912234213546),(1968,106390084321065885076029457),(1969,1058466873409659027),(1970,2069018727022511956627962493747206),(1971,15237497052474294886447),(1972,8560329705971848167591),(1973,1058466322915647623),(1974,37783396411922745173442592),(1975,18136064199188363872485390),(1976,8707921672962383143112),(1978,1121530463808970936),(1979,1085496716705767594),(1980,72846304049984285953097870),(1981,9187573052624927580329),(1983,1085497267669303441),(1984,1094503917571178700),(1985,8855446014478036377647),(1986,12765583798204147130397),(1988,111230030706451772110012464),(1990,874058210368691508877979942944),(1991,23878683284360327426474001),(1992,13356510121307851415599),(1993,7600923328665922953231),(1994,279807093454708262015361998880),(1995,34156139369260889183739936),(1996,104576695564622343550132250),(1997,76170370064718250629636177),(1999,8855419025868774957083),(2003,1059696320886729280101571313679),(2004,16644276252),(2005,39880734527046500988218038830977089672),(2006,134702188298408),(2008,837719562094108699),(2009,66498483964537087903039633),(2010,23878388113937700028153887),(2011,1085494517749383337),(2013,9298212975316300472413),(2014,41875144472763757057525538908229812372),(2015,1058470171474722986),(2016,5050916749743348250800121921994896),(2017,9335110971468507898056),(2020,8043645193034236928064),(2021,9335174030110903369933),(2022,32342344752912628957028366),(2023,12765628834200420605963),(2024,128105185681579),(2025,15435980854),(2026,1884275),(2027,7600896314764337471503),(2031,8892353066758370107560),(2032,76473745618639724662497469),(2033,16644784218),(2034,10551974491763392094230),(2035,9335169500120178032760),(2036,9335151511563211907253),(2037,74962256293718159831400582),(2038,8966099522201434030248),(2039,6369300612288459074867893543829551),(2040,8855491099955487432747),(2041,16913465468),(2042,15771877406),(2043,136351924568119),(2044,16644522042),(2045,8264843959342521901081),(2047,1080969471202172961),(2050,16644964464),(2051,1884184),(2052,76471642491624498616574016),(2053,981883686357368922),(2054,9150566947541339070491),(2055,9298239962829606887517),(2056,138553901891708),(2057,8043708236831480209423),(2058,9298240005716868702286),(2061,940910601039015841510602686524),(2062,869295894763380881),(2064,1085484072322023622),(2065,9187559540726467059880),(2066,9298140900131283918875),(2069,9298212957725321977899),(2070,1067474072664383642),(2071,136355548913776),(2072,123154966519841),(2073,1058470170803527819),(2074,9298244509318174482601),(2075,71637488870292356540752070),(2076,596757829619378413292138127536),(2077,13826056343),(2078,927803652155514904),(2079,111527207249060129654824974),(2080,4169432588349073522705),(2081,8670987639219748421766),(2082,8855139796093801996316),(2083,15436333086),(2084,131956832125040),(2085,67706967192906584519057504),(2086,10551803339584254976022),(2087,37783101309046414865981457),(2088,9150233644879191466009),(2089,15237573604870793191453),(2090,1414224295265525786),(2092,1094503917168582871),(2093,1094495670428688586),(2094,11585118260681968443421),(2095,1585329197751197713),(2096,1116958684795379743),(2097,114852565058373786924490781),(2102,100949475383920686996774982),(2104,13614206068893428342816),(2106,1139544310817661106),(2108,1139531116342124698),(2110,856725237389638869256136818714),(2111,66497856869826268782346380),(2112,614091105900292572028834799814),(2113,1302574),(2114,7084401006901038776476),(2115,133605830647955),(2118,1085496716705276043),(2119,47153494035810483368894497),(2123,1121520016971915467),(2125,1139544861915750605),(2126,936862535571259531),(2127,8634067138824709456011),(2128,1013430327111704779),(2129,34155991687204313848086545),(2130,13355924648406880313391),(2131,70730683838633239379574991),(2132,7674777882052298899627),(2134,8966171583096624423118),(2135,9187564043226314358990),(2138,76171514199766513923932334),(2139,70730204160229230425260170),(2140,6862837375893064073265),(2141,131952066560058),(2142,1661864000654606384),(2143,3772884750793626197420324711481376),(2144,1058470171273437386),(2145,1581102),(2146,1134975279509528599),(2147,12765561280206010277919),(2148,15436611648),(2149,16644915306),(2151,981871586695659553),(2156,15436873824),(2157,309517351981630540618521722909),(2159,126456722890785),(2160,1053947873035296801),(2161,1085496717645291693),(2163,15436726350),(2164,16913318012),(2166,648554082684100624),(2167,79169199546399),(2168,1080987068757049377),(2169,15348200029416728420384),(2170,8966086009753687195827),(2174,777458686794466667999950790679),(2176,1121520016233603229),(2177,16108011632),(2178,9664520208),(2179,240188176272882659873069162527)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546962 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x305a193c649064d 0x9dc31747198e32 0xcc130462f8e06 0x3c4457e849b093a) (w 0xce26382d10132 0x98622b82590c6d 0xf224cdc4051c45 0x31540c6487d90fa)) (q (w 0x13124cfc07f0966 0x4040c544c588a6 0x1ec433649a78e92 0x111623984448f63) (w 0x27ca38cc7191e35 0x23a43ee4a6788a6 0x2ac619e8e749503 0x2ea560c4a115cd))) (q (q (w 0x23424940bb817a 0x17b60d785ec817b 0x2bfe4e28e791329 0x27fe16489ff1199) (w 0x1fea1becb5d06f9 0x6b443b47fb835e 0x363243bc8bf1376 0x2d32583c3c914ee)) (q (w 0x1b2c0ba4b9d857a 0x2f9e6308b709743 0x40f25ffc4731bbd 0x3b2445e4c2f838a) (w 0x3d3c55e80bc987b 0x261415e8b06987f 0x263c4ca898712b6 0x39ac66c89be960f)))) (q (q (q (w 0x317e1cf80ee98ab 0x21e444082bd0dc9 0x19c21a46e590f6 0x15d45ba40678012) (w 0x261c61a8898886b 0x25244d489bd138a 0x2be46504b7595be 0x2be653c873f0262)) (q (w 0x1bd457c82551d41 0x2e843c6878f1056 0x15044fb42558afa 0x1bd430388bd0c72) (w 0x22fc1c6825518b6 0x2be441588c71166 0x1b14367878d0f1e 0x233c3a742558afa))) (q (q (w 0x143c2ed86a9101e 0x1e8c6d986f504e2 0x1ce4414817302e2 0x1b4c768813115f2) (w 0x88c2be86c50d96 0x24945da838d0792 0x30020b9c6d304aa 0x7840c642558aea)) (q (w 0x17b411342718282 0x3d843ee87490772 0x16ec15d8a808a1f 0xee425082271736) (w 0x2ac287893704fe 0x15d449888cf124e 0x1ab41a98f748a1f 0x176e0fc81fd0ef2))))) (q (q (q (q (w 0x1aa62ba87dd0b71 0xc2c0f8834710c9 0x89c5168f1b010a 0x62c0c7813b0772) (w 0x24dc35487970e92 0x2e84287883f0bb6 0x1b1449d88af04ca 0x148c77188cf124e)) (q (w 0x1b4c4978a9b1262 0x89c15a88e88a1f 0x1c241dc8db30e22 0x1140c487971056) (w 0x37cc5ec87dd0faa 0x43c08985270b72 0x2a6c49785750a1e 0x233c49388af04ca))) (q (q (w 0x9fa022c6d31262 0x12bc24841139872 0x24a454a82e68a1f 0x148c56488ae8a4f) (w 0x23458947398da6 0x74440b85268e9f 0x1d3c1dc8b9b00da 0x1084486439b8736)) (q (w 0x18ec5ce874f8cd6 0x1d7c1068001049e 0x8743a5874d0eb2 0x3c6c0568ad3070e) (w 0x1d1456d82bd145a 0x60c7873f0f1a 0x24dc39c839b1626 0x3b8c49880450226)))) (q (q (q (w 0x22bc49d88cf1116 0x1b3c369852304ca 0x11654d81730d8a 0x1abc7ba83370b51) (w 0x1544085852a849f 0x20d431c86210dde 0x2d7c1f9892f0992 0x1a8c3568d5307ea)) (q (w 0x8cc1158f750bea 0x1fe4419824f1fda 0xab447487c50fba 0x1bac2a786071d0a) (w 0x249c362893b115e 0x24d42e48931119e 0x148c7718ba10b9a 0x2b24000424f8da6))) (q (q (w 0x23a43fc8b7b0482 0x24d41278937057a 0x1b3c5d085c90b9a 0x233c49386c5115e) (w 0x1b4c49885231dc6 0x41c58a60849f 0x22bc36782bd0216 0x24c429188cf0d8a)) (q (w 0x245c53840018da6 0x449b90b51d9a 0x93c7038fed0c1e 0x1bac2a783b9044e) (w 0x3b8c362893b1742 0x24a2000c6d30a46 0x89c5cd808d1e2e 0x43c0c5424f8772)))))) (q (q (q (q (q (w 0x3d440f88a451b72 0x1d241e483870716 0x24ba132c7970ede 0x24d413286a917ce) (w 0x24ec3678ba11d12 0x24c446789270d8a 0x3b8c3698937057a 0x744063439b8a46)) (q (w 0x1aa45ce892f0942 0x249c3678265101a 0xaf43698931119e 0xa142408ed6818f) (w 0x396c0a880e307e6 0x79c35085151ee2 0x2ff464d823f04b6 0x31c4ce85cd19ce))) (q (q (w 0x8041158211045e 0x22415e89290736 0xee41138b9b011a 0x864307824f126e) (w 0x1b1449d8ba10dd6 0x1dc36985231dc6 0x10441f890b6818f 0x5540a880db09f6)) (q (w 0x36c3db837081b7 0x1dc113808d1252 0x381c2e68c9305ea 0x31c6e18d2b0772) (w 0x24ec4458ee30002 0x1b143698523115e 0x5cc0228ba10a9e 0x636989231536)))) (q (q (q (w 0x146c56b84cf0a89 0x24dc022cf75177e 0x107420f8668818f 0x127c239849c81b7) (w 0x55616a8ef882a3 0x359a127c613165d 0x84c67a42658b26 0x103c223849e850b)) (q (w 0x13a470f439b8142 0x184c340455187de 0x1bbe44f8ac68b53 0x5aa39ccec713b5) (w 0x1aac34c416b8d9a 0x16661f885988e9b 0x24523afc59315ed 0x2b2c84f47a38392))) (q (q (w 0x1f162be90da8f6f 0x2ac2407c00f132d 0x7e403348178356 0x460c2801080cf) (w 0x1bba44fc1df1a41 0x194c38146ef8012 0x245e15f899e922b 0x49a3f8c7f112b9)) (q (w 0x7f41044127835e 0x20be2ba882e8413 0x21f2403c80713cd 0x231243ec07f0576) (w 0x176c33049978576 0xc022edceaf177e 0x183c2e7466194d6 0xe741cc8dd0933f))))) (q (q (q (q (w 0x27de2f2887e93cf 0x2a0638084811d39 0x7aa54dc9e70e01 0x3c4c29a815b0826) (w 0x387232ec4f30cba 0xb46ff4ab19452 0x345424d4ac79ca2 0x15e43cf4acb93e6)) (q (w 0x10437e45798af6 0xe8e1d18b368af7 0x156c2aa812d1e75 0x2b4e04188528f3f) (w 0x31ca531c63b14c5 0x12244d48f030282 0x3fec439484d909a 0x4940b84af79d96))) (q (q (w 0x2be66f08324824b 0x28da479c8f30aad 0x3102597c37b1a7e 0x41c4364b378cc6) (w 0x19fc7e886789743 0x2ff673886491522 0x30d643881071259 0x212a61ccfbd02f9)) (q (w 0x210442188591b46 0x23246d188b298c7 0x35da632c8bb1162 0x44144274c6d8282) (w 0x31c6799825c98df 0x31fe27b82f90d41 0x261c4de884d1291 0x154231484d917a)))) (q (q (q (w 0x3246782892c991b 0x279457f8ed3136d 0x2ccc57d4aff932a 0xa0c1924ca18ef6) (w 0x329e55689a5184e 0x323a200c40112d5 0x32747544cb997fa 0x26941418c26993b)) (q (w 0x33661968d36997b 0x2a64865843f0c41 0xdec2f24ce79fc6 0x3456083831099d7) (w 0x20ea690c5770e45 0x34ae45988c30592 0x3c9445e4c6598ca 0x34fe2ba89949a67))) (q (q (w 0x3506461808d131d 0x1f743cb83cb1551 0x353e67589609a93 0x357635786b313d5) (w 0x31bc0e38f3f044d 0x358e7ba82df059e 0x2b34446838d12ad 0x35be3598de89acf)) (q (w 0x405269fcd3f1309 0x35d6337866b0956 0x13f62b584fd0ad9 0x18b63168daf0c6d) (w 0x18de0ae815b11b1 0x341c319864d1a59 0x15942b5851100ae 0x33c43194d7788b2))))))) (q (q (q (q (q (q (w 0x35ee326870319e3 0x35de2c98d77089a 0x2e3a6c3c2ad06f9 0x42a25c7c51916ba) (w 0x157434c4d898536 0x259c255895a8abb 0x33ce22c8cf29b1b 0x33e26c7c4ab12a1)) (q (w 0xb342d44cf9855a 0xfe632483f88b53 0x18b46d3c6af085d 0x3b40758a5e9b5f) (w 0x37845a4869c9b9f 0x14541f94b498d66 0x2d265a483251ba2 0x377e3ee87971e35))) (q (q (w 0x16e42de84a51e91 0x36cc13687109bd3 0xf241e382230dea 0x383669689d69bdf) (w 0x38c42e78e11889a 0x15a4096835d05d2 0x383270fc4f320b6 0xd740968e0d96c6)) (q (w 0x1bcc351869d05d2 0x29fc2798e1f0ade 0x99c44f4e1f9056 0x10e1ae835b0086) (w 0x100c58e909d1b29 0x32c448a83f29b2b 0x317e1ca8c5e922b 0xd7a711c15918d1)))) (q (q (q (w 0x2da271ac6f50f0e 0x2dfc5b34e3f98c2 0x14f45524b678b42 0x181c5c74e45953e) (w 0x395615082269c9f 0x228a59ac6551669 0x3c7c43f4e6987ea 0xcf44af4e6b92d6)) (q (w 0x6bc4ff4e6d90e2 0x39d6070817a93ff 0x19b273ccfb11259 0x12bc57a4e83a17a) (w 0x3a565a5804095eb 0x34b274bc00b1d35 0x11b43104e9b96c6 0x193c317446788ce))) (q (q (w 0x3abc23e8bbe88db 0xc9e1f883268c5f 0x193e1f98b1d1201 0x24ba480cd651639) (w 0x1dac82e8293065e 0x22ac3a0874514fe 0x226445e82bf00fe 0x2ac70b89c5137e)) (q (w 0x1f4c73989e49d3f 0x22ac5e5873f0966 0x3a82755c07f025e 0x23244618c111fea) (w 0x3aae0558eab1dda 0xa4c0c78a1d0e41 0x1dbc3a4803b00c6 0x190431f830f1796))))) (q (q (q (q (w 0xafc608807f0fba 0x229c44888850b5a 0x3aac45090451106 0x2ae0558e171d3e) (w 0x692187c5cd210d 0x18231fc379162a 0x168c456406188de 0x168e7b3878c88df)) (q (w 0x71431c83cb044e 0x17d42e482ad053a 0x10c44ee89c30cf2 0x14ec3048cbf15ae) (w 0x11bc48a8409198a 0xde41bd88a513d6 0x102390c96b06e6 0x164c23a88859512))) (q (q (w 0x102448c6530e06 0x13cc5f548a7974a 0x37443598701114e 0x2cd42fa8ad5053a) (w 0x10243048cbf15ae 0x12c44883f31b2e 0x224666e8bfc8813 0x2f143fc48a7a16a)) (q (w 0x277c4ca81c51b0a 0x22b6440902b127a 0x26da50ed0351fbd 0x291c32148ad915a) (w 0x6fc4344a478796 0x226256bc85b10e6 0x25a41f94899836e 0x108c2864b159aca)))) (q (q (q (w 0x14363e6835e8847 0x258a3e6cdbb16d9 0x13cc3f44b358d9e 0x191c6548c8e96db) (w 0x3abc1158efc97d7 0x2dc47624c8f9cc6 0x13947b24ca98d56 0x155400e803f09c6)) (q (w 0x29e474c848d1606 0x210a00ec43f1566 0x3e02271d0ef1322 0x11ec2b244e59bb2) (w 0x10c427984d71c4e 0x3fc190817e89af 0x287a4c8c00f00ca 0x2a14277881b1a3a))) (q (q (w 0x5042ad481b87de 0x259c21d8b4c943f 0xaec03f88e8950b 0x27641c6889c998b) (w 0x21fc0d588c69c2f 0x2a063558a809c4f 0x29f274fc4491ad5 0x38540234a7d88f6)) (q (w 0x34dc4fc8a009d57 0x2c2e0148b0a9d5b 0xf2c1e382ad050d 0x3ace58e9080850f) (w 0x258442185ad12cd 0x3af615e8d9e9d73 0x3b4622b8cc10c65 0x112c0348cc100b9)))))) (q (q (q (q (q (w 0x2812034c09116a2 0x2f942e78a059fc2 0x16747ad909b0e02 0x2f965b885410d56) (w 0x1df436081050699 0x7c43a585cb0e26 0x38521a6c0d5060a 0x1bc408b86391d5e)) (q (w 0x1cb41868dbf1276 0x1c243868711044a 0x249c467893106f6 0x89616082c5055a) (w 0x296c10b86a513ad 0x89408780471b56 0xaac494878d1052 0x1dc040807b142a))) (q (q (w 0x9241a68ba906ba 0x1bac30e8355047e 0x24c41bd887d044e 0xab40808927119e) (w 0x2192160c2c1058a 0x1e403d82250206 0x1c6c3c68829031a 0xb041af8785142a)) (q (w 0x1b2c08b422586f6 0xd1c3b9872d05e2 0xc141a687130e1a 0x6341ae807b01aa) (w 0x924121873f142a 0x8941e48db70f1a 0x249c467893106f6 0xb2c1668dc2822f)))) (q (q (q (w 0xc2437886390cf6 0x385417886070606 0x126a112c6cb1476 0x2c74270889b135a) (w 0x1bfc6e586a11c62 0x8940238a5b0b9e 0x1b643ba422585d2 0x1a2428582c90cd6)) (q (w 0x24dc31d8b430de2 0x3543898773044a 0x24a403b807900f6 0x2b6c466818d06ba) (w 0x1cfc50a8a791056 0xd543c6878f0f26 0xdec43e82270c3a 0x1e60808927119e))) (q (q (w 0xf1c1648117126d 0x1e61bd80791a76 0x6f430382091d09 0x1d4a03dc6851faa) (w 0x1b5c2ee80450a46 0x1a8c30f86f081ab 0x38dc44d869b0ab6 0x5d406a85cf1dc6)) (q (w 0x1874375833700f6 0x84c3f482aa81ab 0x24b427987b711a2 0x1bcc30f856f0ab6) (w 0x28f44eb86db0de2 0x32c06e80d51276 0x1dc403d817505e2 0xcdc388874b126e))))) (q (q (q (q (w 0xc1415682c50592 0xf1c11f824305d2 0x1e341af835d1a76 0x1cfc53f8ab71056) (w 0x233c03c818b0e82 0x1bac30e83551262 0x1e61bd887d044e 0x1e478c87ad0315)) (q (w 0x4643f1407986f6 0x57c71b407b8236 0x356789865d02b6 0x45e27983bb1c5d) (w 0xf1c72b87212009 0x1b340ba86d301ea 0x826363896b13ae 0x2aac4528e3f10ad))) (q (q (w 0x8960e281b70382 0x189c3fc87970412 0x89c58b896b0682 0xeec4aa83bd076e) (w 0x11644ee81170b92 0x21fc0ae856d087a 0x13cc06a811900f6 0x1b340ba86d301ea)) (q (w 0x3d203dc6c713ae 0x45e36386d3044a 0x8960a5808f0339 0x21fa160c09714b5) (w 0x1b1c1db896b022e 0x372c766854c822f 0x3282162c5b30b9a 0x32bc1478ff3065e)))) (q (q (q (w 0x36d4175864485e3 0x1eac3cc82bd0ffa 0x2bec0f182f104da 0xb144ee8b171b0a) (w 0x27344eb86d11152 0x28344b58fe311fa 0x29ac3c68ae5142a 0x45c1a082090f2a)) (q (w 0x25541db83bd044e 0x1b1c4c9887f0776 0x1b4c07a807b0082 0x215a0f1c6cd02ea) (w 0x172415d8dcb13d2 0x277458b8d8505e2 0x1ec7f186cd02ea 0x2b9450a8a0d12d6))) (q (q (w 0x45c1a082090f1a 0x25541db83bd044e 0x9b6363887f0776 0x80411f8cf51f7d) (w 0x3ce415d8a930522 0x17346e589e910ae 0x1040f18aab04da 0x1b4c07a8a5b1326)) (q (w 0x1ec4eb86cd02ea 0x8243c68a0d12d6 0xef411381170682 0x21fc1dd8955076e) (w 0x14cc71741e38d8e 0x10f45a7426d9c76 0x2c5c6c286271326 0x9b42e485cd13ba)))))))) (q (q (q (q (q (q (q (w 0x3d40f1811b0232 0x275c36681750da6 0x1e34572807b1fc6 0x89c08b83410412) (w 0xeec4aa83b7077a 0xd6a0f1c6c710fe 0xaf419790050e42 0x277458b8a3f052a)) (q (w 0x1b340ba86d301ea 0x25ac113895513ae 0x27a42a642c58d8e 0xb47668041014e) (w 0x17345918dcb158e 0x28540f18077058a 0xd04104878d141a 0x2554113811710fe))) (q (q (w 0x3d41dd83bd076e 0x275c36681750da6 0x34da03dc07b0d8e 0x1ec463411794da) (w 0x88414941e38d8e 0x3a6a104c2bf0cde 0xb1627980d5032e 0x7247ba831d0305)) (q (w 0x1f14447831b0d5e 0x9146578dd11b26 0xb4411390b50dc6 0x181c16e82df05ae) (w 0x153c02082ad0a72 0x5d436980f50912 0xedc7c942f18d9a 0x36143fc876f147e)))) (q (q (q (w 0xab42448245195e 0xef411385c905e2 0xbc41de90b485e3 0x2aec483896c85e3) (w 0x1f4c3cb8ab3121e 0x2b740e185bd0fba 0x22b2181c2ad10b2 0x25b411390b50b92)) (q (w 0x271418182df05a2 0x187421f82f11102 0xab429e866506aa 0x12242a780411aae) (w 0x14fc29c86cd02ea 0xbc603d86d301ea 0x34b41de8da7114d 0x337a181c9df0b9a))) (q (q (w 0x282c74483bd0826 0xd6469789648613 0xb5400a430d937a 0xc0c186903506ce) (w 0x153c0208d5705e2 0xab429c853f0a7a 0x5d403d86070612 0x122436980f50d9a)) (q (w 0xbc616289ae802b 0xb445358e8f1095 0x32bc69d82270f2a 0xc0e156895f1c7a) (w 0x40d41b382d52015 0x26a46ab89b70606 0x5417882c50082 0x14e429f853d0912))))) (q (q (q (q (w 0x5d403d86070612 0x5636980f50d9a 0x181c81a836702a9 0x256c0e28d2e82ab) (w 0x26146ab899502aa 0x261c43682c5171e 0xab429c853f0a7a 0x34b20aac6070612)) (q (w 0x18bc69642c59ada 0xbc20aac15505e3 0x3d41628155002a 0x1ec36681750da6) (w 0x346e88e62802b 0xc0e1aa83be82ab 0x173418183671439 0x14e43038b8f1aae))) (q (q (w 0x5d400a82f10a7e 0xc0e36980f50d9a 0xc0c184cf690be1 0x1b4c07a82f10c0e) (w 0xc362968dc48607 0x1abc7ba83130d3a 0xc0c16682cb02aa 0x1b4c07a860705e2)) (q (w 0x2aaa181c6cd02ea 0x15a45b4856f0b72 0x5045358fe316c6 0x34ec03c8795025a) (w 0xd360d786d301ea 0x366c6f085190811 0x3fcc6ae869d05ee 0x215c688896b069a)))) (q (q (q (w 0xb4416682cb059e 0x1b340ba86d301ea 0x1b1c18188c706aa 0xe8a1a6c2ad002a) (w 0xf3c68884090a32 0xf3e1df82db05aa 0x142e5ae8d1d1109 0x343c7f18b111555)) (q (w 0x189c21e850b20b6 0x1da453f8b311fde 0x215c1eb807f147e 0x32bc55482df1aa6) (w 0x1b4c07a83cf1fe6 0x17241568015118e 0xc0c58b822713ba 0xd5436681750b9a))) (q (q (w 0x19cc2bd43cf8d8e 0x3fcc150830d1cb2 0x6bc7f1814100f2 0x215c4b584f30d22) (w 0xf3c16882cf069a 0x5446386d301ea 0x1b340ba85cd13ba 0xfca186c6c70606)) (q (w 0x2cb4692867319a6 0x2be468890750d66 0xd366fe82cd053a 0xefc16d83a31a21) (w 0x2aaa1d1cdfd069a 0x3d40cf81b11a1e 0x372c1f943cf8da6 0x8fc58b850b9ce2)))))) (q (q (q (q (q (w 0x38cc7f1457b997e 0x215c68883cf1e1e 0x2aa416f82db05aa 0xe8c7f9857b0f02) (w 0x1b340ba86d301ea 0x1b1c18188c706aa 0x89c18682ad002a 0x13cc55187a88747)) (q (w 0x10428c8ac68af7 0x1b340ba83a30af6 0x3d41868cbf0606 0x19dc3d743a38da6) (w 0x15ee2068d611c9a 0xd3478c837b1fe5 0x15ec4c98041119a 0x38cc0d78fe30282))) (q (q (w 0xb3c42b8d1112d6 0xe8c16882cd0596 0x5d436980f5061a 0x1b1c18188c70d9a) (w 0xdec78c430d802a 0xcc41968a56869b 0xcc61bd834d1402 0x3f8c0a083b512d6)) (q (w 0x3fcc00a86c7118e 0x418455543a38606 0x1b4c07a819f1a1e 0x23322bdc6c7118e) (w 0x1c0c42b83731e32 0xfcc4b586531586 0x15ec1d18cd1076a 0x32fc18686cd02ea)))) (q (q (q (w 0x3f8c0a086d301ea 0x543638303118e 0x1c0c5dc8fe68747 0x33441df83f30ca6) (w 0x366c34d461f997e 0x74c555464596f2 0x67c4798bc71c02 0x19767f98fe30d8e)) (q (w 0x19741ec8a53063d 0x30dc27084f70c8a 0x5d436980f51b96 0x50418683550d9a) (w 0x231c113808d1fc6 0xc0c3638993002a 0x25ac1bd89f6863f 0xe8c30f8ff3063e))) (q (q (w 0x5d436980f51326 0x3f8c0a083550d9a 0x543638303118e 0x36040178daa863f) (w 0x2aaa1d1ce4d1ca2 0x128426181010622 0x54463849d14b6 0x3d420686c70606)) (q (w 0x15ec7f182a90da6 0xfca30fc0150606 0x3344154864582a2 0x182c1d1861f1fe6) (w 0xc7c2068d611c9a 0x32fc18186cd02ea 0x15a218fc6d301ea 0xc7c2798e37210e))))) (q (q (q (q (w 0x1b340ba86d301ea 0x2fe433e431f86aa 0x42b45d985eb1446 0x173407289210a6a) (w 0x182e27985650ad2 0x2ecc5118bf90cfd 0x2f8230fc565215a 0x131c555865d99ca)) (q (w 0x187c5858f790942 0x1fa420985350202 0x1edc096860b0fc6 0x1b4c07a84f30ad2) (w 0x5d42e686c7118e 0x2f1c680460b8d9a 0x19c45558ce51706 0x128458e84c3098e))) (q (q (w 0x173481c86c7118e 0x3f8c0a086cd02ea 0x231c186831f0c16 0x3d400a86c70606) (w 0x40dc33e461f8da6 0x131c32e4671892e 0xe4455586710942 0x10345e981010c3e)) (q (w 0x5d42e686d301ea 0x182c7f181410d9a 0xc0c463830d063e 0x31ca30fc0150d8e) (w 0x41c5f043cf879e 0x1b1c43f81ad0cbb 0xf3c42b84d51556 0x10fc46381410942)))) (q (q (q (w 0x17344ee861f1326 0x3f8c36386cd02ea 0x54186831f0c16 0xc3434043cf8606) (w 0x3f8c2bd8a008ce3 0x231c186831f0c16 0x19ce00a86c70606 0x1d045988c8119cd)) (q (w 0x17ac29a81010ce6 0x3d430f83cf0ce2 0x5d42e685c90da6 0xc3418f860b0d9a) (w 0x21fa1e7c303002a 0x542bd461f820e 0x1b8c640457b8606 0x204595885719ce))) (q (q (w 0x10fc6368a730f96 0x27742e488c70912 0x182c7f186c70b9a 0xc0c00a830d063e) (w 0x3d41e784eb09c2 0x15ec36681750da6 0x10f403b8a728ce3 0x103458e9021093a)) (q (w 0x13ac2bd86711326 0x182c7f183cf09c2 0x5d436980f5063e 0xc0c00a88c70d9a) (w 0x1fba00ac30d0d8e 0x103424b90a71d9a 0xc7e5ae83038082 0x5600a830d06f9))))))) (q (q (q (q (q (q (w 0x3472186c1b9200d 0x14f44dd43cf8a7e 0x3d4368830d0af7 0x1f52305c9d70da6) (w 0x19ce29086719c3e 0x20f44dd89d90b72 0xf3c44e860b0a7a 0x544eb86d106aa)) (q (w 0x5d436980f50ade 0x32bc4b1460b8d9a 0xb2c16a82270cef 0xb2e15680150da2) (w 0x89c45f8b1118dd 0x7a404e809b0122 0x27641658f0b05ee 0x27442e7874d0d3e))) (q (q (w 0xdf45ae855f1136 0x34b453e853d1376 0x1045c786e10c26 0x1b4436681750c16) (w 0x275c36980f50a7e 0x438c6c4467b802a 0xdf4240867b1eee 0x2d7429f8d2d0fde)) (q (w 0x10400a89d706aa 0x5d436980f50c16 0x29f4696467b8d9a 0x431c64a8a7a8cfb) (w 0x26c04e88bf044e 0x209c24d82ad00ee 0x33041f98f7716ee 0x2c7433e87d11b2a)))) (q (q (q (w 0x19ec27084f709d6 0x15bc305889b0082 0x1b340ba86d301ea 0x544eb86d106aa) (w 0x89c0d882b08c17 0x26c04e89d1117e 0x31bc4dd8f771136 0x14f4660905b0936)) (q (w 0x3d425c844b00d2 0x275c36681750da6 0x1b4400a89c712ee 0x3d469680390c16) (w 0xe600a89d70da6 0xffc33f829b04b9 0x12e47bb84490c92 0x89c16d86768563))) (q (q (w 0x293415682a10026 0x1a6417b86e10d02 0x126c3e884f70d42 0x276425c8497180a) (w 0xfb430583f11aae 0x34b415885cf13a2 0x3d41aa80390da2 0x275c36681750da6)) (q (w 0x27c43b4013802a 0x138427b8df30fa2 0x3c2c35786991cb2 0x184c33f85750596) (w 0x111c68b84771136 0x355c4ec8013087a 0x14f44dd83ed07e2 0x173c4e8860b0972))))) (q (q (q (q (w 0xe43688d2d0562 0x1b4c07a835513ae 0x4e00a86cd02ea 0x38bc35080e71d2d) (w 0xb2e1db90de8073 0x19de4dd861390ee 0x358c45f467b8da2 0x1f744b18749076e)) (q (w 0x26ec1aa8b5f1a5e 0x5d429c8d5713b2 0x3d429f860b0d9a 0x5436889d70da6) (w 0x30cc44d467d855a 0x19e437386e10cfa 0xe42e786490cfe 0xd5436681750cf6))) (q (q (w 0x3d429e8d2d0026 0x544eb860b0da6 0xef4026825c8cf7 0x274445f86490c66) (w 0x2f6421e843f0282 0x4c4c583551be6 0x226c2ba84e11a5a 0x355c4ec867b09e6)) (q (w 0x14fc36681750a72 0x1b4c07a853d1376 0x1b4400a89d70c16 0x3d429e89bb0c26) (w 0x1b4400a89d70da6 0x184e29e8676809b 0x544eb86d301ea 0xcf467646778da2)))) (q (q (q (w 0x3d429e89bb06f6 0x13465e89d90da6 0x1b340ba89d70c16 0x5480386770da2) (w 0x1a7e1db89628cfb 0x14f44dd85750cfa 0x32f44ec86d301ea 0x5d44eb860b009a)) (q (w 0x19f600a86d10d9a 0x1b4c07a84f30cf5 0x226a33dc6cd02ea 0x19f600a867b0cfa) (w 0x2e9c4e8843d07fd 0x19f445f81071cfa 0x401c33d889b0aea 0x13465e89d90cee))) (q (q (w 0x1b4c07a853d1376 0x182c4eb86cd02ea 0x1b4400a80131316 0x262c0a08800809b) (w 0x1b8c637853d1376 0x3d44eb80130a72 0x54368804d0da6 0x19ee1bd891e8cef)) (q (w 0x16f43ee87970d3e 0x355c80382cb13b2 0x182c33b88bf0a7e 0x13429e89bb0942) (w 0x544eb85390da2 0x1b4c07a86cd02ea 0xb2c26b889a8597 0x13429e85390dc6)))))) (q (q (q (q (q (w 0x3d400a89d70026 0x4e36681750da6 0x15bc2ca86730b6d 0x20f422689d920b6) (w 0x1b444c584ab1a5a 0xe42e780132206 0x5d41aa89d709e6 0x26ec36980f50d9a)) (q (w 0x19c473940158da2 0x347444e8521061a 0x20f422389d920b6 0xd5400a853f1a5a) (w 0x5d436980f513ae 0x14f436889bb0d9a 0x564eb86d301ea 0x345401cc3b7117d))) (q (q (w 0x1e5c803867b12c6 0x226c2ba85b70fba 0x4c88184ab002a 0x275c29e89bb1316) (w 0x13636886d301ea 0x3d44eb86d10c25 0xc6c87a42cb8da6 0x173c2fc874d0d36)) (q (w 0x1aac31c864d1b42 0x1348748c27134a 0x14f469689bb0596 0x1b4c07a898b0082) (w 0x440c1aa86cd02ea 0x5436889d70026 0x1a6c27b8d9a809b 0x972186c6ab0e9a)))) (q (q (q (w 0x3b442af8bbb0146 0x15bc23d8cb10b72 0x19345708633184e 0xdcc18685cf0892) (w 0x13400a889b06aa 0x14fc36681750d56 0x275c36980f51a5a 0x135e6588e52809b)) (q (w 0x14fc29c804d134a 0x1aac00a86d301ea 0x16cc4eb86cd02ea 0x1b4c07a857b0596) (w 0x2802026c6d113ae 0x258c01c8521820e 0x1f743cb87490cf6 0x15d416585b9200e))) (q (q (w 0x1b4c07a853d1376 0x276400a889b13ae 0x2f4a00ac6d1009a 0x361438740398232) (w 0x20c428404d848a 0x136809804d131a 0xcf41ae813710b5 0x1c741e383291cda)) (q (w 0x16e456687dd0f2e 0xb2e0098adf15c6 0x1f4c7cb8ae50e71 0x2612194c5b90f3a) (w 0x3f246d082bd1e42 0x89c2fc8329145e 0x33dc1de86390636 0xb2c3558c27134a))))) (q (q (q (q (w 0x14f400983550082 0x1b4c07a818503c6 0x5d42e685c9076e 0xe2194c0150d9a) (w 0x27c04d81eb09ee 0x5740f540399bfe 0x3545b1811b0232 0x366c83f40d589e6)) (q (w 0x10f4749457b85f6 0x2c1c02e87d30106 0xec413b85bd18c6 0x64c62a843b06e6) (w 0x30e43d18181044e 0x1a8c35780ff077a 0x14f40098a5f0d3a 0x52c2bd852f076e))) (q (q (w 0x46408d81eb00d6 0x34b406a83290082 0x6140f185390072 0x3d43668175002a) (w 0x3cb202ec3550da6 0x1341b78a3f0656 0x1f4c3cb876f15ca 0x315421d85bd0fba)) (q (w 0x892026c01306aa 0x19b44ed406b8392 0x18e45728adb1d8e 0x16f461387d30fae) (w 0x1ac62a843b009a 0x14f400983bd044e 0xca42e685c9076e 0xe469680d50082)))) (q (q (q (w 0x540c281e30a72 0x1b340ba86d301ea 0x3e342de418180ba 0xd40498c550876) (w 0x183c10886e90472 0x18e46e88373044e 0x32f44d28d6f077a 0xedc29e8013184e)) (q (w 0x34b406a80410652 0x6140f185390072 0x7ac20985350d22 0x3d402e80150302) (w 0xd636681750da6 0x1b9475e867b13c9 0x2b6c3ee87970026 0x3eaa0c9c5bd0fae))) (q (q (w 0xcdc525822d050e 0x64c2fc86e90bea 0x1f4c3cb8a7920fa 0x121c25085bd0fba) (w 0x24c0ce865b025a 0x98c02681c900de 0x1a4401a83bd044e 0x7ac209853509c2)) (q (w 0x14fc29e801306aa 0x10419485c9076e 0xe40c0846300ba 0x34b406a85cd0a72) (w 0x5d400a818503c6 0xd636980f50d9a 0x1a8c2508939160d 0xa0c03b869d090e))))))))) (q (q (q (q (q (q (q (q (w 0x3e407083730762 0x1bc0bd817f033a 0x4c1aa804d0392 0x1042e483b70a7a) (w 0x5242e6818108c6 0xe469680d50652 0x540c281e30a72 0xd427b853507ea)) (q (w 0x5d436980f500ba 0xf1c7c4404d8d9a 0x1f743eb879715b6 0x72462a843b0b7a) (w 0xdcc070833702f6 0x297c77f8639090a 0x4c0268c27134a 0x52402083b70a7a))) (q (q (w 0xe469680d50652 0x17ac0c281e30a72 0x17401a84f70a6a 0x1b340ba86d301ea) (w 0x216201ad083002a 0x34dc1e589e50592 0x21e46b88836809b 0x13419e887b1102)) (q (w 0xc344d2404d8026 0x52473a86a080bb 0xb8c17d418189ee 0x292c015869b017e) (w 0x17bc2fb8e3b0dc2 0x1bc0c08e2f0a5a 0x72429f83551a5a 0x1b340ba80410596)))) (q (q (q (w 0x78c29e80150026 0xedc36980f5030a 0x2dba0c0c3bd006a 0x13cc71b815b0232) (w 0x31c40fc8d228327 0x1a8473886af0dc2 0x1d340c084e5175e 0x78c00584f71ca2)) (q (w 0xd40c983bd030a 0x1b340ba8355002a 0x10ba112c6d301ea 0x38bc29685ef0dc2) (w 0x17411281810473 0x14e41de8ac70082 0x78c01a80150326 0x1b340ba8355030a))) (q (q (w 0x348a0c0c6d301ea 0x9745d781f90dc2 0x34b400784f71ce2 0x2a144b242258472) (w 0x2b6c112804d12da 0x16f43ee87d70f2e 0x10402e818118aa 0xef41138193158e)) (q (w 0x1b340ba83b7006a 0x14f400a801306aa 0x3d40c281e30a72 0x395c72340358da6) (w 0x141c026c7f90f2e 0x261c020805d138a 0x26fc29c8227158e 0x26a44de88730026))))) (q (q (q (q (w 0x5d41aa80150326 0x78c29e80350d9a 0xef436980f5030a 0x91402686268303) (w 0x35478183bd044e 0x26f40c085c90072 0x14e400a86cd02ea 0x34b44398013137e)) (q (w 0x1b4c07a853d006a 0x89201ac18503c6 0x3d401a85cd077a 0xd5436681750da6) (w 0xd60c281e3002a 0x14d2026c40d0c89 0x1a6434e85eb01ce 0x25aa0c9c6e10303))) (q (q (w 0x2eac5b842259c4e 0x10f42b78c3a8473 0x159212ec56d0ad2 0x1cfc21e87d3154e) (w 0x974096818d11fe 0x98e25b8bf484bb 0x16ba143c53d1d81 0x18ec60842cb8352)) (q (w 0xc3655e8e9885c7 0x7860f081410321 0xa5418382b90005 0x29fc3b58361147e) (w 0x6447b787410e8a 0x4e43864003848a 0x8340018759027a 0x2b451882b90566)))) (q (q (q (w 0x380c1d84003848a 0xace21d8a3e8323 0x14f443f86c710c9 0x19fc3cb82508573) (w 0x4dc2ac86390f9e 0xc1e1bd857d189e 0x272a194c36b0e05 0x1b340ba436b859e)) (q (w 0x173466e8e0486df 0x12161688f1088c7 0x1cba2acce8702e9 0x15cc471457b8aea) (w 0x26443d145738ae2 0x1e8c28e89908c17 0x1b4c43246138296 0x2a040ba464590de))) (q (q (w 0x1b34338cd2d0cb7 0x3664369886f00f6 0x1041b7467390ca 0xcdc31c8e828cef) (w 0x30bc15e8041184e 0x183c43d81751dfe 0x1ec00986cd10de 0x21946cc86d3200e)) (q (w 0x153c6cc83bd10c6 0xeac72583730912 0xeec3218673075a 0x21cc6cc83c115ae) (w 0x330c2e6850a8ce7 0x20bc3c08879047e 0x1b3443d8175057a 0x21bc803807b0026)))))) (q (q (q (q (q (w 0x190c431837b0da6 0x19cc44083bb077a 0x21cc6cc83c110ca 0x2dcc2258d2c8a17) (w 0x1ec4378a5b169e 0x25c43286d3200e 0x5440378df68ce7 0x100c5ee467b8976)) (q (w 0x21b233eca2907e6 0x40c46cc850b0ce6 0x24c430450b90e6 0x2dcc721819d09ea) (w 0xdbe679836e8ce7 0x2fc43d823d1d09 0x32bc15682bd00ce 0x19e43c80091102))) (q (q (w 0x19c2cb85510c15 0x19cc047806506de 0x218c32283bb0c86 0x142c438814f077a) (w 0x40c46cc8ad710ca 0x19e439819f0782 0x55c08e8f1302d5 0xedc4328009001e)) (q (w 0x14d40118444847b 0x21845b684131a5a 0x13cc1e785651112 0x2194363887f02d6) (w 0x38c40ba4023a00e 0x339411e802282d7 0x21a41db885d15ee 0x5d2011c19f00ce)))) (q (q (q (w 0x204494423d84e6 0x2044c94273907e 0x162c4f0436f90ae 0x267412289228aa3) (w 0x343a2c5c0f50da6 0xedc46046459e3a 0x1a7e08382b88ce7 0x181c85a83670ba5)) (q (w 0x1b6e1d9894e8db3 0x3a02350c6a102e9 0x6a446246e5876e 0x134411c46e7857e) (w 0x3fa20eac1d51472 0xea448842398d66 0x1ace67e817489a3 0x1bce1d985cd1839))) (q (q (w 0x339237fca5f02e9 0x309a386c19f19c6 0x1a7c4ea47218082 0x1cb636580f48d3f) (w 0x3a5c0ba472f8a7a 0x1d2e1a08bb48e73 0x21a22a8c59d0aa1 0x204186406780ce)) (q (w 0x43b441d430d8596 0x7040d7885c8ea7 0xcbc1b047538ea6 0x1dc6569898e8eb3) (w 0xb4c3bac3b71029 0x1e6655781748efb 0x26344ca81c305c5 0x1dc4423898710da))))) (q (q (q (q (w 0xb6429e8e891dfe 0x8dc115823305b6 0xc5c34e41c3855a 0x73c03783a10306) (w 0x2614449856f09e6 0x8de5af8e730b72 0x21b40d683b7116d 0xb8e2e68da685b7)) (q (w 0x26544058a6b046d 0xb6c17182391aea 0x34b4172898f130e 0xd9c7ba85f9050e) (w 0x70c77c834f0d5e 0x439c54c86d301ea 0x1df415682891252 0x8de1db8c3c8387))) (q (q (w 0xb967eb8f311181 0x172417280d51765 0x8dc2798e331926 0x8de2b782e30b66) (w 0x8de11b83b71191 0x8dc172c3b7153d 0x202c5728a6b0b6e 0x2342558d751006)) (q (w 0x7ec30b82e30bf2 0xab437d8367086e 0x31ba11bc1c3011a 0x8e218bc2df0c0e) (w 0xc5c30b823705c6 0x70c0418367086e 0x78c00c423783f6 0x8de0e1808d046e)))) (q (q (q (w 0x22f237dc3b71549 0x7ec1438771876e 0xd9c18b82e506ce 0x23404182370df6) (w 0xb6437242378386 0x70c04682370eea 0x3c040ba41c38efa 0x13cc0ba41c38386)) (q (w 0xa1e17a8174846f 0x5d2172c2f702e9 0x1a6c0ba42f58d5e 0xc5e34c817485ef) (w 0x5d2279c69d02e9 0x290c0ba45cd8b9a 0x174e34285d28d33 0x13fa348c69102e9))) (q (q (w 0x1aac0ba44ff8d0a 0x1a7635881748d37 0x5d2275c4eb02e9 0x13c40ba44ef89de) (w 0x1406342850089e3 0x5d227cc4f902e9 0x1a1417e44f789ee 0x1aae356817485fb)) (q (w 0x5d217cc2f902e9 0x1a142e846ad9696 0x1abe5c881748ba3 0x5d2358cc3702e9) (w 0x31140ba46e5984e 0x16662cc81748df7 0x5d23bacccb02e9 0x282c0ba477d99a2))))))) (q (q (q (q (q (q (w 0x1ea647d81748f3b 0x5d228ac51502e9 0x330c0ba47ab9966 0x1ebe66781748f5b) (w 0x5d23e2c83d02e9 0x1a1468347fd9a16 0x209e6ac8174902b 0x5d2412c82502e9)) (q (w 0x1a1435d483799f6 0x20f651081748d77 0x5d2428cdcb02e9 0x22240ba485b9bb2) (w 0x218e71b817490c3 0x5d2437ce3302e9 0x32240ba442f885e 0x2216703817490ef))) (q (q (w 0x5d2444cd5502e9 0x2ab40ba48939c0a 0x1ef63de8174913b 0x5d2453ca7102e9) (w 0x3a740ba48a99c32 0x231666a8174915b 0x5d2466c68513d9 0x324c0ba48e39dfe)) (q (w 0xda61b4817491f7 0x5d2483ce2f02e9 0x3c540ba490f988e 0x247e78981749223) (w 0x5d24b1cd0502e9 0x204c0ba496b934a 0x264660f81749027 0x5d240ec81d02e9)))) (q (q (q (w 0x36940ba49a59d9e 0x26ee7ae8174935b 0x1f6a4e5cf7b02e9 0x2ebc0ba47db8d0a) (w 0x276682c817493ab 0x5d230ac61502e9 0x1a143af49dfa0ea 0x278684381748ebf)) (q (w 0x5d20dec6850379 0x42b40ba40418082 0x282e82d817493db 0x5d250acc5702e9) (w 0x1d340ba43c5878a 0x28866ab81748e9b 0x5d2521cb4102e9 0x3a240ba47378e6e))) (q (q (w 0xd9e1b38174949b 0x5d2052c0a502e9 0x176c0ba46958d2a 0x294e52e81748bb7) (w 0x5d2132c68504c9 0x1a1427e4a5798ce 0x297665e817489fb 0x5d252fcdcf02e9)) (q (w 0x3a540ba425784ae 0x29ee6b7817494e3 0x5d253ecca702e9 0x15740ba4a8198fe) (w 0x1a163428d768abb 0x5d2542cb4902e9 0x36bc0ba4aa7965e 0xc7e18f8174955b))))) (q (q (q (q (w 0x5d2204c40902e9 0x11bc0ba405d80ba 0x2abe766817488df 0x5d255dcca902e9) (w 0xc3c0ba43038606 0x6060c08174861f 0x5d2272c4e502e9 0x9b40ba40398072)) (q (w 0x2af67a9817484db 0x5d206ac0d502e9 0x2f940ba481b9036 0x64e0c98174959b) (w 0x5d2569cb6d02e9 0x118c0ba44a7894e 0x8e611c817488c7 0x5d2379c6f302e9))) (q (q (w 0xb8c0ba47218e42 0xb8e3fa862482eb 0x2bca2eac5d51385 0x303c1af4625846e) (w 0x15f609b857d0706 0xeae1d582771b85 0x16ea3c3c7870de1 0x138463647f5942e)) (q (w 0x2b5e41586f4942f 0xde42bb87f506bd 0x59c0bf47f5826e 0x1d3c336416781be) (w 0x1c1e32c87068cdb 0x2f7a285c1c50a15 0x1b34492474f8956 0x1b3449b4add8a16)))) (q (q (q (w 0x24dc836892895c7 0x11e41b04af3926a 0x3e14581868f126a 0x15bc2c9892d026e) (w 0x18ca23cc4750902 0x33a449a86891a36 0x11e449e838314c6 0x29e449b89290956)) (q (w 0x1f4c41a8a890e3a 0x6e42dc8fd50fba 0x21942408475125e 0x248c0de8d2d0a7a) (w 0x11e64458b5d0ade 0x254c57cc3b31249 0x2c1e0548afb844e 0x2c1c49a906315f1))) (q (q (w 0x24f47ea8835126e 0x1e5c696848116ba 0x16e43ea882b0fba 0x15bc44588650372) (w 0x3612583c53d125e 0x1a2c1de83e90516 0x746f988af083e 0x2bcc782843f1786)) (q (w 0x2acc49388cf126a 0x16e43e98ae514f2 0x24dc49484ab0d92 0x8643f88af8803b) (w 0x18cc11387db047e 0x24a400e80a90ca2 0x1b2441a8a89126e 0x164c75a892d1faa)))))) (q (q (q (q (q (w 0x1f743cb876f160e 0x11d449781b90b72 0x34b429e88650902 0x68c4458b5d0ade) (w 0x161462d8fd48153 0x17bc7ea4219871a 0x1c045fc86e10a5a 0x34b43c585d30e06)) (q (w 0x24a45448fd48517 0x11dc37c89370e0a 0x3f521f4c65308fa 0xfa437e86e10786) (w 0x2494145839d1b86 0x2ca422788d10766 0x34f429e892f044e 0x18bc49b428b9a5a))) (q (q (w 0x2e2478d82ad0787 0x1e5c1b98395124a 0x721f4c5b90fba 0x194c23e84771512) (w 0x3f541f487030c9a 0x2a4145892d0aee 0x6e469683b9044e 0x222c432853d125e)) (q (w 0x18bc00c8924803b 0x3f5469689370432 0x24bc0dc801d127a 0x2bec44588650a7a) (w 0x24f473987dd0f2e 0x219449781b9003a 0x6f41dc888b0a7a 0x194c6478fd4803b)))) (q (q (q (w 0x2a649e81bd0ba6 0x29ac54783011251 0x38a43ca892d025a 0x24dc15e8f1b1b7a) (w 0x222c1bc81bf0152 0x745fd893d1246 0x14f40de40a9844e 0x2a41f4c92f0517)) (q (w 0xfb429e86ba8153 0x4dc7d3444f87e2 0xc046fa892d14d6 0x24a421e844d126e) (w 0x3d7c3198bff14b2 0x1bf41d782770dc2 0x19341e08b2d0e06 0x222c1bc81bf037a))) (q (q (w 0xaf41e142779246 0x15bc6168fd5055a 0x113c49781bd04ee 0x222c1bc82270152) (w 0x2a649e801d1246 0x22ba13bc01d08f1 0x11341de892d1a42 0x1c0c1d78d35087a)) (q (w 0x744918277165a 0x113c497864d0782 0x380c19142779116 0x20fa191c6530e06) (w 0xaa449480bf1002 0xa0437085f11ac2 0x1c0c37e8dc304f6 0xef44578ed5165a))))) (q (q (q (q (w 0x24a403985ee8503 0x11dc5fc8a890a5a 0x24dc140863908fa 0x76401b812f0646) (w 0xef42cd8ed5115e 0x15bc2bb892d1faa 0x174c1f683c11246 0x222c0df85b304ee)) (q (w 0x3f92039c01d037a 0xf1c6e6812f024a 0x1f743cb87490e7a 0x6fc43280730b72) (w 0x74491888b06f2 0x1ce49e80a907d2 0x227a054cd2d0379 0xaf41618b43026a))) (q (q (w 0x1c74415835b06ba 0x1f543538689126e 0x33a411182190fba 0x2fc430181a31ce6) (w 0xde449881bf0b0a 0x1cc00e89231116 0x3b1a039c3e90152 0x2a65728c991666)) (q (w 0xdcc096902d0e05 0x2a4346835b06c2 0xc043ee87d30e3a 0x89c5638bfb1252) (w 0x3f544918aa3076a 0x39ca054c5d3126a 0x24f4092c3831cde 0x249400e89230152)))) (q (q (q (w 0xa2c49781b900e6 0x14fc29c8d2d1116 0x42d2054c935037a 0x68e35a862f059e) (w 0x37fc72682a9158d 0x2a44968bd11252 0x24d42e981a3126e 0x24bc0dc801d1246)) (q (w 0x14e4696888b0516 0x3f540398925037a 0xd8461484bc8153 0x1f743e9871d14f2) (w 0x371c2bb868f0b72 0x1a1449641a3826e 0x248c32683b50346 0x6e40398925003a))) (q (q (w 0x34b4445828b125e 0x37aa054c0a9037a 0x33a438e868920ba 0xe0c73985850fba) (w 0x222c0dc80a9127a 0x1cc492801d1246 0x1cb4432828b125e 0x15942888814803b)) (q (w 0x2a600c83d880e7 0x31a20d1c72f0379 0xf0a0dcc1cb029e 0x13a0dfc2ad0586) (w 0x2be2027c88b0ade 0x2f240844219998a 0x6b40e28de48213 0x6dc0d08de484ef)))))))) (q (q (q (q (q (q (w 0x24bc2d082819116 0x24ca145c86504ee 0xa0443243238d86 0x16644ea83228503) (w 0x2d9c0d1893b0a22 0x31845f389e905da 0xedc49281c5125e 0xa04432828b033e)) (q (w 0x24bc26889248517 0xa2c45781ad0356 0xa2e0cf88650502 0xedc145827d107d) (w 0x9f46a6892484fb 0x1ec213ec28b107e 0x13ca145c63b087e 0x2f9c51e432385d2))) (q (q (w 0xa06140835b9c7e 0x20fc0d481c11bc9 0x24ba0e0c8650502 0x70643281c104ee) (w 0x9de49283410199 0x70449283411a6d 0x37240e983ea8503 0x188437686de8787)) (q (w 0x1fe4411893d0aaa 0x33142fc8c850f9e 0x24142fa85c90d22 0x248c050802b005a) (w 0x138427b8a7311a2 0x70449388cf1262 0x40e449b402b80ee 0x40456782ad0592)))) (q (q (q (w 0x112c496802b0a6a 0x24d4457843d2142 0x2fd403b87cd1512 0x14ec29b8dff096e) (w 0x24941a08b691b92 0x275c0de8d390786 0xd6c41f81c1147a 0x3cc105402b9276)) (q (w 0xef449b817b120a 0x46c6a58d0f08fe 0x4040e081cb0f9a 0x2bc5058c9081e7) (w 0x19fc09584770c92 0xab439887b50992 0x2b3c3a18745126e 0x22bc13985af024e))) (q (q (w 0x704492834101e6 0x24a4432835b107e 0x37245b481a30056 0x2be0808a3d0a76) (w 0x24d4496830d1bd5 0x1284511883d1416 0x2bc0e985c71a1e 0xd6c41f85350202)) (q (w 0x68c015892910ca 0x14dc29d8dc913ae 0x20c40240af947a 0x241459f893501e7) (w 0x128449283bd107a 0x1f341db8d0f1246 0x49e41f81cb0776 0x1e7c0bd839701fd))))) (q (q (q (q (w 0x29cc55b812d1246 0x3c1421f87b311fe 0x171423f883d126a 0x24a40e084a10992) (w 0x37245b489d70346 0x3fe51e85370a76 0xb247828cb50f49 0x70449b883d095e)) (q (w 0x12a4249420b9252 0x4143dc88f91e0a 0x2bac62e8cc50f1a 0x248c1dc89050576) (w 0x24c449a843f14e6 0x24a40e08927119e 0x19fc14c8d44872f 0x15643248e7115aa))) (q (q (w 0xd0410583970b9a 0x3fc2e381d3124a 0x21941ad883f04e6 0x1b0c4eb8a3b0056) (w 0x14ec6e48b691276 0x8dc49684f709c2 0x3fe51e81a3015e 0x24b407f8127115d)) (q (w 0x24a41ad80af046e 0x37244eb81a30056 0xf1a057ca3d0a76 0x3fe492834106e6) (w 0x352c23f83b702fe 0x49e0e081cb0f9a 0x248c1dc82191209 0x1d2409388af146a)))) (q (q (q (w 0x24c424987b90f2e 0x20fc0e08927119e 0x14ec6e48b6906b6 0x2bc4eb841307ea) (w 0xac494843f147a 0x82e6a5819c824f 0x1dc04088af0396 0x21843db88d08433)) (q (w 0x68c49a8127125a 0x14c410c852d1b92 0x28f44eb80af0826 0xd6c41f802b1252) (w 0x39fc2fc90a2824f 0x37b449b89250682 0xda45fe83a90532 0x29ec32687030756))) (q (q (w 0x17345aa87751ce2 0x14dc057852d024e 0x275c5b48dc90a76 0xd6c41f81c1147a) (w 0x2be0d1802b1252 0x102093cdcd1209 0x378a10cca3d037a 0x3b8c3d789351ae2)) (q (w 0x5360e0814d1246 0x24147c78ae10b15 0xdcc19089250762 0x5fc1db83bb077a) (w 0x1b9449e814d02f6 0x11f423f8527126e 0x15045ae8a230992 0x20fc0e0853d16e2)))))) (q (q (w 0x2bc17384a106b6 0x18b20a6c1a30396 0x35f474f84491bda 0x1aac54a83f30dc2) (w 0x150c0ba85cd085e 0x504546892c8533 0xdcc1e44369825a 0x1cfc49e878d12d6)) (q (w 0xb241b4818b00f2 0x2e7c0859101124a 0x22bc0e0853d16e2 0xd6c41f81a3029a) (w 0x36ec14c8935126e 0xa660d189230a86 0x1cbc53d1dc5 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,58034269075629479643529248),(1,698902533048504409910094260174072548548156678403346513926),(2,297137347494770285183347638311),(3,14794586003383372562438),(6,98967590600871),(8,708167596529302768272017711126),(9,16173719607),(10,15435522103),(12,12953460790),(14,10469924918),(16,62871522110316105037914252),(17,1008926727482908696),(21,1117016416538828854),(22,127008760782983),(25,1085481322133446801),(26,87415134281760),(28,69823841872944780985753714),(32,995415378846400626),(33,52174349017582079009859655311515041832),(34,9187564043225508806832),(35,14362820694),(37,16980254908),(38,8523364152535823220878),(39,547216649050131726051156869168),(46,76473745587108479151587442),(47,123709890978007),(48,9887873682463994781706),(51,123158187483160),(52,936862535705043083),(53,716158662482206859),(57,990912328907702387),(58,837722860897443871),(60,309517350985362219609727647761),(61,16644300855),(62,279794095989244148338743451662),(66,122406174417886809864421391),(74,1040445877024596103),(82,571995099381985655736910594162),(84,869298094524858422),(85,623994323613861535828511416337),(86,14508844018487257410486286),(87,136354542624822),(91,63172277740117775260721295),(93,66498631664601462463430801),(94,12322780866295170981919),(99,75264155630644207077425206),(102,29233222134314315883381309761762851770956257607690),(104,56162195229558589182323228187994308633),(106,69823841890960828628459634),(108,52174511276858908223245567086349860904),(109,1657386792527667271),(111,8117414157133615882380),(119,105563720744993),(121,264946674421302480245042307089),(122,1753174),(123,15436316700),(126,932325396946477086),(127,11807033205447501201440),(132,240186664709775253519741476889),(133,14362591255),(137,1121528813870391469),(139,13023964301730452537376),(143,14362591383),(145,4464548965583463874585),(146,37783101309056310470508573),(147,3624255518),(161,3579082724901046706193),(162,10551947467966604615705),(163,10552654589741339967579),(166,123705729720374),(168,113813212414094),(170,9187564043223227007144),(179,4462669911486872350414054800588938),(181,1017933926738837618),(185,58034269075629479643316253),(186,1121525515335147634),(192,73753072219680453824766066),(200,623997044324473749823011897524),(201,75264229494198740293148786),(209,1843315),(210,11806208973589243486237),(218,86871888756769),(220,123709756268701),(221,85771571175457),(222,2031731),(223,75264155590046381301440557),(224,442401),(225,927847637989056527),(227,15436562490),(234,1139547610023469201),(240,18943669410329915171187442776237326350),(241,16643448862),(242,91819019944070),(243,94018043199622),(244,98416089710726),(245,124804368777350),(246,111234457600773039487164461),(248,14905419600110310195234),(249,92918531571846),(250,9298240006262598221958),(251,99515601338502),(255,26296350451642499535708185),(258,2089335797133173826439968242941962),(260,61151790221315500427210358911792193550),(261,48362899556348221025468470),(262,10847144912192706764806),(263,1121523314097250473),(266,95668787273862),(267,126455112851590),(268,136354274689230),(269,131948912058425),(272,1621361843598065703),(274,1116998271308333089),(275,1425454),(283,120410953375858),(284,9335133493863415980146),(285,16108036281),(286,1032479775902164654429017956383),(293,9187564039927309656240),(294,10994736874783114616842),(295,76171514199739022441808041),(296,1441249191900184608),(298,37782510941182860168790047),(299,9335173996571838972018),(302,542281209391555010140188172302),(303,1053937981860438154),(304,1058470171138973835),(305,1058469621383405766),(306,9335038907277064642675),(310,4685796232327918636607165634232434),(312,18943669410329915171187442776304508942),(313,927820691699654671),(315,239478555724504343813927727852129894772234459371716618),(318,16978984993),(319,1121528813870252205),(320,11807033205443206275126),(322,1040455772226838663),(323,102816485367922),(325,309519165923762285324668370958),(326,117570471175457090184601610),(332,616566683636705440432154452022),(333,71335294263840300300902575),(335,11879637135),(344,8892389103253648261258),(345,747788326361744865268194467854),(347,11275411590),(348,15101255704),(352,8523364149783822516369),(354,1121528813870309583),(357,10551893411576533925905),(365,927847632620601377),(369,1562808451506716714),(370,99517816004722),(371,1121520016233332893),(373,11585118260682304167978),(374,1085491220019667089),(375,1013430876330533009),(376,1121528813870309552),(377,11289920815357093109778),(378,136905640812658),(379,134155586650226),(380,102816350888050),(381,102266662445202),(382,102266662445171),(383,4612122900030191558685),(384,1585329197751590944),(385,8523391177432659263602),(387,4888575735318684794046332956573725),(388,1044962122311016622),(390,264946674421302464850335809553),(391,1058472916428152946),(392,309514329630138465305336471574),(395,134155586912370),(397,136904768463029),(399,1040453024588947570),(401,134154512384051),(402,98968060395688),(403,9187564045424532250829),(404,9335115471767922434203),(408,309512515282083773737479692314),(415,136343804387383),(416,16644571193),(420,67132504457827065467285634022837059613),(421,195614173428586314130256011281),(422,86745039536134485736423450),(427,199567870754848),(428,1053965470992777249),(429,15100780689),(435,1121523863517569138),(436,66498557954121483191312411),(437,4888575760105759737261836163317904),(439,9150512881256066441231),(446,16175046832),(452,1085466478256726161),(455,2515266397298923014271456770277404),(456,1085495068646301872),(457,7121285486749087408273),(459,16711991521),(461,8080642292017880490119),(465,8523413693780991525032),(467,309519165923766780676683456544),(481,1013428127551463581),(482,616562451916671906465533198450),(487,1121517817948725405),(489,2973983),(507,16617114724944771795730637837180223498),(508,9187564045424129581225),(511,1085496716772851885),(512,9150593972440189042721),(515,936862535436583047),(516,76473450461718548955234418),(529,136128400686889749762659555718424179056646),(531,9298240005718076661856),(532,986402131404865678),(535,1121530463406276722),(537,1117024664621293736),(538,37782879903088132489469969),(541,1080969473349263407),(545,1139543212782420168),(546,7564079388915934544008),(552,8892398125847945208020),(557,12549799982),(561,72846451641947976074117234),(563,1630361895557537869),(564,195614173281016867888986054670),(566,1139539913509404845),(567,1139527816330846322),(568,1139543211507310793),(578,1085495067438080145),(595,121510330515570),(610,1058470171944542347),(613,123709286916241),(615,132506252378321),(617,1085494517279621265),(619,626471412618535671879138083004),(621,1080987069898670224),(622,1008923428546789520),(623,72543814313632103021019278),(625,105562780213279),(626,129208120082546),(627,12470512451469814947858),(629,118211795902578),(631,120410819158130),(632,117112149532786),(633,134154512908402),(635,118211661160562),(636,120410684416114),(638,8080637785666051260531),(639,981901281160478835),(640,981902380672106611),(641,282280555275775397087943393298),(643,896306371543924372040243961903),(644,27808651491859996669722653),(645,1008859648952377377),(646,37783211921946417352228890),(647,12322933991431280402446),(650,124259109585010),(655,1753143),(656,86441553675610017862246425),(659,75263934260694927893184566),(675,12987588745133709246496),(676,9150598488137800417440),(677,76171219020334487509377181),(680,76473192207307015183794383),(684,1058472919313989746),(686,623995533130323776481479319666),(687,121509995208846),(689,8596691698436079353873),(697,117269494288334069109948482),(700,122407429003680743806222365),(701,309514329630111447007919161370),(702,940939013525403961419945697309),(707,123709890977992),(709,1053959973031501867),(716,9335133493865563725938),(717,1040455773166362759),(719,8634058098081557733406),(721,11843296142911737389103),(724,1121528812326477993),(725,264946977058585738679398121486),(726,1585329197751205905),(727,10551893412126692392977),(730,117570471193471488694116358),(735,927828388281180175),(736,8855419053355559501905),(741,282280554095039643588122443794),(742,129208120270962),(743,15705358563),(744,15436898419),(745,15705333875),(746,9150593986731289845789),(749,5111783787106199814656589785342066),(754,2398346975798534291481),(758,10551830369978246414353),(765,5111761502066994175337067939487770),(768,16644841676),(769,563003284097728541),(770,13282196222757367775272),(773,544757696257681158551681245323),(777,8117288055794293678219),(778,626472923849610675058424225906),(780,9150670557827942711496),(781,1117024664621220021),(783,1116958681976791063),(786,70730241089747271422132338),(790,1058470170803470504),(791,1121528813870227632),(792,8670987641972487217325),(794,8523382168583667310797),(795,8080538682834816122944),(798,2957581),(799,19647221536763092773609498),(801,1008911882129981473),(802,1139543211977138336),(807,9187564032779678744752),(811,9187564032779745624237),(813,1139547608681250930),(814,29319402852422124786892825),(815,20771479611373918284407259527203119136),(816,1932106369059119136),(822,61146921975065661993044060364001869858),(824,1139547609352339570),(825,128655813328926),(827,995415378846400567),(829,7637875372410832822414),(830,7933054828629254725777),(833,1121514518742687889),(834,626472924181629545439391236211),(835,1121528813467697312),(840,134705409843314),(841,8523382166934332252302),(842,9039895508444775866482),(843,1044962120432033961),(844,842271545871089778),(845,139104933027954),(846,139104664330354),(847,123698749366295),(848,124258908258418),(850,9298280541963685331113),(852,1945623765011095584),(853,136905641074802),(854,986406529451376754),(855,1017933926604423282),(856,9298276030116244635762),(857,71335294367430789385797746),(858,139104932995265),(859,9335174029561348718773),(860,8486488679886492393677),(862,9187518998432672465041),(874,14352107383980324208694),(876,623997044324487282062639145134),(877,128655813328954),(878,36574175444396339576037408),(881,132505379938449),(882,1139547610761887858),(883,34153888587224431340994577),(887,7674777888649368551563),(889,71335294367415393269940338),(891,9335174030106943537182),(893,1139540463198052466),(895,1139547609016713330),(899,9335151492319476555933),(900,14351864145614343323654),(901,8486466158039661658246),(902,72846045642424524180013089),(903,896344759624742151614636867626),(904,14315123789751604543522),(905,14942159955973048975366),(906,15089733908562725388294),(907,15089887040847405711394),(908,279807093454649707523289243680),(909,3514655),(910,3547451),(911,8377382952218088548518203918508046),(912,76473745632143375913828466),(913,29319845736432572427624479),(914,3318029),(915,66499000698567076326113426),(916,3514641),(917,3547409),(918,1753203),(920,3449113),(921,3514649),(922,3547417),(923,70730462473201303516487794),(924,8486470661086043594866),(925,3416349),(927,3383583),(931,123160135123144),(932,3547423),(933,96723216018990746208305181),(934,1139547610090717298),(935,4169401053257889529888),(936,14757935753601934344246),(937,86871082803233),(938,990912328437547147),(939,3186983),(940,11584821020907001929754),(942,3350823),(943,9335169526510470668403),(945,279803768724115270662749421593),(946,15053083658781287170102),(947,34155069282441135797829663),(949,3481903),(951,3547439),(952,123158255108126),(954,76171477279255118197964914),(955,3383607),(956,1121528812594897041),(957,11585037196439035723823),(958,1139534964968824946),(959,5903674262249538740366),(960,37781330205429361757511722),(963,1418702609883955260),(964,8670956116774760177821),(971,3547457),(972,1062978720179241074),(973,13577312602188029632529),(974,1058473471284658290),(975,856711332602670283501880361034),(976,15052993570294320398402),(977,8117283551094550700171),(978,1441288224562872352),(979,3318087),(980,124259646742642),(981,1121520566459342962),(982,9187537021627811831922),(983,1062978720179503218),(986,3481935),(987,1053963273782313099),(990,9298276030114096889970),(991,71335294236807155785498762),(993,2892119),(994,1139547609620996210),(995,12802603372845937917984),(996,86441110935733452277014553),(1000,1035908187906162790),(1004,3023201),(1005,98967590600819),(1007,1080944184179867760),(1008,702641815480746012),(1009,1116972981198831736),(1010,12359674331350228451345),(1011,86447051251231685653946400),(1012,118211594018951),(1013,8855148785700870299673),(1015,14832722120),(1017,2973999),(1018,240187873635531824351873859613),(1021,34155069282443883503075345),(1022,777500097263769101223275757627),(1023,307042983687456028022492430370),(1024,436892596644823057),(1026,264946674421302480245042307086),(1027,42041886290876859221802490538449584326),(1028,950357939344203914),(1031,8634062628076712550547),(1032,1117024664487215302),(1033,9335174000970690699378),(1035,2398324453952106733582),(1036,11585118278274758623261),(1037,4766908538978287230469930816168050),(1038,8338910223695174844530),(1039,3449209),(1040,11806208973589243494429),(1042,9003029041347177382002),(1043,76473745654661923538010226),(1045,3416445),(1046,9335174030110903509197),(1047,571966081251154743316013768764),(1048,16643448856),(1050,1121528814205984976),(1051,986399381619105906),(1052,1445708812069117983),(1054,74962256311735308865028210),(1060,995409880751382726),(1062,38884462676264130927647717288361721888),(1064,15168348274),(1066,309512515282083774287235506190),(1069,129208120156274),(1072,990912325082046578),(1073,8338914727845094899826),(1079,1017933926738862194),(1083,76171182131349938308202610),(1086,19647258389713345988214801),(1090,1121520564580032626),(1091,76473708761179823500034248),(1092,68312389324379838768627766),(1096,8892389113699075989684),(1097,8671010163818982113394),(1098,8855419042361449373723),(1099,1364634672860545038),(1100,8264843959344669401113),(1101,15436824666),(1102,1139547610090455154),(1105,12322785372643577421855),(1107,71032952232058840738758770),(1108,1099002568590942322),(1109,10551803340134145040398),(1110,1139547610761625714),(1116,10552249208591949676558),(1122,1139534962686836850),(1125,34155733428273785071722518),(1126,9298280536463375671411),(1128,80273610948662),(1130,837749804301860922),(1132,864771402066083904),(1135,927821796849270862),(1136,1008911873942495263),(1137,1139547610493157490),(1139,981864992377716826),(1140,71946493676246668789299004826024402958),(1141,1008886590141939808),(1143,34156139261156903793066016),(1144,8855491120847081283680),(1145,27808651527870649867649038),(1147,837701420219359255),(1148,8377647825138995449960361045000223),(1149,1121511768487010418),(1151,24181431311140196295327758),(1152,1085496717511106767),(1153,1134987379708313724),(1155,1017928976990093426),(1156,986403230916870298),(1158,297137347494716231541116469282),(1159,9335174027361318928498),(1160,1049459124130234482),(1161,8892375602350840471697),(1162,9335137985368885264541),(1163,279807093454505574191325200401),(1164,1044962121035858055),(1165,1040445326933483655),(1166,1950076232918024206),(1167,986406526230118514),(1168,1040449725315375251),(1173,126458535796947),(1180,3579028681705249832974),(1186,4169401053257620783118),(1193,96718677764131256539545629),(1198,11142342363015744405542),(1201,1139534963089514610),(1204,129207314800841),(1205,1139547609687883890),(1214,11142342353119804121105),(1217,199027308986435),(1224,71335294367411545180586098),(1227,19646778751849431402987537),(1229,1085494517682487497),(1230,15705227370),(1231,1121524965713928361),(1233,123158188507169),(1234,1139547610694869106),(1235,1950141653927059482),(1238,1058472919582457970),(1241,7932964730244871307328),(1242,279806791223253364956077490202),(1244,1121528814138876129),(1245,990912327095312498),(1248,995415378242396298),(1253,9187537021625127215218),(1256,15705358442),(1259,2031846),(1260,1058469622188793970),(1263,1139528917520367730),(1264,124255217016946),(1267,1139535512979595432),(1268,1013430876665798801),(1270,8634067138824910782578),(1271,12322934001327489499206),(1272,193528878342176),(1273,113813011112078),(1274,16644882646),(1275,74957828327451663943327770),(1276,2629919),(1277,1085494517279613073),(1278,139104597410001),(1279,34155069282443883503108113),(1280,10551947470165694996502),(1281,1058459725644046478),(1282,626472924513724994056789401772),(1283,1292568830941724704),(1284,8264979067335235330075),(1285,990912328974811250),(1286,3383599),(1287,1585320400517603359),(1288,2892063),(1289,42041298039091981039655947453574930446),(1290,1022612221130992629449635618845),(1291,104579868404599722252656671),(1292,8855148803293056737310),(1293,139104932864221),(1294,623994626214580122774450634929),(1295,12765556771658043711519),(1296,76473745654662473360932978),(1297,14228791499),(1298,116562125701262),(1299,1139543211641249949),(1300,116562259992721),(1301,309519165923712734181814820878),(1302,11806425149669892284448),(1303,8855419025868775497821),(1304,14206428078128464511811598),(1305,1585329197751148561),(1306,10551947470165694996494),(1307,86441775180659589822799886),(1308,1139547610023592096),(1309,2031703),(1310,2031830),(1311,11142315338119512449038),(1312,1085473625149415478),(1313,75262532168530987465097330),(1314,2170465435547780508135207559380998),(1315,792349332072929257728221052976),(1316,86441553765684210439553055),(1317,13423141001),(1318,1058473471284396146),(1319,14508844018487257410519054),(1320,10551974489564368805902),(1321,1032495794575179479080858001434),(1322,139104596893867),(1323,1121520566325100658),(1325,1040449725315334286),(1326,1139547609687761010),(1327,1139547605325471858),(1328,19647258394216945615552526),(1329,309519165923789306921090285597),(1330,12952387614),(1331,1058466322848489614),(1332,6973580914923319853086),(1333,3514721),(1334,2892097),(1335,1445708812874547232),(1336,8154429267762761384050),(1337,27506087995559712257204238),(1338,1292586425543950368),(1339,3121473),(1340,3383643),(1341,1139531664151781490),(1342,76473745587108476802629746),(1343,3416379),(1344,1017931725836279922),(1345,309519165923766794971609792538),(1346,76472675576862014193336434),(1347,1013431426891784399),(1348,1040449725382910154),(1349,139103322218696),(1352,8707921672962785812686),(1353,19647110820272602746191886),(1354,123709286916303),(1355,1135030266232520905),(1356,16644685902),(1357,9335151504415446753448),(1358,14362869824),(1359,14362591262),(1360,16913186940),(1361,139103053766856),(1362,16644292638),(1363,309519467786282299260091490318),(1364,16644571200),(1365,16644833376),(1366,9187537018878160076914),(1367,129208120057970),(1368,968390482009923719),(1369,3383631),(1370,2892111),(1371,3416411),(1372,968388282987126926),(1373,76473745564587181741637746),(1374,9335106467318923386994),(1375,24181431293125797785845777),(1376,1040445322906624081),(1377,1139543210634641553),(1378,1085494517078286505),(1379,8523413693781327339694),(1380,14361550871),(1381,1067469673812541582),(1382,76473745582603779945537650),(1383,19647110820264355939139598),(1384,9335174030110165172429),(1385,986406525491798130),(1386,132505111175335),(1387,1878069771338743868),(1388,8855446075509857976462),(1389,3481969),(1390,8265006099378763161633),(1391,1135030266030686301),(1393,16107069552),(1394,3383659),(1395,1040445877024571527),(1396,777497073694557694128294322202),(1397,11806208971939372072977),(1398,70730204160228680669446282),(1399,34156139382775536758947882),(1400,267427390867211971266286649376),(1401,827016490425814922734827257910),(1402,13577312604387052888081),(1403,1008893188418838559),(1404,12549881910),(1406,1085497266461343889),(1407,6774948801943641015287354764525582),(1408,23879015370781403396653070),(1409,12765628834750780792858),(1410,11142315338119445266446),(1412,19647258394225192691040270),(1413,114363102060679),(1414,9187564039927443488925),(1415,8265127720761850642528),(1416,37782510941167466200686609),(1417,1531950),(1418,129207314800844),(1419,9150639005139001606187),(1420,837705268711596057),(1421,990912328639144095),(1422,132505379938511),(1423,1711498158918238268),(1424,1058466322848465038),(1426,76473450479738993235148974),(1427,1139531116342493384),(1429,3481963),(1430,139104060407989),(1432,3416427),(1433,139102985756733),(1434,126456722808896),(1435,623994324019996184319509495980),(1436,8523188491806907154567),(1437,1139544860908855483),(1438,15385147569556775731260),(1439,1080959577744744497),(1442,8486470663288824971407),(1443,136355549855856),(1446,13577366650333239574576),(1447,1040449725315760270),(1448,114363102093451),(1449,69823804979456633365446790),(1451,7084252354570109820987),(1452,118211594215559),(1453,14362001441),(1454,1810641),(1455,1585335794821455904),(1456,968388282987135177),(1457,120410617782426),(1458,309519165923789313519502458912),(1460,15101255884),(1461,968389382498336903),(1464,16711950540),(1466,5111746643766496111482519551737903),(1469,13356005721448725102634),(1470,136905573728361),(1471,123709823721632),(1472,139104060407869),(1473,16980476117),(1474,117661905379462),(1475,117661570228358),(1476,3579082717203525926944),(1477,127006881923177),(1478,1139539913039519898),(1479,132506722214088),(1481,15200626059232449781792),(1482,1013430326775750810),(1483,118211594494102),(1484,648548036309671951),(1485,783705503623798799),(1486,111225787599529898595065903),(1487,136904298864847),(1488,927784407883046935),(1489,436899193714614294),(1490,70730683825120790760251596),(1491,27808651491856696322809878),(1493,1013430876196315281),(1494,127007620407462),(1496,1292566082363932698),(1497,8634067138824709456076),(1498,11806479192865420607517),(1499,9298244509318241820880),(1502,13356005721448725102666),(1503,1121528813870252208),(1504,1932106369058734097),(1506,130868618297737561342558240),(1507,9298276025712023183453),(1508,157786428801056),(1509,3579028655864109285390),(1510,8634058125577939419334),(1511,10551803340134145040406),(1513,1040449725517127830),(1514,12765709902292852490266),(1515,8855364983771751915550),(1516,3579082731498653351962),(1517,1139539913509396685),(1519,3579028681705518579744),(1520,3579028655864109285398),(1521,13577312604388730871887),(1523,136904298438801),(1524,114363102478351),(1525,76473450479738995382894798),(1526,851278747542053002),(1527,1053962174002225353),(1528,563003284097794077),(1529,111225787599529900205940815),(1530,1058460275534569670),(1531,7084252339176946802713),(1532,130306826453197),(1533,1053944571010342955),(1535,129206643695786),(1536,29319845736439718850330655),(1537,12322861933837510909966),(1539,968389382498762887),(1540,9298244509318241714380),(1541,37783101309060161311834191),(1542,1085491219147604103),(1543,7708172341677700124820318760296474),(1544,4169450602747650113553),(1545,71032878391039350506381512),(1546,9150666051479267508390),(1547,111225344855148633803726895),(1548,1562802403186180128),(1549,1292583126337929242),(1550,8707921672960638042284),(1552,8560329705974331457736),(1553,1040455772629491847),(1554,9335151511563212128460),(1557,94904624852840169098043423),(1560,12765561280205473407007),(1562,119852807479319),(1566,9298167939323516395550),(1567,23879015370789649801011222),(1568,8707921672962785788108),(1569,2398346971400487747601),(1572,18943669410329915909079727572120764447),(1573,1139544861982859464),(1574,123617277192009961460531234),(1576,309517351944682983435171766286),(1577,15680295474736128606282),(1580,1058460275534078091),(1582,2398328957001978265617),(1583,1139514622124212257),(1584,123708816728209),(1586,343044507118220237439298888728319677956126),(1589,1008905284121591904),(1590,104576031409769848825667615),(1591,15436218384),(1592,6862999541770848927915),(1594,34155069322960886986653713),(1595,76171514199766513923891408),(1596,1139540462862344379),(1597,5132046386646391757549858316468368),(1598,1878069771875614780),(1601,1292568831210225696),(1602,1139544860908806301),(1603,9298240006267967611082),(1605,76171182131347190535807180),(1606,1053962173398212751),(1607,9187564045975429071022),(1611,76473745650166570851860680),(1612,1022604971449958754996294475818),(1613,1121523315976560841),(1614,13392845157603515949088),(1615,123158188392481),(1617,1139543212648267957),(1618,66498742345067554189582476),(1621,827042477460455760500823244872),(1622,16617053865335653605904364094353457167),(1623,37782879758955350617096239),(1624,139103053611165),(1627,16644833485),(1628,76473450479738995181469876),(1629,11806353092076122865689),(1634,8782530966338704681682979587874833),(1635,9335137990317962666160),(1636,1085495067505336465),(1638,869293696008462390),(1643,76473450488742895968469198),(1644,96718677547955176427749399),(1645,1058466873409249419),(1648,9150593985088197378198),(1650,123155906691105),(1652,4612208489316651335712),(1653,37781330205429360616488985),(1655,113808983597131),(1656,71335294236808805858263178),(1658,127008761258150),(1659,76473561092630749182853276),(1660,6530584301838933647389),(1663,118211594469399),(1664,29319845686869884500394006),(1665,139104396075209),(1668,1085491220020101280),(1670,1013423729169260689),(1671,1085491220020125856),(1673,120960977158219),(1675,9298244509318241714379),(1676,1441253589946695712),(1678,121510733349021),(1679,136904768422005),(1681,1044962122310992040),(1682,1139544862318362829),(1683,5050916748228279694518374927654944),(1684,1085496717980852429),(1685,8855301933380122583070),(1686,16711868620),(1687,37782510941170765541015584),(1688,1044962122311319758),(1689,8265069173412978876431),(1691,11806479192865622130720),(1692,16644694215),(1693,11806479192865622065184),(1695,9298140911124588765262),(1696,8855364983772758269967),(1697,1139539913106366621),(1698,7084346957107501006992),(1699,10551785325185745502233),(1700,13024518314303406080032),(1703,4543735157975533664551676160458777),(1704,15034138829),(1705,1135039612953878729),(1709,86871553228939),(1711,1085497818096500936),(1712,1044962122311327951),(1714,129207314849999),(1715,1135009371148263485),(1716,1058462474557808840),(1717,8670987639222433071242),(1718,9187564043225576104141),(1720,309519165923712737481087778833),(1721,8671005660219421343883),(1724,986399382491603098),(1725,626468692387795519981942587530),(1727,1040445877025063113),(1729,16643530809),(1730,13355924648408021327914),(1731,16175046705),(1733,10551929453568162258958),(1734,8855365002463449587776),(1735,8855274878243026100282),(1736,76171514199766512648708300),(1737,9298244509318241714317),(1739,139104396075212),(1741,103916332540050),(1742,86871821705350),(1743,4169432588351288246304),(1744,4169450606599229530144),(1745,309514329630138468605683433504),(1748,579421832554398342737652990090),(1749,968387729405624455),(1750,37783211917454912755327005),(1752,11806479192865420779552),(1753,114859759342597481028821024),(1754,117269494144196338226946082),(1756,122407096840658888262115334),(1757,123709890822301),(1758,3579078213603831447581),(1759,11806208973589042167833),(1760,122105197422654854925770786),(1761,98967590600758),(1768,124806650757288),(1769,11744575542),(1770,5111523776171343925250159546908719),(1771,10670751790),(1773,932356186829086859),(1774,119861130453138),(1775,13023910258534991126560),(1776,139102986346675),(1779,120960977551507),(1780,1010265462141132823406800551968),(1781,12952453150),(1782,1044962122311000233),(1783,64475265903537215234865257122017591328),(1784,9150598491436738052256),(1785,3579082731498653696032),(1787,7674741838959682371724),(1788,869298643206905910),(1789,8597119583838905966732),(1791,1040449725651345550),(1793,1121528813870096557),(1796,14362534027),(1797,5866708692315268587574),(1798,1035948325248581786),(1799,10551947455322220896270),(1800,1058472370967863499),(1801,76473081472792229632860314),(1802,1884247),(1803,9298194926832661831741),(1805,1012654900665982928595003260938),(1806,968388282986668167),(1808,1360178899908419598),(1809,1013430325232271517),(1810,38219199569457789008807764962986541190),(1812,19647258443765338347929626),(1813,67707778714526292569571424),(1814,98416425255046),(1818,37782916774041237999403034),(1820,8043748777478558138458),(1821,1040455772025503878),(1822,981890278393331745),(1823,123709487816849),(1824,990912328102273181),(1825,986406529988247702),(1826,15100788766),(1828,127007083511974),(1829,98967590600728),(1830,1040455773166624934),(1831,1121528813870358728),(1832,8523413693780991524998),(1834,11879440430),(1835,96718234826095207838384153),(1837,19647258394225192691089440),(1838,1121524407836917814),(1839,1044962121573064870),(1840,1139531115805270173),(1841,1121528813870399654),(1842,127007486189734),(1843,1139547610023583904),(1844,12323321301549594304543),(1845,96723216018987997093879839),(1848,129207784546474),(1849,1585335794820972573),(1851,14631485530),(1852,981886976972283931),(1853,7600923336362504347663),(1856,810742502202261534),(1861,1139539913509134509),(1862,1002758937318736161087940681743),(1864,1085495068646342832),(1868,12322906976431257542670),(1869,1121516718168621210),(1871,71032730763038616022532234),(1872,8855491084563197567006),(1873,116010960453811),(1874,1139540462124204220),(1875,995413729243398294),(1876,12987016787981905813536),(1877,15436791994),(1878,309512515282083774287235506198),(1879,1121528814205984944),(1880,86865781137438),(1881,614091105900292572029103235270),(1883,990912328639144093),(1884,106394327572154627270377504),(1885,10604142622),(1886,34155991763773754454695968),(1887,1121516168144322706),(1889,1271288134118283426971757827006145081196797986),(1890,9187577550176570228920),(1891,13355929156955920621615),(1892,9298140884736309698590),(1893,86871888371745),(1896,1062978718636040331),(1898,1121523315976298665),(1900,65894353330339971014918343),(1901,8302021236950171861131),(1902,7121294485151041167390),(1903,9187347845151808798750),(1904,1058472916629209118),(1905,1884374),(1906,8634058125027780444298),(1907,8634121186418619629703),(1908,1085481873164337325),(1909,1139539913106628796),(1910,8855148803289835233310),(1911,1080977166776803382),(1912,226505905635360),(1913,1040418382992457758),(1914,98967590625448),(1915,12987642788327559790621),(1918,9187564043226314031272),(1921,8265123242997524987979),(1922,100953939941839588544659470),(1924,225322920576877649162462814222),(1925,1035926881885814886),(1931,1121528812259319953),(1933,11806425149670160719904),(1934,139103322218711),(1935,11806208974138932191257),(1937,10604437643),(1939,23878056036510077672480790),(1946,100949475365900790123339790),(1947,27808651491857247890653210),(1950,10551749296938616569873),(1955,122408351372412926619615298),(1956,123315045737123898500644930),(1957,1058470171944280203),(1958,222109000056931),(1959,10551893420373096783894),(1967,1139539912234213546),(1968,106390084321065885076029457),(1969,1058466873409659027),(1973,1058466322915647623),(1974,37783396411922745173442592),(1978,1121530463808970936),(1983,1085497267669303441),(1985,8855446014478036377647),(1991,23878683284360327426474001),(1992,13356510121307851415599),(1994,279807093454708262015361998880),(1996,104576695564622343550132250),(1997,76170370064718250629636177),(1999,8855419025868774957083),(2004,16644276252),(2006,134702188298408),(2009,66498483964537087903039633),(2010,23878388113937700028153887),(2011,1085494517749383337),(2013,9298212975316300472413),(2016,5050916749743348250800121921994896),(2017,9335110971468507898056),(2020,8043645193034236928064),(2021,9335174030110903369933),(2022,32342344752912628957028366),(2023,12765628834200420605963),(2025,15435980854),(2026,1884275),(2033,16644784218),(2034,10551974491763392094230),(2037,74962256293718159831400582),(2040,8855491099955487432747),(2041,16913465468),(2042,15771877406),(2043,136351924568119),(2044,16644522042),(2047,1080969471202172961),(2050,16644964464),(2051,1884184),(2052,76471642491624498616574016),(2054,9150566947541339070491),(2055,9298239962829606887517),(2056,138553901891708),(2061,940910601039015841510602686524),(2062,869295894763380881),(2064,1085484072322023622),(2065,9187559540726467059880),(2066,9298140900131283918875),(2069,9298212957725321977899),(2071,136355548913776),(2072,123154966519841),(2073,1058470170803527819),(2076,596757829619378413292138127536),(2077,13826056343),(2079,111527207249060129654824974),(2080,4169432588349073522705),(2081,8670987639219748421766),(2083,15436333086),(2084,131956832125040),(2085,67706967192906584519057504),(2086,10551803339584254976022),(2087,37783101309046414865981457),(2088,9150233644879191466009),(2089,15237573604870793191453),(2090,1414224295265525786),(2095,1585329197751197713),(2104,13614206068893428342816),(2108,1139531116342124698),(2110,856725237389638869256136818714),(2113,1302574),(2114,7084401006901038776476),(2118,1085496716705276043),(2119,47153494035810483368894497),(2123,1121520016971915467),(2125,1139544861915750605),(2128,1013430327111704779),(2130,13355924648406880313391),(2131,70730683838633239379574991),(2135,9187564043226314358990),(2138,76171514199766513923932334),(2140,6862837375893064073265),(2141,131952066560058),(2143,3772884750793626197420324711481376),(2144,1058470171273437386),(2145,1581102),(2146,1134975279509528599),(2147,12765561280206010277919),(2148,15436611648),(2149,16644915306),(2151,981871586695659553),(2156,15436873824),(2160,1053947873035296801),(2163,15436726350),(2164,16913318012),(2168,1080987068757049377),(2169,15348200029416728420384),(2174,777458686794466667999950790679),(2176,1121520016233603229),(2177,16108011632),(2179,240188176272882659873069162527)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546962 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe5a1d5cb9f2201 0x42c3fd42998532 0x16844b5853d06e6 0x123c2c68d1287d3) (w 0x4b40a08ab3125a 0xdec69d89ff0f1a 0x12bc0a688af0382 0xfa449e43eb8592)) (q (w 0x68c0a688af07d6 0x25aa1f4c35b107e 0xc49a43eb8752 0x183c10788a7120a) (w 0x70449388cf1262 0x1c465240039266 0x37e4054834f1b86 0x143c1fa83fd0006))) (q (q (w 0x1b3c2d787450f6a 0x2dc42a080f50216 0x68c0e085430a7a 0xfa449281d3107e) (w 0x534457835b04e6 0x149455f40039252 0x1040a080f511e6 0xc2b7858d125a)) (q (w 0xa644948273095e 0x53445781c1126e 0xd6c41f89230346 0x249419b8ace8007) (w 0xbd41b3810b1eea 0x3a44156822b1b86 0x39742a081130bea 0x7041fa83fb1266)))) (q (q (q (w 0x1c607a8665115e 0xdec317878d04a1 0x16bc49e8ee30e7e 0x15040858dbb1442) (w 0x20fc0e0854316e2 0x68c49488af06b6 0xc4918925029a 0x3a441b38a408227)) (q (w 0x44c75585410c0e 0x44e29e80030346 0x1e449a853d064d 0x170c5108369127a) (w 0xb9c2a18b710a82 0x44c1d584c3124a 0x7041ad883f0006 0x248c0d1814d115e))) (q (q (w 0x28ea089c0af0007 0x183c55640038006 0x24cc21e879d0b9a 0x143c79a848f07ea) (w 0x1d1418687b5126a 0x149c2d78081095e 0x14f42a080f50216 0x22bc0e08937015e)) (q (w 0x24b41ad883f029a 0x21940d181131c46 0x94658686868103 0x24b2040c0af0102) (w 0x9a4720838f0002 0x310c1a38343087a 0x24145758997017a 0x5a446789310772))))) (q (q (q (q (w 0x74c492811306aa 0x1ed439f878d10ca 0x20fc0e085af0e8a 0x1c407a80810216) (w 0x9cc0d180af0a7a 0x24a40a688af06b6 0x2fe2038c0810b86 0x42d47ba892d0d22)) (q (w 0xcdc7718001106a 0x42c1938acf127a 0x170c15d8a2101ea 0x150c29e8b710a82) (w 0x130c1dc89051736 0x22bc0e080af00e2 0x68c0898355029a 0x74c492835b107e))) (q (q (w 0x1e2449a40718102 0x4336892d0c76 0x24144be893d04d2 0xee456d876b12d6) (w 0x1d141b9830b0a86 0x63c5308acf0d9e 0x53445781c1119e 0xb240d1811306aa)) (q (w 0x2040e98925126e 0xac36b835b107e 0x14f407a810b00e2 0x44c01583b91736) (w 0x170c0a688af06b6 0x42c3f2402b8102 0x3adc21e8237091e 0x1a6c05742999c82)))) (q (q (q (w 0xb9e0d18113190a 0x24f2057c53d015d 0xa6449682e70002 0x44c1aa81a30382) (w 0x12bc457827303a6 0x1c449b802b1252 0x2bc07a835b107e 0x2042e18081029a)) (q (w 0x1c61cb89d68057 0xbea040cb710c01 0x2be6f0870106c6 0x331a0a6c0131ff1) (w 0x195452e88ad04f6 0x9ee0e2806683a7 0xa6657b8ecb1179 0x2d4a13ec6cd04f9))) (q (q (w 0x10ac72442e78012 0xd6e21c80c0861b 0x7021b4c1191c55 0x71444c43e98d9a) (w 0xfec5fb896087f7 0x13944eb43fb80ce 0x247a21cc59307fb 0x218c0b589e101ce)) (q (w 0x113e11b8e0c8897 0x16245fc832916c5 0x8dc29e8b690d62 0x22a2194c85102d6) (w 0x11e6225816b0d2a 0x762247c2371d35 0x9cc06080c3199a 0x1dc29a8b6b004e)))))) (q (q (q (q (q (w 0x7040c5818d0202 0x1f4c0af873f115e 0x222423d84830b72 0x4b40ac81630b62) (w 0x8dc0e086b1091e 0x15bc2d9844b10de 0x269c75340278f52 0x9c2dc85930fba)) (q (w 0x57c4578329125e 0x15bc22582370382 0xc42f9844e804f 0x8dc48f891116b2) (w 0xee4173844e83b3 0x8dc5b181d911a2 0x1ea4225816b05f2 0x764096802683b3))) (q (q (w 0x12ac680402788f2 0x20d449e89370b0a 0x7042d9854d0dca 0x1d2c49241d9915e) (w 0x1c0a173c1c10766 0xb9c49e8c7901fe 0x7040c5873f0f1a 0x4040ec892f0a7a)) (q (w 0x24a42e784130a6a 0x2fe4223844d08e6 0x282c01383ed07e2 0x3adc4458569025a) (w 0x3fe11b8b1b115e 0x2ecc57384a117c1 0x7662b4812d0b9a 0x24dc3e98d971ded)))) (q (q (q (w 0x24147a788cb0e7e 0x173c22983b91252 0x9c0e0810103b2 0x3adc4458ad31416) (w 0x24bc11b8b1b115e 0x2c0207fc0ff16d2 0x24a41dc89050b7e 0x3fc29a8b6b07ea)) (q (w 0x10f40e08b1b115e 0x8dc2b4812d1416 0x12ac30c893681ff 0x24bc6968bdf0942) (w 0x173c4ec844d0c52 0xfd420584131252 0x8dc0e0853516d6 0xb9e505843d004e))) (q (q (w 0x2d6450585591c21 0xbe611b82e70062 0x32dc49488350a8d 0x173c0ec8ae717f2) (w 0x1f4c5f084a105f2 0x62c015873f125e 0x40408d88af0e4e 0x2c56980ff05ce)) (q (w 0x15a409680270382 0x1b5c3a840ff846e 0x199c36f41d98a46 0x2b9440f848d0c42) (w 0x20843c687911566 0x24dc0ec893b0682 0x1c1da8679124a 0x16fc043808b120a))))) (q (q (q (q (w 0x24d458085dd0bd6 0x111c2268929082e 0x146c51183f317f2 0x13cc1fa842b0d46) (w 0x248c45785351116 0x56c072886101d6 0x3fc46880cb1376 0x15a421e812d00b2)) (q (w 0x70449388cf1416 0x1e01385c9046e 0x33a41ae86a30645 0x24f40e089230706) (w 0x3fe2df845a80b3 0x24a40e083f5128a 0x57c4578d0119fe 0x222c538812d00b2))) (q (q (w 0x8dc68e8aa30fde 0x1f7438e84ab0ade 0x1c02f892f0602 0x3b9a0afc1c11252) (w 0x7660b181eb16b2 0xef449283491209 0x32ac08e83b30f4e 0x1ab4312843d0012)) (q (w 0x173c40785dd03b2 0x24c40b485b10872 0x14640138523119e 0x2acc3ee87970956) (w 0x17c49783010fa6 0x10dc20d81c11252 0xfb4753853f1276 0x76611b800702be)))) (q (q (q (w 0x10f45de83fd1269 0x165c0ac893d0d5a 0x9c2e481d91116 0x24bc18087d315ca) (w 0xfb40e0892900be 0x7660af853f000e 0x2ef44eb85cd1269 0xb9e49b85c9127a)) (q (w 0x189c45782451bad 0x10e44458935209a 0x9c2e482e70b2e 0x1f4c57287dd0e92) (w 0x24a402f892f0602 0x404432853f0382 0x1c0af83ed1d4e 0x24dc0ec8923046e))) (q (q (w 0x34040cb88ae83b3 0x76421e8a71025a 0x57c1f68ea70202 0x8dc0e089370956) (w 0x1c02f892f0ade 0x33e4492415f9252 0x53c1db888b06fa 0x1c02f892f0ade)) (q (w 0x164c02c888a832f 0x62c0808ea70b2a 0x8dc0968197115e 0x16e43ee871d0e92) (w 0x15bc0e0805f125e 0x24f202cc923000e 0x20fc2cb8cc90502 0x7045e781431116))))))) (q (q (q (q (q (q (w 0xab43d241978ade 0x22bc1db837d124a 0x40421e8d2d032e 0x244448f86ad16c6) (w 0x2d7411b892300b2 0x16e43ee87490f2e 0x15bc0e0805f125e 0x1660af8929000e)) (q (w 0xfc41f8cc904ed 0x21940c58143031e 0x244448f8d2d0202 0x24c421e856108ea) (w 0x1e5c5ae8927119e 0x16e43ee87350e92 0x15bc0e0805f125e 0xeec4578929000e))) (q (q (w 0x6320a1c15f00b2 0x50c538812d01fe 0x1d2402c83bb115e 0x17c49785b90fba) (w 0x166003856f0382 0x7ac08081191171 0x9c2b08455123e 0x24bc2dc87dd0e92)) (q (w 0x1c2b781c100be 0x3fe569807700b2 0x6340f5815b115d 0x3fc356812d16a2) (w 0x9c2af807715a6 0x16e43ee874916ba 0x15bc0e0805f125e 0x243a003c059000e)))) (q (q (q (w 0x2b22013c6471a06 0x42d40de4059800e 0x3fe2e989370dd6 0x1b2c0de8d2d01e9) (w 0x57e568875e8287 0x9bc114830b071d 0x305c5168f1b1d7a 0x2b6c3ee87970956)) (q (w 0x2be40cbc3010fae 0x2b1c34285d283b3 0x24f4396814307e2 0x350c3df42299faa) (w 0x1694226864d19b6 0x16fc0968bca84df 0x7047308d79115e 0xc046ef892484ef))) (q (q (w 0x1c0c49b83730752 0x7042398477106a 0x194c64742818b4a 0xa0413b84ab126e) (w 0x8a4494826f0ba6 0x68c497801d1faa 0x24f4482814307da 0x2ad47824229837a)) (q (w 0x24a425680830b7a 0x7042e98fd5158e 0xfe449b426f920a 0x29ac2de85ad0942) (w 0x249415d83c90f2a 0x1c0c6e183730752 0x7043268d43165a 0x24141f8826f0b4a))))) (q (q (q (q (w 0x20d47ea426f927a 0x24bc25589370ca6 0x9de25081430346 0x174c173cac71fa9) (w 0x50c1f8844905f3 0xc8c5448fd28647 0x6f425082771252 0x174a13bc93d0e5a)) (q (w 0x28a4173840d17ea 0x1efa173cfd507e2 0x24143268d430502 0xdcc3cf42818b4a) (w 0x3614346868b0ef6 0xa0449a8bfb087e 0x292475d81c90c26 0x29e457282e71252))) (q (q (w 0x1f4c7ea87490e3a 0x1bc13b85bd0fba 0x24b40de826f107e 0x24bc0e089230452) (w 0x24f42d289050346 0x8a63968143003a 0x704467893103b1 0xbe449441d986aa)) (q (w 0xfc448a893703b2 0x68c497890507da 0x1c0c326872d02d2 0x742d28229073e) (w 0x1c7a0ecc143127a 0x1f743e980830ede 0x128426685bd107e 0x192449482ad106a)))) (q (q (q (w 0x397407f8d6d0c5e 0x68c49781c1126e 0x6f40ec89050286 0x1b2c07a8fd50d92) (w 0x8a611f8bfe81ff 0x17e42fa8201051e 0x12ac48282ad1b3e 0x70418087dd0ede)) (q (w 0x292c5c58ebc84df 0x7241db80bf124a 0x12240e080770b7e 0x73c05440bf8956) (w 0x183c75e89251bf2 0x19940e085f90476 0x80411482948477 0xfb413780bf0bea))) (q (q (w 0xc043ee876f120a 0x82a05fc47f0382 0x124403b85bf0392 0x2fc1fa903b0826) (w 0x50c00e84db0476 0x1b2c07a8fd5120a 0x12ac2448665037a 0x24bc18087d31566)) (q (w 0x2fe0e080ff0346 0x37dc0608a4b0be9 0xa7c52580c88417 0x1dc4a283f50bea) (w 0xaf4474420b8416 0x72449288af0b7e 0x1bc11d820b039e 0xfb449388cf1262)))))) (q (q (q (q (q (w 0xc043ee84ab0912 0x18f4104420b8382 0x1094320803d00c6 0x20c05880b31806) (w 0x20fc82082bf1822 0x2acc56d80bf0416 0x1f4c3eb876f0e56 0x70425583010fba)) (q (w 0x68c497801d02d2 0x764482814308ca 0x3f5407f81bd0dae 0x1dbc7108e5e807b) (w 0x410415f87dd0bf2 0xb9c03b883f0b5a 0x68c49781c11bfe 0x3f54482814307e2))) (q (q (w 0x18e07f86cb01ea 0x17e449288cd1a45 0x174c56d8bf3173a 0xc0401e87d7126a) (w 0x3fc03189290956 0x68c49781c11faa 0x6f40ec86eb120a 0x18e168862e807b)) (q (w 0x20fa05fc3b90079 0x12ac256893700c6 0x2ccc1ae40ff9252 0x156c3a7868f01b6) (w 0x1f4c53c87dd0e3a 0x36e18087d715b6 0x1c0c319837320a9 0x10f421f89350c9a)))) (q (q (q (w 0x15d42b9893d01b6 0x248c49389310ade 0x70418087dd0e3a 0xd84134824c81b7) (w 0x431c581868f06ba 0x1c24389876101b6 0x1f4c081871d14f2 0x12ac1808be10fba)) (q (w 0x22c0438063126e 0x1dc6ff892904e6 0xfc40e08927119e 0x1cb44328fd50282) (w 0xa2445780bf1246 0xf40d1892f0286 0x20fc04c8dfe81b7 0x24dc25584b31252))) (q (q (w 0x1f4c5af893d1f96 0x28d45e5873f0942 0x7040a08fd501b6 0x50c1f881a3125e) (w 0x2fc49188af007a 0x18d407f40db8e5a 0x34ec49240ff8942 0x18bc49e82ad059e)) (q (w 0x742ca81c102be 0x374a0afc03d0286 0xf20ecc1c11a76 0x347c3784209876a) (w 0x2b6c5f9863b0bf2 0x82e3ea882b0fae 0x11343448b1f090d 0x82c49889350086))))) (q (q (q (q (w 0xb2419b883f00de 0x36fc1bd8d37058e 0x24f40ec8209124a 0x742ca88650512) (w 0x24a43ea882b0e3a 0x1e5c0af89370c6a 0x1cb407f85bd0fba 0x24bc0e08143007a)) (q (w 0x36c4968fd50346 0x16d2021c0bf1246 0x1dc5e5818f020a 0x20fc388806f0186) (w 0xd1c15682c9037e 0x233c4988cbb0792 0x1e5c6df8749124e 0x30e0e085bd0fba))) (q (q (w 0x1c0c35b86590fb5 0x3b5415b80c306e6 0x219445785d30b36 0x57c49b801d0b2a) (w 0x3fc2de87dd0f2e 0x68c49781c10286 0xed449280bf1246 0x36c496872d0086)) (q (w 0x121a061c03d1faa 0x11343268eeb02ee 0x165402180c3171a 0x36c4968143003a) (w 0xeb41078dc28087 0x2cb45938ea50a5a 0x1dc11f8b388187 0x2f2c1af88d1055a)))) (q (q (q (w 0x4b40ab8d3b06f6 0xed44848de7124a 0x16f43ee871d0f2e 0x11cc061893d0382) (w 0x3f5407f804308fa 0xf41f681a3125e 0x165405f8923115e 0x36c4968143003a)) (q (w 0x32dc0a1401d8e5a 0xf41de81a3003a 0xf618a82fc803b 0x270a021d08f11b1) (w 0x2d5c4b640bf978e 0x15bc75440c39ace 0x3fe1568ace81b7 0x50e50081411835))) (q (q (w 0x174c5d684ef07e5 0x17dc5908b0b02a2 0x359c49f415f8052 0x14bc08f40c38186) (w 0x1d603a88b0823f 0x25b20bbc015038d 0x25944b3893f14c6 0x14aa0dfc88f12c2)) (q (w 0x24ba0ecc5bd0f86 0x156477142098da6 0x8ee36e893a8453 0x9365a687d91ec1) (w 0xbc771815f15d9 0x484018811f013e 0x57e2978e0901d2 0x57c22985010451)))))))) (q (q (q (q (q (q (q (w 0x14bc090802f0062 0x24ac77140e981d2 0xc42998b848243 0xc40cd849e8063) (w 0x24f2018c11f01d2 0x24bc49689230622 0x102074c8af0382 0x34a4448411f89fe)) (q (w 0x8a616a8ee882bf 0x1bfa137c47b176d 0x8244cc427789c2 0x25ac45684811a5a) (w 0x4a4211812a8503 0x31341e3429f88d6 0x22cc69583c8859f 0x230412688c885ab))) (q (q (w 0x22f44618eed1176 0xccc106424d9076 0x87c389875b0bc6 0x19bc0ee801f01a6) (w 0xa4c0c7818d0166 0x1dbc3a4872b15b6 0xafc2d687dd0fae 0x1db439480b0803f)) (q (w 0x91c527897d0076 0x2f043b6403b857e 0x28b419580048163 0xecc4ac86dd0bc6) (w 0xf943ca880b0cde 0x25045e083e707c6 0x7c0588a3f0526 0x1603b803b057e)))) (q (q (q (w 0x2564516832d124d 0x189c12289410766 0x2cc438d878d031e 0xf743b4876d141a) (w 0xccc493401f87c2 0x2b3c19589268077 0xee1d989590076 0xa4a058c81710d5)) (q (w 0x7c51f89410076 0x63c083886a803f 0x256201dc7f90e92 0x7e00f82bd0766) (w 0x1b1c1b988ad12fd 0x1ee43cb83c70d9a 0x2bf419c896f017a 0xaec15a88450ffe))) (q (q (w 0xf941ee83db055a 0x25ec4c0863911b6 0x9041d989590162 0xf841ee8627003e) (w 0x2ce30e803b1306 0x42d475786d91439 0x87c363897e843f 0x1b444bb80b112b2)) (q (w 0x7c4bd86390512 0x1bac30e803b1306 0x4c4a0401f8166 0x2c2059c3b30163) (w 0x14f44ba40b18772 0x23400f81b3057f 0xeec17888b5055a 0x1b4c4a0897f12e2))))) (q (q (q (q (w 0x89c4ac80130d8e 0x7e059896f0162 0x1b4c4bf82c512e1 0x25c200fc01f0d8e) (w 0x34a427240b38da6 0x359481042e78b9a 0xf7c1ee8a1e85f3 0x114c20682f885fb)) (q (w 0x181c18482f085f3 0x1b4c2e6897f12e2 0x7c4bc86cd0d8e 0x1aac1f9401f8162) (w 0xc8e36889768163 0x2f9c4ba401f803e 0x3bc0d781b3108a 0xeec0d7c959116a))) (q (q (w 0x9041c3866c8653 0x2f1440183c90796 0x18ec3fc8ae50f2e 0x236c1f083dd177a) (w 0x1b4400f897b057a 0x19c44c0432b8d8e 0x25fc4ac83290656 0xcce36989710d8e)) (q (w 0x183c296869711c5 0xe641b182570dfe 0xca41954257873a 0x25c419982571302) (w 0x1b1c369897712fe 0xca636689590da2 0x104c195c2110ab1 0x96c12981e71dea)))) (q (q (q (w 0x1eac54083f31ce2 0x25fc4b888850f5a 0x25e42e686c70da6 0x242c19486cd0646) (w 0x21140e68a3884a7 0x22d404189750942 0x2f424989ef091a 0x1c82041c3dd07b6)) (q (w 0x2cc431086390f8a 0xf841ee80830f66 0xecc129408392de 0x94e8528978839b) (w 0xbf44b9844b0b9a 0x2f43d98ab71662 0x25041f083dd07b6 0xc8c1db88b48647))) (q (q (w 0x242c0e681770d9a 0x32bc04189808647 0x242c15e81cd1282 0x39c2041c01f12f6) (w 0x1eac3c083f3047e 0x26943d685cd1302 0x256415e808312f2 0x1b34363897f0646)) (q (w 0x242c00f897b02ee 0x2cc24481cd1282 0x14e401c8ac68107 0x1b3436981e312e2) (w 0x25bc0e6818502ee 0xec12940b38106 0x2b1c0d680770b9a 0x14e44ba886b02a2)))))) (q (q (q (q (q (w 0x25c4206853d1a5a 0x1b3436386d312fe 0x242c1f083dd02ee 0x20c4b781cd1282) (w 0x2b1a01dc0b3116a 0x2c9a041c5cd10a2 0x2ce11b845312d2 0x736050840f1449)) (q (w 0x25ba129c26316d1 0x4043da8a5b13de 0x29cc0a187cb00ee 0x250445a81af05fa) (w 0xf6c1dc83b5077a 0x7c4bd83df07ba 0x25fc36889770076 0x98e36989710d8e))) (q (q (w 0xe6c17ecd9d16c5 0x25ba191cbd31a5a 0xef40d783230e9e 0x25ec1ee83db076a) (w 0x1b444bb803b003e 0x25cc11b86c712fe 0x1b34369897104c6 0x17341dc844a803f)) (q (w 0x25c400f82be8077 0x7e36386d312fe 0x295a0d7c58f192d 0xb9c231426389de) (w 0xc8e2ba8f6c857f 0xca634d8d251a59 0x2b3a199cb5d1511 0x14dc512434980ee)))) (q (q (q (w 0x7c493437d881a 0x2a543558432803f 0x39c4325845d15ce 0xdb4192862d0f32) (w 0xc5c35089070632 0x2c004879d0462 0xc662ac85cd005a 0x3fcc7f18dad1f51)) (q (w 0x7443518ee11552 0x264417082f70776 0x19fc404827507ae 0x39c42648d0f08a2) (w 0x10455783f3107a 0x138442d84fb06fa 0xb43ce82310632 0x84c004800b0b9a))) (q (q (w 0x1b8421742758ab2 0x1e742e6827505ef 0x20f4651800c84eb 0xdf40208aaf08da) (w 0x269418c885b09f6 0x1734005802d04ea 0x9d62ac879d0462 0xa8c18cce7109c9)) (q (w 0x9d42e68e3b0ab2 0xdb62788a5684eb 0x139218cc5cd0631 0x2a54548438f8c9a) (w 0xe762968ed88737 0xe3c37d8c4107da 0x35a21d6c5cd04ea 0x1b1c1b743d7880a))))) (q (q (q (q (w 0x1b7c73543db831e 0x1d0c39f881f0f1a 0x17e4770869f07b6 0xef408981d10682) (w 0x2fb40cf83af1bda 0x3eb41b9836507a2 0x2cb42e386a10d46 0x426c38186e508da)) (q (w 0xf5c62086b3075a 0x1bec3d7805b0736 0xc6413a85cd071e 0x14f437088a68227) (w 0x17341ce83170eea 0xfb41c7c11304ea 0x9d42e683d71882 0xe6e2e688510f5e))) (q (q (w 0xbec2e681fb1a45 0xe3e42d838e873b 0x3a4411582971a45 0xfb467a842d10ee) (w 0x18ac08982750b9a 0x8ae42d83190736 0x67c770810b1461 0xa9411385c7032a)) (q (w 0x11f4240823f0402 0x2b2c03b840d07e6 0x18ac13a822b071e 0xa5e42d83190736) (w 0xa960fd860f0d7d 0x17c415283c51829 0x34a42068297104a 0x216c11583f3071e)))) (q (q (q (w 0xc64089839b04f2 0x632089c5cd04ea 0x386a115c087027e 0x2d7a13ac01f0206) (w 0x10419442799422 0xa96371867e852f 0x63218ccc830315 0x43047b5438f940e)) (q (w 0x3c7a1cdcc8b08a6 0x6ae0d587c913f2 0x5921d6c4f51c85 0x38720b2c56b1bce) (w 0x2ec40c543d7898e 0x210c0d488b287b7 0x15120d4c75310d2 0x286463243dd8d56))) (q (q (w 0xf8615e8a6087bf 0xf8e30a899f11c5 0x34bc1e58b1910cd 0xf965af87dd0f2e) (w 0x13921f3cbab16d1 0x32da1fcc5cd17b6 0x19343d784490e42 0xfe627283f90226)) (q (w 0x3f8c6f985751fe5 0x8a437943fd9556 0x351433f42298c92 0x8a41fe819f088a) (w 0x19243d78a91087a 0x44c2e68e71107a 0x1c0c1b28b248453 0xbdc41e82290c8e))))))) (q (q (q (q (q (q (w 0x8442708237023e 0x156429a8e71004a 0x216c2728dff0f3a 0x104c016859b155e) (w 0x1dd2012c5cd0016 0xb62e684f710a2 0x47e17d861b0739 0x47c3de81fb1fd5)) (q (w 0x13941f68e7104b2 0x9401681f50b9a 0x19240fa84772066 0x9401684e50b9a) (w 0xb40f3805b0f5e 0x17342728e71004a 0x38ec296890680b7 0x94007825904b6))) (q (q (w 0x47e2e684e51ce2 0xa8c10a81f918e1 0x64c3508a4d05ca 0x47c0f384f71502) (w 0x1394738802500b6 0x230a02dc3f90b9a 0x7243bf411f8776 0x268436989368327)) (q (w 0x63c746818a83cf 0x2df45f14215803e 0x328a114c6390df2 0xfda12dccb917d6) (w 0x1c02342a3803e 0x1b3c36486d11112 0x1e7429986a086cb 0x31621cec05b0b9a)))) (q (q (q (w 0x104c2ac43f79452 0x1792012c025005e 0xe541cf89671f3e 0x25ac802402f86e6) (w 0x2bb45a743958082 0x24dc017839487f3 0xfe408d88c310f6 0x9400484130052)) (q (w 0xecc4d187e6805f 0x22841dc8e3f044e 0x24dc165814510a6 0x5164c788c310f6) (w 0x14f44df81ad16bd 0x51439f87d3200a 0x230c1fc802f13ca 0x404014811b10f6))) (q (q (w 0x9420980091362 0x21ec1dd87ea8053 0x37ca017c5751be6 0x2cec6428fff145e) (w 0x279480289b10d36 0xa429a84e1005e 0x276c4d8843f0826 0xbe2448041004a)) (q (w 0x26fc0a2c53d2009 0x205a017c02f0597 0xecc43d89670876 0x28404f82271186) (w 0x263c52d8ab100ee 0xa429a84eb005e 0x2792014c413126e 0x1fbc23b8b5f0dca))))) (q (q (q (q (w 0x2cfc39f86bd0fa6 0x268c461881714a2 0xecc01c807712ce 0x26fc2068e5102a2) (w 0x21ec29c8d2d0a7e 0x2d7c4f2402f926e 0xdcc3e9900512d6 0x21ec3f381ab0e7e)) (q (w 0xeec46181b3126e 0x26c411384890082 0x20421cac967137e 0x40bc18743fd881a) (w 0x1a24279440b968e 0xbfc1c18ce90d46 0x594593856f13ca 0x102c5cb8d2d089a))) (q (q (w 0x3b407580e5001e 0x26fc0d3816112a2 0x56c46181531142 0x4124365830e81d7) (w 0xd92075c0eb1342 0x3c00589d30b9e 0x230c083893682c3 0x32b4509436582b6)) (q (w 0x16e42b7900f0b02 0x1cfc25284a30fa6 0x263c1b2818b17c2 0x2e5c1fa81611242) (w 0x272447a80cb0a6a 0x69c07680e5025a 0x56c46181531142 0xb2c2d980eb003e)))) (q (q (q (w 0x24dc36989a110f6 0x1b4c74d89a081cb 0x2b8c27c8937200a 0x46402d40e581ca) (w 0x15d45378d3681d7 0x13dc5e9910281db 0x79a0a9c1e715c6 0xd20a9c1530232)) (q (w 0x79c08c819d033e 0xd20b0c9370292 0xedc4b388a1036e 0x43c20d3c87b126e) (w 0xedc03d803517ce 0xef40a980a7126e 0x69c0b0800f0016 0x14f44d040a7a176))) (q (q (w 0x54e49b86d3200a 0x5864a8889519d5 0x69e5b4859d0b8d 0xb2e0c5822b04e9) (w 0xdcc1d485e512cd 0x2d7c2b789e512d6 0x1cfc45087d30b72 0x6b4083818b1746)) (q (w 0x24dc802836590f6 0x29c46180e51362 0x2912072c153137e 0x7c3894153803e) (w 0x105e00f87148817 0x1c22211c01f0f41 0x7c6dc4425803e 0x81600f82048857)))))) (q (q (q (q (q (w 0x3d1a216c01f1d85 0x7c7a44433803e 0x10ee00f865e8873 0xa32042c01f0109) (w 0x7c2da428d803e 0x113e00f88e8888b 0x332228c01f11f1 0x7c2bc40cd803e)) (q (w 0x118e00f8de888b7 0x15ca235c01f1989 0x7c14f446d803e 0xa7e2a78394803f) (w 0xecc14f802f131d 0x440c2a785b30052 0x472014c3b903ce 0xfc0c5402f801e))) (q (q (w 0x1d2439a80cd14a2 0x16e419f87dd0f2e 0x15bc696893710f6 0x247c2b48b630202) (w 0x6cc11b88f51392 0x4a40b685b8807f 0x1d0c39f87310fa6 0xcf408385e51a8e)) (q (w 0x228443d81298366 0x259c01f812d02b2 0x47c49b89bf0766 0x734113403f828a) (w 0x26fc0149004823f 0xa601f89b1028a 0xca01fc09d0fbd 0x16cc28540338772)))) (q (q (q (w 0x4260d68108828b 0x10a20b6c1b1122d 0x101437741b188aa 0x255c1d3894e8367) (w 0x11a0e6c93f12a2 0x389438141e78d96 0x2a8c2748acb165a 0x55c1dc89f3164e)) (q (w 0x11545a78057076a 0x3f5214fc09d0012 0xcfe04e8455169e 0x85c33186750555) (w 0x129c17d81fb03fa 0x11ec2e785b10c66 0xcfc505844b0b0e 0x2402b8157053e))) (q (q (w 0xee424d89f3001e 0x10a404e8455169e 0x1eda10bc09d08aa 0x1b2c14fc4ef16ba) (w 0x35c441f42ab81ea 0x2a8485f8936867f 0x3d43698a9d133a 0x248c19f893c872b)) (q (w 0xcfe49b8935124a 0x12841558a290729 0x115404e82170936 0x58c0ab815d01de) (w 0x393c03942ab876a 0x27cc1558b1d053e 0x27410b870b0936 0x209a155c4550012))))) (q (q (q (q (w 0x994487407380e6 0x2a8c0398c9708fa 0x126c4f982ab164e 0x28ec10b8455013a) (w 0x26b2039c21701ea 0x1c2c07a80730d96 0x2402b8455013a 0x115404e8429042e)) (q (w 0x26c0488ce480e7 0x145c6f842178362 0x6a42b3817b0756 0x12404884550b1a) (w 0x85c0cf81b10136 0x6c404d8091036a 0x161c54381b28093 0x16340da41b380e6))) (q (q (w 0x171c2748a94836b 0x12410b81b50ace 0x26c0488455033e 0x6cc77140498362) (w 0x2d840d8809b0eaa 0x11543aa8587150e 0x11547ea86ac8367 0x6d622a856b0666)) (q (w 0x248a002c4b30009 0x15b2055c83f0156 0x24da10bc4550242 0x120469c8835000a) (w 0xfcc497883f126a 0x29424a84050da6 0x2440398227042e 0x3d40d980490362)))) (q (q (q (w 0x144c0da800f09fa 0x2a7c22a856d0ad6 0x160da81b10136 0x13f400289ad0241) (w 0x6c402981b50ada 0x1a002c455001e 0x13146b985d102ee 0x126002816300a2)) (q (w 0x243858fd50895 0x140b1805108aa 0x3b8a024c0490b9e 0x173c029cfd50896) (w 0x2a5448780aa814b 0xa7c3498acb163a 0x1cc1138a3d0da6 0x27cc0ae816302ae))) (q (q (w 0x1445a780f50936 0x1402b8455135a 0x2d3c07a86cb0092 0x115400280510092) (w 0x147b19042800b 0x1266f3800503d6 0xac2028c2370ad1 0x15e25c86491da2)) (q (w 0x178c2f088970525 0x7a039d03f0cde 0x16e42de8017027e 0x29ac095818b14a2) (w 0x41c0d687330e36 0x24b41f28924802f 0x12200fc93d0382 0x241a055cf6b08a6))))))))) (q (q (q (q (q (q (q (q (w 0x374431641218b9a 0x4fe255825c8257 0x55e2ba8a751469 0x11b20b1c7d30601) (w 0xb747db41b1851a 0x6d622787dc8367 0x85e4af8141127d 0x9960d681e30381)) (q (w 0x1a0c70e82b70191 0x3b7c03682d3051b 0xa4e0cf8ce506a2 0xa7e17282f509e5) (w 0x37ec1178e5f0029 0xa7c74082d90192 0x1bc33d80fd09ee 0x40743668d2d0976))) (q (q (w 0x3b2c1d980750526 0x16cc0e0819f19ca 0x3261db8265035a 0x185c77981c31455) (w 0x204c1b383ed1192 0x3a0476e8edf1a5a 0x2f5c36688c3055a 0x70476e83d90e1a)) (q (w 0x29941d980750192 0x3b7c0cf85b31d96 0x3f61db8265035a 0x1bc42e48c991051) (w 0x433c351844b079e 0x230c41782450dd2 0x4c4608ea10c1e 0x29a41f48ff502ee)))) (q (q (q (w 0x3f416c83d906e6 0x22dc0e083c11dbe 0x29941d980750192 0xedc2d98ce51d96) (w 0x1d60d6819f04ca 0x14e465283cf0081 0xe9403686cd01fb 0x3394765807503fa)) (q (w 0x67c13280c9076e 0xf6203ac5b30382 0xe8a064c2d906a2 0x302c57782db0b92) (w 0x5d443c863b048a 0x220443d86170aea 0x1c342fc853f055a 0xd9c43383d91026))) (q (q (w 0x7ec1d9834f0742 0x3b2c1f48871033e 0x89c2d980750046 0x21b404188788387) (w 0x16dc28684ab048a 0x5dc30786e90d46 0x1f544338351044e 0x7ec127887a83f7)) (q (w 0x22040a08575047a 0xecc1b983a910ce 0x392c16c83510192 0x7040cf83b50386) (w 0xfa442e8ce510e2 0x16cc03a80231d96 0x28a418190068387 0x1b429c80fd194a))))) (q (q (q (q (w 0xfa40e181fd074a 0x16cc6728023033e 0x702011c0751d96 0xedc03a80231062) (w 0x1d615c88728047 0x70e1ec901d2095 0x1b4366828d01f9 0x70c1a783cd18d6)) (q (w 0x704011819f1556 0x7ee1a88aaa8387 0xd7c19781870529 0x20cc3b7871d0ef6) (w 0x183c37486a30de2 0x704352842721b2 0x67c1ec8373117a 0x2aac4e289bd048a))) (q (q (w 0xe4c1ec89490752 0xedc011819f03f6 0x61e0e183b5044e 0x38b2117c60f0739) (w 0x9402d822f1e46 0xedc55590d9119a 0x67c1ec83a90046 0x70c0fd81870386)) (q (w 0x408a0c3ce3f0046 0x34ca0e1c36702ea 0x1dbc2e482910746 0x19ac122880d15de) (w 0x17e430b89bd084e 0xd9c0e188130a7e 0xe8411389bf069e 0xecc3668aab1292)))) (q (q (q (w 0xb641698e3f18d6 0x7040c382ad05be 0x61e1da83b70046 0x3ea20e1c5cd1a45) (w 0xedc14c8e450342 0x14f40c3802300ea 0x61e1db81870532 0x14f43639051118d)) (q (w 0x1d41db818719ca 0x1ea011c1c10046 0x61e0e080758a7a 0x1dbc38e8759051d) (w 0x3c0c15e855b0f9e 0x9140e289a9137e 0xdcc338896c8343 0x2cac1af850703c6))) (q (q (w 0x41f43e787cb0e3a 0x6844ad896712be 0xd6400982450046 0x89c0c380670c86) (w 0xef40cc8dab0382 0x13840c28023025a 0x14d411b83bb00b6 0x19e1f4811b0826)) (q (w 0x70464f853d03c5 0x67c033819d0126 0x19e08d81850046 0x19c1dd81770381) (w 0x3bc71f81a880cf 0x19c0c3c0231346 0x4640ad83ac80cf 0x3b6c0dd88d88343)))))) (q (q (q (q (q (w 0x14dc5b4805f13d2 0x8c5ca81a100ce 0x1f840db82b88377 0x6ec0ae814f0c6e) (w 0x6de0d080670046 0x6de0db83e9046d 0x8c475827b11b1 0x61c0db81a100ce)) (q (w 0x3474218835a8377 0x1940e086cd00a2 0x8c0dd8c9f011e 0xfec0c381b7033e) (w 0x6ee0c381b70046 0x5740a78043161d 0x61c0d081b70376 0xfea021c0670046))) (q (q (w 0x14e403d41b78046 0x5144d941bb8382 0x23620e2c0231c72 0x5da0fdc8e7028a) (w 0x19f2117c1c10582 0x8bc0e28a2900d2 0x8d401b40698086 0x182a01bc0c1018a)) (q (w 0x11ec01b40c18296 0x10413e85a7152e 0x71404780650182 0x3aa0a5c067033e) (w 0x1bfa0e2cc8d0d9a 0x121c14183b115ba 0x3845a28ce1038a 0x5fc0bd832101c6)))) (q (q (q (w 0xdc46c81990cee 0x8c0cf8e3d028a 0x52c03581c100ce 0xfb402181bb00d2) (w 0x7ea0bfc1b700de 0x1ac02180670046 0x1bfc417896c8333 0x32dc070835912b6)) (q (w 0xdcc6788e3d028a 0x13dc39c83bd02f6 0x6640a480df014e 0x11cc371847d07d2) (w 0x67c037817f08f6 0x1a40a5806b0046 0x5160db80430376 0xfcc5cb86cd09ed))) (q (q (w 0x2e5c1f9417f8382 0x8c0bf81fa8333 0x52c035804300ce 0x6dc02181bb00d2) (w 0x6ec0bf4069828a 0x1a4033806b11d6 0x3e0c6574145836e 0x1bfc4de89c50322)) (q (w 0x32dc02d832101c2 0x13dc39c80df02f6 0x51403786cd0082 0x1ac11788eb0292) (w 0x25240e0804300ce 0xef4113802312c2 0x19e0cf81b700d2 0x30433b867b0cf9))))) (q (q (q (q (w 0x1a403383690336 0x10c0cf81c10376 0x1d40118c9f036e 0xaf465740438382) (w 0x8c71f80ee80cf 0x10c01181a90086 0x8e02180231346 0x89a021c6ab09e5)) (q (w 0xeec0c340698132 0x368c48140238046 0xaf425588e714fa 0x112c02081f703e6) (w 0x1ec00986cd0fbe 0x7ac46a88d10046 0x23641de822711be 0x394400a406b876e))) (q (q (w 0x23ac46a81eb00d6 0x1ae1de83bb11a2 0x440a03ac64d0dc9 0xab415e80c5099a) (w 0x34b40378075003e 0x7e49289d71faa 0x10fc02e857b1279 0x7c5fd89350b9e)) (q (w 0x439c4eb89250082 0x5486c889b1faa 0xef411383b70776 0x6740a7812d1b56) (w 0x7e04981c90236 0xc041b98409126d 0x29e438e87d306be 0x15d42ad893d0f9e)))) (q (q (q (w 0x2fec49a8bd9087e 0x24a401284e10a22 0x7429a892d125e 0x8c00f8413006a) (w 0x36ac1de82270776 0x46c0ce814f025a 0x7e03580930392 0x255c0cb832912a1)) (q (w 0x14d42708bd90aea 0x71c36684130082 0x234c08d80231ff2 0x251c4a189231296) (w 0x53c00f893f1292 0x46c6d5819d025a 0x7240b4806b0126 0xef411383b70776))) (q (q (w 0x11744e08fb2803f 0x1bc240817a80d7 0xa94340843707e6 0xc540bc407b8dc6) (w 0x66403d806f0712 0x1de416e815480f7 0x3ec67086e3177e 0x604340409381f2)) (q (w 0x5f40bd803d016a 0x2dc03d85190a36 0xeec0e4809301e2 0xf608c81490326) (w 0x1ee4a180351251 0x25144a48035125d 0x8c29a83f500f6 0x24d46588d7a80f7))))))) (q (q (q (q (q (q (w 0x368c40283f3127a 0x382c494853f057a 0x2494491892d125e 0x38c36681bd00d6) (w 0x8c03d84f709da 0xef411383b70776 0x1dc0a481c90342 0x7c08c8193012e)) (q (w 0x1ee366801c80d7 0xf45a2409389ee 0x25c03580a70126 0x7e00f81190326) (w 0x184a01bc35b006d 0x72401b81c916ba 0x7c032808f0012 0x1e8c28b80c0803f))) (q (q (w 0x10446d440378392 0x19ca004c009012a 0xf68708879035a 0x2a247dd84770dc9) (w 0x16f42b784a10c6a 0x63c39f87d30b72 0x174c01c88c1020e 0x14e40a88ac700ee)) (q (w 0x24d401e840d1a5a 0x26744e883b510f2 0x89c01e88ca80cb 0x41c032898d076a) (w 0x1b6a01ec879126a 0x19ca032c9350026 0xf603289db007a 0x83c1134065a196)))) (q (q (q (w 0x1d2439a80cc80d7 0x2f843ee813d0f2e 0x45c5af408f8b7a 0x29e2e6825a8127) (w 0x2d60c282550001 0x26f2058c4490161 0x102c3ad403d807a 0x30650489a8816f)) (q (w 0xa52062c6070909 0x3002066c1df03ba 0x24bc491888b0aee 0x37e02386d31cee) (w 0x162070c3ed0829 0x2f242d740e3822a 0x3c6369883f095a 0x12b407cc5291271))) (q (q (w 0x3ee08a883f04e6 0x15dc1bc812310c9 0x2aa47d48ff91276 0x534496814d1556) (w 0x12841fa8bde822f 0x370c1668fb7158a 0x86421f8a7b144e 0x122405390cb1556)) (q (w 0xdec1918aaa8247 0x4f6554893b1fe6 0x6f408b81231ff2 0x6141df4117829a) (w 0x3e644a74117822e 0x1b1420041239292 0x61408b802316b6 0xb4456141179fc6))))) (q (q (q (q (w 0xac3228b6903ae 0x13541834145947a 0xac21f883f1f52 0x2aa47f990cb00f2) (w 0x5040898185028a 0x89c62490ca828b 0x17740a68ff9028a 0x51608b81bd0226)) (q (w 0x13542e385a10a95 0x5140cf84e301de 0x45c0c281bd0226 0x16c02341179fc6) (w 0x2f820a2c101022a 0x2a620a4c9c30c3e 0xa0c5c14117822e 0x12e458e804b150a))) (q (q (w 0x5a60f28e4c8297 0x40e20bcc8491799 0x2b140a5849d0542 0x103418f847105ce) (w 0x45c0c283bf147a 0x1794436414b837a 0x5f665b8ba482f7 0x4045f08ead1389)) (q (w 0x2c74275834117a6 0x504173817d0942 0xd04156838e82ff 0x130c1be903900ee) (w 0x2aa40a082e702fe 0x45c0a581bd1ff2 0x28f208bcfe3147a 0x45e08b814b8046)))) (q (q (q (w 0x2b6c3cd841f1219 0x1d141c7837706ea 0xb242578abf13fe 0x5041b78857146a) (w 0x1dc5e5417f91fa 0x270c42b8ad90966 0x64e2068252830f 0x2aaa0cbc1172009)) (q (w 0x6667fc814117c2 0x139c6368a7902c5 0x15c404384170f82 0x277421f910711fe) (w 0x6640a28111021a 0x12ac51d88fd1276 0x3fe40a08a991556 0x58e0a08be0821b))) (q (q (w 0xfd453c8a170a69 0x10fc180874f0fa6 0x58c080805b126a 0x3fe4255810d0d8e) (w 0x3f8c5558a99147a 0x2292086c197037a 0x1e3471f8341034a 0x21fa0ccca3d0e7e)) (q (w 0x24ec0bf81990a42 0x360c18c417f9532 0x3420cdc3790282 0x1f046368c310a0a) (w 0x1e34124841714f2 0x69431f8103020a 0x50421f834110ca 0x66c015888b119e)))))) (q (q (q (q (q (w 0x5fc363802b1116 0x3f8c54c8a3b1ff2 0x65c08681132196 0x1e62068c1bd0bba) (w 0xbc1fc410d8c72 0x2604c800914b6 0x1dc41f84b31795 0x40140c38ad90d8e)) (q (w 0x24ea017caab1a72 0x5f425086dd0292 0x2aac0178009044e 0x28f469c9005030a) (w 0xf1a017cfe30282 0x3fcc23b878d1702 0x215454490a70e7e 0x1dc1a08a95146a))) (q (q (w 0xbc1be853716d2 0x3fe469c88110b9a 0x6f408b8fe3147a 0x28401f402f81a2) (w 0xbe0178aa8807f 0x8c5ad86c50449 0x118a017c02f030a 0x28f2050c3430e2e)) (q (w 0x6f42e6802f0896 0x13bc187812081a3 0x35fa08bc5cd0d5e 0x125a0a4c587150e) (w 0x8320bfc4050982 0x1fcc58240b7816e 0x1274100862700ee 0x266c25f85f5087a)))) (q (q (q (w 0x24ea0cbc4050c12 0xde44fb419b829a 0x24ec4aa88a5025e 0x2ecc1f6854c8343) (w 0x2cf20d6c23713da 0x3aa44f587d506f6 0x6840d6856f0b2e 0x27744e18955147a)) (q (w 0xbc0cd89e31326 0x3440c28401037a 0x4bc094887e8337 0x1f743cb8e6a8253) (w 0x24ea0d0c56f0b72 0x2b4c56041298252 0x218409687e317c2 0x404002859720f2))) (q (q (w 0x62a0d6c23717a6 0x14409681b7869a 0x6b44f5837b0342 0x28f411b8bd30202) (w 0x66c09488a51276 0x61420089551386 0x2eca094c02f037a 0x1b1c003419b9546)) (q (w 0x446088818e8343 0x23d20d0c1a11479 0x28f20d6c1dd12ba 0x7160a681bb800e) (w 0x1c04445869d1229 0x2c2a0fdc37306f2 0x24845f081eb0942 0x4a2100c101025a))))) (q (q (q (q (w 0x4a601781bd0342 0xb444fd8ac30335 0x4a4554419b877e 0xbc0de81c48253) (w 0x66434f818a841f 0x10f40968c7510ae 0x1c02f8a0b00a2 0x28f47fc81a1200a)) (q (w 0xbc0de81291532 0x1a4a0cccaa9041e 0x428450540998132 0x6f451e820f80be) (w 0x52c0cc8129005e 0x4a62bb8508805f 0x50422289ab0e21 0x6662238c248297))) (q (q (w 0x7442658b7f0a91 0x24ba0e8c5a11c7e 0x2ae41f942258056 0x100c443422f9452) (w 0x173c3be8b1d1d66 0x1a742038886846b 0x7a6350831703d2 0x93e4f1813f1385)) (q (w 0x275a129c9f91e35 0x1f4c5af402f805e 0xc446778ba684b7 0xcc11342658aea) (w 0x9ee3248d2c8067 0x265442c90251001 0xa74170427d938a 0xa0e13f8bbf15aa)))) (q (q (q (w 0x2efc0d982d11df9 0x30c5c48b74851b 0x57c272428f95be 0xa460ba85cd02bf) (w 0x8cc1868b8f1509 0x9fc5df8fcb0506 0x110a119c60711c6 0x8cc26e89fd0862)) (q (w 0x30c56b42838d36 0x291c0c1878f15be 0xc6c3748337063a 0xa3c113418385ea) (w 0x6440aa8ca50b52 0x31dc13f81db0306 0x18e45df82ad1b26 0xa4460483f1106a))) (q (q (w 0x61413e86070506 0x253a0c1c02f0506 0x21044a38943086a 0x18bc3cb82ad1a76) (w 0x9f450783f30fba 0x128426e884d1aa6 0xa440c282830306 0xefa0c1c02f00f6)) (q (w 0xbc0c28bbf05a2 0x2c5c341918306 0x76e37f8807015e 0x55406f831b0175) (w 0x176c30382d705ba 0x146428e851103b6 0x64437186ab0a72 0xbc03d82910306)))))))) (q (q (q (q (q (w 0x1dbc066844e8177 0x24b40ab892282ab 0x16e20c1c93d04e6 0xb1c1e5419188da) (w 0x9f619c814a83b7 0x5ea147cd8f1285 0x5ee020896b06e6 0x5ec149c6d3008d)) (q (w 0xa3c0a083650956 0x21ca0bdceef0b82 0x24bc14083730bca 0x5c3fb42818182) (w 0x219c2e48621067a 0x104390805d0c72 0x10fc49188d31296 0x253c14989471286))) (q (q (w 0x1c5c3b242999246 0x77c13383051262 0xd7c1ae8223065a 0x1e5c38e83c9078e) (w 0xdcc5078be10fba 0x1b5c291804112d6 0x14a45598af284cf 0x283c5f086d30fa6)) (q (w 0xa640a08267008e 0xdcc41c8f1e84cf 0x39dc020896b10e2 0xa040bd8267125a) (w 0x2f520bdc5dd134a 0x2804245832d0f8e 0x12ac4f2834d146e 0x29dc69b42678282)))) (q (q (q (w 0x28040a2832d2036 0x26541bd8141069a 0x170414782671a7e 0xcec0ed42679dde) (w 0x7c40f68dee83b7 0x36cc21584250fda 0x22c08841ed8276 0x48c0a28d008223)) (q (w 0x8ac0ed811103da 0x1d2453c8adb1056 0x1f4c3eb87d50f2e 0x248c2ba85bb0fba) (w 0x234c4ab894312a2 0x24d2091c5dd1296 0x15d4541804700b6 0x24dc080837b04aa))) (q (q (w 0x614074893d1252 0xcb418840e98282 0x43140b140ed81da 0x1b5c09180e901da) (w 0x1a82074c17b04ce 0x9644738e2d09ee 0x943d583f31ce2 0x3b62e687ad00b6)) (q (w 0x1d2469b811104f9 0x6dc50787dd0f2e 0x18ec47782c70586 0x1d9c11380ed135e) (w 0xdec4d888e5005e 0x39dc4968c35128e 0x99c0748985136e 0xbc05d807b02f6))))) (w 0x1d3 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,58034269075629479643529248),(1,1013412181276549174),(2,14698537099),(3,120410952581174),(4,4746655841447030926193631587188881),(6,98967590600871),(8,708167596529302768272017711126),(9,16173719607),(10,15435522103),(11,8701401337294232373236341236031513),(12,12953460790),(14,942134),(15,1008924524702572689),(16,62871522110316105037914252),(17,1761313),(18,1058472920454586482),(19,9335174030111171895410),(20,1080982120619196528),(21,15100780598),(22,76171477279255118398775410),(23,136352328269855),(24,14161666199),(25,132505043869742),(26,87415134281760),(27,8117517739375289573515),(28,69823841872944780985753714),(29,8671010166568364925042),(30,1121524965109669994),(31,8855369496720516964464),(32,995415378846400626),(33,1121513419297931378),(34,9187564043225508806832),(35,14362820694),(36,8670960626971927199878),(37,16980254908),(38,8523364152535823220878),(39,547216649050131726051156869168),(40,990912328974418034),(41,126459005591738),(43,1085496716705767610),(44,986350994181054487),(45,1058472920454709362),(46,76473745587108479151587442),(47,123709890978007),(48,9887873682463994781706),(49,9187564043224904753297),(50,128655813328993),(51,37783101309038718284652591),(52,113809185431598),(53,1121523314097201198),(56,1884385),(57,34155954793723862473629710),(58,9335174026811630264434),(60,309517350985362219609727647761),(61,115),(62,279794095989244148338743451662),(64,1843404),(65,8671010164368804790386),(66,14942074387581001416719),(71,136129065280577995821271562776847566708758),(73,37782510941170765541081120),(74,1040445877024596103),(76,8523382166934332498065),(80,3925101312742167678799194081404364583195639833),(82,128658297282746),(83,76473450479741743960539250),(84,869298094524858422),(85,1058466873409667279),(86,14508844018487257410486286),(87,1139544860908740754),(88,75264672234066509316030578),(89,9335110967620418527346),(90,58033051464419825246535711),(91,252556089988697558548417167366),(93,40047679164302065865037831706555711519),(94,12322780866295170981919),(95,9298276029017134923869),(96,8265123232001669980187),(97,1135012671697158205),(98,9187564043225038971025),(99,75264155630644207077425206),(100,9187347846800874930321),(102,166029410197518),(104,9150643533478849101855),(106,69823841890960828628459634),(108,52174511276858908223245567086349860904),(109,12987503185538090393632),(111,67707889642707956455964703),(112,963883583713894534),(113,986350996395646999),(114,1080944732324888602),(116,38386002177844787696795793474233565215),(117,8671010164365583343730),(119,105563720744993),(120,43524908566333550380703766),(121,264946674421302480245042307089),(122,1753174),(123,15436316700),(124,29319661219454985995214862),(125,510074821094143006808819884055),(126,5050852367792775145742093876559986),(127,53497365846896096621805582),(132,29319661219454987001913369),(133,14362591255),(134,1058472917434515565),(137,1058472921126355058),(139,8671010166568230797426),(143,968390482009841710),(144,8671010161618616205426),(146,37783101309056310470508573),(147,3624255518),(148,29319808766378283138105373),(149,1058456975187476648),(158,623996741465653851740063580192),(159,542281209981927381692559122446),(161,27506087995559712257204246),(162,71032915135853724371771415),(163,10552654589741339967579),(164,8523409193480704614602),(165,4421711386238358975924283461820422),(166,136355616604215),(168,113813212414094),(169,264949393471234821048244518918),(170,1072086299564922611997035716622),(171,309514329630138465305336471566),(175,8892389116449197031538),(176,4868318102953192130084776423186457),(178,66499000662538279307149450),(179,4462669911486872350414054800588938),(180,69823804979453880693768326),(181,1017933926738837618),(182,34156139337708199907377169),(185,58034269075629479643316253),(186,1121525515335147634),(187,15436562487),(188,8634071641874446803142),(189,2821383228733102746942829263496814415482978335),(190,614088990169400760388227301583),(191,1040445326933696657),(192,73753072219680453824766066),(193,41875103942605962609910282790969278495),(195,337599989369216821473234320893567339585562),(200,117278791460860216629329952),(201,1058472921126330575),(203,4888632705347529655972022144327722),(204,626471413208890030132980998347),(205,344405803064018587364684239058294736666769),(208,136354139676786),(209,1843315),(210,11806208973589243486237),(211,1139534415212970144),(212,105563720646689),(213,23878683284364725808521241),(214,11142914320168420458531),(215,626472924366164547869290889416),(216,16617317571327355649384538369299767306),(217,1085494517749325969),(218,7159938197743712403565036066562062),(220,123709756268701),(221,136354139619382),(222,2031731),(223,41875550224953371713215537228148113440),(224,442401),(225,8671014676762310541426),(226,1117025213437395058),(227,15436562490),(230,41875550224943700084874300167228350496),(232,9335169517713907490961),(233,9335174030110097776754),(234,1139547610023469201),(236,29319661228462737555980310),(240,18943669410329915171187442776237326350),(241,16643448862),(242,91819019944070),(243,14362820723),(244,2821381867769768285201828621824797949308256370),(245,124804368777350),(248,14905419600110310195234),(249,92918531571846),(250,9298240006262598221958),(251,99515601338502),(253,5132046383321107460431340124987446),(255,26296350451642499535708185),(256,38386063017646259282333022424557420575),(258,255045873156951779398740230154),(260,15033172055),(261,7160307139843803676287237167374396),(262,10847144912192706764806),(263,1013430327111704690),(266,1002817873374779577945752330262),(267,8043645209524696244251),(268,136354274689230),(269,131948912058425),(271,623997044324496290913711562926),(272,1621361843598065703),(274,10536878134),(275,1425454),(276,7464553207068069997414784109912143),(279,7933054828629254611086),(281,626472924403044519169104150642),(282,5132063720829772909830683879923826),(283,120410953375858),(284,9335133493863415980146),(285,614052415218981403631745884192),(286,1032479775902164654429017956383),(293,9187564039927309656240),(294,343044507442818028931646436756754576703518),(295,41210936202300602497567016657275314190),(296,1121528813467205789),(297,10588940040805330313248),(298,37782510941182860168790047),(299,76473745609623726764548210),(301,1855551772463685664),(302,542281209391555010140188172302),(303,1053937981860438154),(304,1058470171138973835),(305,1121520566727778418),(306,4198810400709563766922617561538582),(310,4685796232327918636607165634232434),(311,9298244509318241820877),(312,18943669410329915171187442776304508942),(313,927820691699654671),(314,15089589791725851959306),(315,1139547606868705363),(316,1292601819042373664),(317,1121528814273126615),(319,1121528813870252205),(321,5132066196709740773098595042852978),(322,1040455772226838663),(323,102816485367922),(325,309519165923762285324668370958),(326,9187564043226314309777),(327,8855364999164914704442),(328,1121528814138876018),(329,14362820663),(331,76473745654661374050680946),(333,71335294263840300300902575),(335,1121511768084078706),(337,2028456387322359838346022978994186),(338,1085497266796888209),(345,747788326361744865268194467854),(348,15101255704),(351,8892389116448727548018),(354,1121528813870309583),(357,8296213657101981575848109505986585),(359,8296297847301297351307029624668192),(362,792354167776081625900378226718),(369,1562808451506716714),(371,1085496718316396658),(373,11585118260682304167978),(374,1085491220019667089),(375,1013430876330533009),(376,1121528813870309552),(377,11289920815357093109778),(379,1121525515469734002),(380,8892389116448727556303),(381,102266662445202),(382,8080619772917077696646),(383,4612122900030191558685),(384,1585329197751590944),(385,8523391177432659263602),(388,1044962122311016622),(391,1058472916428152946),(392,309514329630138465305336471574),(395,134155586912370),(396,19647258430245742634549270),(399,1040453024588947570),(402,98968060395688),(403,9187564045424532250829),(404,9335174030110165229682),(405,8671010155020405497970),(408,309512515282083773737479692314),(415,5111761502068322764295470989099040),(416,16644571193),(420,43221496380180544797007894),(421,195614173428586314130256011281),(427,199567870754848),(437,4888575760105759737261836163317904),(438,1121520566324584562),(446,1040455223410811022),(455,19647110820264355939172366),(456,1085495068646301872),(459,16711991521),(461,76171182131347190535807111),(465,8523413693780991525032),(467,309519165923766780676683456544),(469,1121520016166494365),(481,1013428127551463581),(482,616562451916671906465533198450),(487,1121517817948725405),(489,2973983),(491,1085485721588998279),(493,18136064199188913963876374),(494,9187582053775727722610),(495,41875550185329618828039415127968317470),(496,279794096136885655473190256654),(497,626472924144758580237777051762),(498,56219662734997880008212512),(499,1013430876867403921),(501,9335174018563480723570),(507,1058462474557333643),(510,9150666051479267893455),(511,1085496716772851885),(516,76473450461718548955234418),(523,1841990940500246534),(529,1837523629186318408),(533,14942272545964605792262),(534,155186539809358292502740654338078587346978),(535,1121530463406276722),(537,14942425704640249831496),(540,15053106169082507141192),(541,2535581007247792759326507889188896),(549,1017933926738903154),(551,8782530966035846037480816169443342),(552,1022662088029581465168818470943),(557,14942313110800872046621),(561,123323420671525002857275424),(563,1630361895557537869),(564,195614173281016867888986054670),(565,1072086299564918101250582765585),(567,1139527816330846322),(568,1139543211507310793),(615,132506252378321),(617,1085494517279621265),(619,626471412618535671879138083004),(623,72543814313632103021019278),(629,118211795902578),(631,120410819158130),(632,117112149532786),(633,134154512908402),(635,118211661160562),(636,120410684416114),(641,282280555275775397087943393298),(643,896306371543924372040243961903),(650,124259109585010),(655,1753143),(656,86441553675610017862246425),(680,76473192207307015183794383),(686,623995533130323776481479319666),(687,121509995208846),(689,8596691698436079353873),(702,940939013525403961419945697309),(707,123709890977992),(709,1053959973031501867),(716,9335133493865563725938),(719,8634058098081557733406),(721,11843296142911737389103),(725,264946977058585738679398121486),(735,927828388281180175),(736,8855419053355559501905),(741,282280554095039643588122443794),(742,129208120270962),(743,15705358563),(745,15705333875),(746,9150593986731289845789),(749,5111783787106199814656589785342066),(754,2398346975798534291481),(758,10551830369978246414353),(765,5111761502066994175337067939487770),(769,563003284097728541),(770,13282196222757367775272),(783,1116958681976791063),(786,70730241089747271422132338),(790,1058470170803470504),(791,1121528813870227632),(792,8670987641972487217325),(794,8523382168583667310797),(807,9187564032779678744752),(811,9187564032779745624237),(813,1139547608681250930),(814,29319402852422124786892825),(816,1932106369059119136),(822,61146921975065661993044060364001869858),(824,1139547609352339570),(835,1121528813467697312),(840,134705409843314),(841,8523382166934332252302),(844,842271545871089778),(845,139104933027954),(846,139104664330354),(847,123698749366295),(848,124258908258418),(852,1945623765011095584),(853,136905641074802),(855,1017933926604423282),(858,139104932995265),(859,9335174029561348718773),(860,8486488679886492393677),(874,14352107383980324208694),(881,132505379938449),(882,1139547610761887858),(883,34153888587224431340994577),(887,7674777888649368551563),(891,9335174030106943537182),(895,1139547609016713330),(899,9335151492319476555933),(903,896344759624742151614636867626),(908,279807093454649707523289243680),(910,3547451),(912,76473745632143375913828466),(913,29319845736432572427624479),(914,3318029),(918,1753203),(923,70730462473201303516487794),(925,3416349),(927,3383583),(931,123160135123144),(932,3547423),(934,1139547610090717298),(939,3186983),(940,11584821020907001929754),(942,3350823),(945,279803768724115270662749421593),(946,15053083658781287170102),(947,34155069282441135797829663),(949,3481903),(952,123158255108126),(955,3383607),(956,1121528812594897041),(957,11585037196439035723823),(958,1139534964968824946),(963,1418702609883955260),(971,3547457),(972,1062978720179241074),(974,1058473471284658290),(978,1441288224562872352),(981,1121520566459342962),(986,3481935),(994,1139547609620996210),(996,86441110935733452277014553),(1000,1035908187906162790),(1004,3023201),(1012,118211594018951),(1018,240187873635531824351873859613),(1022,777500097263769101223275757627),(1031,8634062628076712550547),(1035,2398324453952106733582),(1036,11585118278274758623261),(1037,4766908538978287230469930816168050),(1038,8338910223695174844530),(1042,9003029041347177382002),(1043,76473745654661923538010226),(1045,3416445),(1046,9335174030110903509197),(1047,571966081251154743316013768764),(1050,1121528814205984976),(1051,986399381619105906),(1064,15168348274),(1072,990912325082046578),(1086,19647258389713345988214801),(1090,1121520564580032626),(1092,68312389324379838768627766),(1097,8671010163818982113394),(1098,8855419042361449373723),(1101,15436824666),(1102,1139547610090455154),(1105,12322785372643577421855),(1107,71032952232058840738758770),(1108,1099002568590942322),(1109,10551803340134145040398),(1110,1139547610761625714),(1122,1139534962686836850),(1128,80273610948662),(1136,1008911873942495263),(1137,1139547610493157490),(1143,34156139261156903793066016),(1144,8855491120847081283680),(1145,27808651527870649867649038),(1147,837701420219359255),(1149,1121511768487010418),(1151,24181431311140196295327758),(1152,1085496717511106767),(1155,1017928976990093426),(1161,8892375602350840471697),(1164,1044962121035858055),(1165,1040445326933483655),(1166,1950076232918024206),(1167,986406526230118514),(1186,4169401053257620783118),(1193,96718677764131256539545629),(1198,11142342363015744405542),(1201,1139534963089514610),(1205,1139547609687883890),(1230,15705227370),(1233,123158188507169),(1234,1139547610694869106),(1242,279806791223253364956077490202),(1244,1121528814138876129),(1245,990912327095312498),(1253,9187537021625127215218),(1256,15705358442),(1259,2031846),(1263,1139528917520367730),(1267,1139535512979595432),(1268,1013430876665798801),(1270,8634067138824910782578),(1272,193528878342176),(1274,16644882646),(1277,1085494517279613073),(1279,34155069282443883503108113),(1280,10551947470165694996502),(1281,1058459725644046478),(1282,626472924513724994056789401772),(1285,990912328974811250),(1286,3383599),(1287,1585320400517603359),(1288,2892063),(1290,1022612221130992629449635618845),(1292,8855148803293056737310),(1293,139104932864221),(1298,116562125701262),(1300,116562259992721),(1302,11806425149669892284448),(1304,14206428078128464511811598),(1305,1585329197751148561),(1306,10551947470165694996494),(1310,2031830),(1313,75262532168530987465097330),(1315,792349332072929257728221052976),(1319,14508844018487257410519054),(1320,10551974489564368805902),(1321,1032495794575179479080858001434),(1322,139104596893867),(1325,1040449725315334286),(1326,1139547609687761010),(1327,1139547605325471858),(1328,19647258394216945615552526),(1330,12952387614),(1331,1058466322848489614),(1333,3514721),(1334,2892097),(1337,27506087995559712257204238),(1340,3383643),(1342,76473745587108476802629746),(1343,3416379),(1344,1017931725836279922),(1348,1040449725382910154),(1349,139103322218696),(1353,19647110820272602746191886),(1355,1135030266232520905),(1356,16644685902),(1357,9335151504415446753448),(1358,14362869824),(1359,14362591262),(1360,16913186940),(1361,139103053766856),(1362,16644292638),(1363,309519467786282299260091490318),(1364,16644571200),(1365,16644833376),(1366,9187537018878160076914),(1369,3383631),(1371,3416411),(1373,76473745564587181741637746),(1374,9335106467318923386994),(1379,8523413693781327339694),(1380,14361550871),(1381,1067469673812541582),(1382,76473745582603779945537650),(1383,19647110820264355939139598),(1385,986406525491798130),(1389,3481969),(1394,3383659),(1396,777497073694557694128294322202),(1399,34156139382775536758947882),(1400,267427390867211971266286649376),(1402,13577312604387052888081),(1406,1085497266461343889),(1407,6774948801943641015287354764525582),(1408,23879015370781403396653070),(1409,12765628834750780792858),(1410,11142315338119445266446),(1412,19647258394225192691040270),(1416,37782510941167466200686609),(1417,1531950),(1418,129207314800844),(1419,9150639005139001606187),(1422,132505379938511),(1424,1058466322848465038),(1432,3416427),(1434,126456722808896),(1435,623994324019996184319509495980),(1446,13577366650333239574576),(1453,14362001441),(1454,1810641),(1455,1585335794821455904),(1457,120410617782426),(1458,309519165923789313519502458912),(1460,15101255884),(1464,16711950540),(1469,13356005721448725102634),(1471,123709823721632),(1476,3579082717203525926944),(1479,132506722214088),(1481,15200626059232449781792),(1484,648548036309671951),(1485,783705503623798799),(1486,111225787599529898595065903),(1488,927784407883046935),(1490,70730683825120790760251596),(1496,1292566082363932698),(1498,11806479192865420607517),(1502,13356005721448725102666),(1503,1121528813870252208),(1506,130868618297737561342558240),(1508,157786428801056),(1509,3579028655864109285390),(1510,8634058125577939419334),(1511,10551803340134145040406),(1513,1040449725517127830),(1514,12765709902292852490266),(1520,3579028655864109285398),(1523,136904298438801),(1524,114363102478351),(1527,1053962174002225353),(1528,563003284097794077),(1530,1058460275534569670),(1532,130306826453197),(1533,1053944571010342955),(1536,29319845736439718850330655),(1539,968389382498762887),(1542,1085491219147604103),(1543,7708172341677700124820318760296474),(1544,4169450602747650113553),(1545,71032878391039350506381512),(1547,111225344855148633803726895),(1548,1562802403186180128),(1550,8707921672960638042284),(1552,8560329705974331457736),(1553,1040455772629491847),(1554,9335151511563212128460),(1557,94904624852840169098043423),(1562,119852807479319),(1566,9298167939323516395550),(1567,23879015370789649801011222),(1569,2398346971400487747601),(1572,18943669410329915909079727572120764447),(1573,1139544861982859464),(1576,309517351944682983435171766286),(1577,15680295474736128606282),(1582,2398328957001978265617),(1583,1139514622124212257),(1584,123708816728209),(1591,15436218384),(1594,34155069322960886986653713),(1595,76171514199766513923891408),(1597,5132046386646391757549858316468368),(1598,1878069771875614780),(1602,1139544860908806301),(1603,9298240006267967611082),(1607,9187564045975429071022),(1611,76473745650166570851860680),(1613,1121523315976560841),(1614,13392845157603515949088),(1618,66498742345067554189582476),(1623,37782879758955350617096239),(1624,139103053611165),(1627,16644833485),(1636,1085495067505336465),(1638,869293696008462390),(1643,76473450488742895968469198),(1644,96718677547955176427749399),(1658,127008761258150),(1659,76473561092630749182853276),(1664,29319845686869884500394006),(1668,1085491220020101280),(1670,1013423729169260689),(1675,9298244509318241714379),(1676,1441253589946695712),(1678,121510733349021),(1682,1139544862318362829),(1683,5050916748228279694518374927654944),(1686,16711868620),(1687,37782510941170765541015584),(1688,1044962122311319758),(1691,11806479192865622130720),(1692,16644694215),(1693,11806479192865622065184),(1695,9298140911124588765262),(1696,8855364983772758269967),(1700,13024518314303406080032),(1703,4543735157975533664551676160458777),(1704,15034138829),(1705,1135039612953878729),(1709,86871553228939),(1711,1085497818096500936),(1712,1044962122311327951),(1717,8670987639222433071242),(1718,9187564043225576104141),(1724,986399382491603098),(1729,16643530809),(1730,13355924648408021327914),(1731,16175046705),(1733,10551929453568162258958),(1734,8855365002463449587776),(1736,76171514199766512648708300),(1739,139104396075212),(1741,103916332540050),(1744,4169450606599229530144),(1745,309514329630138468605683433504),(1749,968387729405624455),(1752,11806479192865420779552),(1754,117269494144196338226946082),(1758,3579078213603831447581),(1760,122105197422654854925770786),(1761,98967590600758),(1768,124806650757288),(1770,5111523776171343925250159546908719),(1773,932356186829086859),(1774,119861130453138),(1776,139102986346675),(1781,12952453150),(1785,3579082731498653696032),(1791,1040449725651345550),(1793,1121528813870096557),(1797,5866708692315268587574),(1799,10551947455322220896270),(1801,76473081472792229632860314),(1802,1884247),(1803,9298194926832661831741),(1812,19647258443765338347929626),(1814,98416425255046),(1818,37782916774041237999403034),(1821,1040455772025503878),(1823,123709487816849),(1826,15100788766),(1830,1040455773166624934),(1832,8523413693780991524998),(1834,11879440430),(1835,96718234826095207838384153),(1837,19647258394225192691089440),(1838,1121524407836917814),(1839,1044962121573064870),(1840,1139531115805270173),(1841,1121528813870399654),(1842,127007486189734),(1843,1139547610023583904),(1844,12323321301549594304543),(1849,1585335794820972573),(1851,14631485530),(1852,981886976972283931),(1853,7600923336362504347663),(1861,1139539913509134509),(1868,12322906976431257542670),(1871,71032730763038616022532234),(1872,8855491084563197567006),(1873,116010960453811),(1876,12987016787981905813536),(1880,86865781137438),(1884,106394327572154627270377504),(1887,1121516168144322706),(1890,9187577550176570228920),(1891,13355929156955920621615),(1892,9298140884736309698590),(1898,1121523315976298665),(1904,1058472916629209118),(1905,1884374),(1906,8634058125027780444298),(1910,8855148803289835233310),(1911,1080977166776803382),(1912,226505905635360),(1913,1040418382992457758),(1918,9187564043226314031272),(1924,225322920576877649162462814222),(1925,1035926881885814886),(1931,1121528812259319953),(1933,11806425149670160719904),(1934,139103322218711),(1935,11806208974138932191257),(1939,23878056036510077672480790),(1947,27808651491857247890653210),(1950,10551749296938616569873),(1957,1058470171944280203),(1958,222109000056931),(1959,10551893420373096783894),(1967,1139539912234213546),(1973,1058466322915647623),(1978,1121530463808970936),(1983,1085497267669303441),(1991,23878683284360327426474001),(1992,13356510121307851415599),(1994,279807093454708262015361998880),(1997,76170370064718250629636177),(2004,16644276252),(2010,23878388113937700028153887),(2016,5050916749743348250800121921994896),(2017,9335110971468507898056),(2020,8043645193034236928064),(2022,32342344752912628957028366),(2023,12765628834200420605963),(2026,1884275),(2033,16644784218),(2034,10551974491763392094230),(2040,8855491099955487432747),(2041,16913465468),(2042,15771877406),(2043,136351924568119),(2044,16644522042),(2050,16644964464),(2051,1884184),(2052,76471642491624498616574016),(2054,9150566947541339070491),(2056,138553901891708),(2069,9298212957725321977899),(2072,123154966519841),(2073,1058470170803527819),(2076,596757829619378413292138127536),(2077,13826056343),(2083,15436333086),(2087,37783101309046414865981457),(2089,15237573604870793191453),(2095,1585329197751197713),(2104,13614206068893428342816),(2108,1139531116342124698),(2113,1302574),(2114,7084401006901038776476),(2118,1085496716705276043),(2123,1121520016971915467),(2128,1013430327111704779),(2131,70730683838633239379574991),(2135,9187564043226314358990),(2138,76171514199766513923932334),(2140,6862837375893064073265),(2145,1581102),(2148,15436611648),(2149,16644915306),(2156,15436873824),(2163,15436726350),(2164,16913318012),(2169,15348200029416728420384),(2174,777458686794466667999950790679),(2177,16108011632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2546962 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3044e28331125d 0x5ec07489491352 0x2ee01780bb00f6 0x34b2074c27b0cfd) (w 0x1b3c4c5407580ea 0x44637180e881db 0x442091c0bb1fa9 0x9cc553411185a2)) (q (w 0x44444d801521d2 0x71c7718539052e 0xbc05d8185077e 0x8f487941118246) (w 0x440c874837b0aea 0x3b8c020807521ce 0x48c088889b038e 0x1c8a088c0bb005e))) (q (q (w 0x439c874843f0aea 0x10402e81c713a2 0x48c44d8ee30b9e 0x436405d802f0222) (w 0x321c2b541118176 0x58e5d8818c8247 0x3e607c8bc9031d 0xd720bdcd511849)) (q (w 0xba4351812d0f0e 0x6de35083170ad2 0x4e40c482a303b1 0x18c7e04139810e) (w 0x9bc1df8bf91416 0x1f1411b86071a5a 0x18e22585cd0a7e 0x2d8c083812d17c1)))) (q (q (q (w 0xa3c696886703b3 0x17920edc007046e 0x21ec0f6cb63025a 0x8dc4f2837b1a5a) (w 0x764440422b8f8a 0x7663e282371a5a 0x4b43cb8cd917c1 0x34b41808b630fba)) (q (w 0x8dc11584ab03b2 0x34b40f6886c83b3 0x76c0ec899506f6 0x8dc00387c500c6) (w 0xbc03d8111030a 0x66c4fd882680c7 0x9e1df80270506 0x176a07dc0fb01e1))) (q (q (w 0x181c16889fb114e 0x1b4c07d89288337 0x6141df80270336 0x11c017807b0222) (w 0xcdc0d2402780c6 0x165c2c98abb1116 0xdcc68c822881f7 0x2b6c07d896b0dca)) (q (w 0xc043ee87d70f2e 0x1a8c63e87d481f7 0x6962b7855d1d52 0x766483830f0ad1) (w 0xa141f9844d1559 0x6940ec84f903ea 0xdec49b8f4b022e 0x69676a8923127a))))) (q (q (q (q (w 0x10e42fc841b1841 0x2f8408784171b42 0x160c0db84e10272 0x18ec5b2856f0afe) (w 0x233c49881a5133a 0x24dc07d893d06f6 0x89c043808b1246 0x3bbc02380f90b7e)) (q (w 0x82a043c1851252 0x1f743cb8d37066e 0x21c2e6899d0602 0x24dc07d893d06f6) (w 0x9c36989231252 0x1ec0888063008e 0x1c7714027805e 0x4600890c280c7))) (q (q (w 0x403463a83e710ad 0x2a648028fe3087e 0x1040a690cb0d8e 0x21e51e81bd0226) (w 0x24d4045cc492185 0x24b4494892301f7 0x6f40898087021f 0x31d442b40878bba)) (q (w 0x1734096843d0e6e 0x112c02f85690aca 0x2a6451e9005046e 0x21c0de814d0342) (w 0x17e04381bd0376 0x17c369853d008d 0x17740d18113021e 0x8fc08686f0810f)))) (q (q (q (w 0x38c21783db0d46 0x4bc57483830b9a 0x22ac3a0882b14fe 0x248c44581850b7e) (w 0x42c373886481c7 0x269441f893717f6 0x38c49e81d50d6a 0x14f402386d30006)) (q (w 0x17c0c283b5044e 0x52a001c1a3010e 0xd843bd82eb0702 0xcbc103820315fe) (w 0x28c453f87b503ba 0x23412287410e8a 0x170202fc0131e9e 0x430a043c5bd16be))) (q (q (w 0x17e001803d00be 0x173417b903b0bdd 0x280202fc05f00b6 0x26144c3899504f2) (w 0x281202fc00300be 0x1a6c02e896b14ba 0x5042ba89b480bb 0x30d4439888110f6)) (q (w 0x514083886d007a 0x174001801300be 0x1d24008405f8082 0x255c4a38b5f0fba) (w 0xc4a4804100ba 0x46149805f11ee 0x19a486585f90f39 0x228c31c8e9907ea)))))) (q (q (q (q (q (w 0xea41138703011a 0x2b6c3da8fa9076a 0x34043a280bf0baa 0x2aac2558fe30316) (w 0x864802900d0c3e 0xc0a686c71532 0x2d7c49e40118022 0x3ea02fc92d125e)) (q (w 0x24a42ee805f134a 0x24b4500873f0fa6 0x1774045405f9246 0xb41da826c8117) (w 0xb62e6802500b6 0x3bbc1138e691c75 0x173401680a7076a 0x28f40458065004a))) (q (q (w 0x28043a287b500be 0x248c494892d125e 0x9e41658864805b 0x1043b2805d127a) (w 0x24a449685dd0a46 0x42c36b88cf1cf2 0x44016892f030a 0x16c07d405f8006)) (q (w 0xb4080805f147a 0x24a449680030bba 0x1b34008c0111246 0x181c664883e805b) (w 0x24a42508eef095a 0x44016801c80bf 0x28f411b824e8023 0x2340d08ff90026)))) (q (q (q (w 0x1b3400183b5044e 0x844006402d8022 0xb60168a98801b 0x87c439894510f5) (w 0x34b429a8bf907ea 0x41c02382370f8a 0xc0808145022a 0x441da8227011a)) (q (w 0x3b1a045c6cd005a 0x2fe4a489c511e2 0x76c7f887591609 0x4b410f80bf027e) (w 0x17345b18bf9007a 0x112c3e28d2d0b92 0x29fc598876b046e 0x1b4c3a08745008e))) (q (q (w 0xc046808b031e 0xb400883b5044e 0xf4c387408b8d9a 0x4b410f82450316) (w 0x17345b18bf9007a 0x112c3e28d2d0b92 0x250c1da8227046e 0x1b340458ba10526)) (q (w 0xb60088003005a 0xb40dd808b803a 0x16fc07c40bf8022 0x2fc02f83b5044e) (w 0x24a40458007008e 0xc008802d125e 0x7ac0b44003830a 0x30d451a88668023))))) (q (q (q (q (w 0x41c0238a5b00ee 0x132016c101022a 0x376c008404d8a72 0x9c421e82271236) (w 0x1dc27084f714e6 0x296c5e9892d126a 0x2b24206800700b6 0x1ec00185dd0202)) (q (w 0x20c0be405f9246 0x16cc2de84a1076a 0x24d40f090c28117 0x2aac1be819300ee) (w 0x280439f87d30116 0x17c51e8007125a 0x248c03d80030bba 0x1dc3498b9a817f))) (q (q (w 0x3ee112888a81c7 0x12cc086c095107d 0x2efc430893711a2 0x16f42dc84a10ade) (w 0x16442b4410f800a 0x62c071812d09de 0x43c3ee8749031e 0x59434d819881c7)) (q (w 0x39cc2b7893d0156 0x12843e98bbf0b72 0x4bc7f28be10e7e 0x248c0c280e31116) (w 0x641da800500be 0x2ae00180bf00f6 0x20fc229858b0dcd 0x24dc43282ef02ca)))) (q (q (q (w 0xeac2a1824b0b0e 0x6411380ab125e 0xc0c28005076a 0xfaa055c05f017e) (w 0x300406f893d0ade 0x11c49185b304aa 0x2b3449e40df925a 0x44c44589350afa)) (q (w 0x20ac06f892f0756 0x28043a08a7f156e 0x1ec00180ab125a 0x2ae02f80bf1246) (w 0x1cfc25887d30321 0x280449b8be10daa 0x24b473c8d6d125e 0x148c0038d2d0a7a))) (q (q (w 0x2fc36b805f0156 0xc2ee89311246 0x1dc48e405f80f6 0x14642dc8dff0fba) (w 0x1410080510ade 0x2aac11b8bd30202 0x112c05fc20f0157 0x37e03d8003147a)) (q (w 0x1c7411390fd1401 0x61c3ee80090e92 0x10340c285b30116 0x432c36389e31fc6) (w 0x2c5a045c3fd0b9a 0x2cc421e8627076a 0x51c25b87411512 0x22c55583c316d2))))))) (q (q (q (q (q (q (w 0xff42e485cd2196 0x1b1c7f1814d201a 0x37c51e805f030a 0x22e7fc800300f6) (w 0xbf206fc6d300bd 0x8dc0268bd30fd2 0x37c023853f1a5a 0x22c03d8003030a)) (q (w 0x38e149805e81bf 0x23cc7e784b10361 0x5042708ab71796 0x21d442f887b0e82) (w 0xb461a8bd3007a 0x1ec0808145020e 0x35b429e80df00be 0x22c696815100ee))) (q (q (w 0xb600180e3081a 0x12c45de84331e99 0x43e4d589b1136e 0x1fa428180cb0021) (w 0x273c4f284e10962 0x43c5af85710286 0x17421e8055007a 0x12842b78a8917ea)) (q (w 0x2cc43e985bd0b72 0xb40c787410e7e 0x148c06f807b0bba 0x1dc6b684650a7a) (w 0x10340458d2d02a2 0x2c12016c00301c6 0xed41138c2b065e 0xed4041403d807a)))) (q (q (q (w 0x29fc3b5803c80ab 0x26a451a87410e8a 0x54403b853d005a 0x17c06f840d1a5a) (w 0x1ec04580e300aa 0x1744ab402d8006 0x1f4c2dc8b5f0ade 0x25244338a510e7e)) (q (w 0x54403b802d128e 0x38c2068d2d0a7a 0x1ec02f808b01be 0x38b435040038006) (w 0x30d448e402d8062 0x2f2c2de81410fba 0xbe41938b14807b 0x171c5bf84d880bf))) (q (q (w 0x8c3698b5a8117 0xc06fc1c10197 0x19603289bc8007 0x292071c0031fa9) (w 0x2a5c010410f8006 0x214465280fd1452 0xd3c6668dc300da 0x275c0e780c90152)) (q (w 0x5b471a883f06e6 0x15d431d80470bf6 0xc2e7893d04aa 0x89c0718065048a) (w 0x43c73c892d125e 0x13dc17d4021926e 0x275c771874d113a 0xc2e780210472))))) (q (q (q (q (w 0x86001817701c6 0x84036c0231dc5 0x5da010c3b50006 0x280c11740a98006) (w 0x3f60318e788193 0x1040ab807521d1 0x24b40c28eef0b7e 0x27c403a410f93ae)) (q (w 0x1cfc13c87d321d2 0x1dc064411593ae 0x45479e818d107e 0x24b44eb8539021e) (w 0x38c11380fd00b2 0x841da8003125e 0x1660018ee30152 0x3b8c00381151259))) (q (q (w 0x38c07e80590316 0xc01080a9125e 0xfcc40d84188043 0x8202cca671642) (w 0x39e2010c00300da 0x2a400185cf00a6 0x89c588883e80db 0x10f41718bd48193)) (q (w 0x131c57e849b0c72 0x812071c0770b7e 0x2f5458280dd0882 0x29fc55b876b06c2) (w 0x1d043a2826b06fe 0x28d478488f302c6 0x15d406482df01c6 0x14c35a892d127a)))) (q (q (q (w 0x24cc498806d13ae 0xed411382450152 0xc0c285cf00ca 0x1b8c0c140538042) (w 0x14e407484a1163a 0x1c4eb80190d6a 0xc01080a91faa 0x43640018ee300a6)) (q (w 0xc77140198006 0x357a00cc0190046 0x640e340218c22 0xe00180710006) (w 0xc0a00cc4ef0ad1 0x14e02e87c508f6 0x18d4223847b1415 0x244853816680db))) (q (q (w 0x10340a884bb00de 0x28641268a6480df 0x1bd4441837300de 0x1c7453c882b0afa) (w 0x3a843ee87d30faa 0x22ec4648c3d16be 0x19400188b1117a 0xb14029806d076e)) (q (w 0x1b3402380551a5a 0xc0bb81e30da6 0x222c09b85fa80a7 0xc0298dea80ab) (w 0x1be001877080a7 0x24600183b71fe9 0xc0f187c5153d 0x32633087f68153)))))) (q (q (q (q (q (w 0x2a7c22585c916f6 0x22c412280a91192 0x172054c0031186 0x5dc0f18a9f0082) (w 0x3274283405d8006 0x22ec02e88c91d92 0x22dc45e88c30152 0x4c00188b100ca)) (q (w 0xedc53288b10122 0x37ac02980030d9a 0x3bb453240538006 0x2a600181e280bb) (w 0x37644e8ea30e99 0x38e32d8d2d1575 0x14c1e883d512d6 0x230a07ec6cd0152))) (q (q (w 0x174608410f824a 0x43c44181cf1076 0x22c446188c91d42 0x3f402983b70006) (w 0x14e037809100ca 0x14c00180131161 0x140b24053876e 0x176229814908a6)) (q (w 0x97a032c213044d 0xa241df406f8512 0x3f615382268123 0x89a087c2a9044d) (w 0x28c113409d813a 0x45631882268147 0x35aa092c28918f5 0xa2471d41398512)))) (q (q (q (w 0x5061448e50827f 0x3bf20a3cd0d044d 0xa2460e41498512 0x5364e582268297) (w 0x42d20b1c29b044d 0x244c11341658512 0x5a6130822682cf 0x2b1a0b6c2890ddd)) (q (w 0xa24647417d8512 0x61e14483a28307 0x3a7a0c8c28904d9 0xa2418441998512) (w 0x6961b582268347 0x20a0d8cc23044d 0xec11340838512 0x31606282268077))) (q (q (w 0x89a0dbc2890385 0x24113403f807e 0x66e0cd82268013 0x14a04cc099044d) (w 0x38422e40538196 0x37aa070c139027e 0x2c0a029c0530006 0x14f454f41bb9832)) (q (w 0xedc00180530152 0x2a629b840880a7 0xe00180531bd5 0x14e03a87c50081) (w 0x70e2b7837312d5 0x22c20e7c0030121 0x318407741d5a106 0x1220eccb710352))))) (q (q (q (q (w 0x126229839b190e 0x19fa0edc0031345 0x192425c844902c6 0x1e145358b5e82c7) (w 0x39541f7864e83c3 0x15c48080591826 0x1dc1324059a106 0x7c42141ed954e)) (q (w 0xa9401086808403 0x420c45940218dc6 0x5dc06881e28407 0x3ac0c840d18006) (w 0x3ae2e6802500b6 0x19aa0c8c60f1a61 0xf7c45e4205857a 0x15d469342078006))) (q (q (w 0x83e31c866c8417 0x210a108c0830a3d 0xc4413284b300d2 0x25844b6896712be) (w 0x10bc0588aac8427 0xf1408a83f28163 0x7d4016805b06da 0x1240a681b102d2)) (q (w 0x844016c5cd1936 0x5dc36680d1134a 0x24fc0138948822b 0xec54e41698006) (w 0x25b46c6831112be 0xec28f41b192c2 0x6c405d81770d9a 0x51406889a50006)))) (q (q (q (w 0x1874779811502d2 0x257a01dc1770d9a 0x36341888a9d0896 0x2ee001896112da) (w 0x9c4df8767130d 0x4540b4803b0176 0x18740018ef3028a 0x1b342e680d1134a)) (q (w 0x3ac28f403b82ee 0x2ec841803a8177 0xee0bb86cd0076 0x644556844d1125) (w 0x44c29e80490177 0x3442e689a50076 0xfca01dc6cd02ee 0x456007836d0332))) (q (q (w 0xfc40a2c6630295 0x207417d84fb03fa 0x326c01681150242 0x4562e689a50092) (w 0x52e84181db0075 0x11342c68be70115 0x44c8418aad01de 0x1734001814d0296)) (q (w 0xec0118115033e 0x22e0bb80d10d9a 0x48e22c815d0245 0x18340db81f90289) (w 0x48c09c844d07e6 0x45e2e689a5022e 0xbec1f881fd166d 0x1734090881d09f6)))))))) (q (q (q (q (q (q (q (w 0x2c00780e08243 0x242070c5cd0242 0x45404580e1022e 0x2694001803b0046) (w 0xee366817701a2 0x173401d817502bd 0xee0bb80d10d9a 0x5a045c3ef035d)) (q (w 0x252c4698867067a 0x3ae2068c003127e 0x1ada026c04d00d2 0x38644e80dd062a) (w 0x752090c6cd0076 0x147a091c003005e 0x48e09181398a7a 0x1e5443383731e3d))) (q (q (w 0x251c69680d10cb6 0x3d484188b10f8a 0x48c4a486d31ff2 0x346001893f0d9a) (w 0x1dc03490b9102d 0x103429c8a2510ce 0x2544001893f02d2 0x71c36980f51ff2)) (q (w 0x10340a88d2c8247 0x142051c0a3028b 0x251c446814b829e 0x2d94417856f0b0a) (w 0x20343cb8a4682bb 0x219c1648af5067a 0x574061801f1082 0x48c45880a31286)))) (q (q (q (w 0xc49f86cd1292 0x254406889570c76 0x3d47fc803b129e 0x3d429e81c70da6) (w 0x1b92051c6d31ff2 0x1e5431c8a6b01b6 0x3e52068cf1b0e32 0x25ac456856f0c72)) (q (w 0x250c068c0d106e6 0x3d429c81cf0072 0x3fdc09085cf0da6 0xc49f803b0d9a) (w 0x36e4a480a312a2 0x1b4091c3e5128d 0x5a436980f51a5a 0x252415e86cd02ee))) (q (q (w 0x36c363895512ae 0xc49f89510146 0x57e01c817c82bb 0x251a0b4cd2d07e2) (w 0x30c2b785750296 0x5a44a187191f2a 0x22c436981c701ea 0x1b1c31d895502ba)) (q (w 0x1b344a480db12ae 0xc49f803b129e 0x2552051c0a312a2 0x32c05186c70272) (w 0xc01781e28147 0x1c1c035900881b7 0x34b420683ed0cb6 0x1974434406b8d36))))) (q (q (q (q (w 0x1f4a0aecd8d0297 0x3f240268373142a 0x1ac1f6865b111e 0x257c10b815d1a5a) (w 0xc4b08a9d0f8a 0x173c366869b0146 0x13606d803b0242 0xf2c3ca8a6b20bd)) (q (w 0x576001802680d7 0x4472f84f70301 0x47c0a8809d021e 0x1f140888d2d081a) (w 0x13436980f50a72 0x173c366869b0006 0x13606d803b0242 0x20ec5198a6d05a9))) (q (q (w 0x196c004885d06e6 0x420c45e8d2d081a 0xcf41b98af0813b 0x167c42e896b0c72) (w 0x27445b80410e42 0x22cc4608a9f0f8a 0x420c2e48003009a 0x1b3401d81210b9e)) (q (w 0x39401f404181b6 0x14e43e28dff112a 0x57428f90831186 0x1044b389bf1186) (w 0x4842e790830006 0x268c06d86cd0076 0x24201fc0032106 0x10601f8003030a)))) (q (q (q (w 0xc04881690a3d 0x36c09085cf0d9a 0x22da026c03b007e 0x22cc45e88c301a2) (w 0x10402680350123 0x36c36680a30006 0x84a01fc0cb007e 0x34b40368869020e)) (q (w 0x144096814a8083 0x6ea026c003079e 0x1344af82170aea 0x1044ad8d8d037e) (w 0x5dc8418a9d1166 0x259406d80a30d9a 0x258401f896d0076 0xc47040418006))) (q (q (w 0x10600182030082 0x257c5af8a110a41 0x146696806d10d2 0x6fc026815712bd) (w 0x6140288d8d1cf6 0x25840208177153a 0xec01f80db12da 0x13600186cd0146)) (q (w 0x36348278201037d 0x134459816912b6 0x28c3668177153a 0xec4b2896701b6) (w 0xc4b0803f12da 0x8c54e40418082 0x2162020c0030082 0xcf4083807700fa)))))) (q (q (q (q (q (w 0x220403681510012 0x23240138d2d081a 0x1c8a026c03b0006 0x3e6c544884b087a) (w 0x1dc01e84a10966 0x103403681510012 0xec00180271a5a 0x5dc020803f0d9a)) (q (w 0x420c06d86d301ea 0x2410340518146 0xec696840d00da 0x3d40bb803f0d9a) (w 0x2684180db0da6 0x172421e80c91779 0x15bc61e844b1416 0x3bcc00488b716ca))) (q (q (w 0x1b34026837b00a2 0x5dc02080db007e 0x1b4c07a80a32106 0x13603681608013) (w 0x230c0138d2d10f6 0x1b4c07a800913ca 0x1b3400181772106 0x2602080db007e)) (q (w 0x21cc03680c11a9d 0x28c36680031a5a 0x14601f89c501b6 0x21cc5b1812d1a9d) (w 0x14408882371a5a 0x3d48418015117a 0xc00489c50412 0x36c01f80a30d9a)))) (q (q (q (w 0x1dc40b40098082 0x103444088c902a2 0x265200ac1691a5a 0x2f143ee80150602) (w 0x36c01f86cd2056 0x10415e81770076 0x14636980f50012 0x23040368521135d)) (q (w 0x1f60b48d2d10f2 0x29ac03e83011319 0x32bc3c687950e7e 0x1b4c07a80511a76) (w 0x36c05186cd057a 0x5dc01d80090082 0x21ec02688c280a3 0x36c36681691a5a))) (q (q (w 0x13601f89e50082 0x1340ae80351185 0x5dc02886d301ea 0xd600480410146) (w 0x26fc4de80671389 0x28c01d8009006a 0x260658041007e 0xc01790831549)) (q (w 0xfe09c80da806b 0xb1428f40098012 0x36c00488b1004e 0x420c4a48003127e) (w 0xc540718de08083 0x13644e80dd0626 0x112020c04102ed 0x68c329822d1a5a))))) (q (q (q (q (w 0x181c2f881830292 0x1463e28296808b 0x174c36980f5058a 0xec0208177008a) (w 0x2400980db0012 0x5dc4168b708083 0x32c06d80090082 0x19e0e582508083)) (q (w 0x1f658e86b91b21 0x24fa04ec0c50335 0x28e00480030026 0x2524162802703a9) (w 0xc369801301ea 0x28c00480db02ee 0x8c04e90308183 0x10400186cd0182))) (q (q (w 0x28c06d800902ee 0x34b406a8122813b 0xbc401382ad1162 0x3d44ab8949058a) (w 0x28c00186d30026 0x2404e81650ba6 0xec06d81770082 0x2462004c03f0196)) (q (w 0x1614693401380ca 0x7ac0f28e628077 0x354c68e8861007f 0x4e3038013000a) (w 0xc0178009115d 0x1d45ae855e8083 0x3f5402685cf1dc6 0x2c5401e4065806a)))) (q (q (q (w 0x3f441f8f5f0966 0x173c032807700d2 0x248c01a8fd5009a 0x24457892f126e) (w 0x8f43ea8b5e807b 0x3f547718007125a 0x24f41bd88af125e 0xc4928923007a)) (q (w 0xb201ed0830012 0xfc4045402d934a 0x384c52f88d080cb 0x140328a250822) (w 0x30042b7817a80cb 0x5140238065125a 0x1a6c004892f1246 0xcdc2b188e28117))) (q (q (w 0x1a441f82c900d6 0x24dc00189250116 0xf403d802d125e 0x1e0a035c009006a) (w 0x15943fe843d18a6 0xba417f888b1a3a 0x13bc13184f30b92 0xcfa045c3ef0d56)) (q (w 0x24dc001883f0966 0x22c04c409d8012 0x51402380b5125a 0x24f41bd809d00d2) (w 0x248c001892500d6 0xb449a892f126e 0x2401a803d00f6 0x240e08009024e))))))) (q (q (q (q (q (q (w 0x44a01ec071005b 0x64c015805d0e5a 0x420c004802d007a 0x11dc0a381d6807b) (w 0x399c54586e5192e 0x425c0a3405d8a86 0x1e40b9883f125a 0x11c03d805d127a)) (q (w 0x22bc017812f0a7a 0x2494016802b1116 0xf449a89230006 0x240e090830012) (w 0xf6004801c805b 0x164496810b03d9 0x2494497803d1a5a 0x58c6cb893d1246))) (q (q (w 0xb400188af005e 0xbc0b18b710012 0x240168003115e 0x326c0584059a106) (w 0x2400e85cd029a 0xbc093405980b2 0x166004800300b2 0x39e4357800700f9)) (q (w 0x13449e8079025a 0xbc019883f1faa 0x248c0018925005a 0x16400485cf126a) (w 0x23a019c009024e 0x128419b88650216 0x248c492823311c6 0x397401e8931119e)))) (q (q (q (w 0xb1406285dd0cca 0xc00488af005e 0x222a02ec033005a 0x349c49685850026) (w 0xb402e893d0416 0xcc02c8923124a 0x24457802f007a 0x69468440138006)) (q (w 0xe441198c771a2e 0x24bc261802b0a82 0xbc72e80c50026 0xb43328003115e) (w 0xcc2ee80590012 0x10a009d083007a 0x704009402d89e2 0x25c15940138012))) (q (q (w 0x56c2b4402f80ee 0xce00288d109f2 0x277c5e98119015d 0xc7c0af84eb0d3a) (w 0x28f40d0892d027a 0xc491893b007a 0x1044eb80130012 0x27c01c81408087)) (q (w 0x1b14023837d0a6e 0x1044eb80130d82 0x704004893b0086 0x20c08a40398012) (w 0x1666cd86b68087 0xeba02ec1cf0025 0x3d7c32d85a514aa 0x1a6c00180751a5a))))) (q (q (q (q (w 0x14f40f340698072 0x178c2f38aee80d7 0x155a03cc2bd12ba 0x1cfc53c821501ae) (w 0x216044842b010a 0x16642e7853d1049 0x15c6cb40898d36 0x23e68b849a8117)) (q (w 0xab468b8be91611 0x25e303862f0972 0x26600480031249 0x115c04d83f709bd) (w 0x27627b829e8137 0x28e04f811b1b55 0x1a404d809d11a1 0x28c004853900ea))) (q (q (w 0x24f2034c05d0072 0x1c49680691a5e 0x24bc49b8ee3057a 0x26400980091246) (w 0x38449e40699faa 0x24bc49b89350876 0xc49289231262 0x3f5401c80130012)) (q (w 0x10a034c0690b9e 0x1a401c801300f6 0x16602c82fa8087 0x14032809f11a1) (w 0x5a402c86ff1bba 0x2401c801300ba 0x382c83c804e80b3 0x24dc03284f90066)))) (q (q (q (w 0x222a005ca5f0016 0x5ea019c1c91b7a 0x12cc3fa888b1962 0x24bc0ce8033107e) (w 0x1bfa019c69b126e 0xca018c03101ce 0x22b2019c92d1dca 0x1da41b98b311f22)) (q (w 0xcc03b802f1612 0x3c52f800b0062 0x1340b485c900b2 0xaf421d893d003a) (w 0x24bc49b8bfb126a 0xc49289231262 0x1a402e80390012 0x24b2005c0130086))) (q (q (w 0x3e49e820b00be 0x3c77180571a59 0xc49280390116 0x168a007c0091246) (w 0x1b940fd83c70c72 0x181c7ba8b8f066e 0x1342e485cf032e 0x249401c801d0d36)) (q (w 0x24d45fd89230006 0x362017c0130012 0x34bc11182af03c2 0x3f54003892d0126) (w 0x24f41bd8931058a 0x222c0a780188063 0x15bc2c2892d1b22 0x74693820b012e)))))) (q (q (q (q (q (w 0x24f41bd80311dc6 0x24bc0078bfb005e 0x2400189251246 0xe4005805d0026) (w 0x3e1ee8f748017 0x2a00cc0710015 0x2da00ec03900d6 0x4cc09a821d0036)) (q (w 0x38a45848e5b085a 0xaf41bc8bfb126a 0x24dc015888b022a 0xc4928923119e) (w 0x14f42ee80130012 0x7401c800b0032 0x1a1c0ca808e8027 0x15041f98b8f105a))) (q (q (w 0x4c26186071372 0xe400580190a86 0x2e00481c100ba 0x24bc088802700c5) (w 0x240018925115e 0x420c009c07b0016 0x368c068893c8033 0x1c15e892d13ae)) (q (w 0x249449189291dde 0xf400580090006 0x764fa801b8032 0x6c02380031669) (w 0xc600580ec805f 0x253469d86610f29 0xc406886cf2022 0x11c00e802f057a)))) (q (q (q (w 0x6e00c803d0036 0x2400eceef0475 0xbe00c80990016 0x368c49a81171259) (w 0x3bbc068893d0876 0x2449189311252 0x6c01e80130016 0xbc00c8099057a)) (q (w 0x244978009126e 0x38a200cc0710027 0xde44968bfb026e 0xaf4445800701d6) (w 0x248c01581bd147a 0x4c0048003124a 0x24dc02080350032 0x11345b8401b8012))) (q (q (w 0x53408981750c5a 0x1840b8402f8b9a 0x1c942e580cf02de 0x1cec53f81f106ba) (w 0x9243a083470686 0x7fc5e783190486 0x1c0238ac910ca 0x24941bc8931119e)) (q (w 0xac445812f0006 0x9da018c0091246 0x196c0a18cf7062a 0x150c0408ac91516) (w 0x11c0b9893d0d36 0xc4496843f0a7a 0x27fc01e802f126a 0x22bc4458379025e))))) (q (q (q (q (w 0x2494491802b1252 0x6c00580090006 0x22aa017c0190026 0x16fc445837904a6) (w 0x2494491802b115e 0xc600580090006 0xc1b9896b0185 0xce00180c31516)) (q (w 0xbe0098031005d 0xbe0178009126d 0xc6009806b0035 0x15042a1858713d1) (w 0x73402a892c806b 0x27a4019856f1516 0xd408985410a86 0x240018be72106))) (q (q (w 0xbc009801b0032 0x2fec7c740398062 0x2494494883f022e 0xe400580090006) (w 0x150c01980192106 0x6c018802f0372 0x2fec1a5401b8026 0xac494883f1116)) (q (w 0x2400189251246 0x10e84180338016 0xc401c801b0226 0x70401780190026) (w 0x1ec03140138012 0x2c00480030222 0x3b8c020853d0132 0x24ba00cc009115e)))) (q (q (q (w 0x2c0048003004e 0x75a00dc0190132 0x2400181670056 0x20d424086870c0e) (w 0x4c2a084cf16e2 0x6400d81cf0082 0x9fc701804a8033 0x64457401b8dee)) (q (w 0x9444d140198012 0x10400c819f01de 0x420c00cc0130006 0x12b415d80f2804f) (w 0x4a4445801f107e 0x420c49a8bfb087e 0x28f4496813d014e 0x248c494892f038a))) (q (q (w 0x2c0048003124a 0x4c4eb803d0032 0xf40e28012805f 0x86417680428063) (w 0x4c00580310226 0xbc4eb803d0032 0x3b8a017c0090382 0x240038031857e)) (q (w 0x117a01cc013007a 0x41e41418d25006e 0xc34d8e610b2e 0xf401780130016) (w 0x345a01bc019029e 0x27b42b5883f0dc6 0x349c1bd856f1f1e 0x3b8c3038037127a))))))))) (q (q (q (q (q (q (q (q (w 0x53c841803917f6 0xbc0098019000e 0x248c0018925007a 0x24bc00589290382) (w 0x7c6ea40378012 0xf400c801300a2 0x248c0018925005e 0x24b4497800b1252)) (q (w 0x7e0138009006e 0xf400982911dc5 0x70c2dc4041805e 0x1fdc3cb8a6b078e) (w 0x172419b8d850ff2 0x82c49e804511c6 0x24d45fd8ee30c0e 0x24b4013801f0082))) (q (q (w 0xbc01e8013006e 0x7044918003124a 0x24497800b1252 0x25ac6c3842c803f) (w 0x74c4719085066e 0x24944458379119e 0x420c00489230006 0xbc3038019007a)) (q (w 0xec49e40378026 0x24d405286cf006e 0x4c0038039008e 0xc492803d005e) (w 0x222c49781c11246 0x3a201bc009003e 0x34ec2dd82ad0942 0xba4529878f0faa)))) (q (q (q (w 0x14449e81e11032 0x4c00582911dc6 0x24941bc803d005e 0x24bc2bb81c10006) (w 0x248c01b892d026e 0xe6004801f1116 0x10fc0948bfb2105 0xdc4968039126a)) (q (w 0x64497801f1116 0x24a44918003124a 0xca00fc0090016 0x1c01a90830062) (w 0x6400f81c1007a 0xc60048013005e 0x7c01e8113072d 0x3cda01ac031005e))) (q (q (w 0xcc5fd82ed0ade 0xd449a843f004e 0xde4018892d026e 0x24a400f80671116) (w 0xc49289230382 0x64009800b0012 0x261aa8003805e 0xa005c3b30005)) (q (w 0xe640014013850e 0x7e34c80028033 0xa013c1590005 0xe7c001402f86e2) (w 0xce00482f28063 0xa01acb130005 0xd8c00140378776 0xee41b80028073))))) (q (q (q (q (w 0xa01ec8850005 0x23ec00140419112 0x11e4b180028087 0xa026c9bb0005) (w 0x203c001404fa066 0x15e521800280ab 0xa000c0090001 0x3a2c001400993ce)) (q (w 0x17654d800280b3 0xa02fcc5f0005 0x321400140619502 0x19612b800280c7) (w 0xf22001c0290005 0xac445893d071a 0x473b4029924a 0x235a000c0f51542))) (q (q (w 0x21a2033c1df035a 0xa52034cd8d0212 0x8c40c3406b82a6 0x23ba045ce4d1ac2) (w 0xf1a047c2bd071a 0x1ada049c345070a 0x28416740198032 0x25e23182af056a)) (q (w 0xa5204cc78d0fa6 0x1d7413a820d048e 0x834035409b820a 0x1ae15a8db50eae) (w 0x1e5c03583431b61 0xad404d84630fba 0x6347a780d3020a 0x283404680990e7e)))) (q (q (q (w 0x2acc12d406b8132 0x272204dc43f017a 0x27e2eb85d9040a 0x35e2027c457009d) (w 0x3b8a051c02702fe 0x14e03d89a500a6 0x173402d80610239 0x14c03d89d700b7)) (q (w 0x29401289d6814b 0x14c51e807b00a6 0x96012805a80a7 0x6a402f846f03a1) (w 0x256a02dc07b01de 0x16fa02fc96100d2 0x3d415e8acf0da6 0x1cfc04c40698216))) (q (q (w 0x279449b8d8b159e 0x263c43d89c911ea 0x3d40348d41137e 0x83c3cc40698216) (w 0x8fc134830b15b6 0x2b4530874503ba 0x1ec0468f4f1e4e 0x29601a82bd0bba)) (q (w 0x29e436833d1251 0x1a405380a50435 0x3b84029803500be 0x1ec012810b01ea) (w 0x173436b90af1346 0x9451e807b004a 0x173405d405f80f6 0x17c51e807b0226)))))) (q (q (q (q (q (w 0x118a012c07b004a 0x43a486c805f88a2 0x29ac3c682bd21ce 0x27c8238a2d0f2a) (w 0x1e4c5068adb00ce 0x14c8648a2d0f1a 0xc4d18035004a 0x3bbc039406780f6)) (q (w 0x2347da90d91266 0xd403d8003057a 0x19c8648eb1014e 0x24f2033c9a3004a) (w 0x24c44978865012e 0x401c4e3809880d3 0x1a436890e921b2 0x1dac3c687d3019a))) (q (q (w 0x2b3c7a787450e7e 0x8441f4069811a 0x8601a82ad0576 0x5543c687dd00bd) (w 0x233c49880210796 0x43648038539020e 0x23403489d721d2 0x17e7fa90e7006a)) (q (w 0x8444d81550d51 0x401c19e8931000e 0xd404690e921b2 0x14e47588d8300f6) (w 0x19c02f8d83014e 0x14c01290c91346 0x222a029c0251dc6 0x17e49e802b176a)))) (q (q (q (w 0x19e44590530f19 0x96012807100a5 0x2aa40288d8d0b79 0x1f2439f87d300f6) (w 0x21a44ad89251166 0x268c4b08a9d006a 0x2d7c505895e80a7 0x36343038c771a2e)) (q (w 0x2aa454e85bd0942 0x258403d805312da 0x1f2439f87d3004a 0x21a44ad89251166) (w 0x14e86489a3006a 0x3444398817125d 0x1ec0288003057a 0x29f2038c035011a))) (q (q (w 0x1a6c1f18ec500ba 0x1d9c00e8aaa80e7 0x1ec001803500e2 0x25e03d87c4803b) (w 0x1e5404b80171309 0x24a454c80a71cae 0x262446e898710da 0x1ec01a8003003a)) (q (w 0x134c5518cd6802f 0x12b4156867f10ae 0x21fc12e88170942 0x23400381a1046e) (w 0xd403d80511532 0xc42378408803b 0x747f18fcd1f52 0x2aac8658a99011a))))) (q (q (q (q (w 0x1ec01a801700a2 0x16e42b7805c802f 0x3bbc3e981b3051a 0x3c407c873f0942) (w 0x16fc494892f031e 0x42c51e86d30d36 0x9403d801701ea 0x5e02989a3006a)) (q (w 0x1c777828b1259 0x1d9c49a893d125e 0x23403d8003057a 0x234234401d806a) (w 0x554354892c8063 0x24c449e892f000e 0x1ec17882ad0062 0x294202ec035011a))) (q (q (w 0x21fc47e80990e7e 0x2343638031139a 0x24b46a48b5e812f 0x24c4432800700d6) (w 0x432c7f98097119e 0x7402e83411556 0x762ee803500f6 0x247c31280551ab5)) (q (w 0x62c096808700ab 0x1e343ca873f14d6 0x1ec01a80031cae 0x26544c380531346) (w 0x24a44368107004a 0x8dc69f85b880bb 0x37443ca804314d6 0xab416e82d70796)))) (q (q (q (w 0x211c02e82f102ca 0x2a64053810718ba 0x744c3886d1252 0x14c4d18025006a) (w 0x28200ec01700f6 0x2b43e983470482 0x63c035873f159e 0x16fc4948865125e)) (q (w 0x267436988cf1262 0x7407a810b1542 0xd401285dd002e 0x439a00bc0531346) (w 0x14c4d189d700e2 0x41c034401d802e 0x2647934043867a 0x3d3c61f873f0bd2))) (q (q (w 0x14d42708df280bb 0x174080809b07ea 0x24cc44d8575087e 0x10c4678931000e) (w 0x274487490d9200e 0x74873807b006a 0x5c02989a3004a 0x24200bc0171dc6)) (q (w 0x7603d803500a2 0x3a840019071182d 0x220a021c07b006a 0x9e02a80270c06) (w 0x29ac0138b5f1175 0xbc415683cb0f2a 0x22fc00e88c90086 0x9403d8aa50da2))))))) (q (q (q (q (q (q (w 0xcf445e88b71346 0x5c42e8053115e 0x2aa200bc017153e 0x9e00b801d8a7a) (w 0xc02880a913ad 0xd40d5876706e6 0x24c6e0404380f6 0x1e3422d893b0f4a)) (q (w 0x16ac39f841d0a7a 0x4c470788ff1602 0xac496888b087e 0x233c4988935000e) (w 0xd403d808d0086 0x14629e8a988087 0xae401280270086 0x38fc7d44027802e))) (q (q (w 0x10e7f98857071a 0xbc46378e3f1c2d 0x317400182ad0086 0x1d9c36880310356) (w 0xd434f833d0d8e 0x3144445403180f6 0x24f4003802b125a 0xd40468031126a)) (q (w 0x9c00e805100f6 0x7600b80250572 0x25ac49b83731e35 0xd4040859d105a) (w 0xab4063402580f6 0x17c0148953066e 0x1cfc3c680251542 0x16fc015818f1116)))) (q (q (q (w 0x385454e8a3d0da6 0xd400e80f50216 0x5c72280df002e 0x34945b84017806e) (w 0x7603d869b1436 0x2d742968bf51d7d 0x1ec03a80b309ee 0x1bfc01c8670804b)) (q (w 0x275a012c07b004a 0x9403d80350106 0x3409f4025802e 0x1647e1840519ea) (w 0xd42e688c50a2a 0x1044195400d80f6 0x13c02c801f064a 0x1ec2e6800d008e))) (q (q (w 0x340128ee2801b 0xe44ef400d802e 0x34b4032865a804b 0x2b4c008402780f6) (w 0x2f340b6849d009a 0x16f42dc84a10ade 0x28b4555879514d6 0xd40018cb71552)) (q (w 0x1ec00b8341081a 0x1cfc5c98aa88023 0x14d45528101031e 0x1dc23b86fd0d22) (w 0xdf45b48f1d1512 0x9c1a08011157a 0xd400b808b081a 0x9e03d8003001a))))) (q (q (q (q (w 0x15bc2bb806301ed 0xdcc26b896a8063 0x436444d80311712 0x22429f90c9057a) (w 0xc01a869b1152 0x3401385cf0efa 0x9e01389d700f6 0x1ec58e80250095)) (q (w 0x1c05581e2804b 0x22c0068cb7174a 0x9403d82c5006a 0x40e2003c017004e) (w 0x428423081250172 0x12740038551034e 0x10340128a8902da 0x9c00b800d006a))) (q (q (w 0x1f142968178800f 0x1df458e83290e9a 0x1fa400f402580f6 0x1411b816b03d2) (w 0x18458e8025046a 0x9c00385cf0efa 0x1e006801700f6 0x39946a88747192d)) (q (w 0x5c0398353045a 0x24da00cc07b0032 0x1b4c54e8a9f07c2 0x11dc1b98acb00ee) (w 0x150c5b88c4b0cb6 0x3d434d80190b32 0xd403d80070216 0x1c51e8017001a)))) (q (q (q (w 0xba00cc0071dc6 0x2404a801300ae 0x20fc78b84c706a6 0x1bc54e8c5d0da6) (w 0x11407a800503a6 0x3dd419b8017006a 0x1bfa004c07b0d36 0x2e3c288896b0072)) (q (w 0x6c00484710a8a 0x42c006801d0c0e 0x5c00c807b000e 0x1c7718007147a) (w 0x268c0ec805a800f 0x9e40c74007800e 0x25844af896d020e 0x264598869124a))) (q (q (w 0x21c4006c1b516bd 0x205c439887510be 0x1b429e8035002a 0x51403b807b1a5a) (w 0x24bc006893c8027 0x4c4678931125a 0x34b4036853d006a 0x4e0a2807700f6)) (q (w 0x22bc61e87631179 0x2415e801310ba 0x514001806d00ee 0x5c01a853d1a5a) (w 0x122004c00700f6 0x1f6450740138b9a 0x15bc1ab4015973a 0x7ac2e48861177a)))))) (q (q (q (q (q (w 0x5425080950082 0x222c41f80a3087a 0xaf431d86031822 0x24dc4978935127a) (w 0x1ec00980050a3e 0x2454e8a9f006a 0x43200ac017000e 0xe340478c430942)) (q (w 0x24f4468888b0c76 0x1b4c49b802b126a 0x13454e8a9f006a 0x4c00a85430b0e) (w 0x42c07a8007000a 0x403d80170012 0x28a004c0070012 0x20fc44584c71a2e))) (q (q (w 0x2a844978c5d17e2 0x3c19b80f50da6 0xb9c6a98607058a 0xfa007c07b006a) (w 0x161c68b804d181a 0xb9c6a986070986 0x2a7a009c00500f6 0x42c54e8013001e)) (q (w 0x5c0048007058a 0x5c00482c50002 0x8dc6034001800e 0x114c01d81f51dc6) (w 0x5c002807b000e 0x2d7450540098002 0x103c56984470932 0x1ec0b5801f1a5a)))) (q (q (q (w 0x173c771800f800a 0x2600080170012 0x3dac0fb81f30255 0x114c48083ff0076) (w 0x1f2002c07b000a 0x142e78263001e 0x1c00b807b0012 0x486440058002)) (q (w 0x3e5018d2c8013 0x205c62e8077109e 0x401c01a86d1067a 0x3615e800c8027) (w 0xd403b800f1731 0x341c680fa801f 0x233c498800f14c2 0xaf4874889b0026))) (q (q (w 0x14f44974015806a 0x113c00cc7dd16be 0x41c4678931001e 0x5461a90e9200e) (w 0xaf400b8005000e 0x4004807b0006 0xca00acff5006a 0x884302833503de)) (q (w 0x4ec3b987ed0842 0x62c10a8b4d040a 0x1e4c39f877715b6 0xcf472b88ed0f1a) (w 0xaf403d81070da2 0xe9a00dc63b006a 0x7c45de83870aa6 0x81412085df0bfe))))) (q (q (q (q (w 0x2b6c0c5821500f2 0x1e4c39f8a0d15ca 0x3bc200ec63b0f1a 0x7c42ba800d010a) (w 0xd1c1a1838b125e 0x741e583c90052 0x24c44678035057a 0x12d42bf8c0e801b)) (q (w 0x108c03f8189070e 0x119c54981530f76 0x177c2f185ff04ea 0x2d3410282470bfa) (w 0x2b944158adb00f2 0x1e3c3c98a0d14f2 0x18ec15e83cb0f1a 0x81200ec103020a))) (q (q (w 0x2cc440186230bbe 0x54c03c8769141a 0x40c00e83470686 0x24c4499800d020a) (w 0x226c31d801b119e 0x12244e890e9200e 0x548238035002e 0x1ec0048ee30006)) (q (w 0x1400086d7000e 0x563bc8f0a801b 0xf43d587791b85 0x195c6e8401b80f6) (w 0xab4030809d005a 0x423400987d1003e 0x131c78b83d70da2 0x41c19e8c5d18de)))) (q (q (q (w 0x4e03d8035200e 0x173c01e87ab0029 0x31746378f170026 0xd43688107067a) (w 0x24ba009c07b200e 0x55400c401596be 0x14e401a800f0042 0x4c498889b21d2)) (q (w 0x340048007000a 0x6a007c0170002 0xa400a40199e2e 0xaec2f6873f0f1a) (w 0x222c01580148037 0xd1c0a940158262 0x21f41c78a4f0616 0x6c0828103002a))) (q (q (w 0x2e6423582bb0fba 0x173c49a801918de 0x4c4678931001e 0xd487490071136) (w 0x240068005000e 0x482380170002 0x2aa4000c0011dc6 0x28f405f808a800b)) (q (w 0xdf2004c03500f6 0xc00882bd0692 0x20c00280010682 0xe00b803500f6) (w 0x1dc7bf82ad102d 0x2e9424e8477196e 0x21fc42b84c71512 0x3fc7bf400d8d8e)))))))) (q (q (w 0x127423b8cb700ee 0x20fc2638a89174a 0xd0462e8003001a 0xd40418d39000a) (w 0x4004807b147a 0xac0334003802e 0x13ac2a6869f00be 0x4045e98bef09c2)) (q (w 0x20c0048fe30006 0x1c01a8a3d1fe6 0x1ec00280010682 0x275c0008aa5002e) (w 0x76451e40018002 0xdc00080231346 0x16 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h76 h91 h95 h97 h108 h114
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2546962 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3823,(R u1 Z8 1),(R u1 Z8 1)⟩,Z917,Z1770,Z2664⟩,⟨⟨Z309,(R Z3939 u76 76),Z309,Z309⟩,(R u82 Z1119 82),(R u98 Z1948 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z512,Z4015,Z512,Z512⟩,(R Z1287 u91 91),(R Z2116 u97 97),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z722,Z4101,Z722,Z722⟩,Z1509,Z2342,Z3591⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z974 18),(R u34 Z1811 34),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z345,Z3957,Z345,Z345⟩,(R u95 Z1163 95),Z2011,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R (R Z562 u76 76) u91 91),Z4033,(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,(R u82 Z1331 82),(R u98 Z2161 98),Z3372⟩,⟨⟨Z778,Z4120,Z778,Z778⟩,Z1538,Z2371,Z3641⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3902,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1027,Z1872,Z2768⟩,⟨⟨Z401,Z3976,Z401,Z401⟩,Z1196,Z2044,(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z634,Z4051,Z634,Z634⟩,Z1404,(R u108 Z2261 108),Z3462⟩,⟨⟨Z794,Z4138,Z794,Z794⟩,Z1606,(R u108 Z2472 108),Z3706⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z3921 u76 76),(R Z270 u2 2),(R Z270 u2 2)⟩,Z1074,(R Z1903 u97 97),(R Z2804 u114 114)⟩,⟨⟨(R u65 Z440 65),Z3995,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1229,Z2064,(R u108 Z3111 108)⟩,⟨⟨Z663,Z4070,Z663,Z663⟩,(R (R Z1473 u31 31) u61 61),Z2311,Z3524⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z4162,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,(R u34 (R u1 Z1669 1) 34),(R u59 Z2602 59),Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3830,(R u65 Z24 65),(R u65 Z24 65)⟩,Z935,Z1780,Z2679⟩,⟨⟨Z317,Z3943,Z317,Z317⟩,Z1129,Z1958,(R u59 Z2916 59)⟩,⟨⟨Z519,Z4019,Z519,Z519⟩,(R u18 Z1297 18),(R u34 Z2126 34),Z3317⟩,⟨⟨Z735,Z4106,Z735,Z735⟩,Z1514,Z2357,Z3602⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3873,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z985 18),(R u98 Z1826 98),Z2732⟩,⟨⟨Z352,Z3961,Z352,Z352⟩,(R u95 Z1172 95),Z2018,Z2989⟩,⟨⟨(R Z588 u44 44),(R Z4038 u91 91),(R Z588 u44 44),(R Z588 u44 44)⟩,(R u59 Z1345 59),(R u59 Z2190 59),Z3397⟩,⟨⟨Z782,Z4124,Z782,Z782⟩,Z1542,Z2377,Z3651⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3907,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1043,Z1881,Z2782⟩,⟨⟨Z405,Z3980,Z405,Z405⟩,Z1202,Z2051,(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z645,Z4056,Z645,Z645⟩,Z1412,(R u108 (R Z2273 u76 76) 108),Z3467⟩,⟨⟨Z805,Z4145,Z805,Z805⟩,(R (R Z1630 u31 31) u64 64),Z2488,Z3735⟩⟩,⟨⟨⟨Z277,(R Z3925 u76 76),Z277,Z277⟩,(R u18 Z1081 18),(R u34 Z1910 34),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u65 Z447 65),Z3999,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1235,Z2091,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z671,Z4076,Z671,Z671⟩,Z1478,(R (R Z2325 u111 111) u125 125),Z3538⟩,⟨⟨(R u82 (R u65 Z864 65) 82),Z4166,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,(R u34 Z1720 34),(R u59 Z2614 59),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3848,(R u65 Z29 65),(R u65 Z29 65)⟩,Z953,Z1791,Z2690⟩,⟨⟨Z330,Z3947,Z330,Z330⟩,(R (R Z1153 u31 31) u55 55),(R (R Z1983 u47 47) u55 55),Z2946⟩,⟨⟨Z529,Z4024,Z529,Z529⟩,(R u18 Z1306 18),(R u108 (R u98 Z2145 98) 108),Z3323⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z4111,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,Z1526,Z2362,Z3616⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3878,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1000 82),(R u108 (R u98 Z1836 98) 108),(R Z2749 u119 119)⟩,⟨⟨Z377,Z3965,Z377,Z377⟩,Z1185,Z2028,Z2997⟩,⟨⟨Z622,(R Z4042 u91 91),Z622,Z622⟩,(R u59 Z1357 59),(R u108 Z2205 108),Z3434⟩,⟨⟨Z786,Z4129,Z786,Z786⟩,Z1548,Z2381,Z3680⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3913,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1053,Z1888,Z2789⟩,⟨⟨(R u1 Z415 1),(R Z3984 u91 91),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1218,Z2055,(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨Z650,Z4061,Z650,Z650⟩,Z1438,Z2281,Z3493⟩,⟨⟨Z818,Z4153,Z818,Z818⟩,(R u95 Z1635 95),(R (R Z2538 u97 97) u114 114),Z3756⟩⟩,⟨⟨⟨Z293,(R Z3930 u76 76),Z293,Z293⟩,(R u18 Z1095 18),(R u34 Z1924 34),Z2897⟩,⟨⟨Z455,Z4007,Z455,Z455⟩,Z1259,Z2100,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z694,Z4081,Z694,Z694⟩,(R Z1498 u125 125),Z2330,Z3553⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1739 98),(R (R Z2642 u119 119) u123 123),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3854,(R u1 Z91 1),(R u1 Z91 1)⟩,Z970,(R Z1796 u97 97),(R Z2697 u114 114)⟩,⟨⟨Z336,Z3952,Z336,Z336⟩,(R u95 Z1157 95),(R Z2006 u111 111),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z551,Z4029,Z551,Z551⟩,(R u82 Z1323 82),(R u108 (R u98 Z2154 98) 108),Z3335⟩,⟨⟨(R u95 Z764 95),Z4115,(R u95 Z764 95),(R u95 Z764 95)⟩,Z1533,Z2367,Z3620⟩⟩,⟨⟨⟨Z194,Z3896,Z194,Z194⟩,(R u82 Z1010 82),(R u108 (R u98 Z1840 98) 108),Z2753⟩,⟨⟨Z387,Z3970,Z387,Z387⟩,Z1189,Z2040,Z3010⟩,⟨⟨Z630,(R Z4047 u91 91),Z630,Z630⟩,Z1395,(R u108 Z2252 108),Z3451⟩,⟨⟨Z790,Z4133,Z790,Z790⟩,(R u127 (R u95 Z1594 95) 127),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3688⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3917,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1065,Z1898,Z2799⟩,⟨⟨(R u1 Z423 1),Z3988,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1225,Z2060,(R u59 Z3073 59)⟩,⟨⟨Z654,Z4065,Z654,Z654⟩,Z1455,(R (R Z2300 u47 47) u61 61),Z3500⟩,⟨⟨(R Z826 u76 76),Z4157,(R Z826 u76 76),(R Z826 u76 76)⟩,(R Z1658 u128 128),(R u34 (R u18 Z2560 18) 34),Z3762⟩⟩,⟨⟨⟨Z302,(R Z3935 u76 76),Z302,Z302⟩,(R u82 Z1109 82),(R u98 Z1938 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z491,Z4011,Z491,Z491⟩,Z1280,Z2109,Z3221⟩,⟨⟨Z718,Z4093,Z718,Z718⟩,Z1503,Z2336,Z3574⟩,⟨(R u82 Z906 82),Z1752,Z2647,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3826,(R u1 Z9 1),(R u1 Z9 1)⟩,Z922,Z1777,Z2665⟩,⟨⟨Z310,Z3940,Z310,Z310⟩,(R u82 Z1120 82),(R u98 Z1949 98),(R Z2911 u128 128)⟩,⟨⟨Z513,Z4016,Z513,Z513⟩,Z1288,Z2117,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z723,Z4103,Z723,Z723⟩,Z1510,Z2343,Z3594⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3864,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z981 18),(R u34 Z1812 34),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z346,Z3958,Z346,Z346⟩,(R u95 Z1166 95),Z2013,Z2965⟩,⟨⟨(R (R Z563 u76 76) u91 91),(R Z4034 u91 91),(R (R Z563 u76 76) u91 91),(R (R Z563 u76 76) u91 91)⟩,(R u82 Z1332 82),Z2170,Z3373⟩,⟨⟨Z779,Z4121,Z779,Z779⟩,Z1539,Z2374,Z3642⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3903,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1032,Z1874,Z2778⟩,⟨⟨Z402,Z3977,Z402,Z402⟩,Z1197,Z2045,(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨Z637,Z4053,Z637,Z637⟩,Z1406,(R u108 Z2266 108),Z3463⟩,⟨⟨Z795,Z4139,Z795,Z795⟩,Z1620,(R u108 Z2474 108),Z3716⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z3922 u76 76),(R Z272 u2 2),(R Z272 u2 2)⟩,Z1075,(R Z1904 u97 97),(R Z2805 u114 114)⟩,⟨⟨(R u65 Z441 65),Z3996,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1230,Z2076,Z3112⟩,⟨⟨Z664,Z4073,Z664,Z664⟩,(R u95 Z1474 95),Z2320,Z3525⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4163,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,(R u34 Z1714 34),(R u59 Z2603 59),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3831,(R u65 Z25 65),(R u65 Z25 65)⟩,Z936,Z1781,Z2680⟩,⟨⟨Z318,(R Z3944 u91 91),Z318,Z318⟩,Z1132,Z1962,(R u59 Z2926 59)⟩,⟨⟨Z522,Z4020,Z522,Z522⟩,(R u18 Z1299 18),(R u34 Z2134 34),Z3318⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4108,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,Z1515,Z2358,Z3613⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3874,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z997 82),(R u108 (R u98 Z1827 98) 108),Z2736⟩,⟨⟨Z353,Z3962,Z353,Z353⟩,(R Z1178 u119 119),Z2019,Z2992⟩,⟨⟨(R Z590 u44 44),(R Z4039 u91 91),(R Z590 u44 44),(R Z590 u44 44)⟩,(R u59 Z1350 59),(R (R Z2192 u44 44) u47 47),Z3399⟩,⟨⟨Z783,Z4125,Z783,Z783⟩,Z1545,Z2378,Z3652⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3908,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1044,Z1882,Z2783⟩,⟨⟨Z406,Z3981,Z406,Z406⟩,Z1212,Z2052,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z646,Z4057,Z646,Z646⟩,Z1413,(R u108 (R Z2274 u76 76) 108),Z3488⟩,⟨⟨Z807,Z4147,Z807,Z807⟩,(R (R Z1631 u31 31) u64 64),Z2512,Z3738⟩⟩,⟨⟨⟨Z282,(R Z3926 u76 76),Z282,Z282⟩,(R u18 Z1087 18),(R u34 Z1916 34),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4000,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1236,Z2093,Z3177⟩,⟨⟨Z677,Z4077,Z677,Z677⟩,Z1479,(R (R Z2326 u111 111) u125 125),Z3540⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4167,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R u34 (R Z1729 u2 2) 34),Z2623,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3849,(R u65 Z31 65),(R u65 Z31 65)⟩,Z962,Z1792,Z2691⟩,⟨⟨Z331,Z3949,Z331,Z331⟩,(R (R Z1154 u31 31) u55 55),(R (R Z1984 u47 47) u55 55),Z2947⟩,⟨⟨Z530,Z4025,Z530,Z530⟩,(R u82 Z1316 82),(R u98 Z2148 98),Z3325⟩,⟨⟨Z755,Z4112,Z755,Z755⟩,Z1529,Z2363,Z3617⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3879,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1007 82),(R u98 Z1837 98),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z378,Z3966,Z378,Z378⟩,Z1186,Z2031,Z2998⟩,⟨⟨Z624,(R Z4044 u91 91),Z624,Z624⟩,(R u59 Z1361 59),Z2211,Z3437⟩,⟨⟨Z787,Z4130,Z787,Z787⟩,(R u127 (R u95 Z1583 95) 127),Z2435,Z3682⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3914,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1058,Z1892,Z2793⟩,⟨⟨(R u1 Z417 1),Z3985,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1222,Z2056,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z651,Z4062,Z651,Z651⟩,(R (R Z1441 u76 76) u91 91),Z2285,Z3495⟩,⟨⟨Z819,Z4154,Z819,Z819⟩,(R u95 Z1637 95),(R (R Z2539 u97 97) u114 114),Z3758⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z3931 u76 76),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1100,(R u98 Z1932 98),Z2898⟩,⟨⟨Z459,Z4008,Z459,Z459⟩,Z1260,Z2102,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z695,Z4083,Z695,Z695⟩,Z1500,Z2331,Z3560⟩,⟨(R u82 Z901 82),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2644 u123 123),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3855,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z971 18),Z1799,(R Z2699 u114 114)⟩,⟨⟨Z341,Z3953,Z341,Z341⟩,Z1158,(R (R Z2008 u111 111) u119 119),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z556,Z4030,Z556,Z556⟩,(R u82 Z1325 82),(R u108 (R u98 Z2157 98) 108),Z3337⟩,⟨⟨(R u95 Z767 95),Z4116,(R u95 Z767 95),(R u95 Z767 95)⟩,Z1534,Z2368,Z3632⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3897,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z1011 82),(R u98 Z1841 98),Z2755⟩,⟨⟨Z395,Z3971,Z395,Z395⟩,Z1190,Z2041,(R Z3015 u114 114)⟩,⟨⟨Z631,(R Z4048 u91 91),Z631,Z631⟩,Z1399,(R u108 Z2254 108),Z3452⟩,⟨⟨Z791,Z4135,Z791,Z791⟩,(R u127 (R u95 Z1595 95) 127),(R (R Z2459 u47 47) u64 64),Z3696⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z3918 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1069,(R Z1899 u97 97),(R Z2800 u114 114)⟩,⟨⟨(R u1 Z424 1),Z3989,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1226,Z2061,(R u59 Z3075 59)⟩,⟨⟨Z657,Z4067,Z657,Z657⟩,(R (R Z1469 u31 31) u61 61),(R (R Z2302 u47 47) u61 61),Z3505⟩,⟨⟨(R Z828 u76 76),Z4158,(R Z828 u76 76),(R Z828 u76 76)⟩,(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2561 18) 34),Z3763⟩⟩,⟨⟨⟨Z305,(R Z3936 u76 76),Z305,Z305⟩,(R u82 Z1113 82),(R u98 Z1942 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z492,Z4012,Z492,Z492⟩,(R Z1282 u91 91),(R Z2112 u97 97),Z3223⟩,⟨⟨Z719,Z4095,Z719,Z719⟩,Z1504,Z2338,Z3579⟩,⟨(R u82 Z907 82),Z1763,Z2652,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3827,(R u1 Z11 1),(R u1 Z11 1)⟩,Z924,Z1778,Z2671⟩,⟨⟨Z314,Z3941,Z314,Z314⟩,(R u82 Z1121 82),(R u98 Z1950 98),Z2912⟩,⟨⟨Z517,(R Z4017 u91 91),Z517,Z517⟩,(R u18 Z1290 18),(R u34 Z2122 34),(R Z3228 u125 125)⟩,⟨⟨Z724,Z4104,Z724,Z724⟩,Z1512,Z2345,Z3595⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3866,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z982 18),(R u34 Z1815 34),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z347,Z3959,Z347,Z347⟩,Z1167,Z2016,Z2966⟩,⟨⟨Z568,(R Z4035 u91 91),Z568,Z568⟩,(R u82 Z1334 82),(R u59 Z2184 59),Z3378⟩,⟨⟨Z780,Z4122,Z780,Z780⟩,Z1540,Z2375,Z3644⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3904,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1038,Z1877,Z2779⟩,⟨⟨Z403,Z3978,Z403,Z403⟩,Z1199,Z2046,(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨Z638,Z4054,Z638,Z638⟩,Z1407,(R u108 (R Z2271 u76 76) 108),Z3464⟩,⟨⟨Z796,Z4140,Z796,Z796⟩,(R (R Z1628 u31 31) u64 64),(R u108 Z2479 108),Z3724⟩⟩,⟨⟨⟨Z275,(R (R Z3923 u76 76) u91 91),Z275,Z275⟩,Z1076,Z1905,Z2859⟩,⟨⟨(R u65 Z443 65),Z3997,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1231,Z2083,(R u108 Z3113 108)⟩,⟨⟨Z665,Z4074,Z665,Z665⟩,(R u95 Z1475 95),(R (R Z2323 u111 111) u125 125),Z3527⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4164,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,(R u34 Z1715 34),(R u59 Z2608 59),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3832,(R u65 Z26 65),(R u65 Z26 65)⟩,Z941,Z1789,Z2681⟩,⟨⟨Z320,Z3945,Z320,Z320⟩,Z1135,(R (R Z1979 u47 47) u55 55),(R u59 Z2927 59)⟩,⟨⟨Z524,Z4022,Z524,Z524⟩,(R u18 Z1303 18),(R u34 Z2135 34),Z3319⟩,⟨⟨(R (R Z748 u31 31) u47 47),Z4109,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,Z1516,Z2359,Z3614⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z998 82),(R u98 Z1828 98),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z362,Z3963,Z362,Z362⟩,Z1182,Z2020,Z2994⟩,⟨⟨Z618,(R Z4040 u91 91),Z618,Z618⟩,(R u59 Z1351 59),(R u108 Z2198 108),Z3424⟩,⟨⟨Z784,Z4127,Z784,Z784⟩,Z1546,Z2379,Z3661⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3909,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1046,Z1886,Z2787⟩,⟨⟨(R u1 Z411 1),Z3982,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1215,Z2053,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z647,Z4059,Z647,Z647⟩,Z1418,(R u108 (R Z2275 u76 76) 108),Z3489⟩,⟨⟨Z812,Z4149,Z812,Z812⟩,(R u95 Z1633 95),Z2525,Z3739⟩⟩,⟨⟨⟨Z287,(R Z3928 u76 76),Z287,Z287⟩,(R u18 Z1089 18),(R u34 Z1917 34),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4005,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1247,Z2094,Z3194⟩,⟨⟨Z690,Z4078,Z690,Z690⟩,(R u95 Z1484 95),(R (R Z2328 u111 111) u125 125),Z3542⟩,⟨(R u18 Z890 18),(R u98 Z1735 98),Z2630,Z3799⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3850,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R Z964 u91 91),(R Z1794 u97 97),Z2693⟩,⟨⟨Z333,Z3950,Z333,Z333⟩,(R (R Z1155 u31 31) u55 55),Z1991,Z2948⟩,⟨⟨Z531,Z4026,Z531,Z531⟩,(R u82 Z1319 82),(R u98 Z2151 98),Z3327⟩,⟨⟨(R u95 Z758 95),Z4113,(R u95 Z758 95),(R u95 Z758 95)⟩,Z1530,Z2364,Z3618⟩⟩,⟨⟨⟨Z139,Z3881,Z139,Z139⟩,(R u82 Z1008 82),(R u98 Z1838 98),(R Z2751 u125 125)⟩,⟨⟨Z382,Z3967,Z382,Z382⟩,Z1187,Z2033,Z3003⟩,⟨⟨Z626,(R Z4045 u91 91),Z626,Z626⟩,(R Z1362 u31 31),(R (R Z2222 u111 111) u123 123),Z3439⟩,⟨⟨Z788,Z4131,Z788,Z788⟩,(R u127 (R u95 Z1588 95) 127),Z2450,Z3684⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3915,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1059,Z1893,Z2794⟩,⟨⟨(R u1 Z420 1),Z3986,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1223,Z2057,(R u59 Z3042 59)⟩,⟨⟨Z652,Z4063,Z652,Z652⟩,Z1447,(R (R Z2297 u47 47) u61 61),Z3496⟩,⟨⟨Z823,Z4155,Z823,Z823⟩,(R u95 Z1638 95),(R u34 (R u18 Z2551 18) 34),Z3759⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z3932 u76 76),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1103 82),(R u98 Z1936 98),Z2901⟩,⟨⟨Z471,Z4009,Z471,Z471⟩,Z1268,Z2103,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z701,Z4085,Z701,Z701⟩,Z1501,Z2332,Z3561⟩,⟨(R u82 Z902 82),Z1746,(R (R Z2645 u119 119) u123 123),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3857,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z972 18),(R u34 Z1800 34),Z2700⟩,⟨⟨Z342,Z3955,Z342,Z342⟩,(R u95 Z1160 95),(R (R Z2009 u111 111) u119 119),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z4031,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,(R u82 Z1328 82),(R u108 (R u98 Z2158 98) 108),Z3339⟩,⟨⟨(R Z772 u111 111),Z4118,(R Z772 u111 111),(R Z772 u111 111)⟩,Z1535,Z2369,Z3633⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3900,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z1012 82),Z1852,Z2762⟩,⟨⟨Z399,Z3972,Z399,Z399⟩,Z1191,Z2042,(R Z3016 u114 114)⟩,⟨⟨Z632,(R Z4049 u91 91),Z632,Z632⟩,Z1400,(R u108 Z2255 108),Z3458⟩,⟨⟨Z792,Z4136,Z792,Z792⟩,(R u127 (R u95 Z1599 95) 127),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3697⟩⟩,⟨⟨⟨Z244,(R Z3919 u76 76),Z244,Z244⟩,Z1070,(R Z1900 u97 97),(R Z2801 u114 114)⟩,⟨⟨(R u1 Z426 1),Z3993,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1227,Z2062,(R u59 Z3080 59)⟩,⟨⟨Z659,Z4068,Z659,Z659⟩,(R (R Z1470 u31 31) u61 61),Z2307,Z3506⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4160,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,(R u34 (R u1 Z1666 1) 34),Z2594,Z3764⟩⟩,⟨⟨⟨Z307,(R Z3937 u76 76),Z307,Z307⟩,(R u82 Z1114 82),(R u98 Z1943 98),(R Z2908 u119 119)⟩,⟨⟨Z504,Z4013,Z504,Z504⟩,(R Z1283 u91 91),(R Z2114 u97 97),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z720,Z4097,Z720,Z720⟩,Z1506,Z2339,Z3582⟩,⟨(R u82 Z910 82),Z1764,Z2653,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3829,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z934,Z1779,Z2678⟩,⟨⟨Z315,Z3942,Z315,Z315⟩,Z1126,Z1955,(R u59 Z2914 59)⟩,⟨⟨Z518,Z4018,Z518,Z518⟩,(R u18 Z1293 18),(R u34 Z2125 34),(R Z3229 u128 128)⟩,⟨⟨Z726,Z4105,Z726,Z726⟩,Z1513,Z2356,Z3596⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3868,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z983 18),(R Z1824 u44 44),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z349,Z3960,Z349,Z349⟩,(R u95 Z1169 95),Z2017,Z2972⟩,⟨⟨Z579,(R Z4036 u91 91),Z579,Z579⟩,Z1337,(R u59 Z2186 59),Z3395⟩,⟨⟨Z781,Z4123,Z781,Z781⟩,Z1541,Z2376,Z3649⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3906,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1039,Z1880,Z2781⟩,⟨⟨Z404,Z3979,Z404,Z404⟩,Z1200,Z2047,(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z639,Z4055,Z639,Z639⟩,Z1411,(R u108 (R Z2272 u76 76) 108),Z3465⟩,⟨⟨Z797,Z4141,Z797,Z797⟩,(R (R Z1629 u31 31) u64 64),(R (R Z2485 u111 111) u128 128),Z3733⟩⟩,⟨⟨⟨Z276,(R Z3924 u76 76),Z276,Z276⟩,(R u18 Z1077 18),(R u34 Z1906 34),Z2871⟩,⟨⟨(R u65 Z446 65),Z3998,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1234,Z2088,(R u108 Z3117 108)⟩,⟨⟨Z670,Z4075,Z670,Z670⟩,(R u95 Z1476 95),(R Z2324 u111 111),Z3536⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z4165,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,(R u34 Z1716 34),(R u59 Z2609 59),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3847,(R u65 Z28 65),(R u65 Z28 65)⟩,Z950,Z1790,Z2682⟩,⟨⟨Z328,Z3946,Z328,Z328⟩,(R (R Z1151 u31 31) u55 55),(R (R Z1982 u47 47) u55 55),(R u59 Z2928 59)⟩,⟨⟨Z525,Z4023,Z525,Z525⟩,(R u18 Z1305 18),(R u34 Z2137 34),Z3321⟩,⟨⟨(R (R Z749 u31 31) u47 47),Z4110,(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,Z1525,Z2361,Z3615⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3877,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z999 82),(R u98 Z1829 98),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z372,(R Z3964 u91 91),Z372,Z372⟩,Z1184,Z2021,Z2995⟩,⟨⟨Z621,(R Z4041 u91 91),Z621,Z621⟩,(R u59 Z1356 59),(R u108 Z2200 108),Z3432⟩,⟨⟨Z785,Z4128,Z785,Z785⟩,Z1547,Z2380,Z3668⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3912,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1048,Z1887,Z2788⟩,⟨⟨(R u1 Z414 1),(R Z3983 u91 91),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1217,Z2054,(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨Z648,Z4060,Z648,Z648⟩,Z1433,Z2276,Z3491⟩,⟨⟨Z817,Z4151,Z817,Z817⟩,(R u95 Z1634 95),(R (R Z2537 u97 97) u114 114),Z3741⟩⟩,⟨⟨⟨Z288,(R Z3929 u76 76),Z288,Z288⟩,(R u18 Z1094 18),(R u34 Z1923 34),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u65 Z452 65),Z4006,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1248,Z2096,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z692,Z4079,Z692,Z692⟩,(R u95 Z1485 95),Z2329,Z3543⟩,⟨(R u18 Z891 18),(R u98 Z1736 98),(R (R Z2641 u119 119) u123 123),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3852,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z967 u91 91),(R Z1795 u97 97),(R Z2696 u114 114)⟩,⟨⟨Z335,Z3951,Z335,Z335⟩,Z1156,(R (R Z2005 u111 111) u119 119),Z2958⟩,⟨⟨Z536,Z4028,Z536,Z536⟩,(R u82 Z1322 82),(R u98 Z2152 98),Z3328⟩,⟨⟨(R u95 Z762 95),Z4114,(R u95 Z762 95),(R u95 Z762 95)⟩,Z1532,Z2365,Z3619⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),(R Z3895 u76 76),(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R u82 Z1009 82),(R u108 (R u98 Z1839 98) 108),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z383,Z3969,Z383,Z383⟩,Z1188,Z2039,Z3004⟩,⟨⟨Z628,(R Z4046 u91 91),Z628,Z628⟩,Z1394,(R u108 Z2250 108),Z3445⟩,⟨⟨Z789,Z4132,Z789,Z789⟩,(R u127 (R u95 Z1589 95) 127),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3686⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3916,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1064,Z1894,Z2795⟩,⟨⟨(R u1 Z421 1),Z3987,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1224,Z2059,Z3071⟩,⟨⟨Z653,Z4064,Z653,Z653⟩,Z1453,(R (R Z2299 u47 47) u61 61),Z3498⟩,⟨⟨(R Z824 u76 76),Z4156,(R Z824 u76 76),(R Z824 u76 76)⟩,(R u95 Z1640 95),(R u34 (R u18 Z2557 18) 34),Z3761⟩⟩,⟨⟨⟨Z300,(R Z3934 u76 76),Z300,Z300⟩,(R u82 Z1107 82),(R u98 Z1937 98),Z2904⟩,⟨⟨Z472,Z4010,Z472,Z472⟩,Z1271,Z2106,Z3220⟩,⟨⟨Z705,Z4091,Z705,Z705⟩,Z1502,Z2333,Z3572⟩,⟨(R u82 Z903 82),Z1751,(R (R Z2646 u119 119) u123 123),Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3860,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z973 18),(R u34 Z1802 34),Z2710⟩,⟨⟨Z344,Z3956,Z344,Z344⟩,Z1161,(R (R Z2010 u111 111) u119 119),(R Z2962 u123 123)⟩,⟨⟨(R (R Z561 u76 76) u91 91),Z4032,(R (R Z561 u76 76) u91 91),(R (R Z561 u76 76) u91 91)⟩,(R u82 Z1329 82),(R u98 Z2160 98),Z3341⟩,⟨⟨Z777,Z4119,Z777,Z777⟩,Z1536,Z2370,Z3639⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z3901 u91 91),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1023,Z1866,Z2767⟩,⟨⟨Z400,Z3975,Z400,Z400⟩,Z1192,Z2043,(R Z3017 u114 114)⟩,⟨⟨Z633,Z4050,Z633,Z633⟩,Z1401,(R u108 Z2257 108),Z3460⟩,⟨⟨Z793,Z4137,Z793,Z793⟩,(R u95 (R Z1600 u91 91) 95),(R (R Z2461 u44 44) u64 64),Z3703⟩⟩,⟨⟨⟨Z247,(R Z3920 u76 76),Z247,Z247⟩,Z1072,(R Z1901 u97 97),(R Z2802 u114 114)⟩,⟨⟨(R u65 Z437 65),Z3994,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1228,Z2063,(R (R Z3097 u44 44) u64 64)⟩,⟨⟨Z660,Z4069,Z660,Z660⟩,(R (R Z1471 u31 31) u61 61),Z2309,Z3521⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z4161,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,(R u34 (R u1 Z1668 1) 34),(R u59 Z2596 59),Z3765⟩⟩,⟨⟨⟨Z308,(R Z3938 u76 76),Z308,Z308⟩,(R u82 Z1115 82),(R u98 Z1944 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z4014,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,Z1286,(R Z2115 u97 97),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z721,Z4099,Z721,Z721⟩,Z1507,Z2341,Z3589⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1765,Z2654,Z3817⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
