import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s1779004 : Store4 := (node (node (node (node (node (lf 155655) (lf 14430134419) (lf 155655) (lf 155655)) (node (lf 47832447000599) (lf 7449731119) (lf 47832447000599) (lf 47832447000599)) (node (lf 385067) (lf 3326245) (lf 385067) (lf 385067)) (node (lf 136352328261784) (lf 3473791) (lf 136352328261784) (lf 136352328261784))) (node (node (lf 1812062219) (lf 16711884953) (lf 1812062219) (lf 1812062219)) (node (lf 101715094462601) (lf 8121147447) (lf 101715094462601) (lf 101715094462601)) (node (lf 96218677297294) (lf 3473723) (lf 96218677297294) (lf 96218677297294)) (node (lf 4362592311) (lf 113260301500446) (lf 4362592311) (lf 4362592311))) (node (node (lf 43433863553039) (lf 1802456) (lf 43433863553039) (lf 43433863553039)) (node (lf 990895282651873420) (lf 1711438234393477180) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 3691421747) (lf 3359067) (lf 3691421747) (lf 3691421747)) (node (lf 12953551032) (lf 131954281152576) (lf 12953551032) (lf 12953551032))) (node (node (lf 1812127763) (lf 7315480619) (lf 1812127763) (lf 1812127763)) (node (lf 35736342700049) (lf 8658034753) (lf 35736342700049) (lf 35736342700049)) (node (lf 101167352037526) (lf 3375481) (lf 101167352037526) (lf 101167352037526)) (lf 44535523106831))) (node (node (node (lf 1204363) (lf 103367511432038939215151126) (lf 1204363) (lf 1204363)) (node (lf 118207768879251) (lf 111225898279995991998988336) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094042157) (lf 3359023) (lf 4094042157) (lf 4094042157)) (node (lf 1414164371210584090) (lf 105562780467216) (lf 1414164371210584090) (lf 1414164371210584090))) (node (node (lf 13624254603) (lf 1810525) (lf 13624254603) (lf 13624254603)) (node (lf 1269787) (lf 66528440393785) (lf 1269787) (lf 1269787)) (node (lf 35737416622097) (lf 3522881) (lf 35737416622097) (lf 35737416622097)) (node (lf 516143) (lf 100067235512366) (lf 516143) (lf 516143))) (node (node (lf 87420906365063) (lf 1892455) (lf 87420906365063) (lf 87420906365063)) (node (lf 86441664369572614550798358) (lf 1056831) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4094074931) (lf 3514795) (lf 4094074931) (lf 4094074931)) (node (lf 1630279) (lf 131955220676686) (lf 1630279) (lf 1630279))) (node (node (lf 10403094675) (lf 925805) (lf 10403094675) (lf 10403094675)) (node (lf 56628540153895) (lf 3293443) (lf 56628540153895) (lf 56628540153895)) (node (lf 66524816023607) (lf 3473785) (lf 66524816023607) (lf 66524816023607)) (lf 100949364644899552838074382))) (node (node (node (lf 13355786375) (lf 118211661586583) (lf 13355786375) (lf 13355786375)) (node (lf 118207768879239) (lf 16174940336) (lf 118207768879239) (lf 118207768879239)) (node (lf 91277957943850287122169870) (lf 3522863) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 499765) (lf 100065759117336) (lf 499765) (lf 499765))) (node (node (lf 11476885643) (lf 1810588) (lf 11476885643) (lf 11476885643)) (node (lf 253979) (lf 113643749955258445950812216) (lf 253979) (lf 253979)) (node (lf 62126769446953) (lf 3408207) (lf 62126769446953) (lf 62126769446953)) (node (lf 1581121) (lf 105565330604086) (lf 1581121) (lf 1581121))) (node (node (lf 113810124955787) (lf 1892518) (lf 113810124955787) (lf 113810124955787)) (node (lf 10671571094) (lf 909407) (lf 10671571094) (lf 10671571094)) (node (lf 93696104730989123407855638) (lf 3457383) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 127008023044231) (lf 1884262) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 14161207443) (lf 7584211047) (lf 14161207443) (lf 14161207443)) (node (lf 127005875364007) (lf 3547567) (lf 127005875364007) (lf 127005875364007)) (node (lf 66524816023577) (lf 3391869) (lf 66524816023577) (lf 66524816023577)) (lf 113813011087502))) (node (node (node (lf 11208417415) (lf 1777753) (lf 11208417415) (lf 11208417415)) (node (lf 118208171532423) (lf 8121131093) (lf 118208171532423) (lf 118208171532423)) (node (lf 792729753094504590) (lf 3424567) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1573053) (lf 86871887822876) (lf 1573053) (lf 1573053))) (node (node (lf 9664831626) (lf 6376054863) (lf 9664831626) (lf 9664831626)) (node (lf 121508719730843) (lf 16711876792) (lf 121508719730843) (lf 121508719730843)) (node (lf 132504104607889) (lf 3359063) (lf 132504104607889) (lf 132504104607889)) (node (lf 96718788228421268288176160) (lf 113262583201856) (lf 96718788228421268288176160) (lf 96718788228421268288176160))) (node (node (lf 113811198828687) (lf 66527500755017) (lf 113811198828687) (lf 113811198828687)) (node (lf 35736342749209) (lf 1056889) (lf 35736342749209) (lf 35736342749209)) (node (lf 101717107859607) (lf 3375473) (lf 101717107859607) (lf 101717107859607)) (node (lf 1663051) (lf 136354877866086) (lf 1663051) (lf 1663051))) (node (node (lf 10470203538) (lf 909391) (lf 10470203538) (lf 10470203538)) (node (lf 126456052375686) (lf 3473695) (lf 126456052375686) (lf 126456052375686)) (node (lf 136902151184537) (lf 3359103) (lf 136902151184537) (lf 136902151184537)) (lf 14027448465)))) (node (node (node (node (lf 141838208024582) (lf 14363025554) (lf 141838208024582) (lf 141838208024582)) (node (lf 30238650327059) (lf 1974385) (lf 30238650327059) (lf 30238650327059)) (node (lf 352267) (lf 3211559) (lf 352267) (lf 352267)) (node (lf 1414164371881738282) (lf 3506559) (lf 1414164371881738282) (lf 1414164371881738282))) (node (node (lf 2885902347) (lf 1558297154291384346) (lf 2885902347) (lf 2885902347)) (node (lf 972878684850667668) (lf 7986798679) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1450033) (lf 3522875) (lf 1450033) (lf 1450033)) (node (lf 4362592303) (lf 117658348077086) (lf 4362592303) (lf 4362592303))) (node (node (lf 43433863667727) (lf 1802448) (lf 43433863667727) (lf 43433863667727)) (node (lf 990895282651824268) (lf 1056887) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1378131176279400466) (lf 3391835) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 12953551024) (lf 136352327729216) (lf 12953551024) (lf 12953551024))) (node (node (lf 3422740499) (lf 6644391979) (lf 3422740499) (lf 3422740499)) (node (lf 434217) (lf 8657969217) (lf 434217) (lf 434217)) (node (lf 100617260679318) (lf 3408249) (lf 100617260679318) (lf 100617260679318)) (lf 100949364644900102929465414))) (node (node (node (lf 9799024774) (lf 103367511432038939215052822) (lf 9799024774) (lf 9799024774)) (node (lf 87421443301511) (lf 111225898279995991730552880) (lf 87421443301511) (lf 87421443301511)) (node (lf 1433647) (lf 3408175) (lf 1433647) (lf 1433647)) (node (lf 1548349) (lf 113259361976336) (lf 1548349) (lf 1548349))) (node (node (lf 10403045515) (lf 761941) (lf 10403045515) (lf 10403045515)) (node (lf 2080612379) (lf 66528440295481) (lf 2080612379) (lf 2080612379)) (node (lf 62126769446959) (lf 3547567) (lf 62126769446959) (lf 62126769446959)) (node (lf 516127) (lf 105564793733166) (lf 516127) (lf 516127))) (node (node (lf 96217938927759) (lf 108203214782563847118798918) (lf 96217938927759) (lf 96217938927759)) (node (lf 86441664369572614550798350) (lf 974959) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4094107701) (lf 3260771) (lf 4094107701) (lf 4094107701)) (node (lf 56630687948871) (lf 1753174) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 14161191059) (lf 7584194637) (lf 14161191059) (lf 14161191059)) (node (lf 56628540203047) (lf 3350935) (lf 56628540203047) (lf 56628540203047)) (node (lf 66524279136281) (lf 3187075) (lf 66524279136281) (lf 66524279136281)) (lf 114363102478534))) (node (node (node (lf 10134610055) (lf 118761685926038) (lf 10134610055) (lf 10134610055)) (node (lf 100615985488019) (lf 16174940336) (lf 100615985488019) (lf 100615985488019)) (node (lf 91277957943850287122137102) (lf 3162419) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 499757) (lf 117657945423896) (lf 499757) (lf 499757))) (node (node (lf 13624369291) (lf 778327) (lf 13624369291) (lf 13624369291)) (node (lf 87421711769747) (lf 113643749955258445145505848) (lf 87421711769747) (lf 87421711769747)) (node (lf 62126769446929) (lf 3440975) (lf 62126769446929) (lf 62126769446929)) (node (lf 35737953509409) (lf 117659958689846) (lf 35737953509409) (lf 35737953509409))) (node (node (lf 113811198697611) (lf 15503769766) (lf 113811198697611) (lf 113811198697611)) (node (lf 10671571086) (lf 909375) (lf 10671571086) (lf 10671571086)) (node (lf 93696104730989123407757334) (lf 3391851) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 117661570228358) (lf 1966192) (lf 117661570228358) (lf 117661570228358))) (node (node (lf 12013756563) (lf 7584211023) (lf 12013756563) (lf 12013756563)) (node (lf 127005875298439) (lf 3383707) (lf 127005875298439) (lf 127005875298439)) (node (lf 106115288719513) (lf 3416479) (lf 106115288719513) (lf 106115288719513)) (lf 1712209))) (node (node (node (lf 13356032135) (lf 66526426882073) (lf 13356032135) (lf 13356032135)) (node (lf 118209782210711) (lf 8121131061) (lf 118209782210711) (lf 118209782210711)) (node (lf 96768768688294) (lf 3522871) (lf 96768768688294) (lf 96768768688294)) (node (lf 12886450332) (lf 1277980) (lf 12886450332) (lf 12886450332))) (node (node (lf 1171471) (lf 6376054815) (lf 1171471) (lf 1171471)) (node (lf 121508719730837) (lf 16711876792) (lf 121508719730837) (lf 121508719730837)) (node (lf 105564995960976) (lf 3424599) (lf 105564995960976) (lf 105564995960976)) (node (lf 96718788228421268019740704) (lf 117660629778496) (lf 96718788228421268019740704) (lf 96718788228421268019740704))) (node (node (lf 792713258540826760) (lf 66527500754985) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 35736342749201) (lf 1056881) (lf 35736342749201) (lf 35736342749201)) (node (lf 100617327796375) (lf 3441009) (lf 100617327796375) (lf 100617327796375)) (node (lf 647243) (lf 136355548954736) (lf 647243) (lf 647243))) (node (node (lf 1237015) (lf 909359) (lf 1237015) (lf 1237015)) (node (lf 3288670247) (lf 3522847) (lf 3288670247) (lf 3288670247)) (node (lf 105565532897432) (lf 3383707) (lf 105565532897432) (lf 105565532897432)) (lf 16174948497)))) (node (node (node (node (lf 1138823) (lf 7852499029) (lf 1138823) (lf 1138823)) (node (lf 30238650327047) (lf 111225898279995991999184976) (lf 30238650327047) (lf 30238650327047)) (node (lf 1400970) (lf 3309863) (lf 1400970) (lf 1400970)) (node (lf 1414164371881738266) (lf 3539327) (lf 1414164371881738266) (lf 1414164371881738266))) (node (node (lf 10403029131) (lf 1558297154291318810) (lf 10403029131) (lf 10403029131)) (node (lf 972878684850667656) (lf 7986798647) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 62125695688749) (lf 3375425) (lf 62125695688749) (lf 62125695688749)) (node (lf 4362592287) (lf 1294366) (lf 4362592287) (lf 4362592287))) (node (node (lf 87420906365067) (lf 1769680) (lf 87420906365067) (lf 87420906365067)) (node (lf 1302559) (lf 1056879) (lf 1302559) (lf 1302559)) (node (lf 12282388627) (lf 3473755) (lf 12282388627) (lf 12282388627)) (node (lf 12953518256) (lf 117661569302606) (lf 12953518256) (lf 12953518256))) (node (node (lf 3422773267) (lf 1630363545496010794) (lf 3422773267) (lf 3422773267)) (node (lf 160532187676712) (lf 3162371) (lf 160532187676712) (lf 160532187676712)) (node (lf 1515577) (lf 3424633) (lf 1515577) (lf 1515577)) (lf 100949364644900102929465358))) (node (node (node (lf 2617368583) (lf 119311441748119) (lf 2617368583) (lf 2617368583)) (node (lf 100615985504407) (lf 1974480) (lf 100615985504407) (lf 100615985504407)) (node (lf 26941189316623) (lf 3457327) (lf 26941189316623) (lf 26941189316623)) (node (lf 4362575901) (lf 1179664) (lf 4362575901) (lf 4362575901))) (node (node (lf 11476787339) (lf 761933) (lf 11476787339) (lf 11476787339)) (node (lf 2080612379) (lf 66528306077753) (lf 2080612379) (lf 2080612379)) (node (lf 62126769446957) (lf 3342661) (lf 62126769446957) (lf 62126769446957)) (node (lf 4228309039) (lf 1425454) (lf 4228309039) (lf 4228309039))) (node (node (lf 113810124972175) (lf 108203214782563847118569510) (lf 113810124972175) (lf 113810124972175)) (node (lf 86441664369572614550765582) (lf 974943) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1499191) (lf 3359079) (lf 1499191) (lf 1499191)) (node (lf 127008023109831) (lf 126458199326806) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 10403111059) (lf 7584194605) (lf 10403111059) (lf 10403111059)) (node (lf 10847144912192706764806) (lf 3449251) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 66524816023605) (lf 3219847) (lf 66524816023605) (lf 66524816023605)) (lf 114363102478478))) (node (node (node (lf 11208351879) (lf 118761685827734) (lf 11208351879) (lf 11208351879)) (node (lf 118208171532435) (lf 1728691) (lf 118208171532435) (lf 118208171532435)) (node (lf 91277957943849737030778894) (lf 3277107) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 499741) (lf 1245208) (lf 499741) (lf 499741))) (node (node (lf 13624500363) (lf 778319) (lf 13624500363) (lf 13624500363)) (node (lf 87421711769739) (lf 2040024) (lf 87421711769739) (lf 87421711769739)) (node (lf 106114751783057) (lf 3457359) (lf 106114751783057) (lf 106114751783057)) (node (lf 96718788228421268288241712) (lf 1490998) (lf 96718788228421268288241712) (lf 96718788228421268288241712))) (node (node (lf 96217938911367) (lf 15503769766) (lf 96217938911367) (lf 96217938911367)) (node (lf 10671538318) (lf 778303) (lf 10671538318) (lf 10671538318)) (node (lf 101717107957927) (lf 3457387) (lf 101717107957927) (lf 101717107957927)) (node (lf 126457663250566) (lf 2031736) (lf 126457663250566) (lf 126457663250566))) (node (node (lf 14161240211) (lf 7584210991) (lf 14161240211) (lf 14161240211)) (node (lf 100067236438150) (lf 3359007) (lf 100067236438150) (lf 100067236438150)) (node (lf 136902151184567) (lf 3473789) (lf 136902151184567) (lf 136902151184567)) (lf 62127843434513))) (node (node (node (lf 9664798854) (lf 16711885015) (lf 9664798854) (lf 9664798854)) (node (lf 118209782145159) (lf 8121147495) (lf 118209782145159) (lf 118209782145159)) (node (lf 96768768688270) (lf 3359035) (lf 96768768688270) (lf 96768768688270)) (node (lf 1548444) (lf 100066161770526) (lf 1548444) (lf 1548444))) (node (node (lf 25840603766799) (lf 14832836817) (lf 25840603766799) (lf 25840603766799)) (node (lf 990878240020267148) (lf 7315628093) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 131954281685166) (lf 3473751) (lf 131954281685166) (lf 131954281685166)) (node (lf 106115557171377) (lf 1572928) (lf 106115557171377) (lf 106115557171377))) (node (node (lf 936828446616682632) (lf 66528037642313) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 35736342732825) (lf 1056833) (lf 35736342732825) (lf 35736342732825)) (node (lf 101167352135846) (lf 3457393) (lf 101167352135846) (lf 101167352135846)) (lf 1663114)) (node (node (lf 30238650343447) (lf 7449927759) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825541159) (lf 3178789) (lf 3825541159) (lf 3825541159)) (node (lf 136352328261814) (lf 3408255) (lf 136352328261814) (lf 136352328261814)) (lf 131955422773392)))) (node (node (node (node (lf 1204359) (lf 1761367) (lf 1204359) (lf 1204359)) (node (lf 47832447049751) (lf 111225898279995991999184944) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094009387) (lf 3326247) (lf 4094009387) (lf 4094009387)) (node (lf 1414164371881672730) (lf 86871082516496) (lf 1414164371881672730) (lf 1414164371881672730))) (node (node (lf 11476770955) (lf 1558297153620230170) (lf 11476770955) (lf 11476770955)) (node (lf 972878684850651272) (lf 7986667575) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 62125695688745) (lf 3408193) (lf 62125695688745) (lf 62125695688745)) (node (lf 516151) (lf 131951999451166) (lf 516151) (lf 516151))) (node (node (lf 96216999387275) (lf 23757373539) (lf 96216999387275) (lf 96216999387275)) (node (lf 17044242358287) (lf 1056863) (lf 17044242358287) (lf 17044242358287)) (node (lf 12215279762) (lf 3318163) (lf 12215279762) (lf 12215279762)) (node (lf 178126521466952) (lf 1687630) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 10134659219) (lf 1630363544824922154) (lf 10134659219) (lf 10134659219)) (node (lf 1368103) (lf 3187075) (lf 1368103) (lf 1368103)) (node (lf 35737953558553) (lf 3449251) (lf 35737953558553) (lf 35737953558553)) (lf 100949364644900102929432590))) (node (node (node (lf 2617434119) (lf 119311441649815) (lf 2617434119) (lf 2617434119)) (node (lf 118208171548823) (lf 1974448) (lf 118208171548823) (lf 118208171548823)) (node (lf 91277957943850287122169894) (lf 3506479) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 532541) (lf 86871619387416) (lf 532541) (lf 532541))) (node (node (lf 13624270987) (lf 761885) (lf 13624270987) (lf 13624270987)) (node (lf 237595) (lf 113643749955258445950943320) (lf 237595) (lf 237595)) (node (lf 62125695672337) (lf 3359055) (lf 62125695672337) (lf 62125695672337)) (node (lf 4228309023) (lf 131953073193006) (lf 4228309023) (lf 4228309023))) (node (node (lf 96217938911371) (lf 1892550) (lf 96217938911371) (lf 96217938911371)) (node (lf 86441664369572064459407374) (lf 974911) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 93696104730989123407855654) (lf 3424615) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 118211393151111) (lf 136353804124246) (lf 118211393151111) (lf 118211393151111))) (node (node (lf 12013723795) (lf 925807) (lf 12013723795) (lf 12013723795)) (node (lf 100617059360903) (lf 3482023) (lf 100617059360903) (lf 100617059360903)) (node (lf 66524816023593) (lf 3375485) (lf 66524816023593) (lf 66524816023593)) (lf 114363102445710))) (node (node (node (lf 13355835527) (lf 118211594469526) (lf 13355835527) (lf 13355835527)) (node (lf 100615985488007) (lf 1720498) (lf 100615985488007) (lf 100615985488007)) (node (lf 97318524477583) (lf 3309875) (lf 97318524477583) (lf 97318524477583)) (node (lf 4362575901) (lf 136349643374616) (lf 4362575901) (lf 4362575901))) (node (node (lf 86321394720907) (lf 778271) (lf 86321394720907) (lf 86321394720907)) (node (lf 85772310036618) (lf 2039992) (lf 85772310036618) (lf 85772310036618)) (node (lf 132504104607919) (lf 3490127) (lf 132504104607919) (lf 132504104607919)) (node (lf 96718788228421268288241696) (lf 136351656640566) (lf 96718788228421268288241696) (lf 96718788228421268288241696))) (node (node (lf 113810124955783) (lf 66528037642343) (lf 113810124955783) (lf 113810124955783)) (node (lf 87421510402190) (lf 14093888997944969642046) (lf 87421510402190) (lf 87421510402190)) (node (lf 101717107957911) (lf 3285391) (lf 101717107957911) (lf 101717107957911)) (node (lf 126458200121478) (lf 131956831289446) (lf 126458200121478) (lf 126458200121478))) (node (node (lf 10201768082) (lf 909415) (lf 10201768082) (lf 10201768082)) (node (lf 126455515504774) (lf 3408159) (lf 126455515504774) (lf 126455515504774)) (node (lf 136901614297241) (lf 3539325) (lf 136901614297241) (lf 136901614297241)) (lf 16174948559))) (node (node (node (lf 10201669766) (lf 14564384921) (lf 10201669766) (lf 10201669766)) (node (lf 7896026202252887867526) (lf 8121147479) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 96768768655502) (lf 3391803) (lf 96768768655502) (lf 96768768655502)) (node (lf 532543) (lf 105563719991326) (lf 532543) (lf 532543))) (node (node (lf 43432789811215) (lf 14765719760) (lf 43432789811215) (lf 43432789811215)) (node (lf 990895282651873428) (lf 1711438234930479164) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1466419) (lf 3490135) (lf 1466419) (lf 1466419)) (node (lf 106115490054320) (lf 126456722931776) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 936845489248256140) (lf 66528037642281) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 35736342732817) (lf 8658034801) (lf 35736342732817) (lf 35736342732817)) (node (lf 101167352135830) (lf 3482023) (lf 101167352135830) (lf 101167352135830)) (lf 5436448843)) (node (node (lf 47830836387863) (lf 7449927727) (lf 47830836387863) (lf 47830836387863)) (node (lf 368683) (lf 3195173) (lf 368683) (lf 368683)) (node (lf 136351858475160) (lf 3441023) (lf 136351858475160) (lf 136351858475160)) (lf 1728595)))))
set_option maxRecDepth 65536 in
private def p1779004 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd32125c29d0495 0xdec17a434d86f6 0xf761bd832485eb 0xd6a194c2f10651) (w 0xc221adc36506ce 0x6841d4430986f6 0xde416b43658346 0xdec1bc42f385e6)) (q (w 0xc761bd831c8753 0xd821a8c2ef06a1 0xdec1ac43a98752 0xbc417d43df86f2) (w 0xf861c182d685f7 0xf321f1c1a90755 0xf5a1e6c29d053e 0xf3a1f2c26f04ee))) (q (q (w 0xf361e683d90546 0xc4a1e7c1010221 0x3940a182fd06d6 0xf6604d80d68627) (w 0xafa1f3c18f0369 0xfa616c829b0322 0x95c159835b050d 0xa7413b82d904d2)) (q (w 0xfb60fb828c87d7 0x3521f7c0f104a1 0x16406943f1811e 0xcd61af833487e7) (w 0x5e415dc2210575 0xd2419b417987aa 0xc62187c30f066f 0xdcc19342ed85da)))) (q (q (q (w 0xdec1a0431986e2 0xfd61b9831e8683 0x71c1fbc2eb0659 0xdfc16b43f98602) (w 0xfee177830c86ff 0xcea1fec2330795 0xdec19c433b86ce 0x67c0d5839e8673)) (q (w 0xc341af8380873f 0xc42186c11305ae 0xdcc1b8431185e2 0xffe02880d286e3) (w 0xbae07282eb0601 0x35a180c04f01a5 0x6b41d54401809e 0xcbe1bd832e8807))) (q (q (w 0xf0a1a1c3730685 0x7ba1bdc2dd05b2 0xd4419e4405839a 0x1e21a8c20b049a) (w 0xe8a033c0670176 0x48205dc2370466 0xf741bc440781e2 0x9321bcc2d70372)) (q (w 0xd241c143dd84ae 0xbbe177835c8693 0xd76137827b075d 0xa141adc35b0565) (w 0x65408081868707 0x9c016805a875f 0x16e1b082b2804f 0x102604c80950015))))) (q (q (q (q (w 0xb1c13482570705 0xdac172438385a2 0xdae072800305fa 0xb9617382e50005) (w 0xc2a173c1d703e1 0xc7e18f830b86e6 0x59e0b38169072d 0xdba178c2f10645)) (q (w 0x15c06a4323863a 0xd6e1ad828a80af 0xc841b9c35f06a9 0x60a1cbc265030e) (w 0xc2c1a9440b85e2 0xd4e13482c08617 0xd3a206c2690511 0x1640f6434f86ce))) (q (q (w 0x58c03980d086cf 0x104602c81f0881f 0x712209c0f702c5 0x8d41e344158246) (w 0x7e00f805c882f 0xf12022c04501a5 0x35202ec2350466 0xf16069806d80da)) (q (w 0x3521fcc3f901c9 0xea4158441980a2 0xd0c1be42b185ae 0xb740cb81b68753) (w 0x2c40d580c8832f 0xd541af83448193 0xd560e68216868b 0x82c16b8349067d)))) (q (q (q (w 0xd261be82d6867f 0xafa196c32d038d 0x6bc19f435f86de 0xbc41c2433f810e) (w 0x106e16b818906fb 0xe1418dc32b0635 0xb5a195c2d702a2 0x6c0e943df87be)) (q (w 0x6220e9c24f04a2 0x7cc12141898162 0x107e0588224883b 0x71e0e383f7060d) (w 0x542183c37d05ad 0xc1c0c2437d810e 0xb5c1d48222830b 0xea60e581e2860f))) (q (q (w 0xf9a064c2370191 0xb341c143e7833e 0xcfe153833e8707 0x392001c2e90005) (w 0xbfc07242e985fa 0xbf61c282d681cb 0x39216bc38105ad 0xd5c1a540e586da)) (q (w 0xe1a3800285ff 0xeba1a3c2dd07cd 0x8ec19f434b8352 0x9dc0ed83a8867f) (w 0xcc61a1833086af 0x96612c825b07f1 0xa2212dc2f30649 0xbc0ee428987be)))))) (q (q (q (q (q (w 0xd22017c1ef03d6 0x1c410141eb8686 0x96e12d81ba86db 0x9560e480e704a9) (w 0x57a003c007016d 0xa221c0c1450126 0x7fc104428984d2 0xea60e88216870b)) (q (w 0x48c1d7c18b0385 0xfde0b281c087cf 0x352210c0150015 0x9ac1fc40498092) (w 0x48c145426b84da 0xacc0b282ad038a 0xd84157835906c2 0xabe1ef828484db))) (q (q (w 0x2b6056822f0445 0x30c060806900ed 0xf7e00b82168183 0xea21fcc1390385) (w 0xc940dd43a9813a 0x1096039815e8847 0x29a213c1c9049d 0x19e0e080a500ce)) (q (w 0x6fa053c0990429 0x6c07a41bf82ea 0x6da07ac251049e 0x7341274429831e) (w 0x4b409882ea839b 0x4c603d8384825b 0x34a109c2010425 0x342175c1f10066)))) (q (q (q (w 0x2040a943858126 0x10b609f815c8857 0x352217c2f1030d 0x2cc005404d809a) (w 0x10ce10f82148863 0x2a1dbc171076d 0x9bc20644358062 0x10c605a8430881b)) (q (w 0x90a029c05303e1 0x8dc065443783f2 0xd2c19183528197 0x1bc0054323832a) (w 0xd2e0ee841080df 0xdaa21cc1d5042d 0x3c40b04107820e 0xbae02882ea86d7))) (q (q (w 0x99218fc31f030d 0xadc1ea430b8616 0x10f6188810e8877 0x75221fc1cd07a1) (w 0x2a10bc217002e 0x27a220c0970126 0x10b204fc0050012 0xbc4087818301ce)) (q (w 0x25c037442d8622 0x352221c16102ba 0x110405d44458076 0x112605a80d2888f) (w 0xc404f840703ad 0x34c06a800505d6 0x1040218386813f 0xe8401e838a870f))))) (q (q (q (q (w 0x100c1d84387870e 0xa9c104436586ca 0x102c17e438b810e 0x101e0d383b48807) (w 0x15406a440b82e6 0x69c1ce408b8116 0xcc619881e48897 0x47408d802b0841)) (q (w 0x112e0d5844a8843 0x2a226c40b073d 0x69c1d8444f80aa 0x5141d8c40b034f) (w 0xec4226808d02c6 0x114e027844e88a3 0x23422880d507c6 0x102c22684518762))) (q (q (w 0x35403a845288ab 0x22c07c445781a2 0x1154205844d06ca 0xeac22b829686cb) (w 0x554226808d0352 0xd96205845506ca 0x15c1d5c05901ed 0x541d5445581aa)) (q (w 0x115e07883e28757 0x115c1d84459834e 0x102c22883650816 0x85a1b2c19f089a) (w 0x26c06a43a98752 0xd561aa83aa8763 0x3c41d5c1a90759 0x58c1d88355042e)))) (q (q (q (w 0x26c005807500e6 0x8fe114823e842f 0x26c10b802b01a9 0xd560cf83e2842f) (w 0x85e04d821701a1 0x15c06a82950751 0xea604d821702c6 0x26c1d4801501a9)) (q (w 0x67c1de4217842e 0x69e0cf81a68753 0x78a1d8c217080d 0x3bc0b141e383b6) (w 0x102e118824087c7 0x47a226c2190481 0xa1a00cc0130032 0x76c112445184ae))) (q (q (w 0x116e0ba81c488af 0x9a4157445d873e 0x38c0a142af85b6 0xc182831701da) (w 0x60c0c3800d00ca 0xc2418e810f0222 0x40413d81b5064a 0x44401081868007)) (q (w 0xc1928309063a 0xe080827b036a 0x462010c3650145 0x7f2071c1c502b2) (w 0xc40718137026a 0x60e04f800a81c7 0x60c07180b9016d 0x3540698093012e))))))) (q (q (q (q (q (q (w 0x2e610c8241048a 0x2c1c280b30339 0x15605c8055009e 0x27c05cc44101a9) (w 0x4dc09a81fd00b2 0x101c10b80550386 0x6ac1d28219048a 0x27e049840e80ab)) (q (w 0x1560cf80550779 0x46a071c4110771 0x1541d6402d805a 0x4d400e40558352) (w 0x114a033c1c500ce 0x35401080d100d2 0x902010c1a7011a 0xd94045802100ce))) (q (q (w 0x1540d48219075a 0x1560d583a48043 0xb408f40218042 0x7dc0fd8386805b) (w 0x1a613d83ce80cf 0x107a045c20d06d9 0xb6c206411b846e 0x69e16d83528307)) (q (w 0xf8a10bc23b0715 0x8d41ab423b813a 0x2b611b80ac860b 0xaba184c2db0645) (w 0xb7c13642af84de 0xc5e0d4842c84db 0x932191c01307bd 0x41408e43538396)))) (q (q (q (w 0x4e009816086af 0xada1b2c45d080d 0xdb608f80d502b2 0x114c1c2c0b30709) (w 0x101c1aa819b06da 0x66e203845b06ca 0x101c0cd81bf0779 0x10d4210419b833e)) (q (w 0x4740778434837f 0x1ce0398453023e 0xee4208803303b9 0xd3412681c90396) (w 0xefc12b82b306c2 0x57c073845902ca 0xb4c16782c902c6 0xeec03983c30042))) (q (q (w 0x66c14783c10762 0x67c203839f06aa 0x25c04981be80e7 0xd541cf840700e6) (w 0xb4c167835080e7 0x72c071415f85aa 0xefc12b815f0392 0x47407380f1006a)) (q (w 0xeec229800b023e 0x1ec04b809b0126 0xd541cf84070042 0xa3c0cf83c10786) (w 0x3441cf40e38336 0xe92039c07301c6 0x113c1d240e38126 0x38c0b1415f8356))))) (q (q (q (q (w 0x47c0d5815f028a 0x1072071c407005a 0x714039415f8452 0x354015800a80e7) (w 0x8c4121419b81a2 0x344059845503fa 0xa3c07780f10336 0x1cc0ac80d50096)) (q (w 0x1ce02a840701c6 0xc40f883d903ad 0x1cc1d64031806a 0x3bc00540358352) (w 0x45c04f40738886 0xd420380b908a6 0x7c1c440b98756 0x2341b383b903ea))) (q (q (w 0x34c06a8033004a 0x67c027800503e6 0xe3200fc3ab080e 0xcc1b383c703ea) (w 0x4d402781f301a6 0xd41d580b9003e 0x23602580d4803f 0x7e0d5801f0749)) (q (w 0xb4c16782c906b5 0x7c01a81230042 0xea40ba83d48173 0x24c21240e3880e) (w 0x38e071843a81df 0xeac0acc04f01a9 0xfbc1e8419b80aa 0x101c0b280b904ae)))) (q (q (q (w 0x35a0d4c3ab01c6 0x584039811701de 0xeac02a84070352 0xa5a06bc19b006a) (w 0x8240ff840702b6 0x1ec16783590672 0x3be01082d501ae 0xa2c08bc25707a1)) (q (w 0x48c16982c901de 0xd407880e3003e 0x26c1e584070756 0x3be02a840701ae) (w 0x72c0908031078d 0x1cc1e8820b009e 0x8416a82cf0796 0x26c04b809300f6))) (q (q (w 0xce41d5805501ae 0xd4091828b06b2 0x59416482d3003e 0x3bc20380e30172) (w 0x38c08b80ef04a2 0xf4a00fc0ef04a2 0xd40cf83bd026e 0xa3a00fc01f0756)) (q (w 0xd141334021826e 0x4e00a80128063 0x9ec080830b00d1 0x9ec1cb4035803e) (w 0xe4a027c01f0202 0xe202ac08700fa 0x9606180bf004a 0x24e002801506ad)))))) (q (q (q (q (q (w 0x2e611a82370741 0x3e2061c27903c5 0x1fc1d940938126 0xcca02ac0550722) (w 0xc3c0f240d785da 0x10f417e40e38222 0x7c16d82d681df 0x45e043815281f3)) (q (w 0x6e2090c01f0309 0xb841ed41378256 0x4f402f415b85c6 0x5a4150825a80bf) (w 0x58609a81c2827b 0x6160e5827d03cd 0x43c088800d01d9 0xa1c15682be801b))) (q (q (w 0x12e02580d2821f 0xa420cdc26f0511 0x10bc17e419f83f6 0xb0413082248353) (w 0x6760ce81c28357 0xb920dfc2ef01f1 0x100a041c083010a 0x21600f827b0202)) (q (w 0x2cc02e80570015 0x75e06880d50056 0xe8a0f1c1fb0485 0x6403741e580aa) (w 0x3c41b5815d005a 0xb615582868033 0xc4400f844500d1 0x40418f806880df)))) (q (q (q (w 0x5760bb82ba81e3 0x39c086811f0759 0xf22086c1230076 0xf420bbc27904de) (w 0x7c61e381d304fa 0x59e0b383b70721 0x81c02a8081071d 0x9fc075830c840f)) (q (w 0x1e40514225854a 0x936075835280f3 0x5a61da816907a9 0x622051c2190145) (w 0xc408d41898202 0x69a018c27b0202 0xa7c1e5411b86de 0x16e179805a84b7))) (q (q (w 0xa741e8426784ae 0xa2605a83fe850f 0x58a04bc0970091 0x3dc04f4291852a) (w 0x3de0a68206813f 0x1a20c3c01f030d 0x8e40c24069803e 0x30e11a80c2830b)) (q (w 0x114208bc2a7022d 0x7c078420785be 0x8e6153837c81e3 0x9320d6c1ad0449) (w 0x7c20d422584fa 0x38e14080e2849b 0x6a209ec1a10279 0x68c00141a1803e))))) (q (q (q (q (w 0x45e0d781168007 0x8e20d4c271040d 0x8d422b41af835e 0x8961518224840f) (w 0x4f20c4c01f0311 0xb6c0cd413d85c2 0x8d612d83d48337 0xac1c080130015)) (q (w 0x4e04d80d101aa 0x71a11cc0b101e1 0x60c132800d03be 0xa6400f82690202) (w 0xdcc12f825704ba 0x16c15882ef07f6 0xe5410d801f01f2 0x5341ea83cb07a6))) (q (q (w 0x6a2006c17302ca 0x7d40c2405b84d2 0x704091800c8307 0x42c1ae82350386) (w 0xa5c0988162838f 0x35401e83a48263 0xec0988157071a 0xcec1fd80e700d2)) (q (w 0x4041bf82d701de 0xf2c10d801f04f6 0x48c1ca83d5046a 0xfe40e081c302e6) (w 0x40418b4131838e 0x48c0c5801f05fa 0x8d409881bd02af 0x5cc00681c482e7)))) (q (q (q (w 0xfa40328312801b 0x9a40428101030e 0xd241fa82f306de 0x49c09283d5003e) (w 0xf4c098818b029a 0x2bc184400d801a 0xd7411a800c80cb 0x55c0e2400d8216)) (q (w 0x32042c131046a 0x4c404281bd051e 0x16c1e8400d84f6 0x42e01083ac810b) (w 0xa12092c27104cd 0xbbc0c581a702be 0xd8c1b481c306e2 0x9a41f582b30246))) (q (q (w 0x48c042412784ae 0x7cc1574085838a 0x4960928219048a 0x2140b283d104ae) (w 0xf541e682f306b2 0xfbc1f283d3003e 0x42a042c00d075a 0xf4a006c085001a)) (q (w 0x6fc09183d100b6 0x6a202dc3e507a6 0xbcc1ac8269082a 0xa1c1e883e5003e) (w 0xf5c14e805a810b 0x49202dc085038a 0x95c02d8165003e 0xf541e9828707a2)))))))) (q (q (q (q (q (q (q (w 0xe64117806480b7 0x2ac02180f080cb 0x48c1cd83c7032a 0x2ae1d781a0810b) (w 0x1a032c065074d 0x51414b40078056 0x1c00580f18402 0x26c06880d50056)) (q (w 0x194042819c800f 0x3400381cd075a 0x19602d83ef00b6 0x2c07981d104a5) (w 0x26c1c280d1016a 0x13c1f38034810b 0x9a402180b103b6 0xe940e683d3078e))) (q (q (w 0x16c00683ad010a 0x13e02d83ef00ca 0xe1a003c085000d 0x16e01d8067080a) (w 0x16e02d8139033d 0x1bc05481230155 0xbf4080809b01a2 0x83c0b14065803e)) (q (w 0xe1c07381ef048a 0x1a4077803b00ce 0x62c1fc81c30246 0x2c40c481a1027e) (w 0xbc41888101009e 0x34032801f05fa 0xf4414e8065074a 0x341d6827b07aa)))) (q (q (q (w 0xc0c00080ec80cb 0x52407d80e50626 0x6240c381150212 0x2c413d810100d2) (w 0xbdc17c83f507f6 0x91c15e80308003 0xc5409182ff006a 0x62c0a481430386)) (q (w 0x4040c4818700c6 0x9540f440318162 0xc841fd8335022a 0x7341e381db0062) (w 0x16c0588001019e 0x7c1d2827b0202 0x19412483ad000e 0x84027800d029a))) (q (q (w 0xac1734001809e 0x111c02b40078066 0x3600280bb00ba 0xc8a015c2370749) (w 0x27406a80150522 0x34a006c02b001a 0x342238051000e 0x2da003c05d0176)) (q (w 0x75c0288059013e 0x17400380d501a2 0xaa003c00d0176 0x2a00ac0070136) (w 0x3401580f10832 0x104a018c007002a 0x804005829502b2 0x5401880b90872))))) (q (q (q (q (w 0xad2003c00d000e 0x734003400d843a 0x792003c41707fa 0x8741ea401581ee) (w 0xce04c80488063 0x83c099804d0719 0xa341e9802f07d6 0x91410c802b087e)) (q (w 0x1c122821f02ce 0x5ac093402f882e 0xed421f828d07a6 0x91410c821f072a) (w 0xb44163802f077a 0xf5420b8007059a 0xd604a8212805f 0xbc1fe40498056))) (q (q (w 0xac0e780a6805f 0x13e0bd82b6809b 0xbc122821d07f9 0x14610f8240805f) (w 0x12411882890015 0xbc11e804d0056 0x11341c1402b882e 0xed421f83d302d6)) (q (w 0x7dc0f9800707aa 0x1e015802f082e 0xac00380510729 0xf2c00682330796) (w 0x26400540078466 0x35400b800a8057 0x102c059802b042a 0xac05a840a8057)))) (q (q (q (w 0xac20480d08057 0x12615081ea805f 0x48c0ed810101c5 0x1c0f9828f078e) (w 0xec1d6801f03fa 0x102c22482450602 0xae015802f008a 0xbe16c82db07b5)) (q (w 0x122022c0070002 0x2c413c820705b2 0xe941da82b507aa 0xac2258229078e) (w 0x1f41ca4049800e 0x2c4111404d876a 0xcc41034051800e 0x2c413c81db007e))) (q (q (w 0x7ec1e383a5071a 0x8a4122800703e6 0xd040c7811a80af 0x2c40228207077a) (w 0xe941e382b507a6 0xac02b80490452 0x12600f84288057 0xac02bc23d0519)) (q (w 0xb0418c804880b7 0xe541348171031e 0xdec1e98031077a 0xac10f821d0452) (w 0xa841da404980b6 0x6041b7801305e6 0x63c1e98031034e 0x56c10f801f0452)))))) (q (q (q (q (q (w 0x5dc1de8007043a 0xe5202ec02b00b6 0x87c1de83a501b2 0x126015804900ba) (w 0x704179818b0235 0x1141da817f0542 0xc41e382db04e6 0x8a410e821f07a6)) (q (w 0xac02d8007003e 0xa1c1ea402b8092 0x12609581b4808b 0x91202dc1a3026d) (w 0x18e0bf805d843e 0x332032c007060d 0x1c0674067800e 0x1be003820a80d3))) (q (q (w 0x89a03ec0070411 0x1c0f34085800e 0x26600381e8812b 0xbca04ec0070655) (w 0x1c17e409f800e 0x2a6003837e814f 0xf82055c0070691 0x1c16b40b3800e)) (q (w 0x2e6003824c816f 0x48205dc007055d 0x1c09e40cd800e 0x38e00380f8819f) (w 0x66a072c0070355 0x1c1bc40ed800e 0x3c600381ac81df 0x2079c0070341)))) (q (q (q (w 0x541ce4001800e 0x35c04a400780aa 0x1040e5808102a2 0xf2c1ca83c7076a) (w 0x7cc0fd838d07a2 0x5616482c50586 0xf1a02ac175056d 0x7cc0fb83d1060a)) (q (w 0x1f419e83350486 0x22c03a80d1000e 0x86416182970406 0x8741e580550442) (w 0x7dc00a810a800f 0x88410e81650486 0x1c00ac2b7027e 0x5414b400780aa))) (q (q (w 0x1e02a800703fe 0x1c12181f703a5 0xb741de4007843a 0x1e1208007002b) (w 0x1e00380570569 0xf4a02bc1cb07a1 0x641d6408b85b6 0x16c0db81650246)) (q (w 0x10c04a40198372 0x3c07e810680b7 0x44c08880610046 0xbec18880670196) (w 0xca40dd81b90296 0x1a417d80a6801f 0xdc05a80bc8047 0x18604f8422806f))))) (q (q (q (q (w 0x1f2033c2ef016d 0xd7a034c21b00fe 0x1f613482db013e 0x80a059c3370165) (w 0x76c04240bd80ea 0x63400a80ee8197 0x2ea00ac1b101be 0x7e41e340d183e6)) (q (w 0x37e0fa809481af 0xf42077c1350389 0x7c01140f78546 0x16403683f28047) (w 0x602a800080db 0x1c0008055005d 0x15616c83d4805f 0x16a000c001005e))) (q (q (w 0xa7c034402f8502 0x1a613980de80b7 0x5206fc27107b9 0xb8c00c4015803e) (w 0x3e0d2800e8033 0x37a07cc277024d 0x9bc03e40df853a 0xe3401f83a480fb)) (q (w 0x2fe0cc80be807f 0xeb2065c0b10195 0xb40da40fb8256 0xdd4194809f05de) (w 0xe32016c37706de 0x3a07ec3bd01b6 0x3e0538129007a 0xa9c083c00d0795)))) (q (q (q (w 0xfda084c2a107aa 0x48c147410b8316 0xca40d980188223 0xaa415f8377005a) (w 0x9e405980c28033 0x2ce008801c805b 0x1e045800700a9 0x43a02ac1db0131)) (q (w 0x6d40b6816f04d6 0x22e196812d000e 0x1da024c0070091 0x30401280390012) (w 0x9cc033828a8013 0x1c0da4025800e 0x19e00381b68073 0xcfa04cc0070139))) (q (q (w 0x1c04f409d800e 0x29e00380a6813f 0x2aa054c0070151 0x1c05b40ab800e) (w 0x2e600380b8816f 0x332001c0070005 0x1c07240c1800e 0x39600380f0819b)) (q (w 0x3e2078c00701e5 0x1c03240f3800e 0x186003806080cb 0x3a011c0070045) (w 0x1c00c400f800e 0x1e003802c8033 0x8bc0ca80cd030d 0x2d4200402d815e))))))) (q (q (q (q (q (q (w 0x10602080e4815f 0x2d61ca80dd0735 0xe605383290071 0x9bc0d383710155) (w 0x4e0b28012819b 0x25c00540498092 0xe1403b8009006e 0xd041b8802c8013)) (q (w 0x65c1928327063a 0x7c1de839b016a 0x94407b80cc805b 0xa5c146815507a6) (w 0x241018229047a 0x5940cc802d070a 0x7c0ae82b5056e 0x261e583bd031e))) (q (q (w 0xf1c0e98057000d 0xf2c14681f703e6 0x90c12e80d0800f 0xbbc1b883250116) (w 0x8b414d80ab013e 0x9bc0718229040a 0x1c1e980cd00fa 0x1e1de818f003e)) (q (w 0x2600483d5046a 0x9d40248329014d 0xe140578072805b 0x5401c839b02ca) (w 0xf441c682710266 0xb41d683ef011a 0x26c1de818f003e 0xa4c0fd838c802b)))) (q (q (q (w 0xe2016c1230252 0x10fc1e340138026 0xb4009828104fe 0x4a01bc01f077a) (w 0xf44147812304ee 0xf4c01b83ad07de 0xef40c7801f002a 0xa3c0f1813a8027)) (q (w 0x1140e683ef0056 0x560048013001a 0xf5413480190005 0xef40c7814d001a) (w 0x541e980130596 0xfbc1d680090492 0x1141f780fb003e 0x4c00a83d3001a))) (q (q (w 0xf4a004c3bd0012 0x8e2009c12b005a 0x7341e38043031e 0xa00ac013046a) (w 0x5415b8165031e 0x9241f783ad0026 0x241d2814d077a 0x11415181068007)) (q (w 0xe001801587a2 0x19a00cc2f50191 0x1fc00c8325031e 0xe540b283cb01b2) (w 0xef40ae82b7001a 0x6600483a5003e 0x9c4016c3ed07a5 0x8a405f403783e2))))) (q (q (q (q (w 0x2b403280750736 0xa5c0ff820300d6 0x2ac0608343027e 0xef40c780b1006e) (w 0xc00483a5003e 0x724029403787a2 0x96411d824b0016 0x7641d683c707d2)) (q (w 0x98c130822d0456 0x21408080cb01fe 0xa5c0ff820100ca 0xd3c1a18371027e) (w 0x2a405580c101e2 0xef40c782770162 0xc00483a5003e 0xf4401b801907aa))) (q (q (w 0xe540fd805c8033 0xe941de80d901fa 0xa3c0fd813a806f 0x36c0074045851a) (w 0x9d400f83bd071a 0x954017400f87a6 0x3c06b80430226 0x9d41de801303e6)) (q (w 0xfbc1d6804507a6 0x39c128400f803e 0x772017c0430226 0x7b41c6805f0052) (w 0x39c089803b007a 0x3c01783c704a2 0x9d405b83fb066a 0xeb4009804507a6)))) (q (q (q (w 0xe94001801907de 0xe00f83bd0012 0x45c0b282b902d1 0x2a404e82ed0432) (w 0xed4153801f077a 0x24137802c8013 0x39c00181cd0796 0x8fc103400984a2)) (q (w 0x54c02680c7043e 0x2ac0f982ed0686 0xa8413c80c30152 0x3e1da800d07aa) (w 0x3c13c8335016d 0x341ea81690542 0xef400483c703a6 0xc12880e7076a))) (q (q (w 0x132007c427003e 0x5a40a9807b0866 0xed400f83bd001a 0x59415b81688033) (w 0x13c11082b48053 0x93c0e48008805b 0x260f8827707a2 0xf54150801f014e)) (q (w 0xbe00183b5005a 0xf621f8279078d 0xbc054804384ee 0xa8400f831b05da) (w 0xc1da802d07aa 0x3c02a83c6808b 0x33a007c3d1087e 0xed41de8111006e)))))) (q (q (q (q (q (w 0x3a01bc02d07aa 0xcd401b83d301be 0x10c05480b7069e 0x45c1e580190392) (w 0xef4014801f008a 0xed401683d50542 0xe52007c0c50006 0x16c10b806b0146)) (q (w 0xa5c0ff820300e2 0x4fc1e583d50676 0x21c18d81510152 0x7c1e58009005e) (w 0xa840be83bd0052 0xc1da802d07aa 0x740fc802a8013 0x29412282410022))) (q (q (w 0x1ec0268433043e 0xc016800902fa 0xd1c08680228013 0xef401480090162) (w 0xa8404f8325001e 0xc1da802d07aa 0x9441e84009803e 0x3c073800904ee)) (q (w 0xf5415080068013 0x1e00183b5005a 0x10c2007c147052d 0x4c1d6804b0066) (w 0xa400f818f0072 0xb41ea82a1077a 0xe940038003076a 0x2cc05240118012)))) (q (q (q (w 0x4e10f808f0866 0x184088813307a5 0xe34009839501c2 0xef4014801f0022) (w 0xb41ea82a102fa 0x241d28003076a 0xa40cb4011800e 0xa840538329077a)) (q (w 0xc01683d5076a 0x4e008839b003e 0x87c047803500f1 0x1c0088013016a) (w 0xc016817d077a 0x1a001c009074a 0xe0018277007a 0x3a417440078042))) (q (q (w 0x40c1e58083087e 0x6bc04c81930322 0xed406080b9029e 0xf4c13780a70636) (w 0xc000801f07da 0x96401840098162 0x3b41e5812f087e 0x8640f982170176)) (q (w 0x10dc1208243071a 0x144114822b045a 0x4fc0a0829703fe 0xd0c054833b076a) (w 0xfb41e9826f0156 0x460018001003e 0x44060810b0011 0xfb41e9826f0162))))) (q (q (q (q (w 0xf2a004c3a50006 0xed400a82a7039a 0x3d2008c0030002 0x22009c0030002) (w 0x10ac1ca40098022 0xbac1a5401582ca 0x35400782030422 0x24000805900da)) (q (w 0x7cc03140098006 0x95c0d480bb082a 0xd64134800d07aa 0xfb41e9826f013e) (w 0xc000801f0022 0x66004801307a2 0x594122821901e5 0x6a405d841503e6))) (q (q (w 0x27c1ac826904ae 0x441f683d304de 0x4c1e88003003e 0x5e400a401d8012) (w 0x641e5801d0876 0xeb400983d101d6 0x9bc053831b0012 0xed41f683d30022)) (q (w 0x260018001003e 0x54c00680810795 0x7c1da816502fe 0x461ca80030002) (w 0x37c01281e101c9 0x3ac21d841504ae 0xed415280a9069e 0x241e383ad0502)))) (q (q (q (w 0x4e0018001003e 0x8940e484330795 0x5e403d825701be 0x4c0b2801102a6) (w 0x29c054831b069e 0xa9400483c70502 0x7c1d683b501d6 0xe32008c0030002)) (q (w 0xa3c0fd81230082 0xc00083b5051a 0x441e98009078e 0x3d41e84011875a) (w 0x4600180010022 0xc00081090769 0x3bc10f817e8027 0x1a40f9838d048a))) (q (q (w 0xf4c0e48335012a 0x7c003824f016e 0x241e380030002 0x5600680130022) (w 0x4409a81050231 0x86413640198006 0x7d40348245065e 0x5c00c838d03fa)) (q (w 0x7240ea80050036 0x95c14180030026 0x541e8800d07aa 0x1600483c704f2) (w 0x91410c809f04d9 0x7c1c681fd03ea 0x341ea80030026 0xa0c00483c704f2))))))))) (q (q (q (q (w 0x11c013811c802f 0x22404880a10016 0x3bc09a817f0866 0x412b8005002e) (w 0x341ea80030022 0xf1c13c801507a2 0x1c00840058012 0x1c00283d2800f)) (q (w 0x8a40c580cc800b 0x87c01f824102c2 0xf1c001801f07e2 0xf4c00980110012) (w 0x2e002803b000e 0x3541e2820d001d 0x3bc0fe803f048a 0x44000800b02fe))) (q (q (w 0xf1c003800d0006 0x16002803b0012 0x2e002800903a5 0x1bc1d2807b0119) (w 0xe341228219013a 0xed400383d30306 0x72c054833b0022 0x2c1e8818503e6)) (q (w 0x2dc19a83c70796 0x4c0018001003e 0x1e004800503e2 0x409a8093023d) (w 0xec00580030022 0x2f4007400b800e 0x2c01f80d3078a 0xc00483c70002)))) (w 0x3803b000a 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1779004 : (runProg 5 (evenMask 217) (s1779004,get4 s1779004 0) p1779004).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h57 h80 h97 h112 h114 h125
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u84 := (R u114 (R u82 Z909 82) 114)
  have u86 := (R u114 (R u82 Z912 82) 114)
  have u90 := (R u114 (R u82 Z914 82) 114)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u114 (R u98 Z1737 98) 114)
  have u102 := (R u114 (R u98 Z1740 98) 114)
  have u106 := (R u114 (R u98 Z1742 98) 114)
  have u50 := (R u114 Z2541 114)
  have u113 := (R u114 (R u98 (R u82 Z2577 82) 98) 114)
  have u116 := (R u114 (R u98 (R u82 Z2583 82) 98) 114)
  have u118 := (R u114 (R u98 (R u82 Z2586 82) 98) 114)
  have u122 := (R u114 (R u98 (R u82 Z2587 82) 98) 114)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u114 Z4002 114)
  have u81 := (R u114 Z4004 114)
  have u33 := (R u114 Z4088 114)
  have u121 := (R u114 (R Z4148 u57 57) 114)
  have u126 := (R u127 (R u125 (R u121 Z3151 121) 125) 127)
  have u117 := (R u127 (R u125 (R u121 Z3161 121) 125) 127)
  have u109 := (R u127 (R u125 (R u121 Z3162 121) 125) 127)
  have u93 := (R u127 (R u125 (R u121 Z3163 121) 125) 127)
  have u29 := (R u114 (R Z4058 u93 93) 114)
  have u45 := (R u114 (R Z4126 u109 109) 114)
  have u53 := (R (R u114 Z4144 114) u117 117)
  have u62 := (R (R u114 Z4152 114) u126 126)
  have good : Claims4 f s1779004 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u121 Z2106 121),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z522,(R u63 Z2826 63),Z522,Z522⟩,⟨(R u53 (R u29 Z1038 29) 53),Z3496,(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,⟨(R (R Z1446 u84 84) u90 90),Z3884,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩⟩,⟨⟨(R u1 Z205 1),(R u112 Z2268 112),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z599,(R u63 Z3025 63),Z599,Z599⟩,⟨(R (R Z1181 u95 95) u119 119),Z3594,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u63 Z1560 63),Z3969,(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩,⟨⟨Z310,(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),Z310,Z310⟩,⟨(R Z721 u80 80),(R u62 (R Z3201 u61 61) 62),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1236 29),Z3733,(R u29 Z1236 29),(R u29 Z1236 29)⟩,⟨(R (R (R Z1655 u80 80) u95 95) u128 128),Z4075,(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z1655 u80 80) u95 95) u128 128)⟩⟩,⟨⟨(R u1 Z417 1),(R u53 Z2710 53),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z794,(R u63 Z3271 63),Z794,Z794⟩,⟨(R (R Z1392 u95 95) u123 123),Z3858,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,Z1965⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2193,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z542,Z2883,Z542,Z542⟩,⟨(R u18 Z1087 18),Z3536,(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R (R u29 Z1473 29) u61 61),Z3903,(R (R u29 Z1473 29) u61 61),(R (R u29 Z1473 29) u61 61)⟩⟩,⟨⟨(R u65 Z227 65),Z2329,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z618,Z3075,Z618,Z618⟩,⟨Z1190,Z3619,Z1190,Z1190⟩,⟨(R u63 (R u29 Z1568 29) 63),Z4017,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩⟩,⟨⟨Z331,Z2594,Z331,Z331⟩,⟨Z747,(R u63 Z3236 63),Z747,Z747⟩,⟨(R u18 Z1293 18),Z3763,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z1746,Z4110,Z1746,Z1746⟩⟩,⟨⟨(R u65 Z437 65),(R u62 (R u53 Z2755 53) 62),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z926,Z3325,Z926,Z926⟩,⟨Z1401,Z3862,Z1401,Z1401⟩,Z1984⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2211,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z547,(R (R (R Z2909 u118 118) u119 119) u128 128),Z547,Z547⟩,⟨Z1153,Z3543,Z1153,Z1153⟩,⟨(R u62 (R u29 Z1507 29) 62),Z3923,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R (R Z2380 u102 102) u106 106) u109 109) u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z3094,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1200,Z3682,Z1200,Z1200⟩,⟨Z1606,Z4035,Z1606,Z1606⟩⟩,⟨⟨Z341,(R (R (R (R Z2642 u113 113) u116 116) u119 119) u123 123),Z341,Z341⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u63 Z3244 63),(R (R (R Z773 u80 80) u95 95) u111 111),(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨Z1364,Z3789,Z1364,Z1364⟩,⟨Z1792,(R u114 Z4142 114),Z1792,Z1792⟩⟩,⟨⟨(R u65 Z447 65),(R u63 Z2811 63),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z961,Z3339,Z961,Z961⟩,⟨Z1413,Z3874,Z1413,Z1413⟩,(R (R Z2010 u111 111) u119 119)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2223,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z556,(R u62 Z2977 62),Z556,Z556⟩,⟨(R Z1176 u95 95),Z3575,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R (R (R (R Z1548 u86 86) u90 90) u93 93) u126 126),Z3940,(R (R (R (R Z1548 u86 86) u90 90) u93 93) u126 126),(R (R (R (R Z1548 u86 86) u90 90) u93 93) u126 126)⟩⟩,⟨⟨(R (R (R Z296 u66 66) u86 86) u102 102),(R u63 Z2399 63),(R (R (R Z296 u66 66) u86 86) u102 102),(R (R (R Z296 u66 66) u86 86) u102 102)⟩,⟨Z707,(R (R (R Z3121 u116 116) u122 122) u123 123),Z707,Z707⟩,⟨Z1228,Z3716,Z1228,Z1228⟩,⟨Z1630,Z4067,Z1630,Z1630⟩⟩,⟨⟨Z346,Z2655,Z346,Z346⟩,⟨Z783,(R u63 (R u62 Z3265 62) 63),Z783,Z783⟩,⟨Z1375,Z3826,Z1375,Z1375⟩,⟨Z1852,Z4156,Z1852,Z1852⟩⟩,⟨⟨(R (R (R Z510 u66 66) u90 90) u106 106),(R u63 (R u53 Z2820 53) 63),(R (R (R Z510 u66 66) u90 90) u106 106),(R (R (R Z510 u66 66) u90 90) u106 106)⟩,⟨(R (R Z967 u81 81) u84 84),Z3464,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z1439,Z3880,Z1439,Z1439⟩,(R u112 Z2046 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R Z2112 u97 97) u106 106) u109 109),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z524,Z2859,Z524,Z524⟩,⟨(R u53 (R u29 Z1043 29) 53),Z3500,(R u53 (R u29 Z1043 29) 53),(R u53 (R u29 Z1043 29) 53)⟩,⟨(R (R u29 Z1469 29) u61 61),Z3885,(R (R u29 Z1469 29) u61 61),(R (R u29 Z1469 29) u61 61)⟩⟩,⟨⟨(R u1 Z211 1),(R (R u45 Z2299 45) u61 61),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z614 u80 80),(R u63 Z3035 63),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1182,Z3596,Z1182,Z1182⟩,⟨(R u63 Z1562 63),Z3970,(R u63 Z1562 63),(R u63 Z1562 63)⟩⟩,⟨⟨Z320,(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),Z320,Z320⟩,⟨(R Z723 u80 80),(R u63 Z3233 63),(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R (R Z1259 u17 17) u57 57),Z3735,(R (R Z1259 u17 17) u57 57),(R (R Z1259 u17 17) u57 57)⟩,⟨(R (R (R Z1656 u80 80) u95 95) u128 128),Z4077,(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R Z1656 u80 80) u95 95) u128 128)⟩⟩,⟨⟨(R u1 Z420 1),(R u53 Z2719 53),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u18 Z891 18),(R u63 Z3273 63),(R u18 Z891 18),(R u18 Z891 18)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3859,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,Z1979⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z2195,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z543,Z2884,Z543,Z543⟩,⟨Z1129,Z3538,Z1129,Z1129⟩,⟨Z1500,Z3906,Z1500,Z1500⟩⟩,⟨⟨(R u65 Z231 65),(R u62 (R u45 Z2335 45) 62),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u29 Z621 29),Z3080,(R u29 Z621 29),(R u29 Z621 29)⟩,⟨Z1191,Z3620,Z1191,Z1191⟩,⟨(R u63 (R u29 Z1569 29) 63),Z4019,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩⟩,⟨⟨Z334,Z2615,Z334,Z334⟩,⟨Z748,(R u63 Z3241 63),Z748,Z748⟩,⟨(R u18 Z1299 18),Z3771,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z1763,(R u114 Z4117 114),Z1763,Z1763⟩⟩,⟨⟨(R u65 Z441 65),(R u62 Z2767 62),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z935,Z3328,Z935,Z935⟩,⟨Z1404,Z3866,Z1404,Z1404⟩,(R (R Z2005 u111 111) u119 119)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z2219 u111 111) u123 123),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z550,(R (R (R Z2911 u116 116) u118 118) u128 128),Z550,Z550⟩,⟨Z1154,Z3553,Z1154,Z1154⟩,⟨(R u62 (R u29 Z1509 29) 62),Z3929,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩⟩,⟨⟨(R u65 Z238 65),(R u63 (R u45 Z2394 45) 63),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z645,Z3096,Z645,Z645⟩,⟨Z1202,Z3683,Z1202,Z1202⟩,⟨Z1623,Z4039,Z1623,Z1623⟩⟩,⟨⟨Z342,(R (R (R Z2644 u113 113) u116 116) u123 123),Z342,Z342⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u63 Z3245 63),(R (R (R Z774 u80 80) u95 95) u111 111),(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨Z1366,Z3803,Z1366,Z1366⟩,⟨(R (R Z1794 u97 97) u100 100),(R u114 Z4146 114),(R (R Z1794 u97 97) u100 100),(R (R Z1794 u97 97) u100 100)⟩⟩,⟨⟨(R u65 Z449 65),(R u63 Z2814 63),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z963,Z3341,Z963,Z963⟩,⟨Z1426,Z3875,Z1426,Z1426⟩,Z2011⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2233,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z557,(R u62 Z2978 62),Z557,Z557⟩,⟨(R (R Z1177 u95 95) u119 119),Z3579,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R (R Z1549 u90 90) u93 93) u126 126),(R u114 Z3954 114),(R (R (R Z1549 u90 90) u93 93) u126 126),(R (R (R Z1549 u90 90) u93 93) u126 126)⟩⟩,⟨⟨Z300,(R u63 Z2401 63),Z300,Z300⟩,⟨Z716,(R (R (R Z3123 u116 116) u122 122) u128 128),Z716,Z716⟩,⟨(R (R Z1229 u84 84) u86 86),Z3719,(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨Z1631,Z4068,Z1631,Z1631⟩⟩,⟨⟨(R Z400 u80 80),Z2656,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z785,(R u63 (R u62 Z3266 62) 63),Z785,Z785⟩,⟨Z1381,Z3828,Z1381,Z1381⟩,⟨(R u53 (R u45 Z1866 45) 53),Z4163,(R u53 (R u45 Z1866 45) 53),(R u53 (R u45 Z1866 45) 53)⟩⟩,⟨⟨Z512,(R u63 (R u53 Z2821 53) 63),Z512,Z512⟩,⟨(R u18 Z971 18),Z3467,(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R (R Z1441 u84 84) u90 90),Z3881,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,(R u112 Z2057 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u34 Z2134 34),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z529,Z2880,Z529,Z529⟩,⟨(R (R (R (R Z1074 u81 81) u86 86) u93 93) u117 117),Z3505,(R (R (R (R Z1074 u81 81) u86 86) u93 93) u117 117),(R (R (R (R Z1074 u81 81) u86 86) u93 93) u117 117)⟩,⟨(R (R u29 Z1470 29) u61 61),Z3886,(R (R u29 Z1470 29) u61 61),(R (R u29 Z1470 29) u61 61)⟩⟩,⟨⟨(R u65 Z225 65),(R (R u45 Z2300 45) u61 61),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z616 u80 80),(R u63 Z3036 63),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1186,Z3614,Z1186,Z1186⟩,⟨(R u63 Z1563 63),(R u114 Z3974 114),(R u63 Z1563 63),(R u63 Z1563 63)⟩⟩,⟨⟨Z328,(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),Z328,Z328⟩,⟨Z724,(R u63 Z3234 63),Z724,Z724⟩,⟨(R u121 Z1277 121),Z3738,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z1657 u80 80) u95 95) u128 128),Z4103,(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R Z1657 u80 80) u95 95) u128 128)⟩⟩,⟨⟨(R u1 Z423 1),(R (R u53 Z2724 53) u61 61),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z3317,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1394,Z3860,Z1394,Z1394⟩,Z1982⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2200,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z544,(R (R (R (R Z2906 u116 116) u118 118) u119 119) u128 128),Z544,Z544⟩,⟨Z1135,Z3540,Z1135,Z1135⟩,⟨(R u29 Z1503 29),(R u114 Z3911 114),(R u29 Z1503 29),(R u29 Z1503 29)⟩⟩,⟨⟨(R u65 Z232 65),(R u62 (R u45 Z2337 45) 62),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u45 Z622 45),Z3086,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1197,Z3641,Z1197,Z1197⟩,⟨(R u63 Z1571 63),(R u114 Z4027 114),(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨Z335,Z2619,Z335,Z335⟩,⟨Z749,(R u63 Z3242 63),Z749,Z749⟩,⟨Z1341,Z3784,Z1341,Z1341⟩,⟨Z1789,Z4118,Z1789,Z1789⟩⟩,⟨⟨(R u65 Z443 65),(R u62 Z2768 62),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z941 u17 17),Z3333,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1407,Z3868,Z1407,Z1407⟩,(R (R Z2008 u111 111) u119 119)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z2221 u111 111) u123 123),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z551,(R u125 (R u121 Z2957 121) 125),Z551,Z551⟩,⟨Z1155,Z3559,Z1155,Z1155⟩,⟨(R u62 (R u29 Z1510 29) 62),(R u114 Z3933 114),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩⟩,⟨⟨(R u65 Z239 65),(R u63 (R u45 Z2396 45) 63),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z646,(R (R (R (R Z3118 u116 116) u122 122) u123 123) u128 128),Z646,Z646⟩,⟨Z1216,Z3684,Z1216,Z1216⟩,⟨Z1628,(R u114 Z4043 114),Z1628,Z1628⟩⟩,⟨⟨Z343,(R (R (R Z2645 u116 116) u119 119) u123 123),Z343,Z343⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u63 Z3246 63),(R (R (R Z775 u80 80) u95 95) u111 111),(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨Z1369,Z3806,Z1369,Z1369⟩,⟨(R (R Z1795 u97 97) u100 100),(R u114 Z4150 114),(R (R Z1795 u97 97) u100 100),(R (R Z1795 u97 97) u100 100)⟩⟩,⟨⟨(R u65 Z450 65),(R u63 Z2815 63),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z964 u81 81) u84 84),Z3460,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1427,Z3877,Z1427,Z1427⟩,Z2021⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),(R u112 Z2255 112),(R (R (R Z190 u66 66) u84 84) u100 100),(R (R (R Z190 u66 66) u84 84) u100 100)⟩,⟨Z558,(R u63 Z3023 63),Z558,Z558⟩,⟨(R (R Z1179 u95 95) u119 119),Z3589,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R (R (R Z1551 u86 86) u90 90) u93 93) u126 126),Z3964,(R (R (R (R Z1551 u86 86) u90 90) u93 93) u126 126),(R (R (R (R Z1551 u86 86) u90 90) u93 93) u126 126)⟩⟩,⟨⟨Z308,(R u112 Z2472 112),Z308,Z308⟩,⟨(R Z719 u80 80),(R u62 Z3197 62),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1230 u84 84) u86 86),Z3721,(R (R Z1230 u84 84) u86 86),(R (R Z1230 u84 84) u86 86)⟩,⟨Z1643,(R u114 Z4072 114),Z1643,Z1643⟩⟩,⟨⟨(R Z401 u80 80),Z2664,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z789,(R u63 (R u62 Z3268 62) 63),Z789,Z789⟩,⟨(R (R Z1389 u95 95) u123 123),Z3829,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,(R (R (R (R Z1903 u97 97) u102 102) u109 109) u117 117)⟩,⟨⟨Z518,(R u63 Z2823 63),Z518,Z518⟩,⟨(R u18 Z972 18),Z3488,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R (R Z1442 u84 84) u90 90),Z3882,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R (R Z2060 u100 100) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2170,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z531,Z2881,Z531,Z531⟩,⟨(R u18 Z1081 18),Z3506,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R (R u29 Z1471 29) u61 61),Z3897,(R (R u29 Z1471 29) u61 61),(R (R u29 Z1471 29) u61 61)⟩⟩,⟨⟨(R u65 Z226 65),(R (R u45 Z2302 45) u61 61),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z617 u80 80),(R u63 Z3037 63),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1189,Z3615,Z1189,Z1189⟩,⟨(R u63 (R u29 Z1566 29) 63),Z3977,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩⟩,⟨⟨Z329,(R (R (R (R Z2512 u17 17) u33 33) u50 50) u57 57),Z329,Z329⟩,⟨Z735,(R u63 Z3235 63),Z735,Z735⟩,⟨(R (R (R Z1282 u81 81) u90 90) u93 93),Z3756,(R (R (R Z1282 u81 81) u90 90) u93 93),(R (R (R Z1282 u81 81) u90 90) u93 93)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u114 Z4107 114),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨(R u65 Z434 65),(R (R u53 Z2726 53) u61 61),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z917,Z3318,Z917,Z917⟩,⟨Z1400,Z3861,Z1400,Z1400⟩,Z1983⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2205,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z545,(R (R (R (R Z2907 u116 116) u118 118) u119 119) u128 128),Z545,Z545⟩,⟨Z1151,Z3542,Z1151,Z1151⟩,⟨(R u62 (R u29 Z1504 29) 62),Z3919,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩⟩,⟨⟨(R u65 Z233 65),(R u62 (R u45 Z2339 45) 62),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z3092,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1198,Z3680,Z1198,Z1198⟩,⟨(R u63 Z1572 63),Z4030,(R u63 Z1572 63),(R u63 Z1572 63)⟩⟩,⟨⟨Z340,(R (R (R (R Z2641 u113 113) u116 116) u119 119) u123 123),Z340,Z340⟩,⟨Z750,(R u63 Z3243 63),Z750,Z750⟩,⟨Z1363,Z3787,Z1363,Z1363⟩,⟨Z1790,Z4122,Z1790,Z1790⟩⟩,⟨⟨(R u65 Z446 65),(R u63 (R u53 Z2808 53) 63),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z960,Z3335,Z960,Z960⟩,⟨Z1412,Z3873,Z1412,Z1412⟩,(R (R Z2009 u111 111) u119 119)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z2222 u111 111) u123 123),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z555,(R (R (R u121 (R Z2962 u113 113) 121) u122 122) u123 123),Z555,Z555⟩,⟨Z1161,Z3560,Z1161,Z1161⟩,⟨(R u62 Z1516 62),Z3938,(R u62 Z1516 62),(R u62 Z1516 62)⟩⟩,⟨⟨Z275,(R u63 (R u45 Z2398 45) 63),Z275,Z275⟩,⟨(R (R Z669 u93 93) u109 109),(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128),(R (R Z669 u93 93) u109 109),(R (R Z669 u93 93) u109 109)⟩,⟨Z1217,Z3686,Z1217,Z1217⟩,⟨Z1629,Z4048,Z1629,Z1629⟩⟩,⟨⟨Z344,Z2652,Z344,Z344⟩,⟨(R (R Z776 u95 95) u111 111),(R u63 (R Z3247 u61 61) 63),(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨Z1370,Z3823,Z1370,Z1370⟩,⟨(R (R Z1796 u97 97) u100 100),Z4154,(R (R Z1796 u97 97) u100 100),(R (R Z1796 u97 97) u100 100)⟩⟩,⟨⟨(R (R (R Z509 u66 66) u90 90) u106 106),(R u63 (R u53 Z2817 53) 63),(R (R (R Z509 u66 66) u90 90) u106 106),(R (R (R Z509 u66 66) u90 90) u106 106)⟩,⟨(R (R Z966 u81 81) u84 84),Z3462,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1430,Z3879,Z1430,Z1430⟩,(R u112 Z2045 112)⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u84 84) u100 100),(R u112 Z2256 112),(R (R (R Z191 u66 66) u84 84) u100 100),(R (R (R Z191 u66 66) u84 84) u100 100)⟩,⟨Z562,(R u63 Z3024 63),Z562,Z562⟩,⟨(R (R Z1180 u95 95) u119 119),Z3591,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z3966,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩⟩,⟨⟨Z309,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z309,Z309⟩,⟨(R Z720 u80 80),(R u62 (R Z3199 u61 61) 62),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1235,Z3722,Z1235,Z1235⟩,⟨(R (R Z1654 u95 95) u128 128),Z4073,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨(R Z403 u80 80),Z2665,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z791,(R u63 Z3269 63),Z791,Z791⟩,⟨(R (R Z1390 u95 95) u123 123),Z3830,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,(R u34 Z1906 34)⟩,⟨⟨Z519,(R u63 Z2824 63),Z519,Z519⟩,⟨(R u53 (R u29 Z1032 29) 53),Z3489,(R u53 (R u29 Z1032 29) 53),(R u53 (R u29 Z1032 29) 53)⟩,⟨(R (R Z1444 u84 84) u90 90),Z3883,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,Z2064⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1779004 ok1779004)
