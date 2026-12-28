import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2577180 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 102816619585683) (lf 9298167940976811344076) (lf 15369207836)) (node (lf 14161436819) (lf 68723570860085) (lf 1974385) (lf 128654538260526)) (node (lf 8043618172539944263818) (lf 14564270279) (lf 3187075) (lf 16107724912)) (node (lf 6715398561535624495238) (lf 14832803989) (lf 3539291) (lf 138554169589866))) (node (node (lf 11208417415) (lf 12685058197) (lf 8634112179769926238370) (lf 117658348077086)) (node (lf 100615582834835) (lf 9298010295745849426076) (lf 16309182643) (lf 128655075131446)) (node (lf 88521357615247) (lf 1679437) (lf 3490077) (lf 138552290541646)) (node (lf 58827831861259) (lf 118211594469526) (lf 3342701) (lf 58827831861259))) (node (node (lf 7453250302387237781643) (lf 66524816023607) (lf 127558852821158) (lf 12886237248)) (node (lf 7896026205551422750854) (lf 1597507) (lf 942135) (lf 131953878499386)) (node (lf 864779649745649816) (lf 7584096335) (lf 3522863) (lf 131956025983066)) (node (lf 15906250925) (lf 1008925627771322520) (lf 85772107743256) (lf 15906250925))) (node (node (lf 927837191354310794) (lf 33539064422427) (lf 15906726115) (lf 983075)) (node (lf 50031738740763) (lf 1745101) (lf 1990843) (lf 138551351017536)) (node (lf 1482921) (lf 133605092909203) (lf 3547567) (lf 16107044965)) (node (lf 106114751783085) (lf 68725987057749) (lf 131951596797976) (lf 106114751783085)))) (node (node (node (lf 1597575) (lf 8929061900174174208146) (lf 9298154428528259072156) (lf 133051376877596)) (node (lf 86321931657363) (lf 106115557187765) (lf 132506990739632) (lf 138550143057966)) (node (lf 1279072875734867994) (lf 1663051) (lf 3416479) (lf 1597560)) (node (lf 3825541159) (lf 5973401683) (lf 3473761) (lf 16241328242))) (node (node (lf 204807) (lf 3825655859) (lf 893029) (lf 15369224222)) (node (lf 118207768879239) (lf 175926223011896) (lf 68727597867123) (lf 138550679928886)) (node (lf 87971601760398) (lf 13758980237) (lf 3440927) (lf 15369683030)) (node (lf 102816082649227) (lf 66526426882073) (lf 3482023) (lf 102816082649227))) (node (node (lf 112161729912970) (lf 66524816023593) (lf 66528037642343) (lf 14362632278)) (node (lf 119309428072601) (lf 811075) (lf 8121131113) (lf 12885450816)) (node (lf 319523) (lf 925773) (lf 3326259) (lf 15033213024)) (node (lf 1433647) (lf 1558296054712582170) (lf 100065759117336) (lf 1433647))) (node (node (lf 5570207763) (lf 1414162721943142426) (lf 1941613) (lf 100067235512366)) (node (lf 102815008792731) (lf 1630279) (lf 1135040162709586106) (lf 14362894422)) (node (lf 1876149) (lf 8929206034056095482002) (lf 3342663) (lf 983141)) (node (lf 132504104607919) (lf 123709890977997) (lf 86871887822876) (lf 132504104607919)))) (node (node (node (lf 1335443) (lf 4094107701) (lf 123709890961569) (lf 10940039198)) (node (lf 954862087519248530) (lf 103916399599773) (lf 1990771) (lf 13087719478)) (node (lf 8117414157133615890572) (lf 120410416455883) (lf 3383707) (lf 119860592590926)) (node (lf 12416589993) (lf 12617969311018801217558) (lf 3162467) (lf 12416589993))) (node (node (lf 11476770955) (lf 100617327796375) (lf 1941733) (lf 133051511095326)) (node (lf 118209782145171) (lf 106115557171377) (lf 1135041812513980596) (lf 113262180548666)) (node (lf 123705863954589) (lf 1695823) (lf 3178789) (lf 133055269191766)) (node (lf 8633913991695749628042) (lf 123709622509781) (lf 3187075) (lf 8633913991695749628042))) (node (node (lf 113811198697611) (lf 106115288719529) (lf 132506789404841) (lf 1335397)) (node (lf 972878685320454294) (lf 1859779) (lf 8121032761) (lf 119859653066816)) (node (lf 1400995) (lf 63228026216531) (lf 3506491) (lf 131956428636256)) (node (lf 166029410254886) (lf 121510733439131) (lf 113259898847256) (lf 166029410254886))) (node (node (lf 5570453523) (lf 12550824091) (lf 110016824881924623227781164) (lf 13087653934)) (node (lf 120407060603019) (lf 118210990497927) (lf 1711436585662906428) (lf 15033983072)) (node (lf 56628003266567) (lf 5704933397) (lf 3162451) (lf 128658296356966)) (node (lf 1080961229026328744) (lf 121510733389981) (lf 102265050841116) (lf 1080961229026328744)))) (node (node (node (lf 2617434119) (lf 16443154611) (lf 15101264032) (lf 105563719991326)) (node (lf 30238650343447) (lf 139101174472877) (lf 7718199347) (lf 123157516910646)) (node (lf 19193389082) (lf 129206509461643) (lf 3424537) (lf 128656685744206)) (node (lf 32438747504683) (lf 118211661586583) (lf 3391851) (lf 32438747504683))) (node (node (lf 13624270987) (lf 101167352037526) (lf 128108608643271) (lf 11678277678)) (node (lf 118209782145159) (lf 106115490054320) (lf 991319) (lf 12483076154)) (node (lf 106113677893785) (lf 13893189774) (lf 3359023) (lf 14630559834)) (node (lf 11611234445) (lf 119311441666201) (lf 3473789) (lf 11611234445))) (node (node (lf 113811198828687) (lf 864792845495992472) (lf 59930564976683) (lf 15704809578)) (node (lf 50029725442067) (lf 1745091) (lf 2072795) (lf 128655746220096)) (node (lf 1384611) (lf 133605092925651) (lf 3408193) (lf 15435874405)) (node (lf 96768768688294) (lf 53332555817045) (lf 10201374744) (lf 96768768688294))) (node (node (lf 12013723795) (lf 35738222026805) (lf 139104396091565) (lf 123156980039726)) (node (lf 102815008776331) (lf 127008023044231) (lf 16980484285) (lf 15436636262)) (node (lf 100617059360903) (lf 14832836821) (lf 3359067) (lf 138553901154406)) (node (lf 92487031301390908245950482) (lf 123709890863261) (lf 113260167282716) (lf 92487031301390908245950482))))) (node (node (node (node (lf 1138823) (lf 133603213631667) (lf 8265136760400524181660) (lf 126454307012636)) (node (lf 1220629) (lf 68723570860077) (lf 202317723697256) (lf 131953073193006)) (node (lf 8043618171440365453450) (lf 15638012103) (lf 3293443) (lf 16241279043)) (node (lf 8486285992611741450374) (lf 16443416725) (lf 3318163) (lf 133057014022256))) (node (node (lf 13355901063) (lf 16443220149) (lf 8929278099347788546210) (lf 119857371365406)) (node (lf 118207768879251) (lf 1581121) (lf 133605898215603) (lf 131953610063926)) (node (lf 88521357582479) (lf 630859) (lf 3522845) (lf 119861129461846)) (node (lf 102816082665643) (lf 1777753) (lf 3285391) (lf 102816082665643))) (node (node (lf 95118293049483) (lf 66524279136281) (lf 1044962122311188646) (lf 1335363)) (node (lf 1253401) (lf 581699) (lf 843863) (lf 133053390143546)) (node (lf 1008894837821505688) (lf 794703) (lf 3162419) (lf 133055537627226)) (node (lf 15906349229) (lf 51133398212635) (lf 86871619387416) (lf 15906349229))) (node (node (lf 927837191354310790) (lf 1414163272303001642) (lf 130307900334251) (lf 1335416)) (node (lf 50031738707987) (lf 1876173) (lf 1925339) (lf 13825065027)) (node (lf 1876137) (lf 8043744303020015894674) (lf 3178821) (lf 16108003440)) (node (lf 132503030849709) (lf 68725987057741) (lf 133051108442136) (lf 132503030849709)))) (node (node (node (lf 1204363) (lf 1482805) (lf 1843297) (lf 10469965852)) (node (lf 99516339626131) (lf 106115557187757) (lf 132506990739632) (lf 102266795671606)) (node (lf 6936696433977169445004) (lf 58829979623499) (lf 3482023) (lf 16912449603)) (node (lf 11879653543) (lf 5973401623) (lf 3490145) (lf 138554706460786))) (node (node (lf 1138699) (lf 101717107957927) (lf 958565) (lf 126454441230366)) (node (lf 118209782161559) (lf 21475369020) (lf 68727597867093) (lf 105565599039546)) (node (lf 87421510402190) (lf 15906611405) (lf 3473695) (lf 126458199326806)) (node (lf 129205167055019) (lf 66526963769429) (lf 3539313) (lf 129205167055019))) (node (node (lf 112161730035853) (lf 66524816023577) (lf 62129454243881) (lf 14630469667)) (node (lf 828750302635278484) (lf 1630403) (lf 8121131097) (lf 13087801408)) (node (lf 417827) (lf 925793) (lf 3359035) (lf 15369764960)) (node (lf 166029410254886) (lf 1558295504352788506) (lf 102264782405656) (lf 166029410254886))) (node (node (lf 1812127763) (lf 12685107379) (lf 68727060930667) (lf 102266258800686)) (node (lf 120407194837147) (lf 12027736550504384708614) (lf 68726792364093) (lf 14630469699)) (node (lf 1026919682631073954) (lf 5973385299) (lf 3359055) (lf 1876088)) (node (lf 132504104607917) (lf 139103322218715) (lf 10940022812) (lf 132504104607917)))) (node (node (node (lf 1597587) (lf 12416622771) (lf 15101296856) (lf 95668115193886)) (node (lf 1237015) (lf 106115557138589) (lf 7852679251) (lf 113261912113206)) (node (lf 1302559) (lf 129206509478091) (lf 3391763) (lf 123159127523406)) (node (lf 15637815465) (lf 119311441748167) (lf 3260771) (lf 15637815465))) (node (node (lf 13624254603) (lf 101167352135846) (lf 2007269) (lf 10604183582)) (node (lf 100615985488007) (lf 106115557171361) (lf 1135041811574325428) (lf 117660227125306)) (node (lf 106113677910169) (lf 183623744045126) (lf 3309861) (lf 14362280022)) (node (lf 4094009387) (lf 119311441764505) (lf 3375485) (lf 4094009387))) (node (node (lf 96217938911367) (lf 106115288719513) (lf 1049465172316979368) (lf 15435874339)) (node (lf 1269787) (lf 1459221260487196738) (lf 8120901689) (lf 123158187999296)) (node (lf 1466531) (lf 63228026183699) (lf 3522875) (lf 133055940280416)) (node (lf 97318524510351) (lf 14698569883) (lf 117657945423896) (lf 97318524510351))) (node (node (lf 82814444134824463330082835) (lf 12550758555) (lf 139104396091627) (lf 113261375242286)) (node (lf 120409073885339) (lf 127008023109831) (lf 1711436585126035516) (lf 1597541)) (node (lf 88859811120682653817520134) (lf 14564368595) (lf 3293523) (lf 131956831289446)) (node (lf 1080969475564863656) (lf 139103322218709) (lf 105563585773596) (lf 1080969475564863656)))) (node (node (node (lf 10134610055) (lf 12685090997) (lf 1859683) (lf 10603749406)) (node (lf 47830836387863) (lf 139101174472861) (lf 63228563054643) (lf 12214640694)) (node (lf 19193389078) (lf 8634058124478226456770) (lf 3522841) (lf 131955220676686)) (node (lf 58827831877675) (lf 118761685926086) (lf 3457387) (lf 58827831877675))) (node (node (lf 11476885643) (lf 100617260679318) (lf 128108608413863) (lf 12215148598)) (node (lf 6715326495144419672198) (lf 106115490054304) (lf 991287) (lf 15369453626)) (node (lf 123705863938201) (lf 13893157006) (lf 3408175) (lf 15369715802)) (node (lf 15906218155) (lf 123709622395033) (lf 3506557) (lf 15906218155))) (node (node (lf 783713206178758790) (lf 864792845495894168) (lf 1630362445917470762) (lf 16107462768)) (node (lf 50031738724379) (lf 1679561) (lf 2072763) (lf 131954281152576)) (node (lf 1417379) (lf 118211795902611) (lf 3473729) (lf 15436914790)) (node (lf 96768768688270) (lf 68725987057755) (lf 15369175064) (lf 96768768688270))) (node (node (lf 14161207443) (lf 35738222026797) (lf 132507057627309) (lf 11677769774)) (node (lf 120407194820747) (lf 7896134315035445444742) (lf 139104664395965) (lf 15704342595)) (node (lf 127005875364007) (lf 16443449557) (lf 3391835) (lf 131957099724906)) (node (lf 102816619602099) (lf 139103322218653) (lf 117658213859356) (lf 102816619602099))))) (node (node (node (node (lf 1204359) (lf 133602945163411) (lf 9298167940976811344028) (lf 128653330300956)) (node (lf 15944596496403) (lf 68723570860061) (lf 132507057856689) (lf 133052584837166)) (node (lf 8043618172539877081226) (lf 15638143177) (lf 3326211) (lf 16241942642)) (node (lf 8486322021408760414342) (lf 9003002018649834406036) (lf 3375457) (lf 16107110512))) (node (node (lf 13356032135) (lf 9002857885867424759956) (lf 1876069) (lf 123155906297886)) (node (lf 100615985504407) (lf 175926223011896) (lf 1099011914909499570) (lf 133053121708086)) (node (lf 87971601793174) (lf 14832738507) (lf 3359007) (lf 123159664394326)) (node (lf 96218878664843) (lf 66526963769431) (lf 3375473) (lf 96218878664843))) (node (node (lf 112710479093899) (lf 35737953542169) (lf 127558852591782) (lf 1597603)) (node (lf 1677910037) (lf 614467) (lf 843831) (lf 12483231802)) (node (lf 1008911880453079192) (lf 925775) (lf 3277107) (lf 14630715482)) (node (lf 15906218125) (lf 1558296054712647754) (lf 10939990040) (lf 15906218125))) (node (node (lf 1204243) (lf 1414163272303001626) (lf 15772442827) (lf 16912449571)) (node (lf 87421711769747) (lf 1876181) (lf 1925307) (lf 13826023502)) (node (lf 1482925) (lf 8929188018558074372242) (lf 3293509) (lf 16241279077)) (node (lf 106114751783081) (lf 68725987057693) (lf 10201530392) (lf 106114751783081)))) (node (node (node (lf 1335435) (lf 4094074931) (lf 6510321753) (lf 138548935098396)) (node (lf 954848893111279762) (lf 106115557187741) (lf 16175169712) (lf 105565330604086)) (node (lf 8117414157133615939724) (lf 58829979639883) (lf 3514795) (lf 16913031292)) (node (lf 12416524455) (lf 5839151175) (lf 3514795) (lf 16912449656))) (node (node (lf 2885902347) (lf 101717107957911) (lf 1876195) (lf 128653464518686)) (node (lf 100615985488019) (lf 21475369016) (lf 68727597867061) (lf 12482797626)) (node (lf 88521357631641) (lf 14832738445) (lf 3490079) (lf 128657222615126)) (node (lf 8633913991695816810658) (lf 53332287332377) (lf 3342709) (lf 8633913991695816810658))) (node (node (lf 96217938911371) (lf 106115288719541) (lf 66528037642281) (lf 14631067738)) (node (lf 7969822190145161576596) (lf 1663171) (lf 8121131065) (lf 113262583201856)) (node (lf 811043) (lf 1728595) (lf 3391803) (lf 126458870415456)) (node (lf 20267261994) (lf 121510733439179) (lf 105563317338136) (lf 20267261994))) (node (node (lf 3422740499) (lf 12685107371) (lf 68727060930637) (lf 105564793733166)) (node (lf 102814874558611) (lf 118211393167559) (lf 1711436585663037532) (lf 14631329882)) (node (lf 1368103) (lf 6241820755) (lf 3457359) (lf 16912449637)) (node (lf 132504104607913) (lf 123709890977949) (lf 95667980976156) (lf 132504104607913)))) (node (node (node (lf 873787397950750854) (lf 12685058227) (lf 123709823844512) (lf 100066161770526)) (node (lf 17044108140563) (lf 139101174472885) (lf 7852679219) (lf 117659958689846)) (node (lf 157232243359766) (lf 113813212455051) (lf 3162391) (lf 15369617486)) (node (lf 15637881001) (lf 119311441748119) (lf 3342691) (lf 15637881001))) (node (node (lf 10403045515) (lf 101167352135830) (lf 1892455) (lf 138549069316126)) (node (lf 118208171532423) (lf 106115557105825) (lf 991347) (lf 119859250413626)) (node (lf 123705863954585) (lf 13893189830) (lf 3326245) (lf 138552827412566)) (node (lf 11879686315) (lf 123709622509769) (lf 3391869) (lf 11879686315))) (node (node (lf 113810124955783) (lf 101717107875993) (lf 1080992018976014504) (lf 15436374118)) (node (lf 32437673631771) (lf 1646787) (lf 2072819) (lf 15369502784)) (node (lf 1859747) (lf 102158438002440724053245970) (lf 3350935) (lf 15033368672)) (node (lf 97318524477583) (lf 990912328639266970) (lf 119856968712216) (lf 97318524477583))) (node (node (lf 12013707411) (lf 846779546229620890) (lf 132507057873101) (lf 117659421818926)) (node (lf 102815008776339) (lf 118211393151111) (lf 16980549869) (lf 1876163)) (node (lf 100617059377319) (lf 14832804051) (lf 3359063) (lf 133056342933606)) (node (lf 1466419) (lf 123709890928797) (lf 10469531676) (lf 1466419)))) (node (node (node (lf 11208351879) (lf 12416622741) (lf 106994141352965631956762658) (lf 13087522846)) (node (lf 84023517546404981246148614) (lf 9298023808194401697948) (lf 16309313747) (lf 15369420854)) (node (lf 157232243359766) (lf 8634004080183119200394) (lf 3375389) (lf 133054732320846)) (node (lf 32438747488267) (lf 118761685926038) (lf 3506539) (lf 32438747488267))) (node (node (lf 13624369291) (lf 1515577) (lf 127008828350631) (lf 12482723875)) (node (lf 7895918115861830975622) (lf 106115489988768) (lf 942183) (lf 126456320278586)) (node (lf 123708011454621) (lf 113813011087502) (lf 3457327) (lf 126458467762266)) (node (lf 12685025453) (lf 1008925627905638600) (lf 3539325) (lf 12685025453))) (node (node (lf 927828394254614662) (lf 864792845361676440) (lf 1630362445917274154) (lf 16241279011)) (node (lf 32437673615379) (lf 1745097) (lf 1990891) (lf 133053792796736)) (node (lf 1482915) (lf 133605361377491) (lf 3506497) (lf 15704342629)) (node (lf 96768768655502) (lf 53332555816989) (lf 126454038577176) (lf 96768768655502))) (node (node (lf 12013756563) (lf 35738222026781) (lf 9298240007368016167116) (lf 15369355310)) (node (lf 120409073901723) (lf 8486430125394151096454) (lf 1139544861982818492) (lf 15705071722)) (node (lf 127005338427527) (lf 14564368533) (lf 3473755) (lf 133056611369066)) (node (lf 100617462112403) (lf 139103053717661) (lf 119857237147676) (lf 100617462112403))))) (node (node (node (node (lf 1335431) (lf 6863008549520194945170) (lf 9298167940976811278492) (lf 131951865233436)) (node (lf 46731190542357) (lf 68723839311901) (lf 16175169768) (lf 11677925422)) (node (lf 10478164998020038606868) (lf 127557845983430) (lf 3350935) (lf 983107)) (node (lf 1384489) (lf 1761367) (lf 3408225) (lf 138554572243056))) (node (node (lf 891803995751956615) (lf 1499191) (lf 827491) (lf 10604027934)) (node (lf 118208171548823) (lf 175926223011896) (lf 2007157) (lf 12214796342)) (node (lf 87971601793166) (lf 15906480331) (lf 3408159) (lf 14362124374)) (node (lf 129204361732267) (lf 53332287348761) (lf 3457393) (lf 129204361732267))) (node (node (lf 112160656171146) (lf 35737953443865) (lf 127008761233574) (lf 13825761358)) (node (lf 10330573028832560988180) (lf 680003) (lf 712759) (lf 138550948364346)) (node (lf 1008911880453062808) (lf 794701) (lf 3309875) (lf 138553095848026)) (node (lf 8707709976289488486540) (lf 1558296054712647706) (lf 95667712540696) (lf 8707709976289488486540))) (node (node (lf 3422724115) (lf 1414163272302936090) (lf 15772442795) (lf 16912769148)) (node (lf 87421711769739) (lf 1026937276964864194) (lf 1794235) (lf 14362001475)) (node (lf 1876141) (lf 8929206032956583854226) (lf 3342661) (lf 16242221170)) (node (lf 132503030849705) (lf 123709890978005) (lf 138548666662936) (lf 132503030849705)))) (node (node (node (lf 1597579) (lf 7852171315) (lf 193520556802136) (lf 10603487262)) (node (lf 954862087250813074) (lf 103916399665309) (lf 16175136944) (lf 12214362166)) (node (lf 8117414155484147122316) (lf 58829174300683) (lf 3547567) (lf 117661569302606)) (node (lf 15637749927) (lf 5839151127) (lf 3539297) (lf 15637749927))) (node (node (lf 9597722763) (lf 101717107859607) (lf 1908965) (lf 131951999451166)) (node (lf 118208171532435) (lf 175926223011896) (lf 112434528969722038816768052) (lf 13087752250)) (node (lf 106113677910173) (lf 15906480269) (lf 3522847) (lf 131955757547606)) (node (lf 8633913990596238000266) (lf 66526963769369) (lf 3449251) (lf 8633913990596238000266))) (node (node (lf 113810124955787) (lf 101717107974297) (lf 132506789404873) (lf 15033720928)) (node (lf 972878684850667668) (lf 1728707) (lf 8121032793) (lf 117660629778496)) (node (lf 1368227) (lf 50033618231379) (lf 3473723) (lf 128657893703776)) (node (lf 20267261990) (lf 14832853203) (lf 13087473688) (lf 20267261990))) (node (node (lf 5570224147) (lf 102816351084699) (lf 68727060930605) (lf 11677491246)) (node (lf 102814874558603) (lf 127008023060679) (lf 1711436585663037500) (lf 15033172035)) (node (lf 56628003282983) (lf 7852433491) (lf 3539279) (lf 16913309820)) (node (lf 864788446912544936) (lf 121510733455517) (lf 100066027552796) (lf 864788446912544936)))) (node (node (node (lf 1105927) (lf 12148170901) (lf 15101296800) (lf 102265185058846)) (node (lf 17044108140551) (lf 106115557073053) (lf 64329148424243) (lf 119858981978166)) (node (lf 157232243359766) (lf 120410416439435) (lf 3375385) (lf 126457662455886)) (node (lf 1400875) (lf 119311441649815) (lf 3359083) (lf 1400875))) (node (node (lf 11476787339) (lf 828762948696850582) (lf 7047274595) (lf 11677319203)) (node (lf 118209782210711) (lf 106115288670369) (lf 991335) (lf 123157785346106)) (node (lf 123708011454623) (lf 113813011087502) (lf 3309863) (lf 123159932829786)) (node (lf 12684992683) (lf 123709622509721) (lf 3416479) (lf 12684992683))) (node (node (lf 113811198697607) (lf 106115288703129) (lf 1925227) (lf 15704342563)) (node (lf 50029859676187) (lf 1679555) (lf 2072811) (lf 126456722931776)) (node (lf 10773348927599370633250) (lf 120410953392339) (lf 3375425) (lf 138553498501216)) (node (lf 96218744414351) (lf 1810525) (lf 123155503644696) (lf 96218744414351))) (node (node (lf 10403111059) (lf 1548349) (lf 132507057873069) (lf 119858445107246)) (node (lf 120407194820755) (lf 127007486173319) (lf 16980484317) (lf 15435874371)) (node (lf 127005875314855) (lf 14295916693) (lf 3539287) (lf 15436021862)) (node (lf 63225878437907) (lf 139103322218701) (lf 13087506460) (lf 63225878437907)))) (node (node (node (lf 13355835527) (lf 16443187381) (lf 133606435250403) (lf 113260301500446)) (node (lf 87421443301523) (lf 9298023808194401632412) (lf 16309313715) (lf 126456051843126)) (node (lf 88521357615255) (lf 8634058123378647646346) (lf 3391773) (lf 13825409102)) (node (lf 58827831894059) (lf 118761685827734) (lf 3539307) (lf 58827831894059))) (node (node (lf 13624500363) (lf 35737953558553) (lf 127558852821190) (lf 12483584058)) (node (lf 7896026202252887867526) (lf 106115221553312) (lf 942167) (lf 128655343566906)) (node (lf 123708011454617) (lf 647245) (lf 3506479) (lf 128657491050586)) (node (lf 11879686285) (lf 977398781112287384) (lf 3383707) (lf 11879686285))) (node (node (lf 927837190347636870) (lf 1531963) (lf 1630361895557480490) (lf 16241680498)) (node (lf 32437673615371) (lf 1876169) (lf 1990875) (lf 12885884992)) (node (lf 1417385) (lf 120410953375891) (lf 3522881) (lf 15705350250)) (node (lf 96218677297294) (lf 68725718605853) (lf 128653061865496) (lf 96218677297294))) (node (node (lf 14161240211) (lf 68723839311931) (lf 9298226494919463764140) (lf 126455514972206)) (node (lf 8043618172539944263826) (lf 8486466154191170060422) (lf 3162371) (lf 16107044931)) (node (lf 127005875298439) (lf 16443482325) (lf 3490139) (lf 15704457322)) (node (lf 133602945179827) (lf 139103053652125) (lf 123155772080156) (lf 133602945179827))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14923c7c2e90735 0x1e4e2ab87918b7e 0xdc19c4795822e 0x1e661d785dc8f2f) (w 0xaaa3cdc5bf0aad 0xebc2f0479d8f26 0x45a3cfc7850ea2 0x143c2af47a181c2)) (q (w 0x1d323d1c2ad0abf 0x15723ccc7770f32 0x1e9629682ad0a1a 0x1ada3d3c01b0675) (w 0x107c21f47a981c2 0xee61dc82e68f57 0x16123d6c5bf0a71 0x1ec608d87af8f22))) (q (q (w 0x16142a5c5bf0a95 0x1ed61a587728f67 0x14e23dbc34b0c5d 0x8f411a47b98f36) (w 0x1ef617983348f77 0xcea3dfc18f08a9 0xc5417347c18072 0x1f1601a83388f87)) (q (w 0x1d52297c50f0a5d 0x1f263c287c78696 0x1f2e3a083dd0c0d 0x14e628885390399) (w 0x1f3629e85a90a55 0x1b023e7c27d0c0d 0x24c11a47d18696 0x12dc25c872a8fa7)))) (q (q (q (w 0x1ddc26187328fab 0x38408c47d58faa 0x1f6625c86748faf 0x131c35347db8d0e) (w 0x12ec34a47dd8972 0x1a7a3efc7dd0e66 0x1dda3f0c4b70976 0x1f843f1c6a7098a)) (q (w 0x1f960cf81cc8fc3 0x150a3f3c6130c2e 0x55c0fc85310b62 0x1fa605b812a8a87) (w 0x1fae181843b08a5 0xa9a3f6c3150669 0x87c25947ef84fe 0x12b414084ee843f))) (q (q (w 0x1fc622684828503 0x155a3f9c213040d 0x5ec22047f58a96 0xaac3c9811a8fef) (w 0x1fee1dd84188ff3 0x1ff62da85b70b0d 0x49a3ffc0a70251 0x192400a480180b2)) (q (w 0x14442d948038dd2 0x162e2c6858a8a23 0x16a42b648058aba 0x20260f682be900f) (w 0x1562288c5110a49 0x15e2292c5b50b6e 0x20362c2880b8b7e 0x1532407c50d0aa1))))) (q (q (q (q (w 0x204e29388118b6e 0x52407c80f0afd 0x16ca326c6ed0c9a 0x1c3400a48159016) (w 0x190400a470d8cce 0x1bc400a46418d96 0x18fc00a464f8c9e 0x6f4150463f8d5e)) (q (w 0xb4c2838566902f 0xfcc17348198a6a 0x67c31643f387ee 0xece1d983b89037) (w 0xee60f4817b03b1 0x14f240ec35d0735 0x156c0e7853d8a16 0x40400580fe903f))) (q (q (w 0x4060fa826481ff 0x1e322bac5bf0ae9 0x1a4a410c7350972 0x52411c71f0976) (w 0x150231dc6910c76 0x5ec11d45418a1e 0x209e2db85b4904b 0x1d52414c50d0a59)) (q (w 0x5aa415c7250972 0x143429f482d83c2 0x5aa286c52d039e 0xb4a296c7290c92) (w 0x199c0b546498ac6 0x12e436246678ede 0x12e4319482f8d66 0xedc3ef48318c42)))) (q (q (q (w 0x185425d86329067 0x55c2838534906b 0x14d602681268a0f 0x1612416c1e51059) (w 0xaaa41bc1cf0f5a 0x54c11d4839900a 0x6ac0ec483b829e 0x20fe026812a907b)) (q (w 0xb3c1d0484181f2 0x16409548438596 0x1b7c25a86dc908b 0x1a3425d86de908f) (w 0x1a6425d87549093 0x1b3c25f86dc9097 0x213e0f482b8909b 0x15aa428c81f0555))) (q (q (w 0x16dc2bd456b8b7e 0x21561f9841290a7 0x14aa42bc2f30675 0x14419d4859900e) (w 0x21760f582bc90b7 0x54c119485f8532 0xe402d4861829e 0xb9a431c33b066a)) (q (w 0x105c19a82cd064a 0x219e10a823290cb 0xc941f480ff0081 0x5ec433882c81ff) (w 0x12e4394482d90c2 0x5ec22247298ed6 0x219e0bd81de90c3 0xcec19c82ff007e)))))) (q (q (q (q (q (w 0x9f430642ff80a2 0x9f4301486984fe 0x9f4361486b8d7a 0xa1c344486d8c12) (w 0xb44223486f8bda 0x6ec0ec48718596 0x46a439c1e3091a 0x19c400a47a58f4a)) (q (w 0x20ec00a46398c72 0x191c00a483b9086 0x85c04846478dca 0x73c3e6811a8123) (w 0xb9c23d848690eb 0x21e61ad839c90ef 0x1cc20c1c14f0305 0x180a43dc4c3097a))) (q (q (w 0x21f635e862b01aa 0x169a43fc305091d 0xf7c39b450b8a16 0xc1a2d3c5ff0eae) (w 0x16fc2cb4307889e 0x16fe17b833a8b2f 0x2206142819f04cd 0x96612d816104b1)) (q (w 0x123212dc81f0559 0x654247481f88d2 0x221617a833a9107 0x221e053812d0249) (w 0xcd2444c19103dd 0xaa2445c2cb059a 0x86c150488d8a4a 0x22461a5872e911f)))) (q (q (q (w 0xcea449c43108fd 0x1fd413248958046 0x16c427f48978552 0x55c00085311133) (w 0x45641481148a63 0xaaa44dc53b03a1 0xa1c155489d8aae 0x7343dc82aa913f)) (q (w 0x2451c27f1143 0xce227fc50109fe 0x142444d4501862e 0x9419d45098a9a) (w 0x22960da81ae9137 0x1534453c5b70a75 0x22a613f82aa8a9b 0x22ae11f82410bc9))) (q (q (w 0x99a456c7f50551 0xa8415c47f58fea 0x584458c1ed115f 0x67c34348b382be) (w 0x143c2a948b58d8a 0x154e14285fc8a1f 0x4a245bc54b0b65 0xd143a848b980aa)) (q (w 0x22f61a5871a9177 0x1c4a45fc34b0bc1 0xbb419a48c1917a 0x23160c581da9187) (w 0x1662463c19f08b9 0x229c2cc48c98b6e 0x229e1a587828b33 0x158c2b8c5b10ae1))))) (q (q (q (q (w 0x233623584f29197 0x1b7a467c1f50469 0xdd420942438486 0xd1436d48d186e6) (w 0x2356179833c91a7 0x17ca46bc3e905cd 0x941d048d9850a 0xde417348db8042)) (q (w 0x237e02c833891bb 0x114a1e6c3cd0825 0x2386243848d0326 0x238e1d883b505cd) (w 0x105a472c2f50741 0x57c12e48e78262 0x23ae471839e91d3 0xcea46bc3e711ad))) (q (q (w 0x14f40e648ed809e 0x23c602c833c91df 0x23ce11a818d0305 0x171400a48f58476) (w 0x86c15e45c58b9e 0x5940f888f7857e 0x22642b148f982c2 0x21401482d30002)) (q (w 0xaea014c0c7010e 0x21e3f98207042a 0x88e27d82230965 0x1d020acc1590029) (w 0xefc20c44fb868a 0xaea2b1c2db05c2 0x20640ab47f384a2 0xafc0de82ba9033)))) (q (q (q (w 0x1c8c06d85fa9133 0x1086216842091f7 0x103a47ec30105f5 0xb8420348399072) (w 0x80c11d4405880a 0x23fe1a28682880f 0x45c480c7af081d 0x241604d81169207)) (q (w 0x149a483c1fd0469 0x204c08c49098b6e 0x241440982669217 0xa1c154481381aa) (w 0x11fe195847e921b 0xe161cc83970709 0x15ea487c1390575 0xf243d089099212))) (q (q (w 0x92c156491181c2 0xc3406b83c89227 0x121c0e0847e922b 0x16a42be4917891e) (w 0x117c1e2859b8b36 0x11ee23d82e69233 0xd9a48dc87f0912 0x45a48ec4e309ba)) (q (w 0xbcc1d0491f81aa 0x248e1ed83c89243 0x218a462c8c503bd 0x1f12492c33b003a) (w 0x203420747c5807a 0x1102493c3c7101b 0xb4a494c17708a2 0xebc20745678ace))))))) (q (q (q (q (q (q (w 0x24b614d82ba9257 0x103a497c4b70d0d 0x16d62da85b70b0e 0x4aa497c92f0cfd) (w 0x14942794931809e 0x24d613f82a91267 0xcca49bc7af022d 0x24322b6c5a90ada)) (q (w 0xa142f645a98abe 0xe6c011839c9273 0x24f614282649277 0x24fe49d82fd0735) (w 0x184a3d7c7af0231 0x60a4a0c5ed0262 0x250e11982350042 0x2516341834b0cf1))) (q (q (w 0x8e24a3c32b0825 0x94411949498322 0x253603d82349297 0xf124a7c1770881) (w 0xbdc223480d901a 0x10fc3df844692a3 0x254e07082688f7f 0xf024aac0e10791)) (q (w 0x255e1cd83a10156 0xb4a2b2c56505a5 0x16342bf42d39196 0x15e63cd85788aff) (w 0x10623cdc4b70cfd 0xe6a465c41706f2 0x22dc278495985e6 0x16dc293811892b7)))) (q (q (q (w 0x1d4048457b8af6 0x10860aa84208123 0x602104c1530411 0xb3c1b14181829e) (w 0x108e0aa842286c7 0xd9a17dc2cb05f5 0x5440d64367859e 0x6be0a881ae835b)) (q (w 0xda21b2c2cf06c9 0x53c0c24369859e 0x1fae21787ea830b 0x12c217ec2cb05f9) (w 0x54c10344b18866 0x87e219821e840f 0x6c2259c4330965 0xb3418f41b182a2))) (q (q (w 0xc76166831c863f 0x115218dc2cd0635 0x10c423e4455885e 0x114e217845288fb) (w 0x23f2452c1511149 0xdfc11148fd8596 0x2476167891c8447 0x12ba161c2c305d5)) (q (w 0x52c0fc42eb8856 0x10ae214847083f3 0x5ca1aac2c706a9 0x53420e41738292) (w 0x21e0a98086829b 0x20b20a5c14b0a85 0xfe407f441d8562 0xbfe00782fe81ff))))) (q (q (q (q (w 0x21da238c2db10c9 0x140c00044af82ce 0x628280008a07 0x55a039c51300e5) (w 0x16dc28f41578a66 0x1ce2db80728a0b 0x1482289c5af0a31 0x158428d45198b1a)) (q (w 0x147e2b085228a37 0x1452290c5b10b21 0x168c2c945158b62 0x14ce2c185728a47) (w 0x1592281c5830a05 0x15542a445438b06 0x62aa80008a93 0x520a7c14f0029))) (q (q (w 0x55400a415d82ba 0x5460a8801482ab 0x520a9c1530029 0x190c00a415b82b6) (w 0x158632880148aab 0x522b2c6110029 0x197c00a45738caa 0x163632d80148b07)) (q (w 0x522c8c5eb0029 0x196400a45938cc6 0x1e003816a802b 0x5aa006c00d02d5) (w 0x19140b540118022 0x109c164814c82d7 0x10861688420829b 0x1faa211c42d0845)))) (q (q (q (w 0x10cc11145a3831e 0x55616881548447 0x15822aac2c10aa9 0x1bd40b545618de6) (w 0x159630e856482d7 0x160a2b9c6f90ae5 0x1c042c645838e0a 0x16462fb85908b1b)) (q (w 0x522c9c7090b25 0xcb407f40158dfa 0xbfe00182fe81ff 0x12ba238c2e308e1) (w 0x89400844af8596 0x16c62af82aa8b5f 0x7040af8453091d 0x17ae47085b79126))) (q (q (w 0x54a308c0db1279 0x105a321c00d000e 0x9f4154464587f2 0xd5429985468ca3) (w 0x24e4278453383f2 0x23d22a3c3d707f2 0x15f232ac00500f6 0x216408c456d8ada)) (q (w 0x46430946598666 0x197e01c831e8cb7 0x1f6a331c33b066a 0x1bd620986f38762) (w 0x121c24781c11125 0xe6c17483328383 0xf242be88070fb6 0xfd41ba85ed01b6)))))) (q (q (q (q (q (w 0xc3433583d706f2 0x13cc40a83c88afb 0x1bf614283df01b6 0x171c1ef809b1221) (w 0x4dc09f85ed0c26 0x2b40aa47eb827a 0x15f437a482d8166 0xb9c26e86810ce6)) (q (w 0x19dc27086710cfa 0x25643ed457d89be 0x144427946f586ea 0xa141ef80db120a) (w 0x4fc2f686130b8e 0x104a42cc13d026e 0x24bc2be86f30dea 0x15f6338867d05ce))) (q (q (w 0x1602379c3df1229 0x144408c45b18b62 0xc343de86728a23 0x1e4408c46f58612) (w 0x1fba43bc55710cb 0x1408149058aae 0x24f637a87da9273 0x257626e8681125e)) (q (w 0x171c01480c5020d 0x6843ed84cd076e 0x143c2d982670a8e 0x1604405851b0a3e) (w 0x19bc33d895d0792 0x137434083210c6e 0xa1406d83d70d0e 0x138433583f90bda)))) (q (q (q (w 0x10641d184d50d12 0x13343f740c58afa 0x202c2af85b30a8e 0x1a1c49e83c90b02) (w 0xfe42f680db07ae 0x216422c88128a8f 0x184c14286f50cea 0x18de09f85c7026e)) (q (w 0x184c31b857b0791 0x151c33680c5026e 0xf5c1fc85ed01b6 0x1374340857d125e) (w 0x138433584d50d12 0x151e2d883c8818b 0x17b443780e107be 0x4d409d866d0c26))) (q (q (w 0x1a2433a83bf0fd6 0x99415b88ce8b63 0x1a0c2878669091a 0x11ac2c080930132) (w 0x1bf41e4891108d2 0x17b407083df050a 0x18de09b813d0c26 0xf7c2f681310cb5)) (q (w 0x36c4a0465b8792 0x1e44405865b01c2 0x9fc12582a90aae 0xedc2e386370cda) (w 0x104c20b895d0b62 0x13743408687018a 0x1354344857d05c2 0x8d2062c4e10cd6))))) (q (q (q (q (w 0x1eea2bec205015a 0x137c33b45b183ea 0xbe41d040c5818a 0x196e40a83c68c6f) (w 0x1a14335c4b50d0d 0xf1a340c0c50cf7 0x196c27846839212 0xf1a32dc28501b6)) (q (w 0x125c1e346f59016 0x12323ddc4f10c22 0x7d43e947eb88ee 0x216601c86388fa7) (w 0x21be3c885571225 0x4623ffc1350ffd 0xf7c32d48cf81aa 0x11bc23688188cb7))) (q (q (w 0xaec0de81f088db 0xa2c15e446f857e 0x256c308481983d6 0x124e1ef84990926) (w 0x12661ef80db0f75 0x1eee06b83df078d 0x243a32ac0810ca9 0x7c1d0491384a6)) (q (w 0xb4e1698354925f 0xb9a49ec0a70739 0x16821fec3fd07fe 0x162c20743ff8a0e) (w 0xe6c03d83668b43 0x113c21f4941873e 0x257620f895b85de 0xe6a31bc0b90c6d)))) (q (q (q (w 0x16d4278495f85de 0xaa4402840e92c3 0x258e049811a900b 0x11024b2c091019d) (w 0x20e24b3c4470606 0xf94207496984fa 0x25b617c839e92d7 0x25be05480a30c71)) (q (w 0x105a4b8c07d0469 0x9241534973827a 0x13c425684ab08da 0xed420c446d89e6) (w 0xb74177894092eb 0x25e61da841292ef 0x19e43ed867b018a 0x25d4062497b8686))) (q (q (w 0xd0c33c87db0cf6 0x25764ae879a92fb 0x25fe16d844f0381 0x314343895d0f36) (w 0xd0c33c87db0cf6 0xed43ed48ff91fe 0x260625c868692bb 0x35c4c1c683022d)) (q (w 0xd3404980b70c26 0x19a4177839b073e 0x19d425b84bb0cfe 0x19ec06286871302) (w 0x17b44be841107ae 0x25ec1f5867707f6 0xfae47f83430cf2 0xfbe1f883ef05cd)))))))) (q (q (q (q (q (q (q (w 0x6021f8c0b512d9 0x17b6220843f004a 0x8ec11c82130411 0x19e6059817f0cef) (w 0x8ea33fc0b912d9 0xb7434048ff8402 0x25f61eb841292f7 0x13c24c0c27f1071)) (q (w 0x26408b4985911a 0x26260df8110930f 0x16024c5c28b0571 0xc4c19a498d8f46) (w 0x12661428498931f 0x10fa23ac47505cd 0x1e9c1cf499185e6 0xc5c19a47a785ea))) (q (q (w 0x1e9c42c833a9327 0xe7a42cc2f30f7a 0x2564179885900f6 0xb74176894090b3) (w 0x265e25484f0932b 0x23724ccc34d0741 0xc6419c499b864a 0xd84058839c933b)) (q (w 0x26861938486933f 0xe724d1c9010fad 0x7422349a586c2 0x24841b0849d0c72) (w 0xbcc19d87ed12de 0xb6c17083c10f36 0x19ec34383eb0ce6 0x1ef432f833a8c73)))) (q (q (q (w 0x18e43cd865f85e6 0x19cc33d84df09ba 0x18e63ed868707d6 0x1fb616d82ed0cc5) (w 0xfac33988590f35 0x16de19385b68f37 0x238242cc9a10381 0x1e6c3ec45b78b6e)) (q (w 0x198c18181c08f37 0x1f6616d84df09ba 0x18e634386390f35 0x117a3cdc2f70679) (w 0x5fc4a841a18342 0x25be1b9836692a3 0xbcc1cf807b12b1 0x1fc03b89209343))) (q (q (w 0x10fc18287be934f 0x26ae13e82aa9353 0x26c4d6c86f0235 0x3141da86870cea) (w 0x171c31c866b0d0a 0x4c409d866d0c26 0x18e42098417027a 0x184e05681248b8f)) (q (w 0xfe420c88e30fb5 0x19c433e86390b8e 0xbb43d388628ce3 0x19c420881310fb6) (w 0x19cc31c85c70d02 0x203c13343eb87d6 0x10244ae84128b8f 0x31416d83eb12f6))))) (q (q (q (q (w 0x137c31c866b0d0a 0x198a1f5c66b0d0a 0x7d411946398602 0xfac26a867a8cd7) (w 0x19c604c891087d7 0x122339c3e512c1 0x36c1e343298652 0x8403d814e8cf7)) (q (w 0x1a061a186928cfb 0xbd41cf47db8d32 0x25861a5869892bb 0x25a24bdc3db1301) (w 0xbcc3f0496987ba 0x133427849818fbe 0x39431d49af8552 0x26ce1db839e9363))) (q (q (w 0x1ef24dac3450d25 0x92c35349b78612 0x26ee14284f29373 0x22a24d8c0e71361) (w 0x14419c49339266 0xebc1258804937b 0x27063dc81cc937f 0x23cec79d0231)) (q (w 0x22a206ec0dd01be 0xb9a06fc27f0fea 0x24824e1c3f907ea 0x78c0ed49c586c2) (w 0x2726028833c938f 0x77a4e5c37306c5 0x77a462c8c5030a 0x49a452c1dd114a)))) (q (q (q (w 0x15ac19949cd8262 0x3e407a863a939f 0xa4c12b82ba93a3 0x274e14982ba84af) (w 0x25824eac18f0309 0x15040e64961826e 0x276606d888093af 0x15424edc0d70231)) (q (w 0xd2c3124115822a 0x22dc46649dd8c5e 0x73a45bc2851102 0x19f41cf49df82da) (w 0x78c24649e18736 0x27963fa82aa93c7 0x54a4f3c96f073d 0xec45249e980f2))) (q (q (w 0xc0417e49eb83be 0x27be1d0839d13db 0xd1438949f186be 0x14c24fac75113e7) (w 0x3241e049f78366 0x27ee0bd823893f3 0x27f60a8814f03bd 0x27fe16582cd11e1)) (q (w 0x1932500c0591109 0x602501c0b5015e 0x60621f8447031e 0xbd44728373073d) (w 0x16662cc845c940b 0x1712503c0af0249 0x111a504c5d3015e 0xbcc0c04a0b85e6)))))) (q (q (q (q (q (w 0x6341048234941b 0x283e33b818302c2 0x14c2508c9e70741 0x4220b7c17102de) (w 0x5c613285510a32 0x10b421789910eb5 0x262e0f5898a8a63 0xe7a509c30908bd)) (q (w 0x27b250ac3050606 0x27b61d0839d003e 0x285e507801d0ced 0x286600e801f088d) (w 0x1ada50dc3c10739 0x2b44014a1d8696 0x28860958a1f8166 0x72c131816d0cd5))) (q (q (w 0x27a2335c5410a1e 0x288e11c82330166 0x28960e083030675 0x22ba513c16d0395) (w 0x60c0b0815f0316 0x22be11a82330166 0x49a514c0550b7d 0x2140834a2b8f8a)) (q (w 0xd143584a2d81b2 0x1a8c2628772945f 0x28ce1a086da9463 0x49251ac4c30d3d) (w 0x3543034a3781d2 0x1d3251cc6c10c5e 0x1c2c14a3b8f6a 0x1a51ec767001a)))) (q (q (q (w 0x6ba51fc1e503c2 0x18fa520c1d9036e 0x290e35d800d000e 0x1b02522c0530251) (w 0x53c0ec4a47868a 0x5ac006800702a2 0x292e1a186b09493 0x2922521c0111485)) (q (w 0xd1430f4a498022 0xf441ba8366949b 0x1c006856487a3 0x293e31480110c52) (w 0xa1c1ef888d1199 0x2946526862e911b 0x1b32529c0110c81 0x345294a55868a))) (q (q (w 0x1902529c6d5000e 0x1b3252bc04d00a6 0xbea52cc6d30686 0x6340ec42fb92ce) (w 0xba42234a5b8322 0x297e1ba836294bb 0x1ada530c07d0475 0xd2c3b14a639496)) (q (w 0x299e1a1872094cb 0x1e12534c3430e39 0x29b638f8a6b868a 0x22f2537c3430d6d) (w 0xd2c30348bd8686 0xf6c1ee860c94e3 0x29d61a2858c94e7 0x40a53bc63713d9))))) (q (q (q (q (w 0xdcc1e04a7986ba 0x29f61a0874094f7 0x29fe30583af0b81 0x2a063a283af0ba9) (w 0x1b02541ca1508a5 0xf542744a85945e 0x11cc244431d863a 0x141c2ca814c88e7)) (q (w 0x2a1e0728a068b2b 0x281a544c36113dd 0x944f34a0781ea 0x14c0954a8b91b6) (w 0xd0c3a74a8d816a 0xf14174856c951f 0x2a461a187368adb 0x1bc2549ca670ead))) (q (q (w 0x2dc41d46f18686 0x2a5e0bc823a952b 0x22ee46088bd1175 0x29da460c8d106cd) (w 0x20ec02a801f13ce 0x51a468c0f901fa 0x7c0954a77821e 0x4aa54dc39f1533)) (q (w 0x2a7e4f48a9d80be 0x286a54cc0b51531 0x286e16d82e106ce 0x1c7a550c3430e21) (w 0xf943a34aa38686 0x1e12539ca730bfa 0x12a43be4aa58696 0x100e1bc8402954f)))) (q (q (q (w 0xaea508c4e11421 0x9cc0ef4aa98512 0x2aae1a285d084e7 0x1c42556c26d14b5) (w 0x2a8a557c741068a 0xb742044ab1875e 0x29cc2d34ab385b6 0x29ce55984168b4f)) (q (w 0x2ea55ac46b0c59 0x77249dc39d1276 0x77255bca1902fa 0x293a55cc01b0042) (w 0x6ba55dc1e703c6 0x57c52d81dd006e 0x120a0c6c191031a 0xd0c30f44498892))) (q (q (w 0x2af618683c894b7 0x2afe0ca830508a9 0x27060cf89c1054d 0x116a29cc19f0a71) (w 0xf6c311445b833e 0xc1418087aa9583 0xa740b2829e8f57 0xa7e01289e0853b)) (q (w 0x175a561c1c30919 0x1d521d4c3a50752 0xea61d485e5074e 0x174e39283af0ba5) (w 0x29860568a610c25 0x2b1607b80fb029d 0xea61d485d30e65 0x200a2e9c30d0f01))))))) (q (q (q (q (q (q (w 0x2c42b24ac79076 0xe6c181893e9593 0x2b2e006814e927f 0x822566c03703b1) (w 0x2b3e11c823300f2 0x293a568c0ab01a1 0x772569c2970526 0x7ac5274acd959a)) (q (w 0x13743184ad583da 0x8ca56cc4b515af 0x772135cacf04d6 0x2b1a56dc193031e) (w 0x2dc3f480f901ea 0x289616d8a2495bb 0x106256fc3ed082d 0x129c1124ae191c6))) (q (q (w 0x994278808303ea 0x14144088827020e 0xb442114ae3850a 0x19f6167867c8847) (w 0xca21e8c07f07a1 0x10c423f43298066 0x287e05b8a1e88ff 0x266a12bc13904ad)) (q (w 0x44321499b859a 0x2a5e05c8a968c87 0x11c2510c7e91441 0xb1c169447185c2) (w 0x19e6002867885a7 0x5ba48dc1671235 0xc03141498292 0x5ac321406180c2)))) (q (q (q (w 0x5be2738a1080c7 0x290a249c2850925 0x6c49746438d76 0x28461438984925f) (w 0x4a2230c4610845 0xc49c4a438042 0x9421d89d49273 0x2b961f285a093ab)) (q (w 0x2b9e12682950571 0x6ba574c3430bf1 0x2bae0ec8acd0376 0x224a576c24d0571) (w 0xc3437e489385b6 0x3c00986408dfb 0x241e056890695df 0x60a578c2150469))) (q (q (w 0x8541358209000a 0x10bc218848895e7 0x2bde575848c95eb 0x114a57cc01b0471) (w 0x39430948939126 0x2b4102823a95f7 0x56a52bca5715fb 0x7fc1028a53034a)) (q (w 0x259c22a4aef95de 0xd1438b4aff8882 0x2c0e1a5874c9603 0x42582c8bd13e5) (w 0x25c43094907920e 0x2940924971815a 0x24b6097892c960f 0x2b3a014c02b0051))))) (q (q (q (q (w 0x4bc4e9402b8316 0x2b405989fc9613 0x15c02885649617 0x340088572961b) (w 0x28fe0f281e1147e 0x1c00680110b25 0x934588c76b161f 0x111a589c19103c2)) (q (w 0x287c42142fb85f6 0x117a401c0091006 0xcbc0e04b15861a 0xf6c370432f890e) (w 0x2c6623c848c962f 0x117a58dc0ab0469 0xfe4471459b8b36 0x11f402381c6963b))) (q (q (w 0x1e0c1a2871c808f 0x2c861ef8602963f 0x1c006801102a9 0x7ec0314b23885a) (w 0x182c1ef8744964b 0x2ca625486a6964f 0x9d23cdc0570f35 0x8e2076c28d01da)) (q (w 0x13942114b2b8046 0x2cbe1a18624965b 0xe84421830111b9 0x2a5c56448dd873a) (w 0x2cc60a182ba9593 0x123a57cc01d15f1 0x2c411a48939126 0x2cd60bd82329667)))) (q (q (q (w 0x8d411c81771649 0x2ce625b862a966f 0x265e20787fd132d 0x18b259dc4bf0c41) (w 0x27ea59ec63109ba 0x4c420c4b3f816e 0xe1c05a8a089683 0x2b405985c49413)) (q (w 0x3400885c49687 0x2d162ed80070bb6 0x4400680070029 0x1c0a84b478ebe) (w 0x1c3234b498022 0x2d2e38a8011001a 0x1f9234fc4bd0d3d 0x14f43f24b4d8a82))) (q (q (w 0x9a45a8c54f169f 0x2d5606a85fc96a7 0x14345abc1190fae 0x67c2cc87e496b3) (w 0x10bc21884868b33 0x1c4c186873696b7 0x2d7e0708b5496bb 0x15ca5b0c30d1221)) (q (w 0x67c3504b63898a 0x17b43f14b658d16 0x1f8e2118b0f049a 0x108c2f6c5ed0fc1) (w 0x4425a8a3c96cf 0x1f8e3f18b67049a 0x3400880070c9d 0x6440f487e296d3)))))) (q (q (q (q (q (w 0x2414f47e38862 0x3842f4429f8006 0x35c2f84b6b81b6 0x11e43f1848e96db) (w 0x11e626a84d7090e 0x1f5a3f1c4f90911 0x2da23e6c1cd0f9a 0x1c2b94b698e96)) (q (w 0x2dbe3ad800d0022 0x1f8e23c87e30571 0x1d545b8c4b50ea5 0x13e627c848696e7) (w 0x2dde09b8b758576 0x28f25bcc2950575 0x135c5b34b7b8022 0x1f8c0f481ed09aa))) (q (q (w 0x7dc1a9807296cf 0x6740a48085012a 0x1f345ac85270332 0x18b45b5860513b6) (w 0x4fc09b813d0bbe 0x1dc410582950576 0x2d1c3ae86fb0efa 0x67c5b58b5280e7)) (q (w 0x7ac26a84d700e6 0x1f8c0f681e907d6 0x1b12039c4d908f2 0x5263618085896a) (w 0xaec09b813d00e6 0x13544a181f515e6 0x11e43f181ed03d2 0x14344ed407389b6)))) (q (q (q (w 0x4dc09e86170be2 0x66632182950576 0x20a413487d71035 0x73c29d853f1022) (w 0x5b40cc813d16d6 0x135426b84230882 0x7b40f581e907d6 0x2dd426d84790fc6)) (q (w 0x11e45bb419988f2 0x2f41be85ae833b 0x104c1808397077e 0x121c21884f709ea) (w 0x8d427c82bb027e 0x5fc0ce819903ea 0x108c0398441087e 0x7b40f584d509ae))) (q (q (w 0x99a039c4790fc6 0x66613b829b16aa 0x66415d813d16ad 0x14ec29f88111052) (w 0x67c0ce86230fca 0xfac039873f0d6a 0x11e426b84d909b6 0x1d52039c7e303d2)) (q (w 0x1cc5b94199896a 0x14fa039c4d516ce 0x5b41d481cb0b42 0x8d411980a5016e) (w 0x102c5a8826903ea 0x12d4304419d833e 0x6741ee81f78c16 0x67406d81f6833b))))) (q (q (q (q (w 0x12d43bf419d8bda 0x108c0ce81f78efa 0xfac0f684d509ae 0x24b43f181e900e6) (w 0x136c26a814908f2 0x67625a874480e7 0x136403983538e86 0x67c3e6407389aa)) (q (w 0x121e3be863108f3 0x12d43bf84790c65 0x1cc1a98149090e 0x13543f181e907d6) (w 0x1ce26b84db09b2 0x87a27ac3fb0825 0x8fc15444f786f6 0x13e6477852a847f))) (q (q (w 0x7e417585490b59 0x11ac22d420f841e 0x1a8426e86a485d7 0x143609a87fa88b7) (w 0xf222a4c16511d1 0x1e4428b45ad8b8e 0x16be25c87228a2f 0x1f5a080c1010475)) (q (w 0x171e1e485810a5e 0x22a22a1c3e10a85 0xf842b345ed8aae 0xf8c2a147e387c6) (w 0x12a425685948a87 0x206e04981168953 0x13ba474c2ff1149 0x46431048ef899a)))) (q (q (q (w 0xb0e2b482c2925b 0x19f22b4c197144d 0x134c2d04a27862e 0x16ee27889850b76) (w 0x16ec26684cb1009 0x16ee262872a899b 0x1fba402c0d50bf5 0x15e44aa4af38abe)) (q (w 0x16ec34a4b518552 0x22743c887d68b77 0x1c8a44ec27f0d2b 0x20a43eb4b5389c6) (w 0x273447d4b558aa2 0x11641e449cd81a6 0x24043d0445989e6 0xa5c296490187b6))) (q (q (w 0x4541334b678526 0x2dd626e872c822b 0xa1406a83e502e1 0x2dde26f872282e3) (w 0x32a5bec1bf0215 0x1e72110c21b0442 0x24525bfc0d504fa 0x1e541524b819212)) (q (w 0x2e161d682d29707 0x2e1e1fd813b082d 0x9925c4c3dd0cf5 0xdf40884b8b81aa) (w 0xaa411482648223 0x654239818c8453 0x21fc19582e688e7 0x14e42ab4b8d891a))))))))) (q (q (q (q (q (q (q (q (w 0x2e3e4bf82e68a73 0x2e325c8c1eb0fd5 0x65c06f4b8d86f2 0x13341ed8b769727) (w 0x2e561ed84cc96ef 0x1cd413f8b770e65 0x16b2392c7250d66 0x12d43984b77861a)) (q (w 0x1c963998725172f 0x1cca5c9cb9310cd 0x99a5ccc731096a 0x202c4138b9b88b2) (w 0xc344aa4b9d8a96 0x14e629c82aa973f 0x1c41074ba184fe 0x2e960cf82629747))) (q (q (w 0x27a25d3c0930ff1 0x27ec1198acd1572 0x1c943674ab982f6 0x1f4e3e982648e4b) (w 0x2e5a239c1e708e5 0x2eae3998ba989aa 0x2eb656681af03b1 0x253a392cbab0e49)) (q (w 0xffc215494f832a 0x10ae268848287ff 0x2eae10a821b0465 0x1ccc25a84dd0e61) (w 0x23a602c88e8975f 0x1b3c35989cd1725 0x8ea4e6c7df0e4a 0x287c17d8b93893e)))) (q (q (q (w 0x23a44e6804d00a6 0x137c39187d70c42 0x22a42ab879102f6 0x25fc35987df0d9e) (w 0x1ccc5d784b50e62 0x188217dc7350faa 0xf7c3eb85fb11ce 0x137c466872307ae)) (q (w 0x12d439882fb0e5e 0x1e444138baf0e5a 0x1c9445485570ab2 0x1b3c359873504fe) (w 0x120a17dc6750e66 0x228c35946758992 0x67c06f47258d9e 0x1cb40cf872491d3))) (q (q (w 0x1cd417d86b309ba 0x22a217dc733172e 0x27362de87258abe 0x16025cbc7910bd9) (w 0x422392c9550e4a 0x21942f6410987be 0x1ccc5d482fa8bdb 0x3845aa826685f7)) (q (w 0xc344634865833e 0x2ea60ba8ace918f 0x120a5d7c3fb11cd 0x15341334bb1886e) (w 0x268a2a6c19f0fca 0x12fc3c449a387b6 0x12e438f4bb38972 0x2ede1a18b4a976b))))) (q (q (q (q (w 0x21d25dcc34b0f0d 0xfaa5ddc09302da 0xe3c49b4bbd9142 0x260a49bc927081e) (w 0xe2e49b83890716 0x13c249bc031021d 0x13e408d498387b6 0x1ede56a87b6977f)) (q (w 0x240a5e0c52f13b5 0x131c51a490381ae 0x2a861ed8aa0946b 0x103a263c4c70d45) (w 0x6440ee4aa19542 0x22ac4dc85c89787 0x22ac12185cc9373 0x5ac0068b488487))) (q (q (w 0x240e1ee89029157 0x8ca5a4c76716f5 0xc344914b7b829e 0x1e1c1ed8740978b) (w 0x2b065608634978f 0x2f2630382870f0d 0x2f2e30380d70e81 0x1d525c0cb8113b5)) (q (w 0x1a0c3eb4bcd8686 0x2f3e070838a8d07 0xe2e2f880d70715 0x2f4638880db0bf1) (w 0x8e25e9c177159d 0x73c156816d047a 0x17bc25d860a97ab 0x2f661ed870c97af)))) (q (q (q (w 0x4125edc3e50c11 0x1a2a5eec003000a 0x63c5674bdf81c2 0x22405080ca97c3) (w 0x2860a98b7a8113 0x1d143c683db179d 0x22d645a877e8197 0x1c72228c451091d)) (q (w 0xd043c14b7b896a 0x20442ab822897c7 0x2c6a114c5270f22 0x1a5a5f2c24f03fe) (w 0x12ec3454be78976 0x13e627c811897d3 0x1d545f5c4b70e99 0x2fbe002805e97db))) (q (q (w 0x5525f8cbb31731 0x18ca5f9c42102fe 0x11ac38d4bf595b2 0x90438f4bf78e32) (w 0x28d42dd4bf98d26 0x1cac25f87748b77 0x2ce4319472b90f6 0x1c008858c90f7)) (q (w 0x1f9c3164a35801a 0x1e041ed873e8fcf 0x29760b68a5c97f7 0x254a5a7cb4f0a55) (w 0xf742f94953833e 0x145628a864897fb 0x166e0cf859b12a9 0x1b3a5ffc1c30911)))))) (q (q (q (q (q (w 0x6d44554c018972 0x3016260869e9807 0x301e35a8b570c45 0x18b25e0cbc10b01) (w 0x302e35f8c098fae 0x1dfa606c7d70c3d 0x1d12607c6c5033e 0x35427c4be797ce)) (q (w 0x182c4ec87449823 0x304e362877f0f1a 0x18cc60ac0d51101 0x305e362878d0c16) (w 0x1c6260cc9db180d 0x1dea60dc6b10fca 0x18d260ec6c1033e 0x1e3260fc6c70fae))) (q (q (w 0x1bca610c6a90976 0x259458d4c239782 0x121c36149658156 0x12f43b84487896a) (w 0x309e60c85f0984b 0xd143c34c2996ae 0x12ec3624c2b8e42 0x185a617c68b185b)) (q (w 0x307c5748c190c22 0x14fc4088829180e 0x1aca60cc1cf0a76 0x302c39f4805900a) (w 0x30c607081149817 0x1b143bf84790e89 0x189423c87369867 0x1d0261ac74f0d6e)))) (q (q (q (w 0x2f3c1c54c378f9a 0x12e41ee860a8717 0x24c48f438b8716 0x1884261862a9873) (w 0x30ee0f582b88c43 0x13c40338371041d 0x41c30887bb0932 0x14144088853104e)) (q (w 0x19e14289db0a4e 0x17542e587d70b85 0x83e25d8784820f 0x13142ee43718d46) (w 0x1c32644c58b92 0x182a61ec011001a 0x1792481c7451206 0x28d261fc4b90136))) (q (q (w 0x12e43c24a358ec6 0x17441d7871e9883 0x1c72622c3431887 0x14b2623c717097a) (w 0x30f2624cb110972 0xebc3624c3d8e76 0x2a0408387d71897 0x313623c8c3c820f)) (q (w 0x20ba627cc45081d 0x32e1c384b90196 0x31462f383af0f19 0x172a613cc270c2d) (w 0x26c48f4c4b9896 0x31561f2860a98a7 0x315e20783db14cd 0x31425e3c34b178d))))) (q (q (q (q (w 0x1e3262ccc4f07b6 0x316462b4c5598aa 0x16be2d7874498af 0x1c7a62cc4b50e85) (w 0x12d43184b7b96f6 0x2d2262ec63318b7 0x276c3064c5f896a 0x2026128880898c3)) (q (w 0x7025dacbb50e1d 0x12e42fd41c185c2 0x27643964c638c16 0x20bc60984b90bf6) (w 0x1cba632c5af1042 0x2fdc2794c419882 0x149c40d4c678e42 0x31a606a8ae3046a))) (q (q (w 0x42c0868381011d 0x4360f588bc8217 0x31ae1c384df17e1 0x31b614b82931879) (w 0x1c42065cc6b0195 0x16fa480c6b11202 0x13545f845bf8036 0x32e1c380cb18df)) (q (w 0xe1c638c4e117e1 0x101a065c0cb18e7 0xa340a14c758036 0x31de0f682bf0572) (w 0x5c415c82970bf5 0x14b439a86b303d6 0xe8401289ee98f3 0x5544d44c7b8472)))) (q (q (q (w 0xbcc4ac80b11326 0x2dd24c9c6371242 0x1f5c2938853157a 0x1acc38780e107b6) (w 0x30a2387c7230e6a 0x1d6a5bac58f0a5e 0x18c5888c7d896e 0x1d1c5408aa098ff)) (q (w 0x24ac6094a8198ae 0x149c3c888110b0a 0x249a550c40b0b4e 0x41c6138c0701c2) (w 0x30c20585a71542 0x3841d78926820f 0x199c3218b1107b6 0x307c3a34927987a))) (q (q (w 0xa5c15b8b7c980f 0x307e3d88a8096fb 0x24063908c431201 0x8d4621c093183d) (w 0x320621d83a098af 0x315a614caa11851 0x30c6214c578186 0x7ac5ff82b89907)) (q (w 0xb9403188bd17ff 0xe74177843b0782 0x128464182390742 0x30c2058c5703fe) (w 0x315e06584df0e1e 0x320e1178399088d 0xe7c642c43b091d 0x321e4ad81eb0782))))))) (q (q (q (q (q (q (w 0x249c641823b117a 0x102c1a68359093a 0x32c26f870f0186 0x307a641cc57049a) (w 0xdec2524c898186 0xbbc21e83c11917 0x320c11d83a1073a 0x32c38780c30816)) (q (w 0x320e26f8c890126 0x43c06987af1501 0x18c61482970086 0x10bc41d837d06f2) (w 0x110431b839d0782 0x127c250822b12ce 0x32240498c83040a 0x30c2058c57049a))) (q (q (w 0x137406584df0e1e 0x32240498c7a8457 0x1c3c0e489430942 0xdf611580cb09be) (w 0xf045be887f1179 0xd640838927011e 0xa7c5ee88db069a 0x72411d88f5000a)) (q (w 0x32c38780c30816 0x93464480930456 0x41e26f84dd06fa 0xb9417085eb1179) (w 0xe744f782f10782 0x24c08384a10742 0x102c26e822b1912 0x32c26f870f0186)))) (q (q (q (w 0x8ae41b8a80820f 0x944621823902da 0x41e26f80c3020e 0xf1c20780711709) (w 0x2044429858512a6 0x244429387910646 0xbc607083db0f42 0x7d40ff8c791121)) (q (w 0x1cb41788093046a 0x1cd439386b309ba 0x103a1bec4910e46 0x1c3e3d885eb978e) (w 0x1ebe36380e10e8d 0x1c3c493c34b0f3d 0xbc25bec0c30816 0x2d1c3338643084a))) (q (q (w 0x29fa212c063187a 0x240a5c2cc4b123e 0x45c43e8b85096e 0xbcc49249039542) (w 0x7244a182331543 0x41c06584df06fa 0x1f642298bfe970b 0x127c2128a0b16fa)) (q (w 0x12445c281ff0462 0x41c065837d09ba 0x218a212c09309be 0x12dc3c24b8585e6) (w 0x249a5e3c34b0f6a 0x2482493c0c30816 0x12844724bdd8942 0x8d411c8bdd0306))))) (q (q (q (q (w 0x310e4d4839e9853 0x7241be84251851 0xdf608384df0196 0x1c9c35982f10e59) (w 0x2e12212c7230e6a 0x24c21280b90392 0x124426f810709ba 0x72443147278196)) (q (w 0x190c2b082f098af 0x343338c3d168e 0x1586061890285e3 0x1f1414b8043021d) (w 0xe0c1bf82f102b6 0xe642528433043e 0x24c2128c570596 0x1c9c21085610922))) (q (q (w 0x8b421280b90162 0x137c24880cb0126 0x41c26e837d049a 0x1acc1d489a28087) (w 0x30c20587230e6a 0xbcc492823a85e3 0xbd4492437d97ba 0xf021c1c23b11ea)) (q (w 0xe0c250839d0382 0x7243ec837d1506 0x41c26e80c30816 0x32c26f82f10086) (w 0x1fb424e87be8383 0x10d449082f30a62 0x249c2f5437d89ba 0x1af425b86c48707)))) (q (q (q (w 0x14bc6058b4d084b 0xe0e26f83830b1e 0x10c17881c106fa 0x41c26f80cb09ba) (w 0x1b1c1ed86b48087 0x3142083cbfb174a 0x11a4083840f09e6 0x20444138585091a)) (q (w 0x7d408d85270f22 0x123c13b818f1296 0x137412881ed0572 0x10c26f809316fa) (w 0x123c1c141078186 0x8e40bb818f0316 0x10c12884dd020e 0x41e17083c08087))) (q (q (w 0x70605880b902a9 0x2bb2021c4e10085 0x11bc0f881430526 0xb343de42f182ca) (w 0xc643de4383829e 0x268c5a943838706 0x306a2b0c7350d66 0x46c295853d0686)) (q (w 0x138c1c18c1e8e4f 0x2c40e482331286 0x10c0498bf10172 0x11943de43838186) (w 0xf6c61e47ed9416 0xe1422984af0cce 0x20c1eb886305da 0x144c2c280c7081e)))))) (q (q (q (q (q (w 0x12be04985290f22 0x1dac587847711c1 0x11de1d183af132a 0x724257c4af0235) (w 0x32243f684770126 0x11de258809309c6 0x2c42481c4bd0f11 0x240c3cc492798be)) (q (w 0x30c2058903875e 0x12d425b8774932b 0x307c3f68bc68eeb 0x934117847709c6) (w 0x2fc405c8383047a 0xe0e04980430186 0x1e2a23bcc170efd 0x2e145f84b0f97b6))) (q (q (w 0x840218b538392 0x2df65dd82328043 0x7ac1c2847b0919 0x24c06389270106) (w 0x21c4223840d0962 0xf5c220895b085e 0x21fc1e9839a881b 0x7142298303021e)) (q (w 0xa5c0f5848d091e 0x299c1f28ae9038b 0x265406389270106 0x161462783d7081a) (w 0x46c29487910a26 0x24c0618bf11912 0x8f402183830846 0xf4e5be822f049a)))) (q (q (q (w 0x108c206ca0b17e1 0x20c1eb81c488f7 0x144c2c280c7081e 0x50c08d85290f22) (w 0x7ac24681c3057a 0x240c061840b124e 0xf4c274847b17e2 0xe0c04980c30816)) (q (w 0x8bc126823d0086 0x2d4c5e3408396fa 0x20c5f880b9117a 0x11d447040838086) (w 0x218c16582ed070a 0x1614481840f07ae 0x322408d87ed0f22 0x30c20581c909c6))) (q (q (w 0x2fc405c82f10126 0x5a4061840b0392 0x82411882170432 0x20c116804300f2) (w 0x70e04987268287 0x16dc078c0f107a9 0xb2c176839902a6 0x1e420783d710c6)) (q (w 0x2fc405c87b11206 0x2cc40e1847b09d2 0x24c061840b0392 0x8c45d58169045a) (w 0xbc402180790412 0x1e411682090286 0x30c20581c90106 0x30c11540798086))))) (q (q (q (q (w 0x102c1d485608107 0x248417989e68287 0x50e11a81fd0286 0x82463c80811241) (w 0x138c11a81f50286 0x60c01289248287 0x10c0e480830286 0x8e40b680c30196)) (q (w 0xb9a0a1c4e300f2 0x5fc4ad815d008a 0x2a0c197404582d2 0xca41ea8357008a) (w 0x34c1eb8843021e 0x162c08c8c4f17e2 0x2cc40e7853f1052 0x59410a81fd042e))) (q (q (w 0x8e40b682350816 0xb9403140458846 0x256c21d83c117fe 0xd7c0c183a1073a) (w 0x1141048c79000a 0x32c20581c90106 0x5b411a81f50186 0x50c21180790472)) (q (w 0xc5c3de40458086 0x2212041c17f158e 0x2fc40418183142e 0x60a041c1c903fa) (w 0x31e4002835f1242 0x72427480830412 0x11411a81f50472 0x32c02180790286)))) (q (q (q (w 0x10c5c88926808b 0xc720a1c045049a 0x123a0e1c4231416 0x7ac0e181c59506) (w 0xde417282e100c6 0xe841ce83010782 0x8ec005807d0102 0x32141d041c38cee)) (q (w 0x249c0f58c8706ae 0x13a421180c30816 0x102c061824d0386 0x85625a8aa283fb) (w 0xdcc48d422b94d2 0x9446d81eb073e 0x7f40c18a83124e 0x50c5cc81c31086))) (q (q (w 0x102c0e48045049a 0x30c065804300f2 0x1e340b8860a808b 0x268c3a240798d8a) (w 0x1e0a0a1c6c50f1a 0x14c462141fd896a 0xd2c0fe422d85e6 0x1140218231954a)) (q (w 0x1b1c0cf8780808b 0x25dc51387bc85e3 0x14c44d487bf12b2 0xc7657f843505e6) (w 0xca63c484bd0eed 0xcbe33b817f158d 0x283a116c4350459 0xe0e32a8677004a)))))))) (q (q (q (q (q (q (q (w 0x123a1c2c16117a5 0x944567818f03da 0xf4e021804502c2 0x2f1a194c7750651) (w 0x944021838507a6 0xba44cc4045808a 0x46c19983c50126 0x1614297856b1016)) (q (w 0xf6c186840f0b1e 0x1d14399878d0e3e 0x12d453443d38efe 0x139427380cb07a6) (w 0x282a1e9c0450086 0x8423d44759542 0x86022804309ca 0x7241e984751731))) (q (q (w 0x10c27284230196 0x1dd4588447b808a 0x144e4a1898b03f6 0x72404980b9095d) (w 0x10c25880cb1732 0x2a0c0f5848e895f 0x9345cc8927095e 0xf4c2738513047a)) (q (w 0x10c06581c908f6 0xf4e45e80cb808a 0x1e1221fc42f087d 0xc745f841fd83fa) (w 0x2fc223dc4e50846 0x12be2728423045a 0x11402183d308f6 0x32e02183290196)))) (q (q (q (w 0xae40b0817704d5 0x31da135c25103da 0x1e121e9c2510816 0x103445e447b896a) (w 0x10360bb84e50846 0xca2258c4bd0ee5 0x11406583d3081a 0xe7a022c0c30086)) (q (w 0xea455882f30042 0x1141d180c30816 0xe7a010c0430652 0xa6461d404385e6) (w 0x13642438352808b 0x135426b84d91866 0x13f424280728187 0x32e14a8aed0432))) (q (q (w 0x8426d80c30041 0x30e25b87168043 0xe741d083010781 0xa561a08b7a8433) (w 0x1acc39684790e45 0xc062d085508533 0x15421a9c02114b5 0x2e443143d395ca)) (q (w 0x121e1798c29081b 0x198a228c1ed08a1 0xbcc3de848d064e 0x121c1268ad5064f) (w 0x137426f883108a2 0x316c1a980210392 0x18cc59c80210c66 0xa0c25444878042))))) (q (q (q (q (w 0xbac3f888cd09da 0x161c2cb850b104e 0x11ac20785850b12 0x144e1ae89928953) (w 0x18b42548ac11062 0x189c307862909ba 0x10d431786330c6a 0x14a625a86328953)) (q (w 0x14a431884a91671 0xd4c2438633075e 0x316c26a80210c2e 0x31721a9c0210c66) (w 0x86010835309c2 0x28e430382850a99 0x1e1c1a9c6c10ef6 0x12a6487834b090f))) (q (q (w 0x158612b82971469 0x28e430383d31101 0x1e1c360877b0ac2 0x95c14b8b4687a7) (w 0x8d42978c388ac3 0x5c420781f50b1e 0x1e042b0860507ca 0xd2c1e945898d7e)) (q (w 0xe5c47e43d38952 0x268c2ea44a98046 0x99a307c4df0b43 0xf6c070840f0f66) (w 0x172c30785e68c4f 0x3062359c0210c1f 0x8e40fa8bdd02da 0x46c63280931636)))) (q (q (q (w 0x103c2c7852f0a1e 0x137420584df0b4e 0x67c3134717921e 0xa5c63686430cce) (w 0x309a313c27704ae 0x319458d81f5174a 0x103c2c7852f0a1e 0x9dc20586270b4e)) (q (w 0x137435987170b12 0x137c387458989be 0xa8409c82bf03da 0x8e4049860f0e2e) (w 0x16240b0815f02ee 0x7d40b845898042 0x172c2d085e68c1f 0x189e402892c8b43))) (q (q (w 0x2d2413b83db132d 0x243c14b8c6d0cce 0x2dd420746b384ae 0x102c0a186b30b4e) (w 0x162427185a1070a 0x12d42f241438042 0x249a359c5e30b43 0x1c3e12b890f052e)) (q (w 0x182c03c81f518d1 0x1e343628b1118aa 0x1b0c30786088e2f 0x183e5f884b51636) (w 0x183e30784b50f15 0xad60f582b50e2e 0x182c03c84950ce5 0x9dc307878d0f12)))))) (q (q (q (q (q (w 0x1c3c15a82b90ce7 0xad433982ba856b 0xe1401086b30e1e 0xf4c45f42b58b12) (w 0xe140108143056a 0x7d403c41438b12 0xad65f8860f1636 0x7f4055822d0529)) (q (w 0x11e42ea429597e2 0x190a1e9c5cb0bbe 0x158414b8c6d08f2 0xe722b0c257121e) (w 0x16260558b1b0942 0xa641d2838b0e89 0x11441e985610b12 0xe8c01084dd09be))) (q (q (w 0x35403342998286 0x1e34362860b0e8a 0xa6401086b280cf 0xe2c38782b48717) (w 0x33a14cc299070a 0x242067c209042e 0x2c6c1ce80cd06ee 0x4e44b240918156)) (q (w 0x2ac1ce835915a2 0x2a941d288bf1122 0xa640a180210746 0xe7404080ce856b) (w 0xe9444880ab1636 0xad41d18aa5117e 0x33e01081430532 0x17720a1c4bd0bc5)))) (q (q (q (w 0xad62f28299896e 0x33c1c5c4dd0651 0x158626f85d487a7 0xf4c2ef85cb08f2) (w 0x842ee81430042 0xa5c63f4143819e 0x7244a181ff121e 0x2ac261889087a7)) (q (w 0x7b40c587b50472 0xf4c09c82bf0b13 0x180a1e9c143019e 0x5c635e877902e2) (w 0x7d40b884b700f1 0x33c1e981c91286 0xa842c482b880f3 0x33c03c816102be))) (q (q (w 0x2a9a03cc3d30286 0x33c194414388d6 0x1edc15f407980f2 0x842e1813904ae) (w 0x2f7458d40cf80f2 0xc34418861f0156 0x137c3118b6b0b5a 0xf9414284dd0c5a)) (q (w 0x18b40cf80cf0bd2 0x18d401085c309ba 0x1e462e80790c2e 0xb4a03cc07910f6) (w 0x248c1e3830b00e2 0x149c408885312a6 0x3843eb8bcf0756 0x177c2b083db1346))))) (q (q (q (q (w 0x17942e185d909ba 0x1e412985cb0bce 0x178a038c4910042 0x179403880cf896a) (w 0x1c6010807904a6 0x1e62f284d5019d 0x244c0b8c0710042 0x1c214dc0710536)) (q (w 0x5b428443ab89aa 0x9a611c81f504d2 0x1b1423c84d90e89 0x17f21e9c4d70efe) (w 0x1c2284c91f0f42 0x35413443d387a6 0x18240558b1b033e 0x12d45f886c30efa))) (q (q (w 0x94c14d807109ae 0x5c61e983ab02e2 0x1c431984d518b5 0x842f2407182e2) (w 0x2c9458d8bf082e3 0x13843b5898b04d6 0x1c40b88aa504a6 0xca4270807082e3)) (q (w 0x33a0b8c17104d3 0x5c4010807109c2 0x2cdc4c582948043 0x12d45f887670156) (w 0x8412984e10846 0x8603884e502e2 0x1c60bb81930881 0x2c42010c02104d1)))) (q (q (q (w 0x67c335858f1256 0x2d143338b4707b6 0x9dc14b8c6d0c86 0x840978b090576) (w 0x33e26e845109be 0x169c63283a90601 0xb9410c41718816 0x8d40ff84a100c6)) (q (w 0x12846404269816e 0x9a411a823917fe 0x33c0b84295816e 0x1374228829509be) (w 0x250a067c40b0042 0xafc14b81ed18fe 0x7240978b090576 0x2be40818a20852b))) (q (q (w 0x8e41ae81830006 0x15f41c380b718f6 0x2ffc134429b8faa 0x1f6426f845302e2) (w 0xa5420581c90536 0x9a601084dd019e 0x7fc134815f1161 0x7240678295115e)) (q (w 0x12fc5b340cf8042 0x8d4134ca3d016e 0x2c2415d8209052e 0x313a14ac12f15f6) (w 0x102c2d3829b906e 0x2472180c23902da 0x24841cf83730102 0x2dc11a830105e6))))))) (q (q (q (q (q (q (w 0x9ac14a8bf10603 0xa5601080cf09c6 0xaec092829704d1 0x4bc57d8b0901d6) (w 0xeae0678bf084d3 0xf4e62a84b5161d 0x2484041835f0411 0xa6a041c38704d6)) (q (w 0x8e40b6808307a6 0x9a41d580b7046a 0xa54010826b09d2 0x33c1944083819e) (w 0x12e439640838106 0x252c24f8070819f 0x11bc0bb82bf04d3 0x4bc0e48083052b))) (q (q (w 0xe9c39743ab8042 0x23343a045618bc2 0x5c405b837c8b13 0x22f426e802109be) (w 0xeae1d580830bb3 0x2f1a307c4b70ef1 0x11ba1d5c3ab0106 0x4bc58482bf0056)) (q (w 0xeac04180210392 0xac18080208057 0xca41d58bf109c6 0x50c27943018756) (w 0x29c414284f1154a 0xf4c2078587104e 0x50e5dc87d103fa 0xe7c0b682f30535)))) (q (q (q (w 0xea41f280b70472 0x50c1d18c5114fe 0xac18080210816 0xeac19480830756) (w 0x39c57c80a08057 0x22f2041c1250252 0x210c0414143809e 0x288a041cafb016e)) (q (w 0x34214dc0a102fe 0x20ec16a82d9077a 0xd42be8af90142 0x4cc05281250252) (w 0xb641de80cc81a3 0x20c104821705aa 0xd411a8af90142 0x2bec05281250252))) (q (q (w 0x88440b40838266 0x34404182bb057e 0x102c01580a50266 0x12e450f402b8042) (w 0x12e456340838b26 0x4bc57d85930106 0x2bd445e40838042 0x42c1588297001a)) (q (w 0x39c093804f005e 0x2bec1288253049a 0x43415e40cd825e 0x9343948007052e) (w 0x20c05988b904a2 0xac010812f019a 0xa5c4c482bc81a3 0xb6c16f8401000e))))) (q (q (q (q (w 0x24bc1ac83c1011e 0x93420580d1073e 0x3ac57d825104a6 0x2cc094801f024a) (w 0xac0668083025e 0x12dc3a240078042 0x137c0b840838e7a 0x13740158253000e)) (q (w 0x94c00385d8811f 0x2dc04740cd8056 0x10f464540d18042 0x267c11d83a10432) (w 0x5c441d820506c2 0x1c129840b09be 0x3ae26e80d10056 0x8ec102883b0fa9))) (q (q (w 0x9440e480eb0306 0x17e2075c0d10056 0x4362fe8605118e 0x1e043a388c70e41) (w 0x16142cb810d1376 0x43640f8587104e 0x43210bc04f10ad 0x137c2d384dd056e)) (q (w 0x169c2078a4b021b 0x85c003840b09be 0x84075808f0056 0x2a040868c4a8443) (w 0x102c26f82170442 0xac12980070042 0x123a086c08f01d6 0x3441288a83056e)))) (q (q (q (w 0x436015808f021a 0x12844f740cd819a 0x12dc14286028443 0x163c2878c1304ca) (w 0x1dfa158cbb90bd6 0x29fc3cf88b7096e 0x34c158879918a2 0x1374110804f0fd2)) (q (w 0x1f443ea84df0b4e 0x3340c1823b03ea 0x72406880eb021a 0x1c12880210816) (w 0x18da066c02b04a6 0x5fc11d808f0942 0x23e01080cd0166 0x8ea068c4a30885))) (q (q (w 0x4ac1d0801d0942 0x1f5426f81031532 0xc00280b3011e 0x23e0038021019a) (w 0xd408189a717dd 0x5c405b81250252 0x840e484dd09be 0x23c0158253000e)) (q (w 0x17c4d3883a819b 0x60c53040eb806a 0xd4081410d800a 0x20ec1ae892e82e3) (w 0x49409480350206 0x33408687d5016e 0x840e48007011e 0x1d12003c02b04a2)))))) (q (q (q (q (q (w 0x1e3430587890932 0x1c5f8408f8d8a 0xf5401c805e819b 0xb841ab88dd1242) (w 0x321c1af8aca8307 0x2b1409581830432 0x19e427184230386 0x420c1c0b71086)) (q (w 0x32008caf50fd6 0x4433b814f0fd6 0x2dc421818309d2 0x102c0e48af5019a) (w 0xadc1288253049a 0x8400386790056 0x268403f8a9c8023 0xe741c38679065e))) (q (q (w 0x44118402b816e 0x460038329000e 0x4a2066c29710b9 0x60e05b812501d6) (w 0x840e4867917e2 0x1c1948011000e 0x43450b8128800f 0x21c40ad4011816e)) (q (w 0x4aa0e1c0ad045e 0x5fc50c823b04e2 0xac663880068443 0x80417283670431) (w 0x139c4c58235166e 0x20ec10b822a85ab 0x15a413a422b816e 0x2dc115820111fe)))) (q (q (q (w 0x163c2a080070042 0xbcc622422b881e 0xacc11583a3073e 0x88456e812105aa) (w 0x169c1588387016e 0x4bc272842309ce 0x1c01084e10266 0x13543ec422b8816)) (q (w 0xb9602c8b0c85ab 0x2d0a180c0a71411 0x3c401432f814a 0xeae3ad8a3e86af) (w 0x2b221dec38715b9 0x86c57843d3816e 0xffe21483fe8437 0xd5a0e1c0b30385))) (q (q (w 0x2bd45c643578026 0x2d2425f852c8853 0x93449344998512 0x14b6270881904d6) (w 0x9ac29684990575 0x1c115881909c2 0x88407c883a8933 0x88605b8a07024a)) (q (w 0x1394211822b0932 0xca4010800709c2 0x4a2115c00709c2 0x1266503812511a2) (w 0x1e14296c4b70ee5 0xa6e006829a8ad3 0x80457c8143029d 0xd5c05b8239046a))))) (q (q (q (q (w 0xef20a1c7e9070e 0x2dc09080fd1516 0x8d410081430bb3 0x249a0a1c0b70472) (w 0x2b1c0178037038e 0x286c0b7847d1532 0x1fa405b83870816 0x17c25788f4806f)) (q (w 0x724002800b0402 0x71c2738036838f 0x93412880b70fd2 0x9bc0238926806f) (w 0x3d42ec8a1b0476 0x102c01b80fd01f2 0x944099812f016e 0x139415982b7049a))) (q (q (w 0x8ac00380210286 0x2dc00384990562 0x1c27080210562 0xde0dd88aa800f) (w 0x11e0b589070535 0x1a0a1c24d16f1 0x248454f41bb98de 0x824005807d0102)) (q (w 0x1c26a8230838f 0x5841288be08413 0x135426d80731506 0x6ec01080b70412) (w 0x29ec015422b800e 0xae05b82171242 0x168c50d8403073d 0x8e448380470196)))) (q (q (q (w 0x4bc05b8235008a 0x135413584d90266 0xe82022c073085e 0x8ec2d1839f14f6) (w 0x2854022824d038e 0x8ac26a80730cf2 0x102c0e4820909b6 0xe1c1ab80b7000e)) (q (w 0x11601081330376 0x4450b825112e1 0x3aa008c0b70252 0x4a426d80110cf2) (w 0x20ea008c0b7024a 0x4a401a897115f2 0x42023c0b7024a 0x1c0dd804509aa))) (q (q (w 0x20aa003c1c90042 0x23a008c007026e 0x1c415402189c6 0x185c4ec8622808b) (w 0x11da065c4e109be 0x46c293881109c2 0x3ae26e84b9187e 0x204427084df18c9)) (q (w 0x189a0ddc4dd0a4e 0x20c407581bb09c2 0x2fc4022813d027e 0x169a008cc6f0022) (w 0x67c335404589be 0x6ee06986f481d7 0x2aa20e3c38508dd 0x232c1df4209849a)))))))))) (q (q (q (q (q (w 0x2cc45c422b8832 0x9be06d860c8463 0xa6e35a83df0be1 0x1052076c20101d9) (w 0x1822088c3f50222 0xac6318874313b6 0xa2614582891621 0x1fca145c2931621)) (q (w 0x18e411542b38022 0x11ac22443bf8832 0xa04213859487eb 0x100e23582eb0fe2) (w 0x137426f8563077d 0x109e1a28bb4877f 0x1c4158c41077e 0x2fc400882bb04a6))) (q (q (w 0x9340f58c48877f 0xacc1df82bb057a 0x62c13442b38022 0x67c06742698faa) (w 0x153c29e81cb116a 0x2eac0b684df18ca 0x9a4067cc490526 0xacc27081bd105e)) (q (w 0x2fc426e81c917e2 0x23ec1ef88b68397 0x1cb426f85fb0b5e 0x22da134c821105e) (w 0x16bc59383bf81b6 0x12e43bf84df0c16 0x3104410882f04d2 0x94447b8c49052e)))) (q (q (q (w 0x440e582bf09c2 0x2fc426e8bf10566 0x2fc4270882e8397 0xafc0de80ce84d3) (w 0x202427084dd0566 0x7245f881cb0022 0x25fc11540cf84d2 0x33c12987d51056)) (q (w 0x72c00884dd000e 0x465f884d517e2 0x54a067c1751079 0x5ec57f41cb8402) (w 0x9a61fa83aa8457 0x2dba159c22b07d5 0x314c30343f5896e 0x2ae2224c5e10c5e))) (q (q (w 0xfac23ec17b10e2 0x12be449848c8933 0x10742b1c24d0575 0x794115842d1646) (w 0x1444ce441d83c2 0x5ec24f82328b2b 0xadc0f287d50456 0x17660088bf107d6)) (q (w 0x112639784490d81 0xea42f5c3db081d 0x4f463145fb9056 0x4542c282850bf6) (w 0x20c43d080e10f22 0x70c410882f0b5e 0x8ac24f823b0126 0x65c0d7825304a2))))) (q (q (w 0x21c40ec8acd1572 0x17643ea817b09be 0x4427083eb09ba 0x9a45a3411597e2) (w 0xaec0f281e10526 0x78414541c3857e 0x78615f82bb03ca 0x5ec15e8acd1481)) (w 0x4543ea8269883a 0x4427083eb09ba 0x2b0c257411597e2 0xa2e0f4884f1166))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,106115153797167),(6,1026919682631073931),(8,117660697681967),(10,1053922586415644778),(16,7708172398804795333012040434548856),(20,381139348316336702776378328410316899295254),(21,329431717181638850082534306361899429912728),(27,1067478468093370536),(33,1040450275608486038),(34,1135040711793803357),(35,968375087236645023),(48,113261375897743),(49,1026919683100868776),(51,623987673119892078777875218463),(56,1040455771018895529),(57,139104396050625),(60,16979787800),(65,15436824666),(66,12483190842),(67,7121280982050149761170),(68,6789226065828391362707),(71,7708172398804795333002694585712760),(72,65289927187904618030137497),(80,7158165463545855164550),(97,126457662611534),(98,1094498417932353582),(101,777499792744494537431679483933),(102,1085473624679514269),(103,8670811988390934077609),(104,73450803871286449283686566),(110,123615100291544634567647238),(111,562985691508981786),(117,130873009199320292984840239),(118,7121285486198928941203),(120,8117553796212875042955),(127,557139818393957665187208216715),(128,94907429095759373452927002),(131,1008925627301560472),(132,10478313633852252463130),(133,465519862336850895076083253388),(134,69519986919890860119416979),(136,8301994203254759858316),(138,1135039061855576247),(161,1139516820879220896),(164,16241868858),(165,282280554095039643588122443794),(166,194621209362531),(167,873790146729820294),(168,873792345753075846),(169,873796743799586950),(170,124804368777350),(171,14905419600110310195234),(172,873791246241448070),(173,873793445264703622),(174,873797843311214726),(181,107214464712872),(183,968382784086392978),(184,8043618171440365453455),(185,10847144912192706764806),(192,8523413684433464967302),(193,69823399006950930005614726),(194,1035927981128999046),(198,1053944579802652841),(204,15033327712),(206,14630674522),(208,13355924648406880313355),(214,1053944579064430763),(215,1053944578930204810),(216,1053944579064422538),(221,1860071864429928530),(224,1022435325195247754),(225,500934528691930236319462996151055676285041),(226,8892366589651611615382),(227,4908937405125148588855171160064160),(229,7158178974346951868550),(240,7121271971001329229944),(251,16242262122),(252,11289920813158069854226),(254,16242311280),(259,837769598330101906),(260,869297544702107808),(263,16107044919),(266,13825368161),(267,1040449725315408011),(268,8265109735504090431638),(269,103916131229846),(271,138554908508345),(272,69823804979442888060698783),(273,16443482301),(276,10588723865274370416666),(277,8855477611151603654824),(278,8855477611153751400598),(280,932345738918355079),(287,1441187618913443865),(289,105563317280823),(299,106115020071065),(300,105565532897432),(301,35737886384166),(308,594281949540695046807059030176),(309,8929309626192165789865),(311,9297861642867312123931),(313,842269348727054478),(320,14020088512500382261301),(324,869298644482064504),(325,5111763977949803319153916829360284),(330,601711403165136749300704198816),(332,126454038732824),(333,8043618171438351753274),(334,1135012671898730652),(335,118761685573767),(344,10552627601129059090546),(345,8855477611151603597358),(346,15436283928),(353,1837524728832122886),(361,34458075595187426402336786),(362,133606837706953),(370,932341339932188702),(373,109412398870107956040917039),(376,9298212957725321977899),(381,117660630597718),(382,1035941177416278150),(383,7896138818633998917771),(384,968361341193633816),(387,1085494518286459078),(397,1053962173398221003),(398,599235523086714624582649970839),(399,1053962173263995018),(403,72846414748459278966317232),(404,1982694),(407,824246153117777944),(425,594281947880330437689674170415),(426,12470512451469814947858),(427,107214665932886),(433,981902380739747986),(434,1089988771796639890),(435,1089990970819895442),(436,1089990970954113170),(440,16107618416),(446,73451099019195478068289686),(449,599232500034174211926862971030),(450,8929264565456276480169),(453,1925350),(468,123159664853081),(469,8486371567602402451558),(473,8412692696941886718105),(476,8892371081157080899754),(478,7932942225441410891910),(479,309519165923766794970267508765),(486,1013430327178846411),(488,133055739748507),(489,64986515114354246910296094),(501,1425454),(503,8412710713539151020189),(504,1040450275608092807),(505,9335079445721964413122),(506,1035926881885814905),(510,9335079443521531822237),(511,307042983687456028022492430370),(513,34714767716475112885402438281566097306805923577890),(514,1135030266232520860),(515,1094477526070509718),(518,64987400648146177106362519),(526,72544072441935149571367072),(528,15705358563),(529,16242262243),(530,15436562490),(531,14362984561),(532,1085489020795371696),(533,1657391190910009401),(543,127008962789574),(548,708174245916458614943049252976),(552,132506654875817),(553,128108541313192),(554,131957033337000),(556,7708172341677700124820318760296474),(557,100063209406518),(560,16242286819),(566,517282369375258677201055587894100954152994),(567,8855306451275415355552),(568,1013423729370775712),(569,9335137971074227364009),(570,8523413693780991525022),(571,777502515631768517173306130479),(572,481935191867514911),(573,16107069552),(574,1040432681274704047),(575,1135037413930541228),(579,623994323982922519198290542639),(585,4612203982417885093917),(588,1040432681274703918),(596,119310837670039),(599,76171219020333934464827560),(600,131956831314032),(601,138554908508340),(610,126456052252696),(611,131953610063959),(614,4612231007314788229180),(634,139103322177693),(635,138554908549305),(636,25841342079002),(637,131956025802831),(639,14351864145614343323654),(640,120410415939723),(641,14942159955973048975366),(642,3416349),(643,15089887040847405711394),(644,10552519480646496935958),(645,3481969),(646,123708548309145),(647,3547451),(648,25568731162),(649,601711403165294394531263406263),(650,1256559277255524418),(651,2351385),(652,3514653),(653,3547417),(655,3547421),(656,3187043),(657,3285347),(658,3121473),(660,10604142622),(662,131956831363184),(663,3547423),(664,125908511481958),(665,282276323961615250046836957202),(666,788217906391629963),(668,481920898283561007),(670,3481903),(672,3547439),(673,14942425704640249831490),(675,3394610777814941007898),(676,105565532823704),(677,3383611),(678,481918149437284378),(681,8043483046404751335483),(682,80273610948675),(687,3547457),(688,8855401009271242760281),(689,869298094457921696),(690,711649014735487006),(691,1837523629186318402),(692,16108011632),(693,3383631),(694,7342218522535402266698),(696,3187027),(697,1035908187906162790),(698,3383639),(700,2842945),(701,23287029786),(702,1094475876803010707),(703,3514715),(705,1089951383434608754),(708,940906973449409311594649436220),(709,3514721),(710,1080944184179867760),(712,702641815480746012),(713,80273610948728),(714,129206509232267),(715,3383659),(716,486447588594638895),(717,264948790484262715057731133471),(720,10201489432),(721,15637995687),(723,1135030266030686301),(724,1950127362490695709),(726,27808651491857247890653210),(727,14631485530),(728,100615380738099),(730,209463475404888),(731,76171219020333937954742472),(733,15436791990),(735,127007485780103),(738,684627416971264024),(739,3394610777814538117146),(745,9298212923638247186507),(757,1585335794821455960),(758,562985691508891674),(775,138553901154425),(776,11585118278274758623261),(777,824246703410593939),(784,126458199785502),(795,1040449725516931207),(797,819735405792378934),(799,837749804301860922),(800,864771402066083904),(801,837768498281513018),(802,123708816752797),(803,927821796849270862),(804,1747451636638908482),(806,981864992377716826),(807,1008886590141939808),(808,1441187618846343197),(810,1035943925054292115),(812,355825057190371354),(813,4612208486017445355549),(815,8634116677871190270156),(817,1053962173465329862),(819,1135006073687965820),(824,27808651491856697866313753),(826,1657391191178485868),(827,8929061901822569136274),(828,8929264565456209174663),(829,12765561280206010277917),(830,116009685147786),(831,1040450275608289415),(832,113261912268854),(833,3394610782212584628250),(842,409863304245633055),(847,126456051949622),(857,16241590296),(888,15033983055),(889,104576695564619044209549341),(894,37782916841612276182507549),(902,1134987379708313724),(914,37782326473734976650567711),(917,16242229462),(967,118761685925959),(968,3383583),(969,2629919),(970,176473696845846),(971,113813010866315),(972,1035951069798907993),(973,1040445326933483655),(974,35738154688538),(976,1288079525166702614),(977,29058670648),(978,35737886253078),(979,118761685901447),(980,8264979067335235330075),(981,1094503917571219657),(982,3383599),(983,9298140900131283918875),(988,2629935),(989,12765709898993713274909),(990,127008023109834),(992,113813078196363),(993,68916594069877852527411339),(994,13892804747),(995,15033368689),(996,16107962488),(997,8855419025868775497821),(998,409860004838195231),(999,8855139778499468304443),(1001,94907466065759236446699543),(1002,1884374),(1003,157236270161951),(1005,123159128227894),(1006,1491031),(1007,1753270),(1008,1884342),(1009,15053106169082507141186),(1010,166033436925999),(1011,11142887365099633491998),(1012,968374535870169230),(1015,1441220604597854264),(1018,1445688469694529562),(1019,1044962122311065775),(1020,35738154688534),(1021,123708548317337),(1022,3121505),(1023,1013428124329910414),(1024,932341340871843994),(1027,3481935),(1028,1085473625350676640),(1029,3383643),(1030,3579082731499056414794),(1031,2842939),(1032,3416379),(1033,26296350451642499535708185),(1034,3121499),(1036,1085473625619144864),(1037,157240296464410),(1038,1094495120471548102),(1040,16913186940),(1041,13825917006),(1042,1040432131183337622),(1043,3416445),(1044,3514655),(1045,15034138720),(1046,1022417731398590602),(1047,14362820666),(1048,14362591262),(1049,123709622239385),(1050,12215107614),(1052,436899747295928380),(1053,7932924192900087103622),(1055,788217356300238987),(1056,842269348257251467),(1057,14430003350),(1058,932341340804694166),(1059,16241918016),(1060,12886392896),(1061,15033876576),(1062,133055269830720),(1063,1085473625686343855),(1064,35738154819622),(1065,3416411),(1066,9335079445721628868802),(1067,127008023109774),(1068,1135039612953886923),(1069,113812742463627),(1071,1139543209829310624),(1072,1044962120432017583),(1073,932353986195079302),(1074,3948013092329243402271),(1075,1040432130981970062),(1076,1134992872366907451),(1077,8486340029205837258813),(1078,8929061886975671803965),(1079,157788039290905),(1080,15503745190),(1081,132502896615590),(1082,25841073643542),(1083,21542199322),(1084,972895731307430035),(1085,15436333086),(1086,8486340030308973068315),(1088,94905289007684416478355482),(1089,132503567728809),(1091,968361341596418201),(1092,864792845160399020),(1093,1695939),(1094,37783101309053012338475037),(1095,9298010295746184970396),(1098,113809588076679),(1099,2398346977999235465242),(1100,106115221528736),(1101,113810661818503),(1102,562999985562935327),(1103,175930249584669),(1104,35738154819626),(1105,562985691509022762),(1106,8633913992245169733770),(1107,133057014022241),(1108,175930249584699),(1110,173177443942456),(1113,76171218835662161023672476),(1114,1053944579064004651),(1115,309519165923766777377276010522),(1116,932333094467453063),(1117,16107962574),(1118,16107815009),(1120,1089994819513245842),(1121,118211393175753),(1122,8486322025257252274310),(1124,3416427),(1126,14020088508102268911676),(1127,157234122448925),(1129,131954280882240),(1130,1040449725315760270),(1131,8412728729038447247554),(1132,7084252354570109820987),(1134,8412710711340798935190),(1135,113813010899103),(1136,1085497268005273800),(1137,8412728726839155589314),(1138,968389382498336903),(1139,123709823377565),(1140,4612167939325604257818),(1141,68917073721253115616313494),(1142,113812742332555),(1143,14020088512500382269497),(1144,932356186829086879),(1145,69519986937908557633470598),(1146,8486326530506415587462),(1148,1080970025589129376),(1151,842273746773524627),(1152,5111707024243891956183860701814806),(1154,1855551770315939896),(1156,2842911),(1157,21139546138),(1158,1441220604597829661),(1160,3394610777814538117142),(1161,869298094457725081),(1162,104576031414278396255133725),(1163,9298244509318241878237),(1164,32342381650910976496189482),(1167,1288061931101593622),(1168,1040449725517127830),(1170,932353986195153054),(1172,1085494518957400233),(1175,118211594018951),(1176,932332544376094859),(1177,4612172457769041363003),(1178,4612172457769041354808),(1179,66497856824778177679360139),(1180,981886983818403975),(1181,65289927304997658451706002),(1182,972895731106177177),(1183,70428415467721786926940354),(1184,8929206035155875692742),(1186,131956429144110),(1187,130307229155533),(1188,824256049930616982),(1190,950360688727310483),(1191,1040455771153162409),(1192,1040455772629557383),(1193,94904624852840169098043423),(1194,12765561280205473407007),(1195,67707778953249512037597367),(1196,1040450275608510671),(1197,1085494518957662409),(1198,972895730904776839),(1199,1040450275608510665),(1200,7121262956105425625142),(1201,19194372127),(1203,127008761258150),(1204,3579078226248617910301),(1205,1585335794821431325),(1206,1040450275608019079),(1207,1089990971155439762),(1209,123709823656093),(1210,123709488177312),(1211,8929264583050610270409),(1212,123709823836361),(1213,4612122917624928018491),(1214,15101263965),(1215,1135039612953878729),(1216,13893165238),(1217,14020088509750865256508),(1218,4612208486566060326968),(1219,1288059732078313497),(1222,23287308344),(1223,129206509478086),(1224,1044962122311327951),(1229,1026942225639629000),(1231,1094493471136735379),(1232,1040450275608486035),(1234,1094493471136465043),(1236,8855477612254001307846),(1237,175926223003677),(1238,544971291120312342),(1239,114859759342613425759461436),(1240,6715331001493094449206),(1241,1013428126947156118),(1242,113261912399926),(1243,127008023109707),(1244,100065759207481),(1245,14020088505352482938909),(1246,113813010899083),(1247,4464548965583463874585),(1248,3947895998738931843119),(1249,8412728729037172129949),(1250,8966158069548157419667),(1251,1085463729074946190),(1252,932356186829086859),(1253,981904030141407378),(1254,209465354231867),(1255,227054453342278),(1256,6899902026121131114550),(1257,869295895300276381),(1258,128106460790951),(1259,29058523178),(1260,94905289007702009469853725),(1261,157236269932573),(1262,131956429013022),(1263,20268245039),(1264,7969961822627082592394),(1265,132506990272685),(1266,292766965087682586),(1268,873796744135131270),(1269,8633913992245169840270),(1270,8486470663288824971407),(1272,69521315270132641979064454),(1273,123159127662688),(1274,131956429406304),(1275,16616688737389691836617105506075492358),(1276,8265118742702674354337),(1277,1040432681274695830),(1278,7158124910807975280774),(1279,113812541137055),(1280,968387731083485319),(1281,8043748777478558138458),(1282,968391031765778567),(1285,1040455773166624934),(1286,69823804979453883109982342),(1287,599232499111764944048062873734),(1288,4612208486566060294173),(1289,1630414672719790122),(1290,128107534688406),(1292,127008760782983),(1294,123157785485370),(1295,824246153117778006),(1298,9298244509316563935374),(1300,127007485845639),(1301,932333094467387531),(1302,85837127803408787347546131),(1303,113262180835386),(1304,131956831862896),(1305,1080969470195392576),(1307,842261101920100502),(1309,131956832206950),(1313,752189109372567687),(1314,788217906391597191),(1315,131953878229050),(1316,8412526042313250930856),(1318,113260301787166),(1319,810742502202261534),(1320,131955221053470),(1321,864790096045736000),(1322,113262583488576),(1323,601696894284332867983982583872),(1324,123159128309824),(1326,127008760193063),(1327,995415378779332754),(1328,824250002012627091),(1329,123159128260666),(1330,16108003425),(1332,133054732320865),(1333,16107110479),(1334,16107815032),(1335,123157785206842),(1337,9298172442926029996188),(1338,1080944184179867727),(1339,4543804502870635784723267683778700),(1340,601703846640862854327546560650),(1342,1080983763846643791),(1344,12987642854858214801505),(1346,131955221282874),(1347,968361891486474387),(1348,73450730012249808406995078),(1350,968370137823658119),(1351,128657893703759),(1352,123159932780623),(1353,138553499172988),(1354,7932924197847889428614),(1355,968374537145409671),(1356,968383331963191431),(1357,7969961801183921356935),(1361,13825409121),(1362,16107110497),(1365,113259899133976),(1366,851283146326794409),(1367,131956026753114),(1369,1135028616763613340),(1370,8633787863964255625246),(1371,1040455770549117063),(1372,8523269561548874842287),(1373,8892141388779454971934),(1374,12765628834750780792858),(1375,131957033476281),(1376,9298140884736309698590),(1379,6752183951195412414550),(1382,96768768655499),(1385,7121294485151041167390),(1386,8892199937224012447774),(1387,129203220398110),(1388,129203220455454),(1389,128104850071694),(1391,123709756276893),(1392,8412728725738905682080),(1393,8458230325794783856397525666996250),(1395,1139516820879220912),(1397,8744810635517526139046),(1399,4929100957977402469016370397888576),(1401,1950127362490720312),(1402,16175112368),(1403,8892384588107202551974),(1405,824246703410618515),(1406,1094475325906346131),(1407,1080990919329906854),(1408,126457662546022),(1409,126458870505574),(1410,131956429406321),(1411,824246703410593945),(1413,58639654547857848767987850),(1416,98967590600824),(1417,7121276479000144109688),(1418,13355924648408021327914),(1419,9298023757610624966720),(1420,139104395591853),(1422,68917073748281861346967709),(1423,133057014775922),(1424,8486204904174586142811),(1425,124806650757288),(1426,8412557571359201657000),(1427,981870489063325789),(1428,819723859510845494),(1429,896317493198766215),(1430,16242204859),(1431,123155906158622),(1433,968375087236792467),(1434,1040432681274720431),(1435,69823878640316744065187990),(1436,126454441386014),(1437,117658348314654),(1438,86869069873182),(1439,8523364137141049614495),(1440,123709554942109),(1443,1053941280395296874),(1444,1089970077414260850),(1445,927840490828922958),(1446,238051448545327),(1447,157787099717679),(1448,227808473021317093269264859167),(1450,173179188764703),(1451,1288149350664855583),(1452,8043483010117981749279),(1453,1974501),(1454,8265123242997524987979),(1455,981870484633411611),(1456,32342160285471893740576790),(1457,1035908187906162743),(1458,8633913996085943459883),(1460,1008905284121591904),(1461,711654509138894875),(1462,6862891406993494630427),(1463,1035926881885814886),(1464,133055940337760),(1465,16242180192),(1467,264946977058585754074440089626),(1469,16242032718),(1471,35738087579677),(1472,3948017612972643049501),(1473,2398346976348290105366),(1475,139103321694361),(1476,12765583798204147130397),(1477,11584825526706189361181),(1479,623994626214580123325481713858),(1481,1094499516303065238),(1482,4612231007314721120316),(1483,157788307726395),(1485,63145348290970494991996903881989120026),(1486,8458787380978076171463203540656154),(1487,104576031414278396255363103),(1488,563008781655957551),(1489,36272091640008665855344691),(1491,83017490464799),(1492,73146875104243433854066857),(1493,103916131229862),(1494,8633913992795529773222),(1495,139103321710749),(1496,1657386792527913059),(1497,1982551),(1498,14362984526),(1499,927840490828922977),(1501,91819354742815),(1502,95661874184234),(1503,25841342078998),(1504,190771374579741),(1505,833262149673730190),(1506,104576695564622343550132250),(1507,16108011617),(1508,9298239962829606625341),(1509,8855419025868774957083),(1510,15033368655),(1512,8043708243427744768027),(1514,11807276394876959727663),(1515,12215091228),(1516,76167713706561583562072155),(1519,6863008500583537827867),(1521,1090003058870198351),(1522,1094492919233421465),(1523,14631223386),(1524,102266796187706),(1525,126458870571104),(1526,15436873824),(1528,1982678),(1529,8634098644228005576842),(1530,15771877406),(1531,8855491110951476633678),(1532,927841584031473721),(1533,9298212975316300472413),(1534,7084252339178893434944),(1536,117660630065216),(1537,1026919682966642856),(1538,15436529779),(1539,10552672637127211860092),(1540,10552591539343201099835),(1542,10552465438552627986491),(1543,1053944575439527979),(1544,265738219356938269),(1545,777502515631912647754544775215),(1546,94905289007684416478371869),(1549,11142887376095554420783),(1550,8855491099955487432747),(1552,16912924796),(1553,4612167953620597465117),(1554,128658296430698),(1557,138554572914812),(1558,12482723895),(1559,12483739706),(1560,3357577669831192469526),(1562,70730425570687812551573551),(1563,72543592461729484859850783),(1566,981883686357368922),(1568,16107880560),(1571,133056343687246),(1572,117659825176744),(1574,539796265136745083090195832863),(1575,1585380328733417564),(1579,932353985121140783),(1580,133055537684570),(1581,133051511152670),(1582,16241639454),(1583,1089970077414260857),(1584,10552672603038190100511),(1585,14362574876),(1587,940910601039015841510602686524),(1589,1794135),(1590,8043649714780571410522),(1593,1531991),(1594,8965959893569615552647),(1598,15436914809)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577180,get4 s2577180 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577180 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x123c257818f1759 0x7a40bd8af6891f 0x443ea84e107d6 0x4565f8811509ba) (w 0x213c1458297091d 0x137427083eb03d2 0x12be27083288517 0x1f4a2ecc3450e31)) (q (w 0x1d322fdc91f01aa 0x55c3018543027a 0x9dc14182850576 0x132422684ef09da) (w 0x12dc3ac86f70ca6 0x137c39e42818502 0x2c0a226c9bb07be 0x3ac1f544ed827a))) (q (q (w 0x9dc14983ab0c4f 0x113430184ed0576 0x1af414084830b56 0xa2140c46b096e) (w 0x17741a485730126 0x2f9454b82351666 0x3ac1f583ab03fe 0x1d6437b8653050a)) (q (w 0x9dc31340298a36 0x180c27682bb0386 0x120c26784d10052 0xa042de85b90a16) (w 0x12dc3b8846b0d7a 0x1d341ed873c8053 0x2334301813d09be 0x247a0e1c46b089a)))) (q (q (q (w 0x4dc315887d0fa6 0x13b451d86030d7a 0x70c2de852f0a1e 0xa415f82b904ee) (w 0x12dc3bc86bd0ee2 0x14b419484af022a 0x167c2d584028053 0x194c2488283169a)) (q (w 0x99c1e1845c8387 0x16ac2d2850f0b2e 0x132426f84830e7a 0x12dc0e188cd09de) (w 0x16f20e1c19f08d6 0xfac0cf81c313ae 0x1de435e87710756 0x93419484af096e))) (q (q (w 0x1ff44b541c38052 0x13b43014281889a 0x12dc3a687990502 0x21f4288844c8507) (w 0x4f409b86030c56 0x11ac25b86bd0506 0x1d343cc82808507 0x87c1bd84188503)) (q (w 0x19ec0fa834d094a 0x1cf41ef82938c22 0x143c405828109be 0x180c22685bd0b66) (w 0xa0c15e8b6f052e 0x1de435e877108d6 0x12bc21081c3096e 0x944129824d0652))))) (q (q (q (q (w 0x2c9a014c52d0052 0x70e30589bb09be 0x18ca140c13d0f91 0x2a943aa81370bf6) (w 0x1b143c6860b050a 0x1d1451685e48507 0x2f940cd814b164e 0x994225820b09be)) (q (w 0x35424182a104ce 0xaec15f8633037a 0x12441138283008e 0x14bc30582850ed2) (w 0x142c2de850f0a3e 0x1dfc23581c30b72 0x4543c686c50f0a 0x4dc46786328417))) (q (q (w 0xa0e362860b0f92 0x120c1f5843705d5 0x1d1215cc46b1626 0x1d5426f8b270526) (w 0x202c1058283154a 0x16f42d9852f0a1e 0x11ac362860b0386 0x70e3c687850efe)) (q (w 0x167c2d58bb105d5 0x78413b83eb01d6 0x11ac36282810576 0xae2075c78d0f0a) (w 0x14ec3d688c90b4a 0xaf458983eb0fca 0x94458882970502 0x1dfc0e180eb049a)))) (q (q (q (w 0x1e343c287770d8a 0x12bc21083290052 0x226447c82a08053 0xe2c01440eb8576) (w 0x5860b08ba88053 0x238a0e1c13d17d5 0x2dc20f0c4190c8a 0x63c18e420b800e)) (q (w 0x63e4c88a0b045a 0x63c116c34516f5 0x119419a42818846 0xa0411682f3031e) (w 0xe12140c029022a 0xa040fe428384a2 0x35402288b68503 0x17fc35b86250e9e))) (q (q (w 0xa4e1428b8a808b 0x17a431183df077d 0xdf2150c6170c5a 0xae626f82f3081a) (w 0xdf2175cc110c69 0x1d443a589f30a26 0x293218ec0b7026e 0xd2631482a10a26)) (q (w 0x17621bdc2b9145d 0x2d5c295853d0fca 0xd241bd84df0572 0xfac003831d09ba) (w 0x454014828109c2 0x1c26e831d06a6 0xa414084e107d6 0x4dc17542b9822a)))))) (q (q (q (q (q (w 0x1b1c30682f10eae 0x13741f580070572 0x2bfa15cc28109c2 0x8cc55c849f03ca) (w 0x8ea175c17b10e2 0x8ac566849f0382 0x5ec1758251056e 0xa408a82810572)) (q (w 0x110c1cb84188573 0x58c0bb8193166e 0xaec15f81bd08de 0x251218ec20b037b) (w 0x1394211831d037a 0x71c15c81150052 0x7f20dec2b90052 0x108c0c781c7845a))) (q (q (w 0xc7633c8182845b 0x8b608a822d0051 0x11c4168822f11d5 0xbcc298818f088a) (w 0x29cc22a81c7086a 0x1c11684e316e2 0x4540de825107d6 0x18ba0dec2b90052)) (q (w 0x1143a841c78542 0x29e449740458eae 0x1292116c035000a 0x8141d0843d09ee) (w 0x2b1c1b08a61133e 0x4940948035045a 0xdf2116c387016e 0x14c42898445045e)))) (q (q (q (w 0x306a150c43505e6 0x46c295853d068a 0x127c57f42d1838e 0x121c16880930476) (w 0x28bc0b68b5885a3 0x30ac0e3848705a2 0x25d422a82a109be 0x3ac128822d008a)) (q (w 0x137427083eb000e 0xae40148115037a 0x9b40db888e808b 0x107415f82bd03b2) (w 0xa415c804502f6 0x251400389f4808b 0x29d432340eb827a 0x27d408883670c6e))) (q (q (w 0x3b408580f301de 0x244c0f881bf036a 0x1c15e8251049a 0xa3407582bb07d6) (w 0x13942708423031e 0x3ae0228029022a 0x27cc23c85130e6d 0x12d43a984dd0e9e)) (q (w 0x1adc312874b0ea2 0xa408a813d025e 0x3ac1f58007008a 0x4940738ac681db) (w 0xe1c33c80b715f6 0x67c3e68c5881df 0x3cc25a877c81e7 0x1c4fa8adf145e))))) (q (q (q (q (w 0x63c52881fd07d6 0x45402280ef0846 0x3ce01480eb01da 0x12d436187d70e85) (w 0x782085c53f1052 0x277c57f8871085a 0x1c1418b71037b 0x138c62d810b07d6)) (q (w 0x3ac07680ef01e6 0x3ce08a8029008a 0x42e5698563149d 0xbe455f80d10475) (w 0x2b1c497896d02fe 0x2bec09280e70252 0x3461c380b7008e 0x71e3608c1d186d))) (q (q (w 0xa8422a82db0cbd 0x137421a85310a26 0x31b44328b4684db 0xb9a146c277052e) (w 0x127432288e312be 0xa5e1178aff10e2 0x44414b884303c1 0xaf40f881bf02ce)) (q (w 0x9344f98a2f051a 0x9441368a5109be 0x4540688007052a 0x71c1f5802909ba) (w 0x94413684df14a2 0x34426e83eb052a 0x3b407981150052 0x2ae2068c04501d6)))) (q (q (q (w 0x2dc2075c25103ca 0x27ec0e08051117a 0x76420e82b7027a 0x114211846710ce) (w 0x5ec43880eb0456 0x1160688029022a 0x9a415b8acd0381 0x127c27082eb0476)) (q (w 0x8ac02280ed883e 0x3440bd887101d6 0x29b2022c029022a 0x1394068c423031e) (w 0x214c413802081e7 0x46445a85271022 0x182c31980d509f2 0x3cc362813d026e))) (q (q (w 0xa434380070eaa 0x23a088c045022a 0x214c413853d037a 0x464293852b1022) (w 0xa0c18e863301c2 0x138c3a280f30d8a 0x1c3aa811101a2 0x11408a80290d0e)) (q (w 0x94c1db8090811f 0xc243de871e8123 0x11ac2cc834501a3 0x1374270877f0d8a) (w 0xa408a8687011e 0x23e02287850f1a 0x3ac57f80ed0501 0x114384808f02f6))))))) (q (q (q (q (q (q (w 0x1d5a014c1150052 0x274a022c689000e 0x30543be408f849a 0x2c42076c6090d86) (w 0x202440c82890ac6 0x1c09b8b7081e7 0xf244db871c8223 0xf7c06b8853122a)) (q (w 0x18c415887430a4e 0x12d43c586090efa 0xca427284e70222 0x4f45b841bd822a) (w 0xfac00381bd038f 0x44608883ea837b 0x14ca0f0c20b07d5 0x1eec27884ab095a))) (q (q (w 0x138c3a183df145a 0x214c41380ed0526 0x46429385051022 0x1b0c318828501aa) (w 0x12d43c585e30c12 0x4440f0813f01db 0xfac08a8387044e 0xfac00381c7037a)) (q (w 0x1bcc06883c88223 0x35c4ed852710a6 0x139c3bf8745164e 0x11da068c60b09ca) (w 0x204442988270042 0x1b1406a81190a4e 0x4dc305863301a2 0x1a1c0038755027a)))) (q (q (q (w 0xca408a81110f1a 0x139421182208043 0x82462f40d1863a 0x3b2088c26b1032) (w 0x4440488387044e 0xca401080d103c2 0x317a048c029022a 0x9ac04880cd011e)) (q (w 0x24601483290042 0x138c1f383e9171d 0x3cc113806681db 0x1c2420b80ed07ae) (w 0xa400387550ed6 0x3340478b1081db 0xfac048863301da 0xca4135802101a2))) (q (q (w 0x2faa010c029022a 0x17c2048c3eb000e 0x2202068c6b513b6 0x180c43e873d16aa) (w 0x12dc3bc87710d7a 0x137c09b80ed9672 0x13841f584dd0122 0xfac00381c30042)) (q (w 0x18cc06a890a8123 0x4f409b860b08ee 0x137404886c50eaa 0x8427083eb000e) (w 0x43426f81708123 0x3ce05b81250252 0x3cc26f80ed07d5 0x138426e80911012))))) (q (q (q (q (w 0x3b608a80210052 0x1e343198b2700cd 0x89c07984df01da 0x202401084e1022a) (w 0x2c42033c0290122 0x19c066808f07ea 0x19e01480911012 0x15fc490834d0cf5)) (q (w 0x27642d6855116ba 0x169c0cf828501b6 0x1142ff874f0e6e 0x2dc09b812f0d6e) (w 0x3032022c3eb000e 0x20a4184830d0f7a 0x2dac1ef85510b5a 0x188c0cf82850196))) (q (q (w 0x185c2f486350c5a 0xf244db86b08123 0x35c29388530de6 0xa6c2f886bf01a2) (w 0x422065c6c70d6a 0x3463c08605050a 0x22042fe40ed8fca 0x2d7c07687470e7e)) (q (w 0x14ac28288110a7a 0x2440658b570a4e 0x137402283eb01db 0x3cc09e8c3481e7) (w 0xfac00384dd008a 0x2b1c5918a18808b 0x8b40728035019a 0x11c0928129049a)))) (q (q (q (w 0x3ce2288387016e 0x137c1f584dd01d9 0x534275859a81db 0x7e42a285230b32) (w 0x254c133806d041a 0xcca086c0e1033e 0x14f440381d114ba 0x2d2c186810d0a9e)) (q (w 0x3845a7811d08ea 0x2c8c5a38c3d033e 0x23c321810b0cce 0x11407980ed019a) (w 0x138422884df07d6 0x124426e8067086a 0xa408a82270042 0x11612881608043))) (q (q (w 0x278c575822f0389 0x1384145848f04a2 0x72408a832909ba 0x19e014802103d2) (w 0x2ae412680370919 0x5ec0ec887101d6 0x840f48af500ce 0xa626d80218052)) (q (w 0xfac45a8c110c15 0x19e25b8a6c806f 0x19e0338b010ee5 0x3ae01084d50651) (w 0x98a076c3fb082d 0x1c5b9410b832e 0x43601084d507d6 0xdc25a8c110c11)))))) (q (q (q (q (q (w 0x7dc1f5819f18ba 0x108c0c78a85006f 0x8409e80eb09ae 0xfac008810d026e) (w 0x2d7c27c40298052 0x8426a80288223 0xfac18e80108053 0x3b401b411581d6)) (q (w 0x108c0c78115150a 0x136c1f58011021a 0x8407584d70052 0x8aa008c02109aa) (w 0x135426d8423008a 0x8407584d70022 0x67c0888c5c8023 0x4dc09e81f70292))) (q (q (w 0x135c26a84d9021a 0xa601084db07d6 0x2da40b583f3082d 0x1c014814310be) (w 0x10bc26a826b07d6 0x440108073089e 0x2c64524402981d6 0x10bc01481e915ce)) (q (w 0x4426a807304d6 0x2cca008c02101d6 0x5d456640218402 0x80405888f48053) (w 0x8ec0408676806f 0x1ce47988fe808b 0xbea075c9ff13f9 0x4361d183a5073a)))) (q (q (q (w 0x3de07b8a1f1075 0x1b42088c0b111fd 0x11e43bf411597fa 0x50e02687e8823b) (w 0x52625284d509ed 0x1e5a0b0c12d160d 0x12dc39e416b807e 0x1ce100807282e3)) (q (w 0xf6c0dec27f0999 0x7164bd86cc8387 0x762014c1e70051 0x25320e3c1e702ea) (w 0x195450740818102 0x78613e826683a3 0x3da0f2c1ef15e9 0x2cca07bc38701f6))) (q (q (w 0x15ec55e41498292 0xaa42d8826483e3 0x4a20fbc55d0aa2 0x15c45241f98262) (w 0xd9c472420982f2 0x8da105c005140a 0x282c2518445157e 0x8860278336841b)) (q (w 0x1fa2075c05901d5 0xe6a117c04f0f8a 0x972126c2cf0596 0x54c050823b014a) (w 0x9460ae8159029e 0x2162129c04f0a01 0x502134c5b7085e 0x2c44f8426b821e))))) (q (q (q (q (w 0xa0621f89a884db 0x26844f081551415 0x10ec11d428385e6 0xa261ce839f0942) (w 0x238a145c94f0709 0x238a146c2cd0622 0xb9a149c2cd0626 0xa561da876b0e12)) (q (w 0xa5e3de83250cbd 0x1532150c9b50d45 0x1a84334868b04fa 0xf4409242b78bde) (w 0xaf605789a48573 0xaea15fc2871199 0x1b1a15dc223043e 0x17c435f86c1057e))) (q (q (w 0xdd41bf84a4857f 0x3d407c858c85a3 0xc760d488c485d7 0xb9e3b1870105cd) (w 0x155c40583c717cd 0xf5c1138243055a 0x27540ef82b68693 0x137426a89170512)) (q (w 0x96a144c39f09c2 0xfac15bc23d02da 0xa8443382350476 0x12841a683490512) (w 0xe741ba840905c6 0x219c1f5428989aa 0x16b40cf88490543 0x1b343708285061a)))) (q (q (q (w 0x1aac36885f30db2 0x137426a83d70512 0xc01d82fd09c2 0xe741cf83610206) (w 0x4dc090811f1566 0x135420c8131026a 0x1a8208fc0d309c2 0x15343bf41218976)) (q (w 0x12ec2a686a08513 0xa1461042898512 0x90c346434997ae 0x17bc45b86a28487) (w 0x1d1a1a9c6a90d42 0xdee3c08721157a 0x1c3406d88e907d5 0x16444fe8641002a))) (q (q (w 0x2bc05a8a030c7e 0x12ec2c9437d8246 0x7c1c2c63b06ff 0xe741cf812b06c2) (w 0x138426e84d506fa 0x267c54d883a86fb 0x4dc1be4397816e 0x2d0408f8419072e)) (q (w 0xab40cb87f486fb 0x21a419683250082 0xeae0fa8896872f 0xdd41cd843905a2) (w 0x2b6c22983970812 0x13745ad89171566 0xfaa1cbc4d510d2 0x135443483970512)))))))) (q (q (q (q (q (q (q (w 0xe5e2708c2f09ba 0x42a137c26f0e8d 0x42e112804103ea 0x1024046832d064a) (w 0x12c085408d8016 0x23417083810636 0x23656d81e3001a 0x102085c3250635)) (q (w 0x2340f781bf036a 0x13cc234848d0326 0x155c2ac854b104e 0x9bc4c282a9094e) (w 0x245c08583d710d2 0x26e41cb8c2f16b6 0x138426a829d09ba 0x6fc0ed408d84b2))) (q (q (w 0xcb4144804b07d6 0x42c13381970082 0x36c5eb404190d2 0x152c0208be70097) (w 0x10643482a90aae 0x1b1c2f8888d0d81 0x23402086b50d7e 0x2dc09188491372)) (q (w 0x4d427084dd09aa 0x4846094041826e 0x155c3d6854b0fca 0x26e46178869054a) (w 0x19ec2f9408d9092 0x155c15686ab0da2 0x73c29d87ad10a6 0x8d411d823d02da)))) (q (q (q (w 0xd3425080c5011a 0xf5c020839d107e 0x135455984e109ba 0x99a020c137026a) (w 0x162439f408d915a 0xdf408f8040818b 0xf1c06240418832 0x42e413885306f6)) (q (w 0x2782020cb410081 0xd24144411f93aa 0x8c17e809116be 0x138426a8ab309ba) (w 0x111c4a388e0837f 0xe6c1ba849d0812 0x8965ad84d51566 0x185a0dfc1bf07d5))) (q (q (w 0x8c17e81bf0196 0x245c08f82251566 0x138402084d516b6 0x25b41c240cb89ba) (w 0xdd4204894711c2 0x1354559839d06c2 0x17445241bf96b6 0x8940df80230196)) (q (w 0x245c08f84e10082 0x32e26e84d516b6 0x2d7c2938ae317ad 0x12cc6158a510a12) (w 0x12941688223043e 0x10f41ce809313d2 0xa7c0a782fd06c2 0x13741eb88a513c2))))) (q (q (q (q (w 0x138402084d51566 0x12ec1a9411f8196 0xfac5288a6d16be 0x137426a83d7023e) (w 0xe7a065c0cb0082 0x17408fc01f0036 0x1042708c2f0196 0x6fe23586fc8197)) (q (w 0x1b4436c86cd0dc2 0x181210fc6db0be6 0xa142fc85fd157a 0x149c408885304ce) (w 0x18ba111cb5f0a12 0x187c31685e9037e 0x2e5c5ab41bf8c46 0x301a12cc1bf044b))) (q (q (w 0xa26137837b1212 0x6b2112c2251069 0x3fc24681b503d2 0x24ec1ba8409128e) (w 0x308207fc00b027e 0x135407f8849044a 0x2b3207fc4e109ba 0x1841cf81e913aa)) (q (w 0x2c001813f0176 0x2124112828880c3 0x13841eb80ff00c2 0x137426a8b5b122e) (w 0x32c2708041185e 0x42c1e3855280c3 0x149c5ab40bb90a6 0x4fc49d834d0176)))) (q (q (q (w 0x6fc5af800b09aa 0x96410f40ff89ba 0x13541eb80ff0217 0x2a1426a8c2b09ba) (w 0x10427080cb00c2 0x12842d1823a80c3 0x1932065c39d073e 0x159400a864716c2)) (q (w 0x8ea00ac0930172 0xe7456384a1053e 0x267c26e8387002a 0x16cc4d7861881ff) (w 0x160440580110abe 0x18cc5b58abd050a 0x188c30f862d0bd2 0x21a4155413f89ba))) (q (q (w 0x1cfa0d6c7910aae 0x2d7c1f5819f01a2 0x114c1dc814081a3 0x65c28280d10052) (w 0x4fc28482230a4e 0x135406580930156 0x1d1a07fc0ff09ba 0x18d43c0872116c2)) (q (w 0x245c06580ff0126 0x135455984dd16b6 0x3fe1eb804100c2 0x87a09fc4dd04b1) (w 0x137426a813f0022 0x16042978c60827f 0x18d43a3826f06f6 0x13741eb80ff027e)))))) (q (q (q (q (q (w 0x3fe03084d50082 0x138430b881b0195 0x1aec26e84d5122e 0x44355413f89c2) (w 0x14bc2d9813f057e 0x35c48a85811016 0x1ad435886bf0be2 0xf5c03080ff0c2e)) (q (w 0x135402084e109ba 0x2d843af40618832 0x176a07fc73b0e2a 0xf1a09fc69d0132) (w 0x30c38f422381c2 0x1e8448482228187 0xd3443d8083044b 0x2854227839b0126))) (q (q (w 0x2d6c48b89c30606 0x92c49a408387ae 0x1c7c36685d10513 0x9fc236429d97ee) (w 0x1d7436c877f0ef6 0xc3441385570cae 0x24442938791058e 0x1a0a112c7a1044a)) (q (w 0x894049839d069a 0x294414e84fb01c2 0x20c1eb813d0276 0x135426e804100c2) (w 0x13540418c2b0832 0x106030804109ba 0x1aec4e1897f0849 0x18402086b1148e)))) (q (q (q (w 0x10627084dd09aa 0x174413f89bf0e3d 0x1041eb87130d9a 0x162c540884a80c3) (w 0x20e42488a90aba 0x177c112c27f137d 0xa763a786d90efe 0x20c14fc0b70195)) (q (w 0x13745ad891709aa 0x104202812f025a 0xd340dd408389aa 0x29c49e8557024a) (w 0x9fc5fc80610552 0x20c1eb87110d9a 0x39c1bf89b08377 0x4a40928361023e))) (q (q (w 0x1602152c0a7127a 0x273a17ec3c515e6 0xbf4482834d0f1e 0x21245f3830d1372) (w 0xa7c0dd82a5053a 0x245c041840507ae 0x10426a84dd16b6 0xb4415d84a48377)) (q (w 0x24fc21c80af010e 0x138426a839b073a 0x2d342c04087853e 0x2a3c5f3830d078a) (w 0xa7c043834d1046 0xfac02084dd07ae 0x33423f848d03d2 0x20c02084050376))))) (q (q (q (q (w 0x137426a8b5b122e 0x20e26a80411526 0x171a043c0ab0195 0xc3441a81bb81c2) (w 0xa963c88904853f 0x1dfc07082410232 0xa7c31686a10db2 0x21c120c8231522)) (q (w 0x13741eb8b5b122e 0x104041814509aa 0x2640088692828b 0x1c4c30f85d11202) (w 0x1354041804109c2 0x2d743388624853f 0xaee34c874f0bae 0x302418689551069))) (q (q (w 0x163c2c2852f1016 0xaee5f382bb189e 0x51409c829f0022 0x104041840507ae) (w 0x90209cc4dd09aa 0x8942e1414587ae 0x89631286190c66 0x1cdc3a281bd0da1)) (q (w 0x32c049822516c2 0x18404384dd053a 0x20c1eb8145010e 0x13540208b5b122e) (w 0x11e4388406189ba 0x2d1a043c61f0e32 0x32e0f68ad5189a 0x33406582570575)))) (q (q (q (w 0x23c0f483eb010e 0x12340f483eb0196 0x4e403080cd08fe 0x104041840507ae) (w 0x135454984dd09aa 0x18602088bb0082 0x1b3413f89cd18cd 0x255440a88cc8107)) (q (w 0x1d3c5ae862504fe 0x21e36987510e6e 0x1e1a047c57f03ed 0x10453141398682) (w 0x1162020c4e100c2 0x1564030c80b104e 0x2f4404687ef0aae 0x1c7c2e889c30496))) (q (q (w 0x1b341db83b504fe 0x1c6439087150e22 0x11a046c3d70e26 0x202c55e4145845a) (w 0x2f5c112c55701b6 0x2124610822d9152 0x270c24288e1028a 0x10445ad89170852)) (q (w 0x137426a83d7076a 0xb4a120c04109c2 0xf1427880e306de 0x15644058827157a) (w 0xc8413f88a90aae 0x10043ab87490da6 0xf5c1c3830d0482 0x10404683790922))))))) (q (q (q (q (q (q (w 0x1a5a071c4d509ba 0xcac25d88e1028a 0x104447187451386 0x38c39b873b076a) (w 0x38e26a804109c2 0x238425d81450d41 0x238c3bf89c30656 0x1d3c3af83b50822)) (q (w 0x38c27084dd09aa 0x46430c40e38082 0x1b82120cb6b1152 0x14bc120860d1356) (w 0x2dac55e85810abe 0x6b60d681188483 0xa7631186d116be 0x90431681ad0db1))) (q (q (w 0x2d6c4e1829d16d6 0x18920d6c3d7076a 0x1d3c3698b5d0e4a 0x38c0d687570e6e) (w 0x1374020808d07ae 0x34c55e40e389aa 0x155c05b880b024a 0xf5c10f88a9045a)) (q (w 0x87e29287ee835b 0x1b542ed846b0511 0xfe44e182e7052a 0xedc1bc83d7035a) (w 0x2af20d6c411076a 0x92c13782a90af2 0x1e342f389c310d2 0xf5c0d6876f0dc2)))) (q (q (q (w 0x26ea0d6c3b5076e 0x11ac12585fd043e 0x1b443a285d51386 0x87e39d87470e82) (w 0xed41db83d7035a 0x12ec5168532835b 0x152c28280bb04ca 0x12b425585570ab2)) (q (w 0x18144c287ef01b6 0x177c4e1827f0496 0x1e0439f86d90efe 0xedc1da81ad0ebe) (w 0x135424883d7070e 0x2344fa84dd0082 0x38c26a84dd0082 0x4fc13f808e8177))) (q (q (w 0x1b5407089550126 0x42c4e1862901fe 0x2d42047c30d07ae 0x18d44e188690496) (w 0x1dbc370878d0bce 0x87c1eb830d011e 0x270c12c408f87ae 0x23c3af87810db2)) (q (w 0x137426a83b7076a 0x21c3ab408f8082 0x23407180bb011e 0x10426e84d507ae) (w 0x16cc4668370810f 0xa142d6408d9016 0x2ee186808f81b6 0x1602071cbd717ce))))) (q (q (q (q (w 0x1d1c1378abd13ae 0x1dfa071c19f01c6 0x208c071810b8242 0x7a422983eb01e6) (w 0x245c21489c303da 0xf5c1da841116b6 0x10427084dd09aa 0x3ce12b83c081c7)) (q (w 0xb6c21481ed16d2 0x1014200812f019a 0x1041bc84d501c6 0x4441140e3810e) (w 0x2361a4808c835b 0x2345f3804b1579 0x44610404b8022 0x44090404b8096))) (q (q (w 0x6b402581218efe 0x4425d869c8097 0x12c1fc89c3052a 0x27d41bc83d7076a) (w 0x10426e84d501c6 0x1414068404b810e 0x2d5c5af852709f2 0x7a422983eb0122)) (q (w 0x245c21489c303da 0x137426a83b516b6 0x12c043804109c2 0x2d740dd86248123) (w 0xf5c04887370e9e 0x2f9a048c04b09ba 0x445af808d157a 0x44354408d837e)))) (q (q (q (w 0x179c31a8b610132 0x6b4090808d0e8e 0x3fc008813e811b 0xed404689c30c52) (w 0x2444fa83d7076e 0x21c02084dd09aa 0x714388404b8096 0x13541d180878e42)) (q (w 0xf040b08848811b 0x1b4436c8abd01a6 0x16142af880b1152 0xe8c1eb840f0b1e) (w 0x102c20082db080a 0x9243c6409186f2 0xdec130845d07fe 0x157c4058597055a))) (q (q (w 0x163c2c2827b04f2 0x1e041d1840f1072 0x1d1c370830d0cca 0x23404880d18f02) (w 0xc8426e83d70902 0x1041bc840b0802 0x319a046c4d50096 0x1c84366827f0b6a)) (q (w 0x38e4bd8a328123 0x316368827f0189 0x209c06283a301c5 0x4e41d1840f0b0e) (w 0x13741eb808d0122 0x135402580410746 0x1b645cf8618811b 0x157c40588a90da2)))))) (q (q (q (q (q (w 0x1374207858f0b0a 0x34426a83a3010e 0x13741eb8481010e 0x102c20083210746) (w 0x1354025804106f2 0x20c3904087811a 0x4e40718a7c8107 0x13541eb80870106)) (q (w 0x12c02083a309ba 0x64c0798bb68107 0x137448b8429019a 0xde420082e305b6) (w 0x13542058405025e 0x20c020804b117a 0xfac07980ca810f 0x137421481eb03d2))) (q (q (w 0x102c20082db080a 0x1041bc84d50096 0x12c45e80870106 0x23840a28be88097) (w 0x270c362841109aa 0x1aec471832b076a 0x16a42de408389c2 0x17c41258083057e)) (q (w 0xed44e186c50b96 0x1aec26e83d7076e 0x29bc27084d50d8e 0x1aac358804109c2) (w 0x1bca041c4e10096 0x17c41258087931a 0xedc4e186c50b96 0x168c11c408d8d76)))) (q (q (q (w 0xc141e089570156 0x157c34582ad047a 0x20342c7834d185a 0xc1404686b7081e) (w 0xde41d183d7122e 0x1ad418680410d76 0x1aac35884dd0d7e 0x12c30b84d50d8e)) (q (w 0x1bca046c4e10106 0x1afc2f882bf102a 0xd0435b40918d8e 0x2343608091163a) (w 0xf5c35580830c2e 0x1ad426a86bb0082 0x138402586b109ba 0x1040088c2e8083))) (q (q (w 0x52020c4e10096 0x56009800f016e 0xa5400a84bb0c75 0x93442186af0802) (w 0xb64007801305ae 0x137427080410012 0x1dc2004c3d709aa 0x2ea00ac77f096e)) (q (w 0x2643ca4041833e 0x12dc36b404b847e 0x205455e40838dbe 0x2ad4317408d919a) (w 0x26663e876a8123 0x182a062c0111095 0x32e435827d096e 0x33606d827d0b59))))) (q (q (q (q (w 0x7da065c25f0195 0x1b6a068c40f0b16 0xd1441140e38f9e 0x261a07fc37101e7) (w 0x182c31986a701ae 0xd342b641398bca 0x1e9209fc39d073e 0x3a444341458126)) (q (w 0x6b61db841881d3 0x5f617c817d088d 0x1daa0ddcb1d0831 0x1b620dfc69d0976) (w 0x1dfa0e2c5f31702 0xae41ce41eb9702 0x12ec260878883db 0x1a9425a86a6843f))) (q (q (w 0x2c744bb422d843e 0x2c40a8423f9386 0xeaa120c23b152e 0x5ec4fd823b047a) (w 0x95e0c88b488493 0x1b0c43680db0a99 0xf7c04742598c12 0x9860128b2a811f)) (q (w 0x19ea137c01d0309 0x1e845b64279901e 0x47c141427b822e 0xa761a187528513) (w 0x49403f80350b05 0xfb411f429f8252 0xa9615287d6847f 0x1e2a084c0d70211)))) (q (q (q (w 0x1824143886d09b6 0x5ec0e786848573 0xaee10f86a502da 0x1df406d84e30e85) (w 0x7d436189c104ca 0x8e411d88ff047a 0x1a142c1885102da 0x164027812300aa)) (q (w 0x155c2a5821f0d4a 0x4c430482b90556 0x215c4908055053e 0x2dc00886dd0652) (w 0xae65f8821f0d4a 0x2c7c22084610911 0xae419481950322 0x1a945f880b70472))) (q (q (w 0x7b420a42b9843e 0xca20f6c135076e 0xae412e42bb8576 0xaec11d82390426) (w 0x92c15685570f5a 0x1b7405b81ed0bc6 0x87c3528bf10022 0xbbc42a41ed8f12)) (q (w 0x2ac1db89b30f16 0x1d9c3048141050e 0x4436e83290e0a 0x7b410f86a517e2) (w 0x2c940c381728573 0x8e411d85370a92 0x734016816d0a06 0x1e443d68119039e))))))))) (q (q (q (q (q (q (q (q (w 0x155c0498095012e 0x108a04ac2ad0f4a 0x2c940c8894f019e 0x5ec4fd823b0a92) (w 0x2541f58145019f 0x1c0c3b385e30496 0xca421a87890cba 0x87c35280110dba)) (q (w 0xac204ac1ed0c62 0xaac2ab879109ce 0x1b7404a813b0572 0x7b410f86a50022) (w 0x46441481f682e7 0x2ac304886d01aa 0x2fc400886dd0276 0x7b4318821f0d4a))) (q (q (w 0x15245d640d58d86 0x1b7443785e2830f 0x1e2410f86a50022 0x97402e8bc28563) (w 0x84c002800b1242 0x27ec11d8677008a 0x138c3be42b982f6 0x155c3d687e50577)) (q (w 0x1a143eb82ad0e86 0x7b431883290572 0x1b742f1824b0d86 0x87c3528bf10022) (w 0xac44b182b10f12 0x18c40b980d50563 0x25415840d583da 0x3540d681ed0c62)))) (q (q (q (w 0x2c443c409597e2 0xdac1c482d281ab 0x1e9c117858282e7 0x29a45f8821f0d4a) (w 0x6b61d180950ea6 0x1e0c04a834b0ea5 0x64035809c83db 0x27608d81cf0232)) (q (w 0x1452117c0b912b9 0x1c74199809d0646 0x1eb42b582e905e6 0x2ac2ab839f0f22) (w 0xebc26985e3055a 0x1c0c3b283290f12 0x1b745d987310746 0x18c410f86a5000e))) (q (q (w 0x1e92003c0950ea6 0x25414e409d847a 0x4436e429d8e3a 0x18c2158c21f0d4a) (w 0x78c45342b98f4a 0x18c44d685e2857f 0x2cfc04982d18156 0x1e245f882b113f6)) (q (w 0xb8e10f86a50652 0x1a9404980b70571 0x2d2215cc2b1043e 0x8ec0c88213057e) (w 0x764171823d0572 0x5ec5f880950ea6 0xae610f86a50652 0x1e2a12bc1b504ad))))) (q (q (q (q (w 0x9fc15fc10f07fa 0x1d403e896710da 0x1b0c33b842304c6 0x68c0d381b9036e) (w 0x65c15887050ece 0x5ec11d81f50572 0x6de10f86a50652 0x1c741a0848b0f05)) (q (w 0x108c430846305e6 0x6dc5a4894f032a 0x2543a985570a96 0x8ec109825717e2) (w 0x1a94194817b0472 0x2f8a0dbc2b9043e 0x1fbc38e878b08e6 0x33c43086c305e6))) (q (q (w 0x1d4c3b38255032a 0x6dc5f882a3012a 0xca40bd8239047a 0x33e158821f0d4a) (w 0x1d403e8967057d 0x19dc43684230fde 0x68c0d381b90d86 0xaa413b80cf1692)) (q (w 0xac43828767036e 0x8ec109823d0572 0x1a94194817b0472 0x2dc1684075843e) (w 0x2fc43c480750126 0x1d6158821f0d4a 0x1f6001800b0179 0x1a9431880b717e1)))) (q (q (q (w 0xeb400340cf843e 0x1d434280950ea6 0xf6426c8742800f 0x103c2a185670f16) (w 0x1c0c05585e3000e 0x2543a9821f0d4a 0x8440ab85070226 0x19743d288750312)) (q (w 0xac43fc8bbf0366 0x46c3c885850eca 0x33c04980750d0a 0x2543a9834717e2) (w 0x640c489f6800f 0x73c0e6806b005a 0x14bc2a0811b0232 0xd7c49040cf8422))) (q (q (w 0x64016800082af 0x4640e781cd00d6 0x63c887ad0236 0xecc188820b10c5) (w 0xbcc125839f0bc6 0x1d9c5f887890f7a 0xa7400380750e0a 0x6619482b1055a)) (q (w 0x5b450584650845 0x1d434287bd039e 0x155c3d6832917e2 0x6b200cc29d0032) (w 0x87c352872b01aa 0x29a2016c0190746 0x1d4c003839f05e6 0xe8c0168bf1012a)))))) (q (q (q (q (q (w 0x18241f28a10805b 0x134c26585e3025a 0xe7414f8789075e 0x2543a98bf107e2) (w 0xe8c00c80070562 0x1954273836680d7 0x1cac1cf839d0706 0x1c03a802d00d6)) (q (w 0xb61d1821f0d4a 0xe7c1ce84db0705 0x1a9400380750e56 0x4b412c406b843e) (w 0x1d0c3c483af0bc6 0x136414f877d09b6 0x2fc41f8839d09ae 0xe8c016878b00d6))) (q (q (w 0x1a1415880950ea6 0xb600c800700ea 0x178c12589c10575 0xf9407b8609110e) (w 0x9fc0e184cd0e86 0x1a1415880950ea6 0x87c352867900ea 0x1b0c3c480190652)) (q (w 0x4b40158a6880d7 0x1d4c4b4860901de 0x87c35282b1012a 0x1d0c4ad86c300ea) (w 0x1e2c26b84d90846 0x64194802d00d6 0xf9426687888057 0xac404a8753050e)))) (q (q (q (w 0x28a410b8250805b 0x96c0b688ff14d2 0x1d4c38287890496 0x3a42f182a3012a) (w 0x136c3c5802d0c12 0x87c352802b0652 0x1d434280070032 0x1e0f68bf10562)) (q (w 0x157c15680cf0555 0x157c2a08bd48033 0xb602689c68057 0x28da035c1330249) (w 0xf6c1e240758262 0x33e0bd8446812b 0xf2a06ac2730255 0x26e412140e99212))) (q (q (w 0x3de12686e881df 0x62607080e90fad 0x1ad20d3c97d03e1 0x45a0d6c50904f6) (w 0x270c20b41b3871e 0x9bc0ec41b78ff6 0x4ec0db41b983b6 0xa441478a48836f)) (q (w 0x45c28b80c68387 0x1a61aa806f00d2 0x7f2037c8770559 0xf7c30240c789c2) (w 0x38436041178f02 0x2dc41541cd8e82 0x12f400341cf9096 0x7b60f1806283b7))))) (q (q (q (q (w 0x6a40fd81c703b2 0x7ee2b08750838f 0x1d5c38980410bfd 0x169c35b87370e9e) (w 0x7f644586e48083 0x1e4406b81b30f75 0x155c31981b39016 0x1384355420b8972)) (q (w 0x6cc28e8109050a 0x2ecc105889f0c32 0x6ce1a681888213 0x1962105c4b90dbd) (w 0x1dc094421185d2 0x2c2a121c0591002 0x93602c89ff0b2a 0x9561788bbf0c69))) (q (q (w 0x99411184971305 0x149c4088853104e 0x88e1ed87d701c2 0xbcc1b080b10741) (w 0x94011840684af 0x98e00e8c7484b3 0x4aa137c0550255 0x9ce07e80530166)) (q (w 0xda13dc3b10529 0x141364037800a 0xb60d2802c84db 0x2ea039c00500e5) (w 0x2d6c47040bb87be 0xa3e0018862834b 0x836179820d1241 0xa465068a1910ad)))) (q (q (q (w 0x2c5214ac13d0829 0x7aa14ec3cb0936 0x1e343058745164e 0xa7e26a876683d7) (w 0x1b4c36681150389 0x11e436341158da2 0x71631a87810e8e 0xa8e2e5824b0d89)) (q (w 0x187c38880e10d61 0xac60c589488553 0x172082c0350209 0x1d1a15cc0050016) (w 0xf6c39042bb8ba6 0xb4600887e0857f 0x21a42f882870d8d 0xbc082810e85c7))) (q (q (w 0x41615f8710805f 0x24ca0f6c1e703d9 0x25e40d242bf84fe 0xb9e00887de834b) (w 0x92c31942fb85f6 0x1f0446142fd8b86 0x10ac15342ed85da 0x16f42dc855f0a16)) (q (w 0xc1629c83ea8607 0xd8412b84210291 0x151a0a4c99f040a 0x2dac2f8431b81b6) (w 0x17dc1f940d781ae 0x1ad2191c3fb0c02 0x1b3206bcb5f01ae 0x1c62195c5f904fa))))))) (q (q (q (q (q (q (w 0x2f7c34b432d833e 0xcec01c82828683 0x22141c7a70f7a 0x2a243ea434789be) (w 0x1454443498652 0x81403b882486a7 0x77c44d88c480ef 0x270c473435580b2)) (q (w 0xdae3e2893086bf 0x211a1b7c4b50dbd 0x2e4c223437989c2 0x1b5c2df82f702fe) (w 0x1b3c42680110986 0xf2a0bfc0110c82 0x2cc13742f781c2 0xdf600d889486f7))) (q (q (w 0x1e82118c12d0461 0xbea1bfc7ef0f26 0xc104438198d6 0xc028831c8413) (w 0xe1618188ee863b 0xe3e220819515fd 0xe5e05a80af0b25 0x13041d5c4df000d)) (q (w 0x1dfc45a8b76875b 0x12ec55143af8d8a 0xece26e80068763 0x138400343b98982) (w 0x164a1e0c4c1077f 0x313a1e1c0e701ca 0x105c405884b0b0a 0x235438f8009157a)))) (q (q (q (w 0xe5c1e1803d164e 0x4a406980b5014e 0x1dfc1d68be7024e 0x135461084bb0772) (w 0x1f7c26080070fc2 0x215c1d843c7844e 0xec611387df0fc2 0x155c2ac80db1739)) (q (w 0x138448682870d8a 0x1b7c0778bd7164e 0x212c09b87ff0262 0x135461083c70762) (w 0x2f9c26080070fbe 0xee43bf8227075a 0x135400343b18976 0x164a1e4c4c1078f))) (q (q (w 0x1540278397138a 0x1b1411287ee872f 0x1b7c0778bd7164e 0x4dc09a813109c2) (w 0x241a1884b082e 0x1f841d883970e3e 0x1dfc3ef84c1000e 0xeb45f384bb0772)) (q (w 0x89611383c91842 0x2f9a1cbc4bb0c66 0x22d21d6c4df0f9a 0x1c11383ad09ba) (w 0x12ec319825f0982 0x30821d6c3eb044a 0x46426a822904fe 0x1b7c26f8be701c2))))) (q (q (q (q (w 0x1c11383ad03d2 0x89425d86330982 0x8a613f8228875b 0x7ac1a189731095) (w 0x464114884909ba 0x2f9c07084c1000e 0x308411284bb0c66 0x130400384d5044e)) (q (w 0xc9a0f5c4bb0e3e 0x130400387df09ba 0x137c0f583ad044e 0x266a0f5c4c1000e) (w 0xcd414182970f56 0x137c114c00905e6 0x12ec384876b03d6 0x130400382270fbe))) (q (q (w 0x7ac11387e083d7 0xa5e057892083d7 0xeb621c849d0741 0x13c0aa8361052d) (w 0x215a14bc85700aa 0x4c457d43b180b2 0xf261d3880c8773 0x24e21e8c135160d)) (q (w 0x2d4094812b025e 0xf660978a868253 0x4a21f3c4e10459 0x235c20b412980aa) (w 0x39c29a43e98ff6 0xfd6109882487e7 0xde21fcc17b11fd 0x65457743798022)))) (q (q (q (w 0x4423e81d9156e 0x137442341d982f6 0x4442343fd8022 0x52410586ce87ff) (w 0x15c028864107fa 0x82e008866d07fe 0x1b440178c230be5 0x135426f83470dc2)) (q (w 0x2eac10e824f00fa 0x2b340f184e1001a 0x1b5430c82b900ba 0x100e008801b0d9a) (w 0x762202c01114ad 0x209410981ed093e 0x1b6436a81950806 0xffc202820b07fa))) (q (q (w 0x656008866d02f6 0x137c01784130229 0x209403e84a9068e 0x7fc5d5821d049e) (w 0x2b340f184e1001a 0x218400f805d0052 0x18641fe86d5032a 0x5ec1ff84050572)) (q (w 0x36008820b0cda 0x2cd423e81ff03d9 0x19b436a800d0053 0x1b34469801107fe) (w 0x1b32006c0110416 0x9844f4834502d6 0x64c0c88861166a 0x1b2c36d81f30562)))))) (q (q (q (q (q (w 0x340ee8867036a 0x176008866d02f6 0xc46a88df0179 0x105a01fc03f0016) (w 0x443f4834704d6 0x1b341a186d31802 0x2eac01d8031007e 0xa412786df043a)) (q (w 0x294c0ff88250daa 0x219c0da805d03ce 0xffc0bd800d03ba 0x3002018c0110cda) (w 0x7fc36f80310482 0x6d402e81e714a6 0x1b2c006886703ba 0x441ff866d02f6))) (q (q (w 0xc4c3de8298801b 0x17942ed85cf11c6 0x11e42e140318ba2 0x17141048a2907d6) (w 0x177c27082570b96 0x172201fc5d50ba2 0x1684003803f0976 0xad43de83150622)) (q (w 0x173c2e885e511c6 0x1a018c0310bb6 0x179426e803f896a 0x1f6270803e80bb) (w 0x12d41d540bd8bca 0x308c2e141158bca 0x65609e81370b82 0x6d613f83df0635)))) (q (q (q (w 0x17041af889d0b85 0x105c0ca85cd036a 0xc3405e85cb076a 0x177c01881150baa) (w 0x173c03c85e700ba 0x8a401f40318bb6 0x17942e785db0062 0xc62f28299022a)) (q (w 0x8a202ec2f30505 0xc1c46b4079903a 0xe6c1ba80791282 0x8a435940798826) (w 0x104c03c82ef11ae 0x173c01882b50bb6 0x2f60fa8b3480f3 0x171208ac1db0bb9))) (q (q (w 0x23020cac3f90cfe 0xe7c2e2827304b2 0x2dc4208031073a 0x267c0ed41d98b92) (w 0x21040ca85dd03b2 0xf0401885c9016e 0x7664228aaa832b 0xe7a0f1c2f51555)) (q (w 0x17740ed84c504b2 0xc407a85c507e2 0x268401b41db8602 0xe1c08f8ac700be) (w 0x172415e821e806f 0xc040ed812b006e 0x171201bc031032a 0x4ac01b8195823e))))) (q (q (q (q (w 0xde180803103b6 0x17220edc04f1555 0xc0ed83bd0782 0xde03c85e1006e) (w 0x19ea0f3c2250b91 0x26ac2ab880b12fa 0x39c1a685d50b82 0x2dc3f4839d01f6)) (q (w 0xdc2e585cd03ce 0x1e42f081db0062 0xe0c144805e81f7 0x172408f839f073a) (w 0xc42e780070982 0x72407d8301006e 0x17e15e8194806f 0x17c01b81d907d5))) (q (q (w 0xc0403c85e10062 0x3ec180812b01f6 0x1fc0f185c4806f 0x1e42f0839f073a) (w 0xdc07d80310602 0x9f427a85c0806f 0x104a02fc5cd0062 0x1e4446785c1047e)) (q (w 0x179c13f82ab0aae 0x173401885cf0bb6 0x12f42ee80370b86 0xc427a40fb800e) (w 0x6545bf85c0832b 0xdc2e185cd01f6 0xc420940fb8b96 0x170c3eb85d48063)))) (q (q (q (w 0x137c3c885cb006e 0x17c2f340fb81f6 0x3ec2ab88a90556 0x138402fc5cb0b9a) (w 0x233427285de81f7 0x17841558559104e 0x173403c85e707ae 0x8fc08a405f80be)) (q (w 0x17c14385c101f6 0x17342e785db0bce 0xfec0a08ae080bf 0x173c2ed805f07ee) (w 0x19d2018c031006e 0xc0c2ad84ef0a16 0x1bc437240378556 0x1e64f6812a80bf))) (q (q (w 0xca207dc8831165 0x1f7a08ac4e110ce 0x14408a831d10ae 0x5ec0888592832b) (w 0x4545f8832900ae 0x4560ca83e709c2 0x12bc01a886707cd 0x164c0588348806b)) (q (w 0xca43ea8203152e 0x98c2c941958fc2 0x2e40b7407780ee 0x2fc40888593003e) (w 0x654433817b00ee 0xd61f38115006a 0x4442c98b2d02f9 0xf9c270817b17e2)))))))) (q (q (q (q (q (q (w 0x29aa03bc115032a 0x71e0bd876b038e 0x2eac55680ab04b9 0x71c13a8b35104a) (w 0x44270817b17e2 0x1dc01a81150e3e 0x6ac01ac4af07ce 0x1384412832880ef)) (q (w 0x14c2c98201015a 0xe5c35341c7809a 0x2ada0e3c113038e 0xca40d4815103a6) (w 0x1dc2118709006a 0x6a4131815080ef 0x74e38480350fba 0x1ccc0be83ad0889))) (q (q (w 0x74c0ca801f0036 0x1dc0d4815103ae 0x71c15c8709006a 0x2fc4088822c806b) (w 0x6561a9800680ef 0x4540eb84e100ed 0xd402880570b26 0x38413f8264806b)) (q (w 0x1de13f822280a3 0x3c618b83ef01e1 0x1a08ac35d000d 0x129400341c783fe) (w 0x76620f800683a7 0x1a0edc4910845 0x127400341e38946 0x7ce248836683cf)))) (q (q (q (w 0xd920fac359000d 0x12441b441ff8922 0x82e1b080068407 0x1a109c49109d1) (w 0x12444a04205840a 0x88e2be8006843f 0x19da114c2d5000d 0x12445f8423f8922)) (q (w 0x966248872a849f 0x63a130c4910651 0x1244623418f8922 0x9ae2488b7a84c7) (w 0x1120e8c49103a1 0x83400340458922 0x9ce248828a841b 0x1a116c4910459))) (q (q (w 0xaf400340098012 0xa2e248896e8513 0x1a12bc257000d 0xa5c00341498292) (w 0xa6657e8006852f 0xfa003c029000d 0x38c36040298922 0x354012816e807f)) (q (w 0x9a06ac0b5000a 0x352013c2190726 0xc3414e40d580a6 0x2a541e089d081c7) (w 0x86606a80f501f2 0xf1214eca950c75 0x202c18681c31642 0x155c39e875b0ef2))))) (q (q (q (q (w 0xa9c25e8c2504c6 0xd3413a84db04ee 0x8f403c81d503ae 0xefc272817504da) (w 0xde41fc820111fe 0x4ac42283e70042 0x3541e0829d015e 0x50c1f340798432)) (q (w 0x2e6a03cc21900f2 0x35606d83df050a 0x20fa095c2790c21 0xec49b41c381ce) (w 0x22e045810e83ab 0x1b6436680bb0be5 0x1d545c4860a83af 0x8660088c048403))) (q (q (w 0x41a131c7bd1809 0x4d4077410785b6 0xeec1af426d826e 0x2b7a13ac6910d3a) (w 0x1a741af42798262 0x6ec4b942b18d22 0xefc34541bb827a 0xd3415ec189056b)) (q (w 0xb540a283a085ab 0x1854184828d0d2e 0xa0c1da835f0f7a 0x26040dd868d01de) (w 0x1a743ef87e1045a 0x1e9430a428d8d22 0xed434680ef0562 0xe844b980930fbe)))) (q (q (q (w 0x1f7c34e8691163a 0x1a8418682bc85ab 0xd3414683b30d26 0x8b416a81150d2e) (w 0xac430a42bd8fbe 0xaf63ef83b5057a 0xac430a87d70569 0x8b4199856f0a5e)) (q (w 0x1f7c15e82e9076a 0xac61468693061a 0x1a8415883ab0d2d 0xac611683b3045a) (w 0xad63ef822d0011 0x9d65a082750561 0xa3215ec3ed0011 0xa36348869d036e))) (q (q (w 0x1a2c13a87d70c29 0x1a5c11683aa84eb 0x1a2c3468b9704ea 0xa541db82b084eb) (w 0x1f7c146822d057a 0x3b4354427584ea 0xac420940ed84ea 0x1aa41fd80ed0276)) (q (w 0x3b611683bf04ea 0x13f209dc1eb185d 0x36c3a242758646 0x2a432742958c16) (w 0xac61488c048153 0x76a15ec7a30aed 0x236437042d589ca 0x2ca432d42ef85c6)))))) (q (q (q (w 0xc065ad8a6485eb 0x1dba03ec07d0ed5 0x9dc13f827d04ea 0x9d6218843305be) (w 0xb7e405882701a9 0x10b404c87f703c9 0x796217816702c6 0x1d7c23583851381)) (q (w 0x12d414f83b30cce 0x294c35d82750ed6 0x1f40b3816902c6 0x1fdc1f581e50ec6) (w 0x6fc04c842d085e 0x2661db893c80fb 0x1f603e83010e95 0x1f603e8011037d))) (q (q (w 0x159401c83990669 0x58e310801b00f6 0x228413f83c704a9 0x2b5c59e8617033e) (w 0x4430c8b3b077e 0x58c3de83eb0126 0x6c17285650072 0x139c101416380f6)) (q (w 0x58c19d4167877e 0xcd20b1c8310732 0x5a603e82ed0f86 0x276320809d0141) (w 0x2863d080e101d1 0x24c19d80390139 0x58c008807b059e 0x27619a8395045e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15238852613418722279455),(3,72846304054465343981478002),(4,995415378846400626),(6,127005874454574),(8,1581239),(10,15705358442),(12,130869909619371662761017375),(16,968376736571383955),(19,4543797082182609001458172593029255),(20,991347),(21,1950159254032228399),(22,1085463729074856075),(23,36558191914900458220800452084559372427),(24,1013428126544494616),(26,102816082419832),(27,4612231016111954993212),(31,8855301948774091194429),(32,5111746643766496111482519551737903),(33,1040450275608486038),(34,7785363769252576936051),(35,968375087236645023),(37,2398346975798534291481),(40,94905288935630121780789279),(46,1040450275608486082),(47,15034073283),(48,8458787380978076171463203540525082),(49,1026919683100868776),(51,16108011726),(52,56162195234510953839389655133675798553),(53,869282149592932502),(55,35737886253082),(56,1040455771018895529),(57,8486344547653704138899),(58,1013412731167154326),(59,37783175050993310903001119),(60,118210050777247),(62,229),(64,116010826260627),(65,15436611648),(66,12483190842),(67,309517351944683001578791362589),(68,6789226065828391362707),(69,66497856869814173953056908),(70,309519165923766794971609792538),(71,4612095886679368613917),(72,8855491084563197567006),(74,12765709902292852555850),(76,1013428127752511641),(78,64987548262639410370298007),(80,3357676757270472679446),(84,67707778687504694805348448),(93,37782879876059936313393181),(94,1040432681274695731),(97,15436726350),(98,15033966688),(99,16107659376),(101,1035913680564756539),(102,27808651491859996669722653),(103,1040455772025577647),(104,3712052368799887024581642130251802),(106,940939013525403961419945697309),(107,8043618172539943247899),(110,123615100291544634567647238),(111,562985691508981786),(113,7343088965789655503642497999257626),(117,7637740263871517638790),(118,123707273224246),(119,105565331324985),(120,564566854351322172346376364171),(121,13825917041),(123,14497112150),(125,76171218835662160486801564),(127,16107815094),(128,94907429095759373452927002),(130,9298140911124588765262),(131,123159866613912),(132,7084261361771176714269),(133,15704965226),(134,63475689917244338323857497),(136,968376736504135827),(138,120410953375858),(139,9298212941231439978587),(142,8633616708483093487647),(143,118761685377159),(144,15705055338),(148,65894390201300223350005895),(149,37782326473739374294351901),(156,86444911428943329501315163),(157,132503634886711),(159,65289927034732198289334346),(161,7932924206644854997131),(162,83017490432031),(164,8634044614227690414194),(165,282280554095039643588122443794),(166,194621209362531),(167,873790146729820294),(168,873792345753075846),(169,873796743799586950),(170,124804368777350),(171,8523382168583599734931),(172,873791246241448070),(173,873793445264703622),(174,873797843311214726),(176,824246153520562329),(177,7785458344844214853662),(179,117661905674386),(180,7933054828628852359307),(181,13892935819),(183,968382784086392978),(184,126458467917914),(185,4206308057702352912402),(190,1040455773166362759),(191,7896138809285666750528),(192,8523413684433464967302),(193,69823399006950930005614726),(194,1035927981128999046),(195,579413973687921528972961431704),(196,409872651033993247),(198,1053944579802652841),(199,8855477611153751400563),(202,8486470661086043594866),(204,15033327712),(206,14630674522),(208,13355924648406880313355),(210,8892393619499001807063),(211,68010046828697926813081626),(214,10552519497145680912406),(215,1053944578930204810),(216,1053944579064422538),(217,950309554120777759),(218,4612095886679771406365),(219,1026944423119003801),(220,8486322025807343861928),(221,8412728725738234585245),(222,4612231007314788229179),(224,1022435325195247754),(225,788217356501565579),(226,76170960693835118029013039),(227,100617462112370),(229,7158178974346951868550),(230,8855419042361449373723),(231,123155973857376),(232,569516195771272647961903939699),(233,1099002567986659442),(234,8117414163180929843339),(235,4746593936584871744530098501935146),(236,129208120270962),(237,15705333875),(240,11584848044703789326362),(241,124808731189362),(243,15235440754),(245,16173719607),(246,8892357563211104788655),(248,3948017612972643049498),(249,981901281160478835),(250,118211795902578),(251,129361814882671981649944602),(252,1013397337870090382),(253,8855446079355061403737),(254,1597518),(255,963886882650996851),(256,104580348240637964166250555),(257,981902380672106611),(258,100617327632498),(259,837769598330101906),(260,8634008573885799587975),(261,118211661160562),(262,4868350298766709493825410859974770),(263,16107044919),(264,896259761522335770),(265,1135035763589070963),(266,13825368161),(267,1040449725315408011),(268,15436619891),(269,103916131229846),(271,8043753311868605218931),(272,932356186828955787),(273,828762947421626482),(274,1302583),(276,132505044328562),(277,8855477611151603654824),(278,1491059),(279,972895730905047175),(280,7637776292669274923143),(287,6863013045421294633075),(288,532372856547274895651708911754),(289,932341340871843987),(292,571983612963129057768741756954),(294,8670902060383414247575),(295,1753203),(296,58639986625279972223303814),(297,120410416078987),(299,8523364149785433104498),(300,15436791923),(301,35737886384166),(304,1884275),(305,968387732895613043),(308,9298244509318107455688),(309,13825368142),(310,1013409982522318905),(311,932332544376094855),(313,8523413677836462268531),(316,123709756268701),(317,1013429227600052344),(320,1080990919330308294),(321,8523368657784718016706),(324,972895727683526770),(325,981904029939548275),(326,1013423727826935862),(327,932353986195079307),(328,8523413693780991590574),(329,71032804631086303169601739),(330,981870488727281691),(331,8523418197380618772594),(332,824250001945419890),(333,8043618171438351753274),(334,7932816104309470052406),(336,1040432130646196270),(337,837753097937174585),(338,4612095881731566403615),(340,8043708259925788049435),(344,8338896709048270700659),(345,8855477611151603597358),(346,121510666289334),(347,101716033282095),(348,113260302065807),(349,9298212975317508284491),(350,23018872888),(351,563009333223759931),(353,1837524728832122886),(360,1884353),(361,34458075595187426402336786),(362,15235244147),(367,1032566825940000646801157218333),(369,1135009371148263485),(371,1753281),(373,8855279415932480438384),(375,9298023806543120015419),(376,9298212957725321977899),(378,450647957474902386828214976541),(379,12765556771658043711519),(381,14362820694),(382,711652308370792478),(383,7896138818633998917771),(386,783685163397120059),(399,1053962173263995018),(403,72846414748459278966317232),(405,7600923335263932358715),(406,8634004010904221769771),(407,824246153117777944),(416,8043618185727237677083),(426,8486434619096563007647),(427,107214665932886),(431,8412728717491897098397),(433,981902380739747986),(437,113810125013131),(439,12885844032),(440,16107618416),(444,12550856768),(445,932345738851205255),(446,13892771975),(447,37782289463144991978414102),(448,14698594490),(453,1925350),(455,1080990919330046118),(459,450590),(468,123159664853081),(469,1794162),(471,4746544413541805826861177466486810),(472,1040449725315539103),(473,1925234),(476,1013410532143898771),(479,1532018),(480,1531959),(481,716158662817661048),(483,2072690),(484,29319845736439720394178585),(486,1013430327178846411),(488,1013410532143874201),(489,64986515114354246910296094),(492,968380033428332691),(500,8412728727937257570457),(501,1425454),(505,788217906391654539),(506,8523229028602338467990),(528,15705358563),(530,15436562490),(531,14362984561),(548,708174245916458614943049252976),(556,7708172341677700124820318760296474),(557,100063209406518),(570,8523413693780991525022),(572,481935191867514911),(573,16107069552),(585,4612203982417885093917),(588,1040432681274703918),(600,131956831314032),(601,138554908508340),(611,131953610063959),(614,4612231007314788229180),(639,14351864145614343323654),(640,120410415939723),(646,123708548309145),(647,3547451),(652,3514653),(656,3187043),(660,10604142622),(663,3547423),(668,481920898283561007),(676,105565532823704),(677,3383611),(682,80273610948675),(687,3547457),(690,711649014735487006),(692,16108011632),(696,3187027),(697,1035908187906162790),(698,3383639),(703,3514715),(709,3514721),(713,80273610948728),(715,3383659),(723,1135030266030686301),(727,14631485530),(733,15436791990),(735,127007485780103),(757,1585335794821455960),(758,562985691508891674),(775,138553901154425),(776,11585118278274758623261),(777,824246703410593939),(795,1040449725516931207),(797,819735405792378934),(799,837749804301860922),(800,864771402066083904),(804,1747451636638908482),(806,981864992377716826),(808,1441187618846343197),(812,355825057190371354),(813,4612208486017445355549),(815,8634116677871190270156),(817,1053962173465329862),(819,1135006073687965820),(829,12765561280206010277917),(830,116009685147786),(832,113261912268854),(842,409863304245633055),(847,126456051949622),(889,104576695564619044209549341),(902,1134987379708313724),(968,3383583),(972,1035951069798907993),(973,1040445326933483655),(974,35738154688538),(976,1288079525166702614),(978,35737886253078),(980,8264979067335235330075),(983,9298140900131283918875),(988,2629935),(990,127008023109834),(994,13892804747),(995,15033368689),(997,8855419025868775497821),(1002,1884374),(1003,157236270161951),(1005,123159128227894),(1007,1753270),(1008,1884342),(1009,15053106169082507141186),(1011,11142887365099633491998),(1015,1441220604597854264),(1020,35738154688534),(1024,932341340871843994),(1029,3383643),(1031,2842939),(1032,3416379),(1033,26296350451642499535708185),(1040,16913186940),(1042,1040432131183337622),(1043,3416445),(1045,15034138720),(1046,1022417731398590602),(1047,14362820666),(1048,14362591262),(1049,123709622239385),(1052,436899747295928380),(1053,7932924192900087103622),(1060,12886392896),(1061,15033876576),(1064,35738154819622),(1065,3416411),(1067,127008023109774),(1069,113812742463627),(1073,932353986195079302),(1080,15503745190),(1081,132502896615590),(1085,15436333086),(1092,864792845160399020),(1093,1695939),(1098,113809588076679),(1102,562999985562935327),(1104,35738154819626),(1105,562985691509022762),(1106,8633913992245169733770),(1108,175930249584699),(1114,1053944579064004651),(1116,932333094467453063),(1117,16107962574),(1121,118211393175753),(1122,8486322025257252274310),(1124,3416427),(1131,8412728729038447247554),(1134,8412710711340798935190),(1137,8412728726839155589314),(1142,113812742332555),(1144,932356186829086879),(1146,8486326530506415587462),(1151,842273746773524627),(1164,32342381650910976496189482),(1168,1040449725517127830),(1170,932353986195153054),(1172,1085494518957400233),(1175,118211594018951),(1176,932332544376094859),(1192,1040455772629557383),(1193,94904624852840169098043423),(1194,12765561280205473407007),(1195,67707778953249512037597367),(1196,1040450275608510671),(1197,1085494518957662409),(1200,7121262956105425625142),(1201,19194372127),(1204,3579078226248617910301),(1205,1585335794821431325),(1213,4612122917624928018491),(1215,1135039612953878729),(1223,129206509478086),(1237,175926223003677),(1246,113813010899083),(1248,3947895998738931843119),(1249,8412728729037172129949),(1252,932356186829086859),(1253,981904030141407378),(1260,94905289007702009469853725),(1262,131956429013022),(1266,292766965087682586),(1268,873796744135131270),(1269,8633913992245169840270),(1276,8265118742702674354337),(1277,1040432681274695830),(1280,968387731083485319),(1282,968391031765778567),(1285,1040455773166624934),(1286,69823804979453883109982342),(1288,4612208486566060294173),(1289,1630414672719790122),(1294,123157785485370),(1298,9298244509316563935374),(1300,127007485845639),(1301,932333094467387531),(1302,85837127803408787347546131),(1304,131956831862896),(1313,752189109372567687),(1314,788217906391597191),(1320,131955221053470),(1322,113262583488576),(1324,123159128309824),(1327,995415378779332754),(1329,123159128260666),(1333,16107110479),(1335,123157785206842),(1339,4543804502870635784723267683778700),(1350,968370137823658119),(1355,968374537145409671),(1356,968383331963191431),(1362,16107110497),(1367,131956026753114),(1373,8892141388779454971934),(1375,131957033476281),(1376,9298140884736309698590),(1379,6752183951195412414550),(1382,96768768655499),(1387,129203220398110),(1388,129203220455454),(1405,824246703410618515),(1410,131956429406321),(1419,9298023757610624966720),(1422,68917073748281861346967709),(1426,8412557571359201657000),(1427,981870489063325789),(1431,123155906158622),(1438,86869069873182),(1439,8523364137141049614495),(1457,1035908187906162743),(1458,8633913996085943459883),(1471,35738087579677),(1473,2398346976348290105366),(1475,139103321694361),(1476,12765583798204147130397),(1477,11584825526706189361181),(1482,4612231007314721120316),(1488,563008781655957551),(1489,36272091640008665855344691),(1491,83017490464799),(1493,103916131229862),(1495,139103321710749),(1498,14362984526),(1501,91819354742815),(1502,95661874184234),(1503,25841342078998),(1504,190771374579741),(1506,104576695564622343550132250),(1507,16108011617),(1508,9298239962829606625341),(1509,8855419025868774957083),(1510,15033368655),(1512,8043708243427744768027),(1515,12215091228),(1516,76167713706561583562072155),(1523,14631223386),(1526,15436873824),(1529,8634098644228005576842),(1530,15771877406),(1533,9298212975316300472413),(1537,1026919682966642856),(1538,15436529779),(1543,1053944575439527979),(1545,777502515631912647754544775215),(1550,8855491099955487432747),(1552,16912924796),(1553,4612167953620597465117),(1559,12483739706),(1560,3357577669831192469526),(1568,16107880560),(1572,117659825176744),(1579,932353985121140783),(1585,14362574876),(1593,1531991)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577180 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28636880a10d55 0x1f52074c4c30ae5 0x16fc0aa41bf813a 0x19f403d81bf088e) (w 0xd8c16e82fe837f 0x7960df807b013a 0x1ad42fe819f03c1 0x214c1e586d10e7e)) (q (w 0x6b406b85271022 0x9dc3fc80a083c3 0x7941f581e1021e 0xc2418c8033007a) (w 0x58c008834d0126 0x59c1b1837714be 0xf603d809d037e 0x6fc01e89c9051d))) (q (q (w 0x59c17d84bf0756 0x2efa01ec09d00f6 0xbec25c83b3116a 0x1ec0b38380813b) (w 0xfaa050c03d0732 0xefc16e82ff013a 0x24c05083630406 0xf41cc807b02c6)) (q (w 0x56c0ac8c48813b 0x8c04e82cf02ba 0x8e03d803d0732 0x8c03d837d0181) (w 0xbbc17186aa807b 0xb3c02e8c04813b 0xf41ca83b30046 0x19f45058c048143)))) (q (q (q (w 0x4540ed80230183 0xac2087c03d0142 0xe64011810f1392 0x28401e811503b6) (w 0x43c18b80c0821f 0xf4011811503b6 0xe5414140c18142 0x198a087c2cf0732)) (q (w 0xe6410f82e10142 0x286060803d072a 0xf41cc81f502d1 0x18ea050c0a1059e) (w 0x1ec1be80c196c6 0xf4050810f0046 0xf61e683368047 0x106420b88d71395))) (q (q (w 0xb3c05f81350a1a 0x1022050c07d00f6 0xf40f98325078e 0x4c40918375066e) (w 0xe541cc84190826 0x16ea01ec02300f6 0x8c01e80a11452 0x104c1e78a5e807b)) (q (w 0x8c01e80b700f6 0xdcc0ff83aa8143 0x2dc03d80a11396 0x37a01ec023007a) (w 0x59c17d40a1852a 0x37e01180b700f6 0xe42087c23d0465 0xd3404982e9057a))))) (q (q (q (q (w 0x27a408780df074e 0xcbc05b817f059e 0x1ec01180b30cfa 0x43c22380e8821f) (w 0x2cc33e882d01be 0xe42074c07b0046 0x15d419d82e90752 0x43e027834d0aae)) (q (w 0x49c019837714ed 0x1f1419c836314be 0xaac13b804f04a6 0xf40498011021e) (w 0x2dc07480df014a 0xf22019c07b0046 0x80c36883c7162e 0x441a68309062e))) (q (q (w 0x13c01985cd0672 0x294008807b01d2 0x73c06f8023016e 0x2d8a019c03d0046) (w 0xe6419d805d0072 0x1ec16780b5072a 0xdf405f40398046 0xcc03d8039007b)) (q (w 0xe64476863a8073 0xcc011807b016a 0xcc03d8039007a 0xf6167805c8073) (w 0xe4053c0a70fbd 0x60201cc0330046 0x2fe019833d0036 0x37e01983990fbd)))) (q (q (q (w 0xcf400d804f02a9 0x37c478807b017e 0x30200dc0230072 0x6e00d803300f6) (w 0x8c01c80df0441 0x6c02a833c8067 0x37c01c80230066 0x8e03e88e28037)) (q (w 0x2c92019c07d00c5 0x1f446e403980fa 0x1ee03e829280c7 0x2c7205fc07d11ad) (w 0x1f44e140c180fa 0x3a603e81b681bf 0x7b2087c07d1805 0x1f41af412380fa))) (q (q (w 0x56603e83e8824f 0x3c2003c07d000d 0x1f40dd40f180fa 0x56e25a870680fb) (w 0xbda01ec03d12b1 0x2520aec2c7058a 0x186a04ac2c7058a 0x12ec38341638312)) (q (w 0x5a613e89e482cf 0x1ab20bfc4b70e0d 0x49c1df861b02ba 0x1bbc2fa857f12fe) (w 0x117c1ed83df0b3a 0xb2416082c51232 0xeac375870b058e 0x19bc0cf83b30df6)))))) (q (q (q (q (q (w 0xefc35683b30df6 0x17d4093861a8303 0x25406a815d0dde 0x15642a5880b104e) (w 0x1c11e82a70aae 0x25fc356827f0302 0x4436482c1077e 0x1bac38581670d1e)) (q (w 0xf1c1d986fb0756 0x2540bf86f6812b 0x1b9c25c8706812b 0x58e027816282bb) (w 0x1bda0bfc3b30291 0x57437184b710ae 0xb140b181818e0e 0x1ab41d586eb058e))) (q (q (w 0x6220b1c6e3077e 0xeac37582c7058a 0x23d20dbc3bf0d5a 0x1542aa820504ae) (w 0x6dc30d80b700b2 0x57437181670d1e 0x1bfc1a2818102c6 0x2e2a04ac15b012a)) (q (w 0x1ec3de415b84fa 0x57616a83be80f7 0x67c0eb83c70dc1 0x18a0b1c33108ae) (w 0x55a031c40106ea 0xf1c3c341578162 0x20ac1a18bb482cf 0x6de17982808303)))) (q (q (q (w 0xeaa0ddc4c10d45 0x4c445d41bf88f6 0x78611286a283af 0x32441c8021007d) (w 0x6fc3e586db0746 0x7940218bc683cb 0x27c0358c410ea2 0x7841e881610c26)) (q (w 0x10e0f083d11176 0x1b043e5810d01a1 0x1e14008803f0db6 0x1d4404c8c4080d7) (w 0x1fc17580e500d6 0x140df804301a6 0xa62021c1e1013e 0xec4258406b82f6))) (q (q (w 0x20415b80448133 0x2641f584b11242 0x97c0dd80110db6 0x24840bf8a308133) (w 0x25ea04cc0990416 0x2bec098875103f6 0x1b6c02181bf0e82 0x3543bd409f8022)) (q (w 0x15fc2a588270766 0x19440fb85570ab2 0x9fc04f860701b6 0xf1c1118787047a) (w 0x1d0400886db097e 0x131c04c872f037e 0x131a04cc0990e5e 0x264057872f015a))))) (q (q (q (q (w 0x8943518afb03ae 0x1dec4e083ea8133 0x11ec12583b300d6 0x97c01f87850ad2) (w 0x2642f080110db6 0x1b02021c1e10086 0xde204cc0430782 0x1a8c0108111056e)) (q (w 0x1b0403c83eb0132 0x31cc36040798086 0x10e03c872f0086 0x82c03cc3b70739) (w 0x2e0a04cc72f0146 0x1cbc13f824b0136 0xfec06087870f0a 0x4436d8013082e))) (q (q (w 0x1a8c1df81cd0d82 0x6fc021862f041e 0x1b0204fc5e10832 0x6fc3a083bf054a) (w 0x4436d80430c5e 0xf1c3c3820f0d46 0x83c3518089047a 0x17b43174089813e)) (q (w 0x1b040e681670086 0x10c31781bf077e 0x226044813d0db6 0x18ba04fc24b00dd) (w 0x6fc3a08043113a 0x31c00886db0d82 0x31e037862e815f 0x1b6c063824b0f09)))) (q (q (q (w 0x10c31781cd0022 0x1e1c26d85e1037e 0x2bc3c38b87015e 0x105a044c0890376) (w 0x59a057c4190182 0x10c0df87410212 0x11ec04c80890c0e 0x30400884c68183)) (q (w 0xdc204cc47b0132 0x1bcc0b340c18022 0x10c044862f0c0e 0x1d0423d83b30ef6) (w 0x1d045e0871b037e 0x2240df862f0c0e 0xf1c5e440c78086 0x1b6c5e586a30096))) (q (q (w 0x9140a5815a8097 0x2e0c0cd8811048e 0x112404d88130a4e 0x95c360803f0e5e) (w 0x1dec0258227077e 0x1b6c06385690766 0x19404c85e10182 0x2245e586070ec2)) (q (w 0x11ec0df80430c5e 0x12e04a86488087 0x372032c09509fd 0x2543f14089812a) (w 0x6604a80188133 0xcda000c0950001 0x35a04ac025003a 0x89c09d409b8226))))))) (q (q (q (q (q (q (w 0x31e00889608183 0xba068c01104a1 0xa2c490400b8016 0x2f1c5f6402f807a) (w 0x18b43ce86d881af 0x1b145bf860a81bb 0xeac008836f096a 0x14041d5804f0a52)) (q (w 0x42618b89bc81cb 0xc5c00788c301e1 0x3c00d81d0801f 0xeac12c83ab0006) (w 0x3c3de8380801f 0x139c18b80e50212 0x6e0af8184801f 0xc5c1d5800f04c5))) (q (q (w 0x18da007c00f0fbe 0x1ba072c42103c6 0x12dc3c640f1847a 0x4d40ac41098ef2) (w 0x15c403485e6821b 0x12c1d183b7047a 0xdb40d380070e6a 0x62419f83eb071a)) (q (w 0xaec0e281f10cb2 0x1b1c3b683b30f02 0x18d41df87af0e8e 0x5fc0ca40698e42) (w 0xc3c0d040ad815a 0x4ee52180ea8223 0x59410384b303a5 0x5541e383b3035e)))) (q (q (q (w 0x4f60a882d9059e 0x2b1c2b280931861 0x1c3413f84bf06ae 0x6c427184d70c9a) (w 0x1a4400880cf0c82 0xb2c0aa81970982 0x6c20a5c63f02a2 0x52c09e80cf0766)) (q (w 0x4f60a882cb02aa 0x4f41df80290e11 0x12dc384402982a2 0x6c452413d8ae6) (w 0xa409e401b835e 0x90454b801302a2 0xa61fa89fa8027 0x3da054c0a30151))) (q (q (w 0x3de16b838704f6 0x4f61cf828b0741 0x43a0a5c8a507d5 0x43e0ee81df0322) (w 0x5460c581930889 0x1a020acc1a307d5 0x1ea439b415b8022 0x596139822a82bf)) (q (w 0xdc20c2c10f13f5 0x9241f5418b8696 0x5ec01481848323 0x33c1868210830b) (w 0x1e320c9c1db0efe 0x65626b807780ee 0x254a0cdc0e10326 0x3843bf88b501c6))))) (q (q (q (q (w 0x654071c3eb0d8a 0x149c40888531192 0x1d54362819b0fae 0x12d41b7822d0e8a) (w 0x57e1a1815e832b 0x308413f8b951095 0x1a0cdc8490d4e 0x29bc0cd800d01e2)) (q (w 0x6540e483c702be 0x6541e340f18182 0x1adc5e286be8343 0x1dfc5fd81bc8347) (w 0x68c23c874f0db2 0x149c42983b3038a 0xfac0d0815f0232 0x3c60ca811301e2))) (q (q (w 0x8140918acd02a5 0x46c04988250052 0x2e0a00bc17b002e 0x224032826500da) (w 0x14840a68111002e 0x152c2cb804b0132 0x1cfc15785570f22 0x10d400383b3047a)) (q (w 0x9fc37687390c96 0x1d1c1f183e10d6a 0xecc29c873e802f 0x9fc266801707d6) (w 0x1ad45f383c70e8e 0x3c439b86d10e8a 0x135c0c94017832a 0x38a025c22d096a)))) (q (q (q (w 0x204442988c909ae 0x12d402587d70a4e 0x922025c08501c2 0x17b43c64065974e) (w 0x12c07084b506de 0x514014404b810a 0x1aac35780e904ba 0x17c2036c18d047a)) (q (w 0x1c11e806d010e 0xb0a036c6bf0d56 0x155c04b83330002 0x6415687a50ade) (w 0x17c407485cb0546 0x1b1c03683eb1846 0x30bc25c830d078e 0x18f435586c50d7e))) (q (q (w 0xecc21a86af0d72 0x922000c0170096 0x9fc1bf806d8126 0x340038069047a) (w 0x1a60e480e10226 0x1a442485ed1841 0x1a60708331078e 0xf1c0e2827f01b9)) (q (w 0x1a41f584790db2 0xecc089800101c2 0x1a000c0170096 0x6b2025c17b030e) (w 0xa2034c09b00da 0x1a4074825d12c6 0x6343f785570f22 0x9fc1d98007047a)))))) (q (q (q (q (q (w 0x1bb45f383c70e8e 0x1ad400b8745096a 0x9fc18280010da2 0x1b4435a83c70e8e) (w 0x1d1425a83b30e7e 0xae411f40018002 0x14411e80bc802f 0x1e84293881106fe)) (q (w 0x146070827f00da 0x93a034c00104d5 0x21e0bd806d9416 0x2141f584b50239) (w 0x135c0ed8069010e 0x1dc3624085845a 0x21425a836f0eaa 0x17603d805c80ef))) (q (q (w 0x403b81fd049e 0x1a6042821300d2 0x1de36c889d0f01 0xf1a03dc14f1415) (w 0x414266408580d2 0x227439040878e42 0x21400086b10d9a 0x82442d863e8113)) (q (w 0x5442a481ee812f 0x24940e080e5046e 0xedc193828f10c6 0x163c2f586b708ea) (w 0xe8c04b83eb0032 0x44c01e82f304ae 0x1b1c355863d0d72 0x1a404280890766)))) (q (q (q (w 0x216c0aa4097905e 0x255a04cc209019e 0xb6c17083090366 0x26e179865f0f7a) (w 0x7042a480e5046d 0x2fcc0a881ef00b6 0x11d41db8327051e 0xbcc01e83b310ae)) (q (w 0x24c01440bd84ae 0x14443987a50cce 0x1c006823d031a 0x1da06ec1c902f6) (w 0x25c06e83eb08f2 0x1de03480850766 0x28c0548bd912a9 0xd34293892110a6))) (q (q (w 0xc2402b81890fae 0x1ef419d8107062a 0xecc179803d0cbe 0xedc077806e80af) (w 0x2124070803d00ae 0x2240428069185e 0x1dc3ef405780ee 0x24bc02d405780ae)) (q (w 0x215c23a828f03ce 0x15c044806905e6 0x15e03b87df0226 0x26202dc3c7033a) (w 0x16bc034c2f304ae 0x1be388819d0766 0xfac0cf8bbd0da1 0x6741d9873f00de))))) (q (q (q (q (w 0x402d874704fe 0x2f9c02b86d10d6a 0x12d4535400180ae 0x16e000805784d6) (w 0x425a87c708f5 0xe9401e82fa80df 0x263c0ed40778746 0xf4179818f04f6)) (q (w 0x1bc042c4b5049e 0x59a02dc05b0002 0xdc423c83eb00a2 0x1b043a083b30ef6) (w 0xfaa028c05b0002 0x2c14028406f830a 0xd1402840898002 0x78c03c825c812f))) (q (q (w 0xa4412838f031a 0x1c8203cc17b13f6 0xfaa04cc27f078e 0x99c049819f00f2) (w 0x155c3c8854b0f42 0x2ed438c80990556 0x44c04b86b10552 0x16c04483b30002)) (q (w 0x1440798001155e 0xa040ec809a80a3 0x1b04620803d05e6 0x22602d83b280f3) (w 0x1e204bc1b70079 0x402d80510f8e 0x12e404d82fa8133 0x1e450e80890132)))) (q (q (q (w 0x1e6028805b0002 0x1e940b680930419 0xedc1f582a304b6 0xecc417803d00d2) (w 0x2661e3878c8113 0xc204dc69504fe 0xbec01e83b7013e 0x224070809b0972)) (q (w 0x14402d800100f2 0x1ef42cf8a128063 0x1a41f5819f0032 0xa0420d81d90e7e) (w 0x1ad42d7803d05e6 0x4018864b0e72 0x212a018c05100b6 0xf1c61040798316))) (q (q (w 0x20cc07782a50113 0x1f7c617803d00f2 0x14402d800117ce 0xecc36c40018062) (w 0x1b4400684790063 0x402d88490d56 0x12d45e6826a8003 0x5ec00b818480a3)) (q (w 0x16e2718000802f 0x11203cc16507d5 0x24c00b409b8732 0xccc2b7852f0236) (w 0xba404d83d50612 0x194067817b01a6 0x22d445040658226 0x93a032c06507d6)))))))) (q (q (q (q (q (q (q (w 0x76c4a8859302ae 0x8b402d8001001e 0x282c0ab814e8137 0x26a04fc951001e) (w 0x248204dc051096a 0x3c08a809f0382 0x26c1d58000801f 0x1e3413f80648137)) (q (w 0x76c4ad80bf09b2 0x1b14384826b049e 0x13643c64065896a 0xfac45a88a104fe) (w 0x12d4362806502ca 0x16c000809b03b6 0x19600083ab06de 0x4445809f049d))) (q (q (w 0xeac032805b03b6 0x41d5822d0002 0x16e19589e48003 0x982032c3dd0199) (w 0x71c087409b8002 0x2e40bc8a970472 0x26604d80988147 0x264307809b078d)) (q (w 0x8241f540998002 0x26e04d83aa8153 0x264362889d0e89 0x109407081708173) (w 0x2fc2f68424817f 0x26600080990172 0x2e651282690671 0xca04cc09b0131)))) (q (q (q (w 0x8d411c81c702ea 0x404c80828067 0x266008822c8003 0x26e00880c101fd) (w 0x17bc1e38c230d51 0x1a5c34980ed0d42 0x4404c83b30136 0x2fe04c83aa8137)) (q (w 0x1254095409b8136 0x22ea066c65b07be 0x298a067c1eb0136 0x1a62067c0cf0136) (w 0x33c06ec01102b6 0x55403d409b8136 0xc241f5879b1392 0xd34105818908f2))) (q (q (w 0xecc49086970d42 0x24c17382f30756 0x1a2c34880990136 0xf6c044407b8022) (w 0xf41d18011081e 0x22606a80888127 0xa3402e85ef0d42 0x209c2c28093018a)) (q (w 0x149c3c8881110a6 0x1f7c1d586970f42 0x1a4404c809b00f6 0x2a9203dc0110d16) (w 0x209c04440938976 0x4e4293881110a6 0x31403e83b717ae 0x25c0ec810b0126))))) (q (q (q (q (w 0x12ec5f380c10e12 0xf403d81130022 0x26c04c80bf05ce 0x1ee1688011185e) (w 0x164121813b13d5 0x20041aa803b1002 0x4a414b8a0c8077 0xe5a03ec3b10022)) (q (w 0x8641d9408980f6 0x4a4144829c8127 0x25e008807b0c2a 0x17bc2c7850f13b1) (w 0xa741d183d90bd6 0x4a434b868b012e 0x25e008807b0c2a 0x1aa404b804f1455))) (q (q (w 0xfac10c85bb078e 0x1a6404981210076 0x2fc008807b0c2a 0x1f43ef403b8112) (w 0x2fc01d8099009f 0x1ec00880890c2a 0x1e6201dc08901ba 0x1cf203ec3a3007a)) (q (w 0x3ec0dc409381aa 0x67c1f581e90022 0x1f41d44097832e 0x26e004841680fb) (w 0x1e0430286110e7d 0x3160d583ea8183 0xfaa029c05307d5 0x6a41f540cf83be)))) (q (q (q (w 0x3860bd83ea81bb 0xfaa026c04d07d5 0x724444405980b2 0x3be0e4892481c7) (w 0xfaa078c8c507d5 0x72450640f39402 0x3fe55d83ea81f7 0xfaa082c18d07d5)) (q (w 0x2cfc1f5410b959a 0x4461e983ea821f 0x1ca089c1c90fcd 0x7240c140738392) (w 0x4660a183ea822b 0xfaa08dc17d07d5 0xb41f540138026 0x47641283ea805b))) (q (q (w 0xfaa090c1c90521 0x7241d74123849a 0x4ae1aa83ea8253 0xfaa09cc3f307d5) (w 0xd41f5413b951a 0x1e00383ea806b 0xfaa075c0eb07d5 0x1ac1f541438386)) (q (w 0x6e00d83ea80d7 0xfaa0a2ca4507d5 0x12c1f540298052 0x2f60e480bc8097) (w 0xfaa00bc01707d5 0x1a41f540338066 0x28e05183ea80d3 0x1a840a6c22d0765)))))) (q (q (q (q (q (w 0xf1a0a8c0890022 0x25aa0aac011045a 0x162c5168b8902e6 0xc2c2a885190afe) (w 0x301404b808f04ce 0xa1409985c90d36 0x4bc2f780db07ca 0x54435480c70d46)) (q (w 0x1ec30a86990076 0x23e04480110d16 0x25e1d1803d0fbd 0x16142c3850f05bd) (w 0x23c04b896b0b1e 0x55435480bf0d2e 0x4bc2f786990d16 0x22403d86150076))) (q (q (w 0x1a6434081510022 0x23201dc0110112 0x13a046c0db07be 0x1a9c25a82d10756) (w 0x224008807b0c2a 0x13c04d87de809f 0x4dc35384b50756 0x4403d80890c2a)) (q (w 0x124c066403b8076 0x1ee14b8120809f 0x22601d8001072d 0x2fd2047c12702c5) (w 0x1ba04bc03b0002 0x16411680bf8246 0x31e06b8097812e 0x31c0ed80790459)))) (q (q (q (w 0x44ee40c781ae 0x66c34b40cd8076 0x31c34583c70756 0x52a091c0890076) (w 0x4ce150812f82d6 0x33402c812301c2 0x31e06b80c70766 0x33a00dc01b01e1)) (q (w 0x21ea066c059025e 0x11ac15f40cf8002 0xf1c34b86a907be 0x17bc60280d78756) (w 0x1a2c35180ed0d42 0x31c044803b0d1a 0xec06740f18716 0x2dc1b580ea819f))) (q (q (w 0x98406787d502fe 0x2a61c580f10152 0x1a5c354835105e9 0xbec1d984e309ae) (w 0x1a4434580a900ba 0x22406380ed0bde 0x1a8411680d681d7 0x1a8c07685ef01d6)) (q (w 0x22401d868d0d16 0x441840d7818e 0x21c4063805d0076 0x31e05480d701c2) (w 0x2a40638059017d 0x76c03c40bf81ae 0x24413f803680f3 0x18bc03c83c70c6a))))) (q (q (q (q (w 0xec00086330c2e 0x2fc05480d7001a 0x35c07080bf019a 0x430a40378152) (w 0x1a7a048c0890076 0xeac1a040a98112 0x2a41e386a90bda 0x224345803b0d1a)) (q (w 0x3cc0b5801a8153 0x185409580590b76 0x6e0a680890152 0x1a3434c807712f5) (w 0x1a9c354868b0076 0xc240da40778112 0x1dc07683390bde 0xeac1e386970d52))) (q (q (w 0x6c116809100b2 0x22401d868d0d16 0xec00085288037 0xf1c1d980b880ef) (w 0x9840678059006e 0x1b2048c097006f 0x6c070809103b6 0x1a4418406d806e)) (q (w 0x1b401d80010766 0x4ca034c0370036 0x3841d9806900b2 0x6e00d803700da) (w 0xaa01bc03b0105 0x32c4f2402b814a 0xa7449880d301ce 0x1f540cf817f016e)))) (q (q (q (w 0x9840678089084a 0xe2c3f08037002a 0xc7c04a40378036 0x4b40988107004e) (w 0x8bc50283ab0206 0x15413788b90faa 0xdc00180050166 0x1f841c580cf04c2)) (q (w 0x315c1be820c8007 0x20c4179803d01de 0x9e30a8633096a 0xf1c31a8ac10379) (w 0x185425a8831001e 0x185c30c861d0c66 0x22401d80010006 0x20c400780bc806f))) (q (q (w 0x9c01b8625096a 0x22430a80030036 0xec000861d0c66 0x12410d808a801f) (w 0x18c0a3854904ba 0x5dc092898f0192 0xbc022808100fe 0xf405b8921042e)) (q (w 0xc26b803b05e6 0x582013c4e3001e 0x9c12740378786 0x1f7a013c14d0766) (w 0xc00d822d00f6 0x27e43094045801e 0xbc040835b00fe 0x63c4ad809f0742))))))) (q (q (q (q (q (q (w 0x1c24179803d016e 0x9c0ed84b5049e 0xbe00780450006 0x85c42b80551075) (w 0xda01ec0b70292 0x203c10040378462 0xe2403e80371826 0x3c00184350036)) (q (w 0x20842d7897b0972 0x12e436f83c70756 0xf417d882b105e 0xec0138045005e) (w 0xf2013c00f0006 0x15414b80fb0766 0x12d425c82fb10ae 0xbe00780030036))) (q (q (w 0xc02e824f0765 0xde0178709004e 0xf1c01e88a31041 0xa540b44045810a) (w 0x256c04f81270c16 0x12638481db049e 0x8a441081270141 0x1241e3803d0756)) (q (w 0x1c2401b8c0f008a 0xbc36286a70dbe 0x6c044803b004e 0x44a001c00f0006) (w 0xd3c5d1400f8f72 0x30408b867b09e2 0xc45d401b8e7e 0xc19686b0804f)))) (q (q (q (w 0xec3588bd100b6 0x14c051402f8006 0x14c0268152806f 0x2dc01ec06f023a) (w 0x40018a50808b 0xec52a40498076 0x2cc0a2404d8006 0x4c41dc813901a2)) (q (w 0x344081813a80a7 0x19a02cc38706ae 0x2ebc3c3405b8006 0x1a5c04686a880bb) (w 0xeac1e3827d0d42 0x1a4c11685ef0766 0xec346868b01da 0x642031c0030112))) (q (q (w 0x138c05b827d052a 0x1e412786c50c16 0x14c02d800d096a 0x109a033c0270092) (w 0x19c035803d016e 0x16c013800300c6 0x11462040638092 0x12403186a30086)) (q (w 0x10e02d80270112 0x1a5c5b280db13c9 0x17bc1d583b304fa 0x1a3434580ed045a) (w 0x9aa022c0890076 0xecc031c003068a 0x152c0b6810080cf 0x26ac06d855710a2))))) (q (q (q (q (w 0x1a6302873f04fa 0x110a017c345005d 0x18dc55f823b03c6 0x11c08f801f003a) (w 0xbc09881f9022a 0x16c01383ab016e 0x1340318067084e 0x10c0138003008a)) (q (w 0x9fc02e401d8092 0xecc60e88a1007e 0x7436d86c108f6 0x9c01d80430092) (w 0x187425c8356803b 0xec00fc0010e12 0x76044801d0d22 0xc30f80e9165d))) (q (q (w 0x46a013c03b0002 0x2b5c085815301ca 0x47400b80ff0572 0xc055802900de) (w 0x22430a80e1003a 0x75400582a0802f 0x71c5d5821d0222 0x20c407f80df0052)) (q (w 0xf1c1d5804b12fe 0x189403b8ad7000e 0x7407080270686 0x22430a80030c3e) (w 0x2e01d8001019e 0xbf41568ad9001d 0x1864319800b004e 0x20c2005c03b0002)))) (q (q (q (w 0xec00080cf002e 0x18941d5809a801f 0x50425a88310686 0x3c001861f0c66) (w 0x3e01d80010016 0x18cc25a85391679 0x185c30c85e904fa 0x2c007803b0002)) (q (w 0xec0018a588003 0xec006868c8017 0x2243ed400f8112 0xc10a40178006) (w 0xec1b740278332 0xfe13c8000805f 0x43c014810504b9 0x98412784e3016e))) (q (q (w 0x9c086822d0076 0x138c60740298002 0xfc305827d1142 0xbc25a86c50052) (w 0x2dc1274029804e 0x182c13e8191005f 0x1b7c1308053052a 0x8b401d84b50d8a)) (q (w 0xfe00080270052 0xae01582a30559 0x409880af049d 0x135c3c64027804e) (w 0x9f4450804f181e 0x1b7c3a280270c16 0xec01f84b50d8a 0xd0c06140278052)))))) (q (q (q (q (q (w 0xdc06840298006 0x405b80270286 0xa60148bec806f 0x180a01fc0270755) (w 0x152c41384b70126 0x15fc2ab8559164e 0x8f40fb87ef057e 0x464234803301a6)) (q (w 0x5402c81a5005a 0x109406580b7015a 0xf1c084803b0106 0xc004809b0262) (w 0xfc01380010766 0x1f8400e80290faa 0x26c09880cb0a72 0x20c21287d5007e))) (q (q (w 0xec01483b3002a 0x2601380010006 0xc03580370301 0x5c0008009004e) (w 0x157c454802a802b 0x1c8413f80868053 0xae00186b10e3e 0x2e843a7402d8686)) (q (w 0xecc01686b70eae 0x9c1e380150016 0x25a4631400b807e 0x2dc2d7882f0752) (w 0x3401e81cf014a 0x36000802700d6 0x1b3436881630061 0x9c001803b0d56)))) (q (q (q (w 0xb601383b2802b 0xc636284cd0d8d 0x1d1c15d82f100c9 0xa5409440338c1a) (w 0xc401984cd0e8a 0x5401680410056 0x2c04e85a7001a 0xec00b83c7007e)) (q (w 0x2e00480270006 0x15641ef80610175 0xf1c15786a90aae 0x36c15a841704da) (w 0x9f401f869708b6 0x1a2c34980ed0bde 0xc044803b0d1a 0x3600580270002))) (q (q (w 0x3c368808f0db1 0xc01d86ab0d9a 0xecc1e3897f0756 0x9c004801d0016) (w 0x25fc093400f8002 0x9c00083b3078e 0x56004800b003a 0x209c25c80d50035)) (q (w 0x20bc631854b1016 0x156417d88210b5e 0xf415780b70aae 0x224003806b047a) (w 0x27400783ab0766 0x2401383c7002a 0xec000800d003a 0x36419082d2800f))))) (q (q (q (q (w 0x16f422c8023078a 0x2284255813f0b02 0xa8c508830d0052 0x17c435f86c70536) (w 0x1ae436286b10d6a 0x5404e800f0766 0xe1c003803b078e 0xc04d8135016e)) (q (w 0x4013800d0756 0x14e403440098016 0xeac1d980b70012 0xf1c00a809d001e) (w 0xec000800d004e 0xf7c0944001800e 0x20bc63184b901b6 0xbec5da88210b5e))) (q (q (w 0x5404e80070002 0xec1e383b30756 0x1a42000c0270006 0xec0448001003e) (w 0x2001c4db0003 0x314000400789ca 0x2e13880008013 0x2006c0fd0001)) (q (w 0x3d4000400f81f2 0x5e2738000802b 0x200dc3bf0001 0x374000401d82b2) (w 0x8e0b78000803f 0x2013c8ff0001 0x8400040298072 0xae03980008043)))) (q (q (q (w 0x2016c3790001 0x1d40004031806a 0xd60e580008067 0x6a000c15d0001) (w 0x8b400d403784c2 0xe3c03884988073 0xe400080e10566 0x4c1274001806e)) (q (w 0x7c0ed89290052 0x40708009003a 0xc2000c0370072 0xe400082a1096a) (w 0x82000c01b006e 0x260588027056e 0x46116801106dd 0xba40118bbb088d))) (q (q (w 0x642b780090666 0x1da43bf8745061a 0x4425a824f0cc2 0x4003801703b6) (w 0x14a4130826b045a 0xbcc0778a0a8023 0x400381db049e 0x4f2008c2610022)) (q (w 0x2a6409e401385f2 0x1600b8005016a 0x14400080fb1809 0x663ef800703b6) (w 0x6402a889504dd 0x4200cc0510022 0xb200ec019005e 0x8ec0a780010012))))))))) (q (q (q (q (w 0x741278931006a 0xdec02880190022 0x2600880510032 0x3c05b80130539) (w 0x93c1138015001a 0x4e11680110012 0x4f4012800b0475 0x89c007829d001a)) (q (w 0x44005c0b7002a 0x4c12c822d0012 0x76c0908c048013 0xa2006c001000e) (w 0x24a411d82390a92 0xa1c428826102da 0x15c25a878d0c16 0x2dc01680330006))) (q (q (w 0x1c116824f03b6 0xe00080110012 0xc9a006c7df001a 0x840c7854901c6) (w 0x2dc498883b0056 0x5c00881db0002 0x1c001800d049e 0x4002824e8003)) (q (w 0x29c09240018022 0x4400083d1026a 0x93a000c0990012 0x44000822d0016) (w 0xe16680018036 0x6a002c4bd0035 0x17c0004007897e 0x3dc25a801a8013)))) (w 0x1c00080090dd2 0x143de86f88013 0x400180090dd2 0xe)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  intro h6 h7 h8 h16 h24 h59 h95 h124 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u123 := (R u59 Z3018 59)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2577180 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1273,Z2376,Z3954⟩,⟨(R u65 Z452 65),Z1507,Z2859,Z4029⟩,⟨Z668,(R u98 Z1827 98),Z3318,Z4096⟩,⟨Z964,(R u98 Z2161 98),Z3741,Z4161⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1331 82),Z2537,Z3970⟩,⟨Z541,Z1551,(R u125 Z2957 125),Z4045⟩,⟨Z752,Z1905,Z3456,Z4113⟩,⟨Z1043,(R (R Z2222 u111 111) u123 123),Z3817,Z1043⟩⟩,⟨⟨Z244,Z1401,(R (R Z2642 u119 119) u123 123),Z3988⟩,⟨Z564,Z1659,(R u63 (R u59 Z3031 59) 63),Z4061⟩,⟨(R Z824 u72 72),(R u40 Z2019 40),Z3543,Z4129⟩,⟨(R u82 Z1115 82),(R Z2275 u124 124),Z3918,(R u82 Z1115 82)⟩⟩,⟨⟨(R Z350 u72 72),Z1455,(R u125 Z2731 125),(R Z4013 u124 124)⟩,⟨Z634,(R u98 Z1739 98),(R u127 (R u125 Z3163 125) 127),Z4078⟩,⟨(R u82 Z907 82),Z2106,Z3620,Z4145⟩,⟨Z1210,Z2341,Z3936,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1286,Z2380,Z3958⟩,⟨Z486,Z1527,(R (R Z2907 u119 119) u128 128),Z4033⟩,⟨(R (R Z695 u6 6) u16 16),Z1852,Z3331,(R Z4100 u124 124)⟩,⟨(R u18 Z972 18),(R u59 Z2173 59),Z3761,(R Z4165 u124 124)⟩⟩,⟨⟨(R u8 (R u4 Z146 4) 8),(R u59 Z1345 59),(R u34 (R u18 Z2560 18) 34),Z3974⟩,⟨Z547,(R (R (R Z1629 u16 16) u31 31) u64 64),Z2966,Z4049⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1938 98),Z3463,Z4117⟩,⟨Z1063,Z2233,Z3830,Z1063⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1412,Z2652,Z3996⟩,⟨Z610,(R u34 (R u1 Z1669 1) 34),(R u59 Z3073 59),Z4065⟩,⟨(R u18 (R u1 Z833 1) 18),(R u40 (R u8 Z2027 8) 40),Z3561,Z4133⟩,⟨Z1129,(R (R Z2300 u47 47) u61 61),Z3923,Z1129⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z1473 u31 31) u61 61),Z2753,Z4017⟩,⟨Z647,Z1746,(R u125 Z3175 125),Z4082⟩,⟨(R u82 Z914 82),Z2116,Z3651,(R Z4149 u124 124)⟩,⟨Z1217,Z2357,Z3940,Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z1299 18),Z2474,Z3962⟩,⟨(R Z510 u66 66),Z1534,Z2912,Z4037⟩,⟨Z723,Z1880,Z3341,Z4104⟩,⟨(R u82 Z1007 82),(R Z2192 u47 47),Z3765,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1381,(R u98 (R u82 Z2586 82) 98),Z3978⟩,⟨Z554,Z1643,(R Z3013 u124 124),Z4053⟩,⟨Z807,Z1958,Z3488,Z4121⟩,⟨Z1075,Z2250,Z3866,Z1075⟩⟩,⟨⟨Z342,Z1425,Z2680,Z4003⟩,⟨(R Z616 u68 68),(R u98 (R u65 Z1695 65) 98),(R u59 Z3080 59),Z4069⟩,⟨(R u82 (R u65 Z862 65) 82),Z2076,Z3595,Z4137⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),Z2309,Z3928,(R (R (R Z1155 u7 7) u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z426 1),(R u125 Z1492 125),Z2779,Z4021⟩,⟨Z653,Z1781,(R (R Z3200 u61 61) u64 64),Z4086⟩,⟨Z936,(R u34 Z2126 34),Z3697,Z4153⟩,⟨(R Z1231 u72 72),Z2364,Z3945,(R Z1231 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1323 82),(R (R (R Z2486 u104 104) u111 111) u128 128),Z3966⟩,⟨Z518,Z1541,(R u59 Z2928 59),Z4041⟩,⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),Z1894,Z3434,Z4109⟩,⟨Z1025,Z2211,Z3803,Z1025⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1392 u95 95) u123 123),Z2623,Z3982⟩,⟨Z558,(R (R Z1654 u95 95) u128 128),(R u63 (R u59 Z3024 59) 63),Z4057⟩,⟨Z815,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3536,Z4125⟩,⟨(R u82 Z1108 82),Z2258,Z3877,(R u82 Z1108 82)⟩⟩,⟨⟨Z346,(R Z1443 u124 124),Z2710,Z4008⟩,⟨Z625,(R u98 Z1732 98),(R u127 (R u125 Z3153 125) 127),Z4074⟩,⟨(R u82 Z901 82),Z2093,Z3615,Z4141⟩,⟨(R (R Z1177 u95 95) u119 119),Z2330,Z3932,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z446 65),Z1501,Z2794,Z4025⟩,⟨Z658,Z1792,(R u125 Z3212 125),Z4092⟩,⟨Z960,(R u98 Z2154 98),Z3733,Z4157⟩,⟨Z1259,Z2370,Z3949,Z1259⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1274,Z2377,Z3955⟩,⟨Z459,Z1509,(R (R (R Z2881 u24 24) u55 55) u64 64),Z4030⟩,⟨Z669,(R u98 Z1828 98),Z3325,Z4097⟩,⟨Z966,(R u98 Z2163 98),Z3756,Z4162⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1332 82),Z2539,Z3971⟩,⟨Z542,Z1606,Z2958,Z4046⟩,⟨Z755,(R u40 (R u34 Z1906 34) 40),Z3458,Z4114⟩,⟨Z1051,Z2223,Z3823,Z1051⟩⟩,⟨⟨Z281,Z1404,(R Z2644 u123 123),Z3991⟩,⟨Z565,(R u34 (R u1 Z1663 1) 34),(R u63 (R u59 Z3035 59) 63),Z4062⟩,⟨(R Z825 u72 72),(R u40 (R u8 Z2020 8) 40),Z3553,Z4130⟩,⟨(R u82 Z1120 82),Z2285,Z3919,(R u82 Z1120 82)⟩⟩,⟨⟨(R Z351 u72 72),(R (R Z1469 u31 31) u61 61),Z2733,(R Z4014 u124 124)⟩,⟨Z637,(R u98 Z1740 98),(R u127 (R u125 Z3164 125) 127),Z4079⟩,⟨(R u82 Z909 82),Z2112,Z3632,Z4146⟩,⟨Z1212,Z2343,Z3937,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1288,Z2435,(R Z3959 u124 124)⟩,⟨Z491,Z1528,(R (R Z2908 u104 104) u119 119),Z4034⟩,⟨Z718,Z1860,Z3335,Z4101⟩,⟨(R u82 Z997 82),(R u59 Z2180 59),Z3762,Z4166⟩⟩,⟨⟨Z194,Z1369,(R u34 (R u18 Z2561 18) 34),Z3975⟩,⟨Z548,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z2977,Z4050⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1948 98),Z3464,Z4118⟩,⟨Z1064,Z2235,Z3832,Z1064⟩⟩,⟨⟨(R (R Z299 u66 66) u72 72),Z1413,Z2654,Z3997⟩,⟨(R Z612 u68 68),(R u98 (R u65 Z1689 65) 98),(R u59 Z3074 59),Z4066⟩,⟨(R u18 (R u1 Z838 1) 18),(R u40 (R u8 Z2031 8) 40),Z3589,Z4134⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),(R (R Z2302 u47 47) u61 61),Z3924,(R (R (R Z1151 u24 24) u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z417 1),(R u125 Z1480 125),Z2755,Z4018⟩,⟨Z648,(R Z1770 u36 36),Z3197,Z4083⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z2119 34),Z3680,(R Z4150 u124 124)⟩,⟨Z1223,Z2358,Z3942,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u82 Z1316 82),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3963⟩,⟨Z512,Z1538,(R u59 Z2915 59),Z4038⟩,⟨Z724,Z1881,Z3403,Z4105⟩,⟨(R u82 Z1009 82),Z2198,Z3771,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1389 u95 95) u123 123),(R u98 (R u82 Z2587 82) 98),(R Z3979 u124 124)⟩,⟨Z555,Z1644,(R Z3017 u124 124),Z4054⟩,⟨Z809,(R (R (R Z1984 u7 7) u47 47) u55 55),Z3495,(R Z4122 u124 124)⟩,⟨(R u18 Z1081 18),Z2253,Z3873,(R u18 Z1081 18)⟩⟩,⟨⟨Z343,Z1426,(R Z2697 u124 124),Z4005⟩,⟨Z618,(R (R u34 (R Z1729 u2 2) 34) u36 36),(R u59 Z3081 59),Z4070⟩,⟨(R u82 (R u65 Z864 65) 82),Z2083,Z3596,Z4138⟩,⟨Z1158,(R u125 Z2321 125),Z3929,Z1158⟩⟩,⟨⟨Z429,(R u125 Z1493 125),Z2781,Z4022⟩,⟨Z654,Z1789,(R (R Z3201 u61 61) u64 64),Z4089⟩,⟨Z941,(R u98 Z2145 98),Z3704,Z4154⟩,⟨(R Z1234 u72 72),Z2367,Z3946,(R Z1234 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1325 82),Z2488,Z3967⟩,⟨Z519,Z1542,Z2932,Z4042⟩,⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),Z1899,Z3439,Z4110⟩,⟨Z1032,(R (R Z2217 u111 111) u123 123),Z3806,Z1032⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1393 u95 95) u123 123),Z2630,Z3984⟩,⟨Z559,(R (R Z1655 u95 95) u128 128),(R u63 (R u59 Z3025 59) 63),Z4058⟩,⟨Z816,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3538,Z4126⟩,⟨(R u82 Z1109 82),Z2267,Z3878,(R u82 Z1109 82)⟩⟩,⟨⟨(R Z347 u72 72),(R Z1445 u124 124),(R (R Z2722 u55 55) u61 61),Z4010⟩,⟨Z628,(R u98 Z1735 98),(R u127 (R u125 Z3154 125) 127),Z4075⟩,⟨(R u82 Z902 82),Z2094,Z3617,Z4142⟩,⟨(R (R Z1179 u95 95) u119 119),Z2332,Z3933,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z447 65),Z1502,Z2795,Z4026⟩,⟨Z659,Z1794,Z3222,Z4093⟩,⟨Z961,(R u98 Z2157 98),Z3735,Z4158⟩,⟨Z1262,Z2371,Z3950,Z1262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1277,Z2378,Z3956⟩,⟨Z460,Z1510,Z2898,Z4031⟩,⟨Z670,(R u98 Z1839 98),Z3327,Z4098⟩,⟨Z967,Z2166,Z3758,(R Z4163 u124 124)⟩⟩,⟨⟨(R u65 Z130 65),Z1337,Z2541,Z3972⟩,⟨Z544,(R (R (R Z1627 u16 16) u24 24) u31 31),(R Z2962 u123 123),Z4047⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1936 98),Z3460,Z4115⟩,⟨Z1052,Z2229,Z3826,Z1052⟩⟩,⟨⟨Z282,Z1406,(R (R Z2645 u119 119) u123 123),Z3992⟩,⟨(R u4 Z567 4),(R u34 (R u1 Z1666 1) 34),(R u63 (R u59 Z3036 59) 63),(R Z4063 u124 124)⟩,⟨(R Z828 u72 72),(R u40 (R u8 Z2021 8) 40),Z3559,(R Z4131 u124 124)⟩,⟨(R u82 Z1121 82),(R (R Z2297 u47 47) u61 61),Z3921,(R u82 Z1121 82)⟩⟩,⟨⟨Z406,(R (R Z1470 u31 31) u61 61),(R u125 Z2743 125),Z4015⟩,⟨Z645,(R u98 Z1742 98),(R u127 (R u125 Z3165 125) 127),Z4080⟩,⟨(R u82 Z910 82),Z2114,Z3639,Z4147⟩,⟨Z1213,Z2345,(R Z3938 u124 124),Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u18 Z1293 18),(R u40 Z2446 40),Z3960⟩,⟨(R Z507 u66 66),Z1529,(R (R (R Z2909 u104 104) u119 119) u128 128),Z4035⟩,⟨Z721,Z1866,Z3337,Z4102⟩,⟨(R u82 Z998 82),(R u59 Z2184 59),Z3763,(R Z4167 u124 124)⟩⟩,⟨⟨(R u1 Z211 1),Z1370,(R u98 (R u82 Z2577 82) 98),Z3976⟩,⟨Z550,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z2978,Z4051⟩,⟨Z804,(R u98 Z1949 98),Z3465,Z4119⟩,⟨Z1071,Z2236,Z3849,Z1071⟩⟩,⟨⟨Z340,Z1421,Z2665,Z3998⟩,⟨Z614,(R u98 (R u65 Z1692 65) 98),(R u59 Z3075 59),Z4067⟩,⟨(R u18 (R u1 Z840 1) 18),Z2064,Z3591,Z4135⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),Z2307,Z3925,(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z420 1),(R u125 Z1482 125),Z2767,Z4019⟩,⟨Z650,Z1777,(R (R Z3198 u61 61) u64 64),Z4084⟩,⟨Z917,(R u34 Z2122 34),Z3684,Z4151⟩,⟨Z1226,Z2359,Z3943,Z1226⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u82 Z1319 82),(R (R Z2484 u111 111) u128 128),Z3964⟩,⟨Z513,Z1539,(R u59 Z2916 59),Z4039⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),Z1882,Z3422,Z4107⟩,⟨(R u82 Z1011 82),Z2200,Z3774,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1390 u95 95) u123 123),Z2594,Z3980⟩,⟨Z556,Z1646,(R u63 (R u59 Z3019 59) 63),Z4055⟩,⟨Z810,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3496,Z4123⟩,⟨(R u82 Z1103 82),Z2254,Z3874,(R u82 Z1103 82)⟩⟩,⟨⟨Z344,Z1428,(R Z2699 u124 124),Z4006⟩,⟨Z621,(R u98 Z1730 98),(R u127 (R u125 Z3151 125) 127),Z4072⟩,⟨(R u82 (R u65 Z866 65) 82),Z2088,Z3613,(R Z4139 u124 124)⟩,⟨Z1161,(R Z2324 u111 111),Z3930,Z1161⟩⟩,⟨⟨(R u65 Z440 65),(R Z1494 u95 95),Z2782,Z4023⟩,⟨Z656,Z1790,(R u125 Z3208 125),Z4090⟩,⟨Z948,(R u98 Z2148 98),Z3716,Z4155⟩,⟨Z1235,Z2368,Z3947,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1328 82),Z2512,Z3968⟩,⟨Z536,Z1549,(R u125 Z2955 125),Z4043⟩,⟨(R (R (R Z750 u7 7) u31 31) u47 47),Z1901,Z3451,Z4111⟩,⟨Z1037,(R (R Z2219 u111 111) u123 123),Z3808,Z1037⟩⟩,⟨⟨(R u65 Z238 65),Z1394,Z2636,Z3985⟩,⟨Z560,(R (R Z1656 u95 95) u128 128),(R u63 (R u59 Z3029 59) 63),Z4059⟩,⟨Z819,(R (R Z2010 u111 111) u119 119),Z3540,Z4127⟩,⟨(R u82 Z1113 82),(R Z2270 u124 124),Z3879,(R u82 Z1113 82)⟩⟩,⟨⟨(R Z348 u72 72),(R Z1446 u124 124),(R (R Z2724 u55 55) u61 61),Z4011⟩,⟨Z630,(R u98 Z1736 98),(R u127 (R u125 Z3161 125) 127),Z4076⟩,⟨(R u82 Z903 82),Z2102,Z3618,Z4143⟩,⟨(R (R Z1180 u95 95) u119 119),Z2333,Z3934,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z449 65),Z1503,Z2800,Z4027⟩,⟨Z660,Z1795,(R Z3229 u128 128),Z4094⟩,⟨Z962,(R u98 Z2158 98),Z3738,Z4159⟩,⟨Z1264,Z2374,Z3951,Z1264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1282,Z2379,Z3957⟩,⟨Z472,Z1516,(R (R (R Z2906 u104 104) u119 119) u128 128),(R Z4032 u124 124)⟩,⟨(R Z694 u16 16),(R (R Z1850 u68 68) u104 104),Z3328,(R Z4099 u124 124)⟩,⟨Z970,Z2170,Z3759,Z4164⟩⟩,⟨⟨(R Z139 u68 68),Z1341,(R u34 (R u18 Z2551 18) 34),Z3973⟩,⟨Z545,(R (R (R Z1628 u24 24) u31 31) u64 64),Z2965,(R Z4048 u124 124)⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1937 98),Z3462,Z4116⟩,⟨Z1053,Z2230,Z3829,Z1053⟩⟩,⟨⟨(R (R Z295 u66 66) u72 72),Z1411,(R (R Z2646 u119 119) u123 123),Z3994⟩,⟨(R Z588 u16 16),(R u34 (R u1 Z1668 1) 34),(R u63 (R u59 Z3037 59) 63),Z4064⟩,⟨(R Z829 u72 72),(R u40 (R u8 Z2026 8) 40),Z3560,Z4132⟩,⟨Z1126,(R (R Z2299 u47 47) u61 61),Z3922,Z1126⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z1471 u31 31) u61 61),(R u125 Z2744 125),Z4016⟩,⟨Z646,(R u98 (R Z1745 u66 66) 98),(R u127 (R u125 Z3166 125) 127),Z4081⟩,⟨(R u82 Z912 82),Z2115,Z3641,Z4148⟩,⟨Z1215,Z2356,Z3939,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u18 Z1297 18),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3961⟩,⟨(R Z509 u66 66),Z1532,(R (R (R Z2910 u104 104) u119 119) u128 128),Z4036⟩,⟨Z722,Z1868,Z3339,Z4103⟩,⟨(R u82 Z1000 82),(R u59 Z2186 59),Z3764,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1375,(R u98 (R u82 Z2583 82) 98),Z3977⟩,⟨Z551,(R (R (R Z1632 u16 16) u24 24) u64 64),Z2989,Z4052⟩,⟨Z806,(R u98 Z1950 98),Z3467,Z4120⟩,⟨Z1074,Z2242,Z3861,Z1074⟩⟩,⟨⟨Z341,Z1423,Z2679,Z4000⟩,⟨(R Z615 u68 68),(R u98 (R u65 Z1694 65) 98),(R u59 Z3079 59),Z4068⟩,⟨(R u82 (R u65 Z859 65) 82),Z2065,Z3594,Z4136⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),(R u125 Z2308 125),Z3927,(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z421 1),Z1490,Z2768,Z4020⟩,⟨Z652,Z1780,(R (R Z3199 u61 61) u64 64),Z4085⟩,⟨Z924,(R u34 Z2125 34),Z3688,Z4152⟩,⟨(R Z1229 u72 72),Z2362,Z3944,(R Z1229 u72 72)⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1322 82),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3965⟩,⟨Z517,Z1540,Z2922,Z4040⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1893,Z3432,Z4108⟩,⟨Z1023,Z2205,Z3801,Z1023⟩⟩,⟨⟨(R u65 Z232 65),(R Z1391 u123 123),(R u59 Z2596 59),Z3981⟩,⟨Z557,Z1649,(R u63 (R u59 Z3023 59) 63),Z4056⟩,⟨Z813,(R (R Z2006 u104 104) u111 111),Z3505,Z4124⟩,⟨(R u82 Z1107 82),Z2256,Z3875,(R u82 Z1107 82)⟩⟩,⟨⟨Z345,Z1432,Z2700,Z4007⟩,⟨Z622,(R u98 Z1731 98),(R u127 (R u125 Z3152 125) 127),Z4073⟩,⟨(R u18 (R Z900 u2 2) 18),Z2091,Z3614,Z4140⟩,⟨Z1167,Z2329,Z3931,Z1167⟩⟩,⟨⟨(R u65 Z443 65),Z1500,Z2783,Z4024⟩,⟨Z657,Z1791,(R u125 Z3211 125),Z4091⟩,⟨Z952,(R u98 Z2152 98),Z3724,(R Z4156 u124 124)⟩,⟨Z1254,Z2369,Z3948,Z1254⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u82 Z1329 82),Z2525,Z3969⟩,⟨Z539,Z1550,(R u125 Z2956 125),Z4044⟩,⟨Z751,Z1903,Z3452,(R Z4112 u124 124)⟩,⟨Z1038,(R (R Z2221 u111 111) u123 123),Z3809,Z1038⟩⟩,⟨⟨(R u65 Z239 65),Z1400,(R (R Z2641 u119 119) u123 123),Z3986⟩,⟨Z562,(R (R Z1657 u95 95) u128 128),(R u63 (R u59 Z3030 59) 63),Z4060⟩,⟨Z822,(R u40 (R u8 Z2015 8) 40),Z3542,Z4128⟩,⟨(R u82 Z1114 82),(R Z2273 u124 124),Z3881,(R u82 Z1114 82)⟩⟩,⟨⟨(R Z349 u72 72),Z1447,(R (R Z2726 u55 55) u61 61),Z4012⟩,⟨Z632,(R u98 Z1737 98),(R u127 (R u125 Z3162 125) 127),(R Z4077 u124 124)⟩,⟨(R u82 Z906 82),Z2103,Z3619,Z4144⟩,⟨(R (R Z1181 u95 95) u119 119),Z2339,Z3935,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z450 65),Z1504,Z2804,Z4028⟩,⟨Z667,Z1796,Z3317,Z4095⟩,⟨Z963,(R u98 Z2160 98),Z3739,(R Z4160 u124 124)⟩,⟨Z1265,Z2375,Z3952,Z1265⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
