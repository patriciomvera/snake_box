import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s2572843 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 11142112670088899674150) (lf 12470512453668838203410) (lf 3359063)) (node (lf 96216999387271) (lf 16443154581) (lf 12765570287405265141786) (lf 3506559)) (node (lf 119307280490633) (lf 4228341807) (lf 128108608430249) (lf 119307280490633)) (node (lf 127004935774343) (lf 120410416455883) (lf 208914994790492) (lf 127004935774343))) (node (node (lf 10134610055) (lf 3288719377) (lf 6241853525) (lf 3514795)) (node (lf 7674638247921714299016) (lf 100617260679318) (lf 761885) (lf 128653061865496)) (node (lf 120407060603019) (lf 1745101) (lf 129207784521898) (lf 120407060603019)) (node (lf 12416589993) (lf 6241755211) (lf 3383707) (lf 12416589993))) (node (node (lf 1138699) (lf 11289668611578937106450) (lf 12617996332616565440534) (lf 3408241)) (node (lf 12013756563) (lf 1531963) (lf 6241787937) (lf 102266258800686)) (node (lf 121508719730837) (lf 127007083520135) (lf 1990771) (lf 121508719730837)) (node (lf 96218878664843) (lf 12322848423588720623686) (lf 3522863) (lf 96218878664843))) (node (node (lf 7453250302387237781643) (lf 1482805) (lf 5973401625) (lf 3473785)) (node (lf 118207768879239) (lf 1548349) (lf 1892455) (lf 126458467762266)) (node (lf 160532187676712) (lf 15638012103) (lf 958549) (lf 160532187676712)) (node (lf 11879686315) (lf 5436465169) (lf 3178821) (lf 11879686315)))) (node (node (node (lf 9799024774) (lf 97318524510375) (lf 133605361361107) (lf 3490135)) (node (lf 113811198697607) (lf 31339772796967) (lf 990912328639266970) (lf 100065222246416)) (node (lf 7969714099905612644488) (lf 12685025441) (lf 1925227) (lf 7969714099905612644488)) (node (lf 127005875298439) (lf 120410282221707) (lf 778303) (lf 127005875298439))) (node (node (lf 13355901063) (lf 97318524526737) (lf 14295916693) (lf 3359079)) (node (lf 1812127763) (lf 3825655849) (lf 121510666338460) (lf 113260167282716)) (node (lf 837755303000948874) (lf 56630151028807) (lf 893005) (lf 837755303000948874)) (node (lf 15637881001) (lf 15906480331) (lf 3178789) (lf 15637881001))) (node (node (lf 5033517067) (lf 133602945179827) (lf 118211661586583) (lf 3506545)) (node (lf 117108257235091) (lf 11584834534455804051498) (lf 1585318752055590944) (lf 119858981978166)) (node (lf 8117414157133615939724) (lf 127008023044231) (lf 1666395641519685682) (lf 8117414157133615939724)) (node (lf 129204227498123) (lf 114912858267791) (lf 3408183) (lf 129204227498123))) (node (node (lf 95118293049483) (lf 4094107701) (lf 729161) (lf 3219847)) (node (lf 819738705199775878) (lf 4094074909) (lf 1612345298024710182) (lf 819738705199775878)) (node (lf 12081004712) (lf 14027399305) (lf 16443408564) (lf 12081004712)) (node (lf 12685025453) (lf 114912858316945) (lf 3342661) (lf 12685025453)))) (node (node (node (lf 4764852231) (lf 96768768688294) (lf 120410953375891) (lf 3473755)) (node (lf 927837190414786694) (lf 11437260579666835849238) (lf 1810525) (lf 126453501706256)) (node (lf 7969822190145161560200) (lf 1515697) (lf 1630361895557480490) (lf 7969822190145161560200)) (node (lf 1035927981531652230) (lf 129206509461643) (lf 3227907) (lf 1035927981531652230))) (node (node (lf 110510650499207) (lf 11879686289) (lf 16443482325) (lf 3506535)) (node (lf 5570256915) (lf 12416639157) (lf 778327) (lf 1490998)) (node (lf 981886983751221386) (lf 56630687883271) (lf 15906717868) (lf 981886983751221386)) (node (lf 32438747504683) (lf 14027432077) (lf 3326245) (lf 32438747504683))) (node (node (lf 11476770955) (lf 102816619585683) (lf 972895731106496662) (lf 3424627)) (node (lf 954862087519248530) (lf 103916399648939) (lf 63229100089443) (lf 119859250413626)) (node (lf 2214830105) (lf 1646665) (lf 134156727894226) (lf 2214830105)) (node (lf 129205167022219) (lf 114363102478478) (lf 3359035) (lf 129205167022219))) (node (node (lf 112711552966797) (lf 12685058227) (lf 119311374647496) (lf 3441021)) (node (lf 84122774184073) (lf 12685107373) (lf 1044962122311188646) (lf 84122774184073)) (node (lf 56628540203047) (lf 8560262142083443769480) (lf 206715971502168) (lf 56628540203047)) (node (lf 15906349229) (lf 114912791167120) (lf 3162443) (lf 15906349229)))) (node (node (node (lf 9597689991) (lf 96218677297294) (lf 1089988771796639890) (lf 3408225)) (node (lf 97316510998665) (lf 828762948696850582) (lf 6241869853) (lf 102264782405656)) (node (lf 50031738707979) (lf 630857) (lf 129758144512202) (lf 50031738707979)) (node (lf 11879653543) (lf 1053955576194228362) (lf 3449251) (lf 11879653543))) (node (node (lf 110511187435657) (lf 32439284441139) (lf 12617996333166656897094) (lf 3441003)) (node (lf 14161191059) (lf 101717107875993) (lf 6376054863) (lf 1785946)) (node (lf 121506572230805) (lf 118211393167559) (lf 202317388120144) (lf 121506572230805)) (node (lf 58827831894059) (lf 8707854109071898132620) (lf 3326251) (lf 58827831894059))) (node (node (lf 13624270987) (lf 837769598330101906) (lf 5973401685) (lf 3375481)) (node (lf 47832446984211) (lf 103366643826858) (lf 133606435250403) (lf 119860592590926)) (node (lf 10805813401) (lf 5973352521) (lf 133605831098546) (lf 10805813401)) (node (lf 1053944578930204810) (lf 5436465229) (lf 3244349) (lf 1053944578930204810))) (node (node (lf 43433863553039) (lf 12416622741) (lf 52232909905995) (lf 3383707)) (node (lf 119307280507017) (lf 12685058205) (lf 860263) (lf 119307280507017)) (node (lf 96218610196615) (lf 58829979639883) (lf 7852630109) (lf 96218610196615)) (node (lf 34637904994347) (lf 63227623530515) (lf 3440975) (lf 34637904994347))))) (node (node (node (node (lf 1138823) (lf 11142112670088899674126) (lf 120410953392339) (lf 3408215)) (node (lf 113809185431687) (lf 9002857885867424759956) (lf 121510733373595) (lf 3539327)) (node (lf 119309428007061) (lf 4228309039) (lf 15638249672) (lf 119309428007061)) (node (lf 100617059360903) (lf 129206509478091) (lf 208914994790460) (lf 100617059360903))) (node (node (lf 11208351879) (lf 3288702993) (lf 14564368595) (lf 3162467)) (node (lf 7674638256168252850316) (lf 1515577) (lf 121510733455517) (lf 1277980)) (node (lf 120409073885339) (lf 14228750536) (lf 1941613) (lf 120409073885339)) (node (lf 11879653513) (lf 6241787981) (lf 3490059) (lf 11879653513))) (node (node (lf 2885804043) (lf 11289920815357093109778) (lf 119311441748167) (lf 3441009)) (node (lf 14161240211) (lf 33539064487963) (lf 5973352481) (lf 119858445107246)) (node (lf 6936696433977169445004) (lf 127008023109831) (lf 64329148555347) (lf 6936696433977169445004)) (node (lf 129204361732267) (lf 12322848423588720623630) (lf 3162419) (lf 129204361732267))) (node (node (lf 9887797121271134814221) (lf 3825639475) (lf 5973401673) (lf 3506553)) (node (lf 118209782161559) (lf 4094124085) (lf 1612345848116297798) (lf 128657491050586)) (node (lf 1417385) (lf 13490512009) (lf 958517) (lf 1417385)) (node (lf 12684992683) (lf 663629) (lf 3195205) (lf 12684992683)))) (node (node (node (lf 1105927) (lf 97318524510351) (lf 120410819158163) (lf 3359067)) (node (lf 783705509597364358) (lf 31339772796951) (lf 120960977617050) (lf 102264245534736)) (node (lf 7969822190145161576596) (lf 1548465) (lf 1630362445917470794) (lf 7969822190145161576596)) (node (lf 819750800968704134) (lf 129206375243915) (lf 25636356158) (lf 819750800968704134))) (node (node (lf 13356032135) (lf 11879702697) (lf 14832836821) (lf 3408231)) (node (lf 3422740499) (lf 3825655833) (lf 121510666272924) (lf 119857237147676)) (node (lf 981870491076804746) (lf 56630687899719) (lf 892973) (lf 981870491076804746)) (node (lf 15637749897) (lf 13758980237) (lf 3227941) (lf 15637749897))) (node (node (lf 80396297311661228071944203) (lf 102816485367955) (lf 118761685926086) (lf 3539313)) (node (lf 99516339658901) (lf 11584834534455804051482) (lf 1585318751787155488) (lf 128655075131446)) (node (lf 8117414155484147122316) (lf 963883583378350214) (lf 1666395090623021106) (lf 8117414155484147122316)) (node (lf 102816082649227) (lf 113813078204559) (lf 3424567) (lf 102816082649227))) (node (node (lf 112710479093899) (lf 7852204085) (lf 729113) (lf 3375485)) (node (lf 963853893275631750) (lf 4094009373) (lf 127008828350631) (lf 963853893275631750)) (node (lf 1368103) (lf 15638143177) (lf 7852597337) (lf 1368103)) (node (lf 11879686285) (lf 114912858284177) (lf 3162439) (lf 11879686285)))) (node (node (node (lf 2617434119) (lf 792729753094504590) (lf 133605092909203) (lf 3490139)) (node (lf 927837190347636870) (lf 11437260579116744491030) (lf 6241869909) (lf 128652524994576)) (node (lf 1269787) (lf 1515681) (lf 130307900334251) (lf 1269787)) (node (lf 1384489) (lf 129207314768011) (lf 3285391) (lf 1384489))) (node (node (lf 92919001325703) (lf 11879653521) (lf 14832803989) (lf 3539303)) (node (lf 10134659219) (lf 101717107974297) (lf 778319) (lf 1523770)) (node (lf 1286173) (lf 12027664488512367419398) (lf 15906472108) (lf 1286173)) (node (lf 58827026571307) (lf 15906611405) (lf 3309863) (lf 58827026571307))) (node (node (lf 13624254603) (lf 133603213631667) (lf 118761685827734) (lf 3473779)) (node (lf 1237015) (lf 103916399648923) (lf 194620672491619) (lf 126456320278586)) (node (lf 2214830097) (lf 5436416071) (lf 134156727894194) (lf 2214830097)) (node (lf 837765199746654346) (lf 114363102445710) (lf 3391803) (lf 837765199746654346))) (node (node (lf 918828891648401546) (lf 12148170901) (lf 119311240331416) (lf 3473789)) (node (lf 101715094462613) (lf 12685107357) (lf 127558852591782) (lf 101715094462613)) (node (lf 56628540137479) (lf 1663051) (lf 206715971502136) (lf 56628540137479)) (node (lf 15906218125) (lf 114912656949392) (lf 3244363) (lf 15906218125)))) (node (node (node (lf 10134560903) (lf 1450033) (lf 1089990970819895442) (lf 3440993)) (node (lf 114910844559497) (lf 101167352135846) (lf 6241869853) (lf 113259898847256)) (node (lf 102814874558611) (lf 178126521466952) (lf 129758144512170) (lf 102814874558611)) (node (lf 12416524455) (lf 1053962173263995018) (lf 3482023) (lf 12416524455))) (node (node (lf 110512261243017) (lf 63225610018867) (lf 103366625961301253300994070) (lf 3457387)) (node (lf 10403111059) (lf 12416622745) (lf 6376071249) (lf 1884262)) (node (lf 121506572230797) (lf 127007486189767) (lf 202317388120112) (lf 121506572230797)) (node (lf 10994520702001000833034) (lf 1695823) (lf 3359023) (lf 10994520702001000833034))) (node (node (lf 11476885643) (lf 1089971177462849682) (lf 5973401685) (lf 3408249)) (node (lf 100615582834835) (lf 103366643826842) (lf 15705358563) (lf 126457662455886)) (node (lf 10805813393) (lf 7047159881) (lf 2007157) (lf 10805813393)) (node (lf 1417261) (lf 5436465225) (lf 3244351) (lf 1417261))) (node (node (lf 9961593089371192508422) (lf 16443187381) (lf 12765570287955625001034) (lf 3408255)) (node (lf 119309428007063) (lf 12684992669) (lf 7047274537) (lf 119309428007063)) (node (lf 127005338443943) (lf 50033081278475) (lf 7852630077) (lf 127005338443943)) (node (lf 26941189349391) (lf 63228026216531) (lf 3457359) (lf 26941189349391))))) (node (node (node (node (lf 1204359) (lf 11142112670088899641358) (lf 133605092925651) (lf 3424599)) (node (lf 113811198713999) (lf 1499191) (lf 120410684874907) (lf 85771570872336)) (node (lf 119309428007049) (lf 1432179320012849198) (lf 15638249640) (lf 119309428007049)) (node (lf 127005875364007) (lf 113813212455051) (lf 208914994659388) (lf 127005875364007))) (node (node (lf 13355835527) (lf 3288670225) (lf 14832804051) (lf 3309923)) (node (lf 7674638256168252850312) (lf 31339772813337) (lf 121510733389981) (lf 100066027552796)) (node (lf 120409073868947) (lf 1630279) (lf 893035) (lf 120409073868947)) (node (lf 15637815465) (lf 14027432139) (lf 3326221) (lf 15637815465))) (node (node (lf 5033287691) (lf 102816619602099) (lf 119311441748119) (lf 3457393)) (node (lf 14161436819) (lf 33539064422427) (lf 1585318752055656528) (lf 102266795671606)) (node (lf 8117288054694580748428) (lf 118211393151111) (lf 1666395641519816786) (lf 8117288054694580748428)) (node (lf 102815948431499) (lf 12322848423588720590862) (lf 3277107) (lf 102815948431499))) (node (node (lf 86321394720907) (lf 4094074931) (lf 5973401625) (lf 3539321)) (node (lf 118209782145171) (lf 4094124077) (lf 1612345848116297766) (lf 128658296356966)) (node (lf 1482921) (lf 14564335817) (lf 134706483601589) (lf 1482921)) (node (lf 11611234445) (lf 663625) (lf 3227973) (lf 11611234445)))) (node (node (node (lf 1543626759) (lf 97318524477583) (lf 133604958691475) (lf 3391835)) (node (lf 927820697673220230) (lf 11437260579666835947558) (lf 120960977551514) (lf 113259361976336)) (node (lf 7969822186296669536392) (lf 1548449) (lf 1630362445917470762) (lf 7969822186296669536392)) (node (lf 1035923583082487942) (lf 129207314800843) (lf 3162371) (lf 1035923583082487942))) (node (node (lf 7305658333200028598407) (lf 97318524493969) (lf 16443449557) (lf 3424615)) (node (lf 5570224147) (lf 3825639449) (lf 121510263619740) (lf 126454307012636)) (node (lf 981886983818403986) (lf 56630687948871) (lf 130307900154029) (lf 981886983818403986)) (node (lf 8560118009301034123400) (lf 14832771277) (lf 3260709) (lf 8560118009301034123400))) (node (node (lf 9597722763) (lf 133603213615283) (lf 972895731106496662) (lf 3359091)) (node (lf 117108525703317) (lf 11584834534455803985946) (lf 1585317652275527712) (lf 113262180548666)) (node (lf 8117414157133615890572) (lf 1035941177416278150) (lf 134706483585203) (lf 8117414157133615890572)) (node (lf 129205167055019) (lf 114363102478534) (lf 3473719) (lf 129205167055019))) (node (node (lf 95118293082253) (lf 7852236853) (lf 119311441764505) (lf 3391869)) (node (lf 963870385950048390) (lf 11658617006051033448476) (lf 127558852821190) (lf 963870385950048390)) (node (lf 30239724216359) (lf 14564270217) (lf 7852597305) (lf 30239724216359)) (node (lf 15906250925) (lf 114912791199944) (lf 3211591) (lf 15906250925)))) (node (node (node (lf 4764917767) (lf 96768768688270) (lf 133605361344659) (lf 3318163)) (node (lf 1187857) (lf 101717107957927) (lf 6241869901) (lf 133050571571216)) (node (lf 50031738724379) (lf 1450145) (lf 130307900137643) (lf 50031738724379)) (node (lf 3825606697) (lf 1053962173398221003) (lf 3326211) (lf 3825606697))) (node (node (lf 110511187370119) (lf 797232803100295312) (lf 16443416725) (lf 3359083)) (node (lf 10403094675) (lf 12416639145) (lf 6376087639) (lf 1687630)) (node (lf 121506840682651) (lf 12027736546106405347334) (lf 7315726417) (lf 121506840682651)) (node (lf 58827831877675) (lf 14832738445) (lf 3326247) (lf 58827831877675))) (node (node (lf 10403045515) (lf 133602945163411) (lf 118211594469526) (lf 3506547)) (node (lf 30238247673875) (lf 103916399583387) (lf 194621209362531) (lf 128655343566906)) (node (lf 2214797329) (lf 5973286983) (lf 134156727763122) (lf 2214797329)) (node (lf 1053944579064430763) (lf 113813011087502) (lf 3473723) (lf 1053944579064430763))) (node (node (lf 918828892453707914) (lf 16443154611) (lf 1794139) (lf 3506557)) (node (lf 119307280507029) (lf 103916399665309) (lf 127008761233574) (lf 119307280507029)) (node (lf 10847144912192706764806) (lf 50033081294923) (lf 206715971371064) (lf 10847144912192706764806)) (node (lf 8707709976289488486540) (lf 1728595) (lf 3342667) (lf 8707709976289488486540)))) (node (node (node (lf 11208302727) (lf 3288719405) (lf 5973385299) (lf 3473761)) (node (lf 6493974569610265067656) (lf 101167352135830) (lf 761941) (lf 117657945423896)) (node (lf 120407060603027) (lf 1679561) (lf 129758144315562) (lf 120407060603027)) (node (lf 11342766217) (lf 1679437) (lf 3514795) (lf 11342766217))) (node (node (lf 900812294115631238) (lf 32439284424723) (lf 12617996333166656897046) (lf 3506539)) (node (lf 12013723795) (lf 12416524441) (lf 6241853521) (lf 1917034)) (node (lf 103914386137229) (lf 127008023060679) (lf 202317387923504) (lf 103914386137229)) (node (lf 10994736881380184383498) (lf 44535523139655) (lf 3457327) (lf 10994736881380184383498))) (node (node (lf 13624369291) (lf 1089973376486105234) (lf 5973401673) (lf 3424633)) (node (lf 118207768879251) (lf 103366643761306) (lf 16242229475) (lf 128656685744206)) (node (lf 10805780625) (lf 14027399367) (lf 958579) (lf 10805780625)) (node (lf 4094009387) (lf 663631) (lf 3350935) (lf 4094009387))) (node (node (lf 96216999387275) (lf 12685058197) (lf 12765570287955625000986) (lf 3441023)) (node (lf 119307817394325) (lf 851282596235411612) (lf 860233) (lf 119307817394325)) (node (lf 100616656707719) (lf 12175328513094859710474) (lf 7852499005) (lf 100616656707719)) (node (lf 34637904994343) (lf 63228026183699) (lf 3490127) (lf 34637904994343))))) (node (node (node (node (lf 1204363) (lf 11142112669538808283150) (lf 118211795902611) (lf 3473751)) (node (lf 113811198697611) (lf 34638441930803) (lf 120960977617098) (lf 1179664)) (node (lf 6789122479188201341064) (lf 1548473) (lf 15638003880) (lf 6789122479188201341064)) (node (lf 127005338427527) (lf 129207314784459) (lf 208914457788476) (lf 127005338427527))) (node (node (lf 11208417415) (lf 11879702701) (lf 16443416787) (lf 3342691)) (node (lf 7674638256168252833928) (lf 3825655861) (lf 121510666338508) (lf 102265050841116)) (node (lf 120409073868939) (lf 47834058006599) (lf 7315742765) (lf 120409073868939)) (node (lf 12416524425) (lf 14832738507) (lf 3244303) (lf 12416524425))) (node (node (lf 5033385995) (lf 100617462112403) (lf 119311441649815) (lf 3482023)) (node (lf 86321931657363) (lf 32439015923739) (lf 1585318752055656480) (lf 113261912113206)) (node (lf 8117414157133615939732) (lf 127007486173319) (lf 1666395641519816754) (lf 8117414157133615939732)) (node (lf 129205167038635) (lf 114912858300615) (lf 3359031) (lf 129205167038635))) (node (node (lf 95117487743115) (lf 7852171315) (lf 729173) (lf 3187075)) (node (lf 118209782145159) (lf 4094124061) (lf 1612345848116068390) (lf 133056342933606)) (node (lf 1482925) (lf 15638077641) (lf 16443654356) (lf 1482925)) (node (lf 15906218155) (lf 663569) (lf 3293509) (lf 15906218155)))) (node (node (node (lf 2617368583) (lf 96218744414351) (lf 133605361377491) (lf 3440987)) (node (lf 927837190414786698) (lf 11437260579666835947542) (lf 120410617757850) (lf 119856431841296)) (node (lf 7969822190145161576584) (lf 12416589985) (lf 1630362445917274154) (lf 7969822190145161576584)) (node (lf 1035927981128999046) (lf 120410416439435) (lf 3187075) (lf 1035927981128999046))) (node (node (lf 84122371432583) (lf 11879702673) (lf 14564368533) (lf 3457383)) (node (lf 3422773267) (lf 3825541145) (lf 778331) (lf 1425454)) (node (lf 981886983818403978) (lf 56630151012359) (lf 15906717900) (lf 981886983818403978)) (node (lf 1400875) (lf 15906513101) (lf 3309861) (lf 1400875))) (node (node (lf 10403029131) (lf 133602810945683) (lf 118761685926038) (lf 3391859)) (node (lf 954862087250813074) (lf 11584834533905444192282) (lf 1859683) (lf 117660227125306)) (node (lf 1318945) (lf 1035945575462789254) (lf 133605898215603) (lf 1318945)) (node (lf 129204361715851) (lf 936862535504150670) (lf 3522871) (lf 129204361715851))) (node (node (lf 112710479126669) (lf 12416622771) (lf 119311441666201) (lf 3416479)) (node (lf 1253401) (lf 12685107381) (lf 127558852821158) (lf 1253401)) (node (lf 30239724199943) (lf 15638012041) (lf 7852466233) (lf 30239724199943)) (node (lf 12684992653) (lf 114912791199888) (lf 3342663) (lf 12684992653)))) (node (node (node (lf 4765048839) (lf 96768768655502) (lf 981902380739747986) (lf 3375457)) (node (lf 97316511015049) (lf 100617327796375) (lf 761947) (lf 1245208)) (node (lf 50031738707987) (lf 103366442483872) (lf 129207851638955) (lf 50031738707987)) (node (lf 7046832169) (lf 981897982156300426) (lf 3350935) (lf 7046832169))) (node (node (lf 92919001391241) (lf 1466419) (lf 1761367) (lf 3391851)) (node (lf 12013707411) (lf 12416639129) (lf 6376087631) (lf 1753174)) (node (lf 103914386186389) (lf 12027736550504451858438) (lf 7047094321) (lf 103914386186389)) (node (lf 32438747488267) (lf 15906480269) (lf 3162411) (lf 32438747488267))) (node (node (lf 11476787339) (lf 133603213598867) (lf 1777753) (lf 3252619)) (node (lf 47832447000599) (lf 102816351084699) (lf 194621209395299) (lf 133053390143546)) (node (lf 88521223381137) (lf 7047028807) (lf 1099011914909499570) (lf 88521223381137)) (node (lf 1053937981860438154) (lf 1712209) (lf 3522875) (lf 1053937981860438154))) (node (node (lf 1171471) (lf 12685090997) (lf 51133398278171) (lf 3359103)) (node (lf 101715094462601) (lf 103916399599773) (lf 1908841) (lf 101715094462601)) (node (lf 100617059377319) (lf 58829174317131) (lf 206715166064696) (lf 100617059377319)) (node (lf 1433647) (lf 63228026200147) (lf 3359055) (lf 1433647)))) (node (node (node (lf 13355786375) (lf 3288719401) (lf 6241820755) (lf 3490145)) (node (lf 7674566190327676371080) (lf 101167352037526) (lf 761933) (lf 126454038577176)) (node (lf 102814874558603) (lf 1745097) (lf 1062978719843958954) (lf 102814874558603)) (node (lf 15637749927) (lf 5436448843) (lf 3547567) (lf 15637749927))) (node (node (lf 900812294652502150) (lf 63225878470707) (lf 12617996333166656798742) (lf 3375473)) (node (lf 14161207443) (lf 833265998702641304) (lf 6241853473) (lf 1982578)) (node (lf 121506572181645) (lf 118210990497927) (lf 202317119488048) (lf 121506572181645)) (node (lf 102816082665643) (lf 43435743043599) (lf 3506479) (lf 102816082665643))) (node (node (lf 13624500363) (lf 1089973376620322962) (lf 729175) (lf 3449251)) (node (lf 100615582834823) (lf 102816283967642) (lf 16242262243) (lf 133054732320846)) (node (lf 88521156264080) (lf 14564270279) (lf 7852679221) (lf 88521156264080)) (node (lf 4094042157) (lf 5436465169) (lf 3547567) (lf 4094042157))) (node (node (lf 113809185431691) (lf 16443220149) (lf 12765570287955624935450) (lf 3473791)) (node (lf 101715094446217) (lf 4228341815) (lf 860201) (lf 101715094446217)) (node (lf 127005875314855) (lf 12175328519691929477130) (lf 7315628093) (lf 127005875314855)) (node (lf 34637904994319) (lf 12470512451469814947858) (lf 3162451) (lf 34637904994319))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x113a374c40f0895 0xc8a2a6c29d0a9a 0xd741e846eb86ca 0x38400446ed87aa) (w 0x1bc633c86288ddf 0x13e4379c46b0d3d 0x1bde05d82da8deb 0x21437cc3e907a1)) (q (w 0x1bf623586968df7 0x190a37fc65f0cb9 0x14fc380c65d0cbe 0x1c161b284728e07) (w 0x22383c4d909d9 0x11bc19147098826 0x16ee33c85ba8e17 0x1c3632e865f0c35))) (q (q (w 0x13e42b8470f8996 0x1c4e01080088e23 0x19dc2c54715817a 0x1c6632c87178b42) (w 0x19da38dc6790c2d 0x1c762c586170cf2 0x1bc432c471f8996 0x13e438884e30e43)) (q (w 0x174633c85d08e47 0x1a1a392c3e70d21 0x18542d7472787ce 0x1ca618d81610bce) (w 0x13a4395c59b0c5d 0x1cbe38c87108e5b 0x141a398c38d090d 0x67c283473386ce)))) (q (q (q (w 0x1cde01083d28e6b 0x1ce601080590011 0xf4c39dc3a50dd5 0x1cfe33c863e8e7b) (w 0xfac19147418cee 0xee4191474387d2 0x36c12a829c8e8b 0xf54376834e8e8f)) (q (w 0x1d2e0e682188e93 0x1c423a6c1710401 0x94c14e47038e06 0x1d462dd863e8e9f) (w 0x162a3a9c25305b1 0x1c642ba47558d02 0x1abc0e686b28e33 0xf9c0aa84ca8eaf))) (q (q (w 0x1d6e07084528eb3 0x1ae239ec73d07a9 0x6e4101475d895e 0x1d8635786b30ebf) (w 0x223b1c18709e5 0x199c2e1476584ae 0x1d9e13d85688b87 0x1da62b182e30b05)) (q (w 0x1dae10f84ff0a75 0x1db61ae836508a5 0x14e4314c73f0c51 0x1dbe29284f909ce) (w 0x8543b8c0590a39 0x1dd613782588ee7 0x13ba39dc4230e75 0xaec0b44777830a))))) (q (q (q (q (w 0x19b433786188ef3 0x1df62d0866a8ef7 0x17ea3bfc6210c3d 0x18842fe45fb8c8e) (w 0x172a2dfc5bf0bfb 0x12d435c45cb8b32 0x1e0e17f86b28f03 0x4743c2c1210011)) (q (w 0x46c08f80088f0f 0x182e33c860a8f13 0x19bc2e9478b8c2e 0x1e36305866a8ba7) (w 0x162a3c7c3430799 0xaf43bc467d8cfa 0x1c2e236870a8ef3 0x223c8c23f0d61))) (q (q (w 0x1e561c98793882a 0x4b23cbc59b0b79 0x1ada096c12f000e 0x171a097c6b50972) (w 0x8dc16544b98cf2 0x181632f86048f33 0x1964300c6790c01 0x1e7605d80ec8f37)) (q (w 0x162c2de86470cfd 0x17023cfc2050b7b 0x18142fc45c18b3e 0x8522fcc3c5087e) (w 0x180430b47a18382 0x1e96337866c8f47 0x16762ce861f0991 0x17123d3c22702d1)))) (q (q (q (w 0x164e2d682430b26 0x5a22d6c5e10635 0xc0c35845c5857a 0x165c2d847a98d5e) (w 0x21c10c459782c2 0x1e9e11587a68b63 0x1eae16d805b05b1 0x14723d6c1cb0011)) (q (w 0x174c2e447af839a 0x1ec63bd84cc8b93 0x146a3d9c05b0011 0x19e42fb47b589b2) (w 0xf143dcc6170f6f 0x1836337860c8f77 0x1cac30346038c06 0x3423dec43f09ce))) (q (q (w 0x9f613e84330282 0xf4c1e680590115 0x1abc18086b28117 0x1e063c086b68f7f) (w 0x13ca3e0c38f090d 0x61410c47c3830a 0x1f1e27c84e68f8b 0x18a429f47c98d76)) (q (w 0x1f2635d84f90f92 0x1af23e5c4b10d6d 0x1f3e35f87cd89a2 0x5123e8c27301a1) (w 0x72c10a47d3894a 0x113a3ebc0870fab 0x1a02203c46d080e 0x91416c46818c42)))))) (q (q (q (q (q (w 0x94414e47d985de 0xe941f947db81b6 0x1f761e983d506ca 0x137a322c59b0c89) (w 0x14723efc05d0a3a 0x14ca3f0c1e303e2 0xc841f947e3875e 0x19e431a47e5863e)) (q (w 0x15da3f4c6590fcf 0xf4a380c5390e02 0x6e416647eb868e 0x59c15f47ed85ce) (w 0x30412d47ef82c6 0x14ea3f8c2d905ba 0x197c32847f38ea2 0x14402b809c8ca3))) (q (q (w 0x1fde39f86348feb 0x143233cc6790c99 0x11323fbc5390fee 0xd1401647f98806) (w 0x1b240b886e08ff7 0x20c03f80088ffb 0x20063f3866a8fff 0x19e431f48038a16)) (q (w 0x19363be864c900b 0x15da266c70d0999 0x1664338477d8cb2 0xf4a2ccc65d0b0a) (w 0x13e4380465d87ae 0x9dc16d47018a4a 0x1e9432d480784de 0x202e0f081689013)))) (q (q (q (w 0xb6c16f81e303ad 0x203e333858c901b 0x20460b080010b52 0x193a409c46b0ae9) (w 0x19e432c464f8cde 0x6e410348158a8e 0x206621780d0902f 0x240dc36d0079)) (q (w 0x14322c6c58f0b1a 0xa3a2c7c5a10c6a 0x196411b85a10b8e 0x171e3d286408b43) (w 0x152231ac02907a5 0x7840ec46418aba 0x1aba40ec219042e 0xaac34b481f8432))) (q (q (w 0x208e05d80089043 0x20962c4823f059d 0x16122cfc59f0bad 0x14622ebc4a105ce) (w 0xaac4094827871a 0x133623584cd1027 0x19aa414c17109d1 0x20b6165882b8ba2)) (q (w 0x1732417c4a10b01 0xe341ea459b8b36 0x15c02c85208b9b 0xf9c110853e9063) (w 0x17de39f85f69067 0xe3439fc4b30d69 0x68c3fd48358eba 0xf9c29f47fb8332))))) (q (q (q (q (w 0x494208848e906f 0x1c2c06e844c9073 0x20ee092848a889b 0x175431dc6470c75) (w 0x78c0f482148bab 0x20f60cc82148c8f 0xa342cdc59b0c5d 0x18da317c58909d2)) (q (w 0x175428646378cde 0x9c412c45d5859a 0x21062cf82c8907f 0x88441987510405) (w 0x210e0b8828c8ea3 0x17842ffc6670bfd 0x17c633385f0908b 0x161a423c21b0a79))) (q (q (w 0x103c24748498a4a 0x2136292853c9097 0x812316c65f0c59 0xd0c1ea465f8fe6) (w 0x9c01584548fe7 0x21462158322909f 0x214e1d6876d089e 0x114a42ac3390799)) (q (w 0xd1422a473b8e76 0x2166212832290af 0xa3a2eac5890ba9 0x200c2c345c98b92) (w 0x216e31d850e9007 0x217614e819b0319 0x8fc2e4485f8542 0x17822e4c589104a)))) (q (q (q (w 0x203e18d8001101e 0x8e611c823d1021 0x50a408c27f0ad1 0x1752412c06905f6) (w 0x133c2a945d58372 0x218e12982a090c3 0xd2a432c25305bd 0xc84255486786be)) (q (w 0xf9c26544a98952 0x21a631086488957 0x1d6a435c40f089d 0x10c42a8475b8e16) (w 0x21be204848b10db 0x582438c38d0799 0x8bc10a45938b26 0x394073800890e7))) (q (q (w 0x21de216856890eb 0x21e624783a70915 0x137243dc2530ab1 0x91c14e44eb89d6) (w 0x21fe2ae871890fb 0x19ea440c71d098d 0x162c23d88838c1a 0x221e2578497110b)) (q (w 0xdd61ba837b101d 0xdee1b3835d09e5 0x122c243805d0731 0x2226292850a901f) (w 0x222e00f8363007d 0x223621f87a30995 0x223e13a827f05b1 0x11ac387c70f0aed))))))) (q (q (q (q (q (q (w 0x6401f489189f2 0x1152449c0a70146 0x125c23f48958686 0x20f641e8218912f) (w 0x226602e805507a1 0xdf42ca85dd0be9 0x21a430f45f58002 0x21a612985528c3f)) (q (w 0x219244dc3dd0a71 0xf6c265486583a2 0x227e23584c6913b 0x1a062c586810c11) (w 0x74a450c67b0b15 0x128444048a383ce 0x5f415c829e914b 0x229e24b88808573))) (q (q (w 0x162c336866f0cf5 0xc6a337c5810cdb 0xbc08345e98bd2 0x22a633585828cf7) (w 0x22ae29981e70a41 0x19de33b871b0989 0x18a629c862909c5 0x1d92304c6210c11)) (q (w 0x167c341471b83a2 0xb3e2c582cf115b 0x173a457c3910011 0xa3c34185cf8bbe) (w 0xa422745df8b16 0x941e648b18896 0x841ea48b387a2 0xb2a45ac857068a)))) (q (q (q (w 0x187c26248b785ce 0xd3422548b98a72 0x9c0c648bb9162 0x22fe14d829d117b) (w 0xa6c14e81651179 0x1e2e3c584c8917b 0x17823a0c7410b15 0x178618d86230cce)) (q (w 0xa6a460c4f909c5 0x179418d48c3856a 0x23162e385808bcb 0x13b4277802b0695) (w 0x13b439a84f4918f 0x23261b9851c8e6b 0x1e8c26248cb835e 0x179c18d48cd887e))) (q (q (w 0x233e1c384868bcf 0x15a2468c4cf0aa1 0x234e2a8855904ea 0x15a246ac70d0ae1) (w 0x162a45ec767117a 0x1ee426446778cee 0x211418d47b98786 0x235e3dd84ca908b)) (q (w 0x123a309c6210c25 0x22b42c548d9824e 0xbfe17f86c0915b 0x146c28c805f072d) (w 0xb2e45682ca8d83 0x220e2c5888308f9 0x22456c2f305b5 0xd0c22548db817a))))) (q (q (q (q (w 0x237e415858491bb 0xe5a470c16b09c9 0x2dc3e848e380ba 0x239621888108fa3) (w 0xae2203c0dd080d 0x12bc44b42b981be 0x1d863df8760912f 0x229a446c4b11119)) (q (w 0x12c446648a7895e 0x16562ca80008963 0x12a000c5910001 0x16a40b0404b8b46) (w 0x168e2d581608b23 0xc120b0c5af02c1 0x178c18d43058bb6 0x16a6341858a8637))) (q (q (w 0x12a2c5c67f0b15 0x199c311404b8c42 0x16be33385ea8b57 0xc6a2dbc6670b6d) (w 0x195c000431b8cd2 0x168e32b85a28003 0x179a2edc6570bc9 0x17742d245e38c2a)) (q (w 0x16d62ee85b48b4b 0x16522dcc5dd0b71 0xc043f645958bba 0x177602d87de8603) (w 0x105a2f2c18904b1 0x179e06280090692 0x1ca22f5c115116d 0x16c0eb435986b2)))) (q (q (q (w 0x1405f885e8c2b 0x1c061880c8c43 0x195e3a0853c8c47 0x199e2ba879b0879) (w 0x21b2334c5cf051d 0x109c2ac467f884a 0x1641cd46838aa6 0x162a3cdc3d3079a)) (q (w 0x1e3423f47df8c76 0x126c08a85870f1b 0xfd446847ed85ce 0x22de062841690db) (w 0x21a2466c05703ad 0xfd42aa48d18ab6 0x23a60c4800891cf 0x149432b48eb8536))) (q (q (w 0x23b61a484548caf 0x1602477c7a50c55 0x180c21e48f18a46 0x19ac2c2460388fa) (w 0x199e06b866691e7 0x17de29c85f70781 0x146247ac1e70a65 0xf1c26e88f79156)) (q (w 0x2247cc44b11ba 0xaac33348fb8046 0x16662cc85748ccf 0x2222413c523104d) (w 0x157426887110fd2 0x23f617c81688fd3 0x1ca629585290e51 0x14e247fc7410a71)))))) (q (q (q (q (q (w 0xe3447b49018a4a 0x1886062862091ef 0x1152481c32508a9 0x21141ff4905804a) (w 0x22161bc888487ff 0x19da008c011066d 0x14942c0433787ba 0x112c05f841a8cef)) (q (w 0x134c2a3490788a6 0xf0c00883c09213 0x242e26c88d28023 0x13ca486c4d90a31) (w 0xe841e0490f867a 0x2b420049118746 0x5a2056c439087e 0x189426949138492))) (q (q (w 0xd240708454922b 0xf04022837e922f 0x39c4764919878a 0x246e208800891db) (w 0x161448ec77b098d 0x19de2ae8676923f 0x248609383930919 0x432491c0370359)) (q (w 0x156c2a949258fa2 0x13d41b084ee924f 0x24341d386c09253 0xd24229492b89b2) (w 0xb74138825a925b 0x47c16e492f85be 0x22499c1d11263 0x24de070893581ba)))) (q (q (q (w 0x24e624680c30831 0x122c2aa81130f31 0xe5c00384168f33 0x24f619684389277) (w 0xb72311c0c50c45 0x14e249fc2f1038e 0xcf448349418a52 0xfd42a44943863e)) (q (w 0xe642464945846e 0x2526129829a928f 0x1322493c4cf124d 0x127c2f4494b8942) (w 0x12942518322929b 0x14841d988f4894b 0x17c42d648f58a32 0x16743aa494f9232))) (q (q (w 0x1dee3bd85868b3b 0x254625082e70992 0x13bc276802b0315 0xa7c137825c92a7) (w 0x116426249558542 0xeb43754957893a 0x24e424346eb8856 0x256608e848a9273)) (q (w 0x5a24adc4f709d9 0x257e0bf895d848a 0x1a0634083fb1279 0x24f61ee85251171) (w 0x25861d983a9090d 0x23f24b1c5e109a9 0x1dfc31e496585f6 0x25a61d6832292cf))))) (q (q (q (q (w 0x24024b5c25305b5 0x1b404e490187ba 0x154445b855292db 0x25be2d58590916f) (w 0xc8449c497189ae 0x13b249cc8f711ea 0xc6419a49738686 0x2a42ca85f50bde)) (q (w 0x11ec23e8015008e 0x114a00ac43d0872 0xf52054c3450e6e 0x17c41be431980fe) (w 0x109c39843358b5a 0x54c264437d8862 0x11c19a442787ce 0x17be1c68938808f))) (q (q (w 0x12322fac61f0a79 0x8ec2a34737894a 0xfec00a423b8abe 0x148402b83d0802b) (w 0x15742c2455f8722 0x25d61e384869273 0xcca386c70d098d 0x139418d80170bda)) (q (w 0xc6e011818a802f 0x1312199c3a710a1 0x13dc27945ed87ae 0x1554060848a92ef) (w 0x25ee1c883d092f3 0x25f620980e5089d 0x25fe20a8125091d 0x113a37cc3830df1)))) (q (q (q (w 0x156c2aa49818826 0x261612b82de9307 0x132a4c3c3a710b1 0xf524c4c5390c3e) (w 0x10544ac498b868e 0x263e211841a931b 0xd0c22980bf11b9 0x30c05d88949323)) (q (w 0x13b41b587349327 0x235646a84ca932b 0x14fa4cbc3af0645 0x187e1f384ab0c3e) (w 0x10f24ccc2fb02d1 0xfec21c499b87f6 0x267e3b282da933b 0x90a4d0c2370535))) (q (q (w 0x17f431e42438b86 0x26962cf82cc9347 0x131a4d3c5cf0521 0x5a23bdc4a10ef6) (w 0x17d425549a985de 0x8c40b449ab87ce 0x128448f49ad8466 0x1c0e27c8702923f)) (q (w 0x151c1fc82870481 0x189c2e184d30a8a 0x90639485970b22 0x1662143c4cf09c9) (w 0x251416d43f98aba 0x1ca22e1c1230916 0x1ca4a2c5630ac2 0x13f412049af8756)))))))) (q (q (q (q (q (q (q (w 0xbac17482e709fe 0x16042ba85710e22 0x19e42ae85850cee 0x1bfc30c87a50c2e) (w 0x98c48442418c36 0x14942d687290b56 0x160c24e849f09fa 0x16142ba85710e22)) (q (w 0x1e9430b86790aba 0x242630d86ff0c32 0x26c627f82af0aed 0x26ce1f284fd0a7d) (w 0x161a4dac11508f9 0x1cd24dbc585128a 0x2fc00449b989b2 0x61c26d49bb804e))) (q (q (w 0xb7a4dec1cd042e 0x11ac45349bf839a 0x270e26c85209383 0x27161ea83e90735) (w 0x1cf24e3c2e70b0d 0x215c1a284530846 0x13f427f87289393 0x273617a81689397)) (q (w 0x145c10c49cf85ee 0x1bea4e8c18709ea 0x9c416f49d38706 0x48c16e49d585ba) (w 0x10b4211897893af 0x22523cdc79b0856 0x11cc23880dd0826 0x1e6e190879a92f3)))) (q (q (q (w 0x133c4ad497992f2 0x10b4211855092b7 0x276e040821693b3 0x15c24eec4d913b1) (w 0x21c1ea49df8aba 0x20f40c7821893c3 0x27962a084ea93c7 0x279e24680c3090d)) (q (w 0xe6a4f4c17b09dd 0x93416c49eb874a 0x27be12b82da93db 0x1c862bb872109cd) (w 0x27c60a480b50299 0x22ae48684d91155 0x22224f9c56b0b01 0x5ec108486d90da))) (q (q (w 0x27de17889a893eb 0x27e616e80c105b1 0x224fdc33b0645 0x207435749fd80aa) (w 0xf2c317816b02e2 0x4a405d8455064a 0x1cfc1c787cb0266 0x1af4268875d090a)) (q (w 0x18be11f82c1106a 0x17240d781b9103d 0x213c42b80d30042 0x18bc351811d0012) (w 0xaac242838f0226 0x1cfc1c0870b0d2e 0x20d435e87cb0eba 0x128432e84cc8b93))))) (q (q (q (q (w 0x215c01081510aba 0x20ec3518009068a 0xe3c2e486b30246 0x1c2c34b84850906) (w 0x1f2c3ae873f0702 0x19940698668899b 0x156c004881310ae 0x15642a882370182)) (q (w 0x138426d84cd0d7e 0x12141c788350b12 0xe0438586970556 0x13363e5875d0e7e) (w 0x10b42bb85a10aa9 0x13cc39e84df09ee 0x24427802109ea 0x22544c9834301a6))) (q (q (w 0x1a5c15584cd0d76 0xe041c784850e16 0x1cfc3e58589106a 0x1d42266c4570eba) (w 0x13dc1d7851d035e 0x1a1c357832309be 0x100c3b684f509e6 0x8c0418089081e)) (q (w 0x15400488b50042 0x1e3c1a183d500ee 0x1cfc3e585891326 0x1db44cb45a18eba) (w 0x1c122e4c8710a32 0x5c4358829f056e 0x1a1c3578221040a 0x1dc01180830112)))) (q (q (q (w 0x1aec2c488b307aa 0x215c20185a108a6 0x1f2c39f875d068a 0x19760a986a28c5f) (w 0x172431f884d0d79 0x18bc26e85bb0442 0x123434386af0b42 0xf5c37580830112)) (q (w 0x103c20188b307aa 0x1f2c1a2885708a6 0x25d22e4c75d0e7e 0x20b2317c45510a6) (w 0x19a62aa8587046e 0x1c1628e88f90a46 0x1abc0b5821b0425 0x191418084e9109a))) (q (q (w 0x19cc3e785d10de2 0x136c424867f0cd6 0x1acc17387050d7a 0xc941e4812700b6) (w 0x22c435186bb0012 0x44c2d080bb0896 0x12442158431094a 0xf5c2c48487091e)) (q (w 0x1d7419184030c5e 0x1ac21e4c7cb0e7e 0x2ec266800901ce 0xf1c22586eb0916) (w 0x1cfc31783c9071e 0x1d743e583230806 0xf1e39f83e907d6 0x18a21e4c8230911)))))) (q (q (q (q (q (w 0x13442ae87230976 0x1fc41143e989f2 0x1cfc3ae83d1091e 0x1f2c458844f078e) (w 0x12ec21584868977 0x1a8a25dc75d0646 0x121c3ae44e985ce 0x2124400850c8e0b)) (q (w 0x175617385d48e47 0xd1442b8021079d 0x15643e785d48ea3 0x1d7409280c10d66) (w 0x21222eac5090226 0x1acc17383011056 0x136c2ea8009024e 0x1aec3ae85090a4a))) (q (q (w 0x156c46f43018226 0x1acc2aa82e7059a 0x6bc00481250182 0x23d428e889909ba) (w 0x123c08983010d7a 0x124425283b30d46 0x12ec37d86af0e0a 0x1d443c7875d0b12)) (q (w 0x21543e5873f078e 0xc061e3873f0f96 0xf1c39f807f07a1 0xd1404183ce8977) (w 0x1bee247875c8bab 0x156c2e8866b0bad 0x13740d78555059a 0x104418042cd8a3a)))) (q (q (q (w 0x22180c7cb0eba 0x1f2c2ea83010976 0xf4a180c3c70e7e 0x122a25dc3450106) (w 0x15a22e8c3230856 0x137c0c5855502ca 0x204a2eac4ed09e6 0x156435f45d78cb2)) (q (w 0x200643a87ca8ea3 0x12ec004482b8d62 0x1154266882a905b 0x1d741c787cb0896) (w 0xfa435f44cd8e7e 0x1494060855907d3 0x21bc1f4482b8822 0x136c00483231056))) (q (q (w 0xd0c1a283390d76 0xe3c1c087cb064a 0x1af4292873f0eba 0x1d421f4c301106a) (w 0x115422b80bd0fd2 0x13923f4c4110896 0x1fa4416484f8c5a 0xf1c3e584e109b6)) (q (w 0x1cfc3ae838f06e6 0xfa418088350d7a 0x25e41b585d48fd3 0x2f44ca84df0f36) (w 0x10444c884551002 0x12ec1e98009010a 0x17563ae873f0f96 0xfa42ea87e90d75))))) (q (q (q (q (w 0xf1c1808835071e 0x1c02180c75d0e7e 0xb6c35943c787ce 0x1f2c45a83c887d3) (w 0xf1a1e4c75d0e7e 0x1a1c40086b10556 0x115422b86bd0602 0x1f2c225870b0d2e)) (q (w 0x1bac02a8488878f 0x17561c783cd07aa 0x112c3ae873f078e 0x1bac1e443c78f96) (w 0xf1c1c083cd0baa 0x1cfc3e5844b08aa 0x1ec442443c78eba 0x49435982e707ce))) (q (q (w 0x1a8c0a984910d7a 0x1cfc1e38339094a 0xc04343875d0f96 0x1d7422b8705091e) (w 0x1f2c1e383450012 0x2ec24743c98e7e 0x1d7400483c9089e 0x1f2c39f83c7068a)) (q (w 0x1c061d683f28793 0xce418086fb1132 0xf243e5873f078e 0x1d7439f83c90f82) (w 0xb8417383e88793 0x1f3c05e85251006 0x10ac33f86a3089e 0x1af42488483094a)))) (q (q (q (w 0xc8c1b984e109b6 0xe3c00483390702 0xf1c1a2875d0792 0x122a1f4c73f0f96) (w 0x136c35e83e91056 0xe3c004832509c2 0xf1c1a2875d0792 0x14e21e3c73f0f96)) (q (w 0x157427c8545100a 0x21c04480088793 0x1722241c6af07d3 0x14941e445c98042) (w 0x103c35f87cf07ce 0x1f2c35e83c707ea 0xf1e18086870eba 0x2419183af0abd))) (q (q (w 0x14643e583450672 0x21c21e4c8350e7e 0x14840f383c90fc6 0x103c20184dd0a32) (w 0x1d7439f87cb0822 0x1bac22543c9906a 0x19a237dc73110e2 0x1acc26e852305ce)) (q (w 0x16c09385210a3a 0x2ec191800906fa 0x22d42c4862f075a 0x20d424781130922) (w 0x1bec19c84a50d46 0x1d7439f87310f96 0x2584166851886fb 0x1acc21582e70646))))))) (q (q (q (q (q (q (w 0x2ec09280c1089e 0x1a8c1be88990012 0x44c37d8339094a 0xf2439888b5091e) (w 0x1f2c2c483c7106a 0xb36270875d0e7e 0x113a1bec5230a79 0x137c4ca43c79046)) (q (w 0xb3435d8343106a 0x1d743e5840f0e7e 0x147431f837c8793 0x88410284df0b76) (w 0x26ec229437d92e6 0xaac4d345bb8896 0x20042b886b10cca 0x22542ae869701a6))) (q (q (w 0x16ec22b83c90e16 0x13b427a84f702d6 0xd0c2c486bf09be 0x20d43e582cd0d76) (w 0x1cfc3ae838f0702 0x12e42ad85d68793 0x5ac05e82910aaa 0xdac01084f30012)) (q (w 0x1ac4191873d0556 0x34c40086970856 0x2254266870b0916 0xe3c1e4840f0dd2) (w 0xd0c3ae85890702 0x1f2c39f82cd0d76 0x2420884888793 0x1d742dd80230dd6)))) (q (q (q (w 0x1f2c1a183d50f1e 0x1aec1e485a10e7e 0x172448d44b9859a 0x12e427a84df0df6) (w 0x212c39f834307aa 0xf2416686bb0b42 0x12b225cc7cb0eba 0x123420183b3094a)) (q (w 0x13d426f86fb0a3a 0x1684425878f06f6 0xf5425c80570eba 0x1aec3e583430792) (w 0xdf2266c73f059a 0x12341d6832306ce 0xf5403b878f07ae 0x1a1c2c4884b0686))) (q (q (w 0x15c3ae85a10602 0xf5425c80870d5e 0x1aec3e583430792 0x13340b5873f059a) (w 0x100c2ea88dc8603 0x1aec1a184b90602 0x1d7439f87cb059a 0xc060b58218859b)) (q (w 0x114a1bec5c10405 0x10944b443c9931e 0x76225cc48f091a 0x20744f1818f02c6) (w 0x154413a8258899b 0x16c26645a18ab2 0x27ac1e944cd93c6 0x175639d83d28b93))))) (q (q (q (q (w 0xd322ebc5270b05 0x18be22a844f06be 0x1562334c40f0ab1 0x1bee207855104ea) (w 0x103c37d82590ab1 0x1cee0e5892e8e0b 0xa7a2e8c8790ba1 0x17c4f1473f830a)) (q (w 0x1d761e983d10686 0x13b427a819f0315 0x1ec6188809c8f37 0x14623e5c3b30a65) (w 0x13d23f4c5211146 0xd7425c48018686 0xc8a401c3d507a2 0xd0c3cd482b867a))) (q (q (w 0x66c12e829c905b 0x6364aa818d02ca 0x152241ac5b70b21 0x170410048538c9e) (w 0x215e11f828c90ab 0xd0c3f985d51129 0x228e1a184f28bab 0x237e1b5836108a5)) (q (w 0x18aa47cc17109a5 0xecc28f462b8c6e 0x14ca28fc387091a 0x9427a491b83e2) (w 0xcf42e849558046 0x140a2e8c455089e 0xa427a496191be 0x2026404858292d3)))) (q (q (q (w 0x5a24bac0bf0aa9 0x14942c1497983ea 0x269e138825c931f 0x151a4f5c35f069d) (w 0xea429049ff89a2 0x1e434343a98a36 0xf743464a018d6a 0x28161f0853e9407)) (q (w 0x29a4c4c3dd1311 0x210c3574a0780de 0x282624b86b89087 0xf0a505c4a1098d) (w 0x12144714a0d87ba 0x238e16b83a90a42 0xea428d891b05b9 0x210642085a89237))) (q (q (w 0x862471c8e31235 0x1e2c23f4a0f839e 0x1ac23c5c5890932 0xc0c17f47838f06) (w 0x84402a88fa85ff 0xb744fc88fb842a 0x5a4509c1bf1423 0xc1c3d48783142b)) (q (w 0xadc15d82bd0622 0x117c22786b6942f 0x6fc0b44a1988ae 0x205640a85729437) (w 0x94c35f87cf0aba 0x20242b94a1d846e 0x287e2a986be9013 0xb84404855b0aba)))))) (q (q (q (q (q (w 0x1af42928a1d05b2 0xcb43144a1d89f2 0x154c34187669443 0x156c3c685849447) (w 0x1c342ba478d8936 0xf7c1bc87b88e1b 0x24a41a54a258b12 0x28a613b82d8944f)) (q (w 0x6860d0819b0421 0x105a515c6f109c9 0xd40844a2d884a 0x6fc32382dc945f) (w 0x28a61378a289463 0x16242558a030995 0x16241ef88d69467 0x22461f3889091af))) (q (q (w 0x189c26a4a3582aa 0xde41e04a378b2e 0x28ee209862e9473 0xe623c5c3dd0f15) (w 0xa8251ec48f10f2 0x96c16d4a3f8306 0xc0c3644a41900e 0xac40b446c98d86)) (q (w 0x12843554a43856a 0x157434a46ab892e 0x29162c4870c8d2b 0x17e2301c5890c05) (w 0x162419683e100f2 0x2941d880748bf3 0x206408343b1813a 0x9cc16c4a47821e)))) (q (q (q (w 0x292600e8209020e 0x5e410b8021148d 0x9410c4a478066 0x1d5c35d81870ec6) (w 0x14fc35e84f709f2 0x132430e8645109a 0x1a1c250815307ce 0x7dc160821b045e)) (q (w 0xbbc52381689497 0x285c525831705e2 0x162400286a30d2e 0x13dc2774a478f52) (w 0x157435d85711497 0x234c50c86bf0f9e 0x32626780c90172 0x115c3438153098d))) (q (q (w 0x324083810b006e 0x3262508a170b12 0x1ae435f845f1335 0x37424785590d6e) (w 0x133c06480d3017e 0x1bfc287850d06e6 0x19c430087e70efe 0x1494424866b0cea)) (q (w 0x2416a82d10d7a 0x8440d787570396 0xb840fb85890582 0x1f3c2c740c98942) (w 0x149442485590cd6 0x26fc0d786bd09b6 0x2ec05f80bd05be 0xa1c418458f8d76))))) (q (q (q (q (w 0x289430b86bd0de2 0x212c0a986b90992 0x16439d83dd0d0e 0x23ec35a807700fa) (w 0x3b40e587d7042a 0x12842c4858f0012 0x1c8a143c6bb09f2 0x6bc35e87cf0a4a)) (q (w 0x2e416f89bf0aaa 0x3443e88569016a 0xa1c0878107085e 0x5ac0bd819d0d76) (w 0xbbc0b484a10192 0x1ea418b82e105e2 0x1afa05aca170d46 0x1d5c28d84d90482))) (q (q (w 0x1af429186bb08ce 0x213429e84f91396 0x132430e86450a7e 0x984250815307ce) (w 0x8bc113868702d2 0x1a5c05a821b0456 0x7dc2c482c10d46 0x5a205aca470f52)) (q (w 0x8400c810704e6 0x27e416c811f0012 0x82c113822b05ba 0x2d43d482f3062e) (w 0x2922064c697142e 0x156c46240d1804e 0x1af41418525109a 0x34410c875705ae)))) (q (q (q (w 0x1ae41f384970196 0x7dc160868702d2 0x47c00481230436 0x8ac113822f0192) (w 0x285c05a82f3062e 0x1ca064c7a90d2e 0x1cec0a18147076a 0x8bc125824d0192)) (q (w 0x89c11581690196 0x1ea450b82f3062e 0x322039c0b50d2e 0xbcc03982db0236) (w 0x156c4734073816a 0x32629187ae816b 0x162450689a30a1d 0x123c06282da81a3))) (q (q (w 0xdcc1bc86b9024a 0x6bc35e852501a2 0x1ea44fc81cd13f2 0x133c52540d180ee) (w 0x1f9c322850d0a72 0x1d6435d86170c3a 0x1a1c0aa83e71122 0x1ad42358525010a)) (q (w 0x162410780d10d7a 0x6bc18b82a300e6 0x3463d489f9039a 0x11ac0a8855d1489) (w 0x1aac107c6a30d7e 0x46c06181250aaa 0x5a4403826f04f6 0x1fbc06882170336))))))))) (q (q (q (q (q (q (q (q (w 0x3bc3d483170546 0x272c2bb40d180e6 0x158c3d286ff0b0e 0x291430c861b0ac2) (w 0x12842358151098e 0xbcc35886a30556 0x1cc2c480d105c2 0x27bc061855481a3)) (q (w 0x32606486bc8337 0x26ac143c5250d79 0x27e40e6846b02aa 0xbbc10d80730b12) (w 0x1a1c113822b02d2 0x3463d480d1045e 0x20431e877f1465 0x133c4de850d0112))) (q (q (w 0x1284351458f835e 0x11ac0aa89aa8e47 0x113c45880e88e77 0x15d44d88944918b) (w 0x186c32286ff1366 0x11ac39d87590c3a 0x86c11786870556 0x1ac403987a90b12)) (q (w 0x268e0c3821691cf 0x22442c786bb12aa 0x1af4235858902aa 0x18ac286458f839a) (w 0x1aec3e784f909ca 0x26f40b581870aa6 0x163c3438081042e 0x73400486bd0a4a)))) (q (q (q (w 0x9ec51487ab035e 0x9be177831704de 0x5a4315c17913b5 0x22460df81cb0012) (w 0x854040807d0011 0x163c00448919122 0xc5c50a81a10396 0x178c24f858705c2)) (q (w 0x272c39d822302c2 0x15dc2b0856309fa 0x1e9437f85751362 0x1a1c3ac86190c36) (w 0xaac235826f1122 0x34403987a90b12 0x2222039c8e70d62 0x32429e40d18c6e))) (q (q (w 0x9c10b40c9909a 0x7b4509426f8042 0x1e3435c458f83e2 0x30c35181250aaa) (w 0x7a417b811311f6 0x94c16c82df05c2 0x9a41d1835883d3 0x160429c81df032a)) (q (w 0x1232134c53b0b06 0x14621acc3930242 0x1aea39dc51b00be 0xc741f8478d89ca) (w 0x16c16d43ef87de 0x22461ee84c887e3 0x762473c88912ce 0x14ea0ecc21700ae))))) (q (q (q (q (w 0xe4084496789f2 0x1ada519c15d144b 0xde435c4a4787f6 0x292e1bc847e9493) (w 0x23fa526c1230915 0xdac28348ff8a4a 0x29460dc850c949f 0x294e26c89dd11a5)) (q (w 0x11f422d8463008d 0x1804305843908f6 0x1a8c24d85810cd6 0x30c35c87810296) (w 0x11e1fa86b7082a 0x11a2afc55f0011 0x22dc2ad856904fe 0x234c2af84150172))) (q (q (w 0x148c1d983b7075e 0xc841ce8383121a 0x11e1dd84d90a12 0xb2435182e10295) (w 0x228416785d3022a 0x16c02886b30f7e 0x14840d7871b039e 0x1ae43c080090722)) (q (w 0x19fc2048429081a 0x103626c8683046e 0x7cc0f8814b0d45 0x157e29185330fda) (w 0x58c0e1850712a5 0x13bc0d282168e37 0x1c6c0b481d302f6 0x304359855f0f6a)))) (q (q (q (w 0xe44004876504aa 0x1e0445583730796 0x1cc42b284350d72 0x19fc341840d0aa2) (w 0xd1c19d80470646 0x11e19284d90686 0x196408688210ae5 0x1ad425b871714a6)) (q (w 0x13642a8855b008e 0xf2c2e886b88797 0x13dc0d481ab0696 0x74c0bd84ef1252) (w 0x17c02384d902d2 0x254c1b0871a8797 0x1e0c1e581630386 0x30405b80bd0d62))) (q (q (w 0x14062824f04aa 0x6a414f424f89b2 0xc842f388d286c3 0x11c02f83cb872e) (w 0x52c274440d89b2 0xb3c2e981130592 0x78c0e187bf1142 0x9641b0816903ca)) (q (w 0x10242a88565086a 0x10341c383230cfe 0xac01488c7025e 0x93c00483490682) (w 0x6bc02384d90d66 0xc8a127c23700be 0xf2c26c838710de 0x93c3b282d70682)))))) (q (q (q (q (q (w 0x93e02f804709b2 0xf2e1a58005082d 0xf2a206c3490e11 0x1b02274c323070e) (w 0x13a418e83410f26 0x93c2ac8683081a 0x11c26c851500be 0x13a61c98008849f)) (q (w 0xd0446987951275 0xea4023831f067a 0xd2a2e9c4d9049e 0x1406080bd0ba2) (w 0x231c0b185068ba3 0x174400483490a66 0x146c02383930812 0xea42e983230d06))) (q (q (w 0x254a2e8c4d9049e 0x157c359858f04a6 0x19fc28d81690a0e 0x13641d483230d06) (w 0x157c0b185328abf 0x10142a88565086a 0x12dc001805d0696 0xc8c2e886b9072e)) (q (w 0x93c28d83a90ba6 0x11c35a84d906e6 0xe5e19088aa849f 0x9242a98a230a99) (w 0x10d60b2850712a6 0x9640bf836109dd 0x10d42b481690aa6 0xe5c46984490886)))) (q (q (q (w 0x1c0e781d10696 0x24340f380470006 0xd8626c824f0a42 0x1364206839711a5) (w 0xf2c469440d849e 0xd84206839709b2 0x14ca1b0c24f008e 0x118c2ed43978642)) (q (w 0x246421c85f308b6 0x14e431f87b70c02 0xfd4050868707c2 0xebc28388d3034a) (w 0xe5c191839d076e 0xd2c27b8955003e 0x142435b812f118e 0x148c02386b5064a))) (q (q (w 0x93c290890d03ce 0xd2e1b0847509b2 0xd2c425805b0819 0x1364127852106c2) (w 0x280410d80a08697 0x1efc2de82070402 0x73c0e880510d5e 0x93c29081af1062)) (q (w 0x11c097836306ba 0xd2c494816b067a 0x1054469424f89b2 0x199c14e86b086c3) (w 0x2e4086869708ca 0x1d9c1fa80c51376 0xd8445b855b11a6 0x1adc097824f0012))))) (q (q (q (q (w 0xcf41a083631252 0x13641a5831f06be 0xc744554047808e 0x67c02f812f8a0e) (w 0x11c38384d909ea 0x240c381d2849f 0x15442a980c5049a 0x67c28a812e8683)) (q (w 0x11c38384d909ea 0x87c06a8592825f 0x804148828d043a 0x15cc33285c10b9e) (w 0x74c3d482ab0582 0x6240c386b10d5e 0x1a5a06ac1af02d6 0x744ca80d5021a))) (q (q (w 0x1c1c27b85410f36 0xa74140855b04c2 0x9ec2b288d31376 0x93c0b3834104ea) (w 0x35626c804709ea 0x15c2086c49708f5 0x43430786ff08be 0x104c35c86b70f02)) (q (w 0x3540c380090f2a 0x156c2b288d307ea 0x136427a81670682 0x93c023870709ee) (w 0x356097890d06e6 0x314086c5e50011 0x154c3418568825f 0x71c127812f04eb)))) (q (q (q (w 0x13d40cf80d502d2 0x4be023870709b2 0x43400282550f35 0x4bc2ac410d89ea) (w 0x5a40e181c7021a 0x13d40cf824f01aa 0x356023870709b2 0x59c0c2858f04b1)) (q (w 0x2804110865e825f 0x20c41c880a10d0e 0x1c1c27b810d0f7e 0x148402384f502d6) (w 0x136406a851b0a46 0xaa441a410d8d5e 0xa3402181bd054e 0x17042e78201040a))) (q (q (w 0x1a1c110853b0c96 0x1ea43cd89550142 0x43416082530d62 0x154c11b812f0d5e) (w 0xc7c1b3836f0ad2 0x5ac27b85090a0e 0x11c38384f5033e 0x7b40ed81670a46)) (q (w 0x146c1d4853303e6 0x26e2086c4d901aa 0x11c06288d3063e 0x14ca023c10d09b2) (w 0x154c341856902ce 0x35428d83a9008e 0xe341e8404789b2 0x43604283d081ab))))))) (q (q (q (q (q (q (w 0xa7c14d808111b5 0x14403a412f842e 0xd8c05280a102b6 0x214323424f863a) (w 0x1344396858a84f7 0xd0617882dc8503 0x1e0a1a5ca170215 0x11ac34e43618582)) (q (w 0xe76062825c872f 0x1a1a1cbc45f072d 0x18fc29c43cb845e 0x1036326858287c3) (w 0x10d6329872b09c9 0x84222dc8ef09c9 0x2f412e451580ae 0x252a2a6c29f0536))) (q (q (w 0x56434386a307ce 0xc5a2afc14f02ba 0x5a43d385d185f6 0xd2c21482730fa2) (w 0x139c318877f0abe 0x5dc0c286bb09f2 0x114c14f832502d6 0x1adc071844f053a)) (q (w 0x285c3c187bf08be 0xb0422b85890dfa 0x5a411885d08ba7 0xac1b18273007a) (w 0xa7c087810b033a 0x1adc071829d08a6 0x174622b82b708be 0x1dca2edc0870eb9)))) (q (q (q (w 0x145410b45e5839e 0xf0c46586bc8a2b 0x28041ef87610406 0xb3435786870d6a) (w 0x11c35f45e78f7e 0x6940cf82168be7 0xc741cd86ec8c1f 0xb740e588da8737)) (q (w 0x122c355464b85b6 0x17ec2c5465f8922 0x1e5c02482028ccb 0x125c2f8858b06fe) (w 0x1c744ab84c50b5a 0xc9c3a0853d0a52 0x12cc33283c3078a 0xd8c01e432787ba))) (q (q (w 0x114c087802b06ff 0x251415485768be3 0x16142c383e50a6a 0x6c01e4665898a) (w 0x1a7606581108ccf 0x266a384c053135d 0x39c51f471b896a 0x1cb625989888e3b)) (q (w 0x176a340c4b70d01 0x12cc49e45db8006 0x23c00180908ebb 0x24625a899c811f) (w 0x22423b9c4b31419 0x95c0cd47818966 0xcde25983368337 0x239a3c9c4b71109))))) (q (q (q (q (w 0x12d400a47958966 0x12d61778568802b 0x4a23dac0211209 0x1392094c003000a) (w 0xe3440147d189a2 0x1dee2c4877a8fdb 0x247a41ac5d305ce 0x1e9442448858b12)) (q (w 0xfd426785569123 0x22ae02f87488aaf 0x23ea45bc2c10f7d 0x16243de48c780b6) (w 0x13bc49485068f7b 0x198c3bf87589197 0x1a1c34b84f70aee 0x2401280810f86))) (q (q (w 0x290c0e184df04aa 0xa8c50b82b51196 0x174c2c4829f0542 0x85c28a821106c2) (w 0x1f9c292850c91cf 0x156c2ba88ef8cb2 0x137c35e85d30aaa 0x5a446581c3099e)) (q (w 0x2fc15182b50562 0x8446d80090536 0x84428a81af11ce 0xa6a473c361042e) (w 0x290c38ac29f0e2a 0x84410b84db0386 0x1c5410b49058a2a 0x1aea48fc5151233)))) (q (q (q (w 0x2043438697146a 0x285c15180090b12 0xa8405f85589277 0x85c48f893b04aa) (w 0xd8447389050a2a 0x13e44778576920b 0x174c35d87cf0d7a 0x6bc47381c30546)) (q (w 0xd8452189050422 0x145410b83610e2a 0x1af40e181f48e2b 0x1a8c292896500da) (w 0x1d64265868702a2 0x16241ee85390a46 0x1dfc33086450ba6 0x61435d84f90cc6))) (q (q (w 0xac40b48a170d2e 0x239e1b0871502ee 0x85429281c30d79 0x16243ac8687010a) (w 0x198432285390ba6 0x285c34b86630efe 0x1ad40bb82b102d2 0x1aec27c857711ce)) (q (w 0x174c1b08715030a 0x8540f280a291df 0xf5c3ac8687010a 0x5a447386b511de) (w 0x162450b82b10d2e 0x15dc331877f02ee 0x61435d84f90ba6 0x1782473c3610e2a)))))) (q (q (q (q (q (w 0x21242b084d706a6 0x14a42cc83f9098a 0x259435184a10b0e 0x139c473831705c2) (w 0x1bc43d2877f09ca 0x15dc32c865b0cc6 0x5dc0b585d30b12 0x1c540c286bb09f2)) (q (w 0xeac03a43f986c2 0x191c1e880a300be 0x1ad4343808510e6 0x1d61eb83dd07ce) (w 0x135c0ca826b12dd 0x1e94272853f0b0a 0x149429586f10c8a 0x185c30e86190482))) (q (q (w 0x128403a84c51172 0xc5c17089650d46 0x1aec27c83f90546 0x5dc0b585d30b12) (w 0x1d61b08715030a 0x1c44484826b12e1 0x2512135c61b0dfe 0x14fc2bb8329032a)) (q (w 0x1bc432286ff0f8e 0x1cb430b861d0c36 0x174c2c484cb11aa 0x1aec27c814f02d6) (w 0xf741b08715030a 0xf4a194c6b500ea 0xeae1eb8687010a 0xc943bf84cb0956)))) (q (q (q (w 0x16242bb87210cc6 0xfe627c814f0ba6 0x132c25583250755 0x198c378877f0f8e) (w 0xeae2e985890cb2 0x14ac30b826b1455 0x128441a84c70a4a 0x13e42e9858905ce)) (q (w 0x574393853e89af 0x65430e86970c8a 0x128426b84c71362 0x53c2e985890756) (w 0x25120cac3f909f2 0x9aa195c5390656 0x14e411185250af6 0x1bc432284e50a7e))) (q (q (w 0xabc46a86170c3a 0x1a1c34b83e70eb2 0x654351815b02b2 0x13e40a785d30b12) (w 0x61435d807502d6 0xfe419483610e2a 0x61403a86bb0652 0x1d61b0871502d6)) (q (w 0x146c28c805f03a5 0xb0403a87be832b 0x9ae123829880eb 0x22dc03a83e70795) (w 0xca604380088533 0x1f221d5c0890c69 0xd0c004805f0602 0xa6410d836101ca))))) (q (q (q (q (w 0xc0619288b700ea 0x8341f482470535 0x8ac11381690562 0xf2e1b08075116e) (w 0x1a5c4b280cb0299 0x54c0aa84910d46 0x1adc44684b1029e 0xf4419287090602)) (q (w 0x34c1d583cb07a6 0x8bc34382990ba6 0x1d4115822702d2 0x6143e44301916e) (w 0xa6410d829f02d6 0x8ac11381690562 0xeae1b08075116e 0xeaa048c0910d71))) (q (q (w 0xfe618083d3064a 0xfe4106826b07d1 0x89c0b482b10602 0xd8403a88b70456) (w 0x162424b84c484d7 0x1f0c35d43018ba6 0xeaa1fcc325065a 0x13dc1fc843f01a6)) (q (w 0x187430086450a7e 0x174c2c483010c2e 0x22dc03a821b06c2 0xcb41d544d78532) (w 0x5a4158873f0d76 0x1d445b822b044e 0x37c3c243ab86c2 0x2594065814701b6)))) (q (q (q (w 0x55424886a30d2e 0x2234258814f02a6 0x8bc34383610ba6 0x22dc115822702d2) (w 0x151a258c0d300ea 0x19e435f85298aba 0x133c31f82370492 0x61427a853f0536)) (q (w 0xcb41fc86bb09ee 0x1ae41d584b1064a 0xac414c821b09ae 0x22dc115822702d2) (w 0x1aea1d5c36100ea 0x14fc27b87c309f2 0x1a5c3ac861d0c8a 0x86c2e9858901c6))) (q (q (w 0x22dc11786870532 0x147a1fcc36100ea 0x1a8c1a5870b0242 0x53c0a986970d72) (w 0x132c3ac83010f9e 0x1924378877f09ca 0x2427c853f0c7e 0x5ac0c1820909ba)) (q (w 0x1aec124824704e6 0x162439f829d053e 0x1a1c14c821b0ba6 0x89c0b482b1045e) (w 0xd8403a88b70456 0x283c12484de82a7 0x1aec0c284ef0536 0x1dc29f84f709f2)))))))) (q (q (q (q (q (q (q (w 0x55430e88d70c8a 0x2434b83250eb2 0x39c07280e307f2 0x16241d586b702a6) (w 0x1a1c14c821b0ba6 0x89c0b482b1045e 0xd8403a88b70456 0x1392135c26b0d6a)) (q (w 0x155c272434b90c2 0x18fc30086f1087a 0x13e41fc853f0d6e 0x6143e486bb064a) (w 0xa7414d80d302d6 0x86c2e985890492 0x89c0b482b10532 0xd8403a88b70456))) (q (q (w 0x13942a185708757 0x180437886ff087a 0x14fc35b863f0c86 0x1aec19284f907f2) (w 0x16240b581850f92 0x1d410d83610ba6 0xfe60698299116e 0x37c20c87c10011)) (q (w 0x124434b86b901c6 0x162426287590602 0xd8434382990ba6 0x8bc13587e507de) (w 0x22258c8b700ea 0x1f0c26f8029141e 0x14fc27c86bb1196 0x91c258861d0c8a)))) (q (q (q (w 0x86c1e583f90536 0x89c0b482b10532 0xfbc115873306c2 0x22dc1358075045e) (w 0x1cc435c43cb8d7e 0x131418087cf0922 0x1924378877f09ca 0x106427c853f0c7e)) (q (w 0x54c35d816b048e 0xf2c39f829f053a 0xa6410d85d30b12 0x8ac11381690562) (w 0x9ac3f283ef06c2 0x54e45b8075045e 0x156c0c287030d75 0x54c12483ab0536))) (q (q (w 0xac414c821b0ba6 0x22dc115822702d2 0x14ca03ac36100ea 0x1b9a0a9c51b0752) (w 0x289c27a424789f2 0xc1c8874884d7 0xc061bc85108533 0x2321b0c1cd1421)) (q (w 0x185416d43ab80aa 0xf2e17781670fb2 0x288a1fcc0e30539 0x5fc26d44b184a6) (w 0x94c4a484d784ea 0x150e0ad86a28a3f 0x160a2abc9831489 0x116e29284d108b6))))) (q (q (q (q (w 0x13e42a388050a75 0x1764176459989a2 0x1bf44d542ed8b46 0x56c0a785890d0e) (w 0x174e3c1807302b2 0x77c29582eb0d46 0x89413682ec8a57 0x1d4292884d0b02)) (q (w 0x1ae41b9847e84db 0x86c08981230192 0x1af40e6836105ba 0x182c32287a504da) (w 0x132430b861d0c32 0xb840a787a90b12 0x56c34383e70a56 0x3263c180730d46))) (q (q (w 0x5e41cc83e9042d 0x33c0b480090642 0x1c240a58273016e 0x6fc2e9821b091a) (w 0xb7416d81cb039a 0x125c2bf86b90246 0x56c0ac80c90922 0x1e0c03987a90d46)) (q (w 0x9b625080c985c2 0x4aa176c55d0d7d 0xe664fc82dd00ba 0x262a2bfc4f90ae5) (w 0x93435f45d38112 0x133c3d385470bb3 0xb6428d8361046e 0x14942bd86bd039a)))) (q (q (q (w 0x19e417087a90a46 0x1cc0a787810c2e 0x178a2bdc26d0f06 0x158427e879506ee) (w 0xd842ae84d50d7a 0x5842cb862709f2 0x14f42c0821b032e 0x19143d2857b1136)) (q (w 0xf743c0861d0c32 0x1e0c039814f0f52 0x324174852b05c2 0x9342a9437784da) (w 0x26f40df817902d2 0xfa40048215042e 0x1ea43c187d70336 0xddc35a855b05da))) (q (q (w 0x204c34b419b85c2 0x19c43bf86ff0abe 0x16240cd85810cea 0x1ac4136878300e6) (w 0x157c1f385f48337 0x86c117815f0d0e 0x1cc3d485890336 0x57e06481330f06)) (q (w 0x7343d7838d0731 0x57c29185250d7a 0x32409983770d6a 0x3263d4878305c2) (w 0x93410c818709b9 0x284400487a70112 0x1ea43c182d913f2 0x66e27c84e482bf)))))) (q (q (q (q (q (w 0x11fc308826d8e56 0x137400489850226 0x5e424d816b0d76 0x5a4351821113ea) (w 0xbc417782f30612 0xe441c686b902be 0x1ebc1b980730b12 0x148c0e6851b099e)) (q (w 0x1ea429286bd0f06 0x4943c586b882bf 0x137400489850226 0x8442f289f502f2) (w 0xbcc18481690d46 0x1cc0a782f105de 0x1ebc1b981cd0a36 0xc2635a87a90f06))) (q (q (w 0xc241bbc3151421 0x149435e81cd02be 0x1e0c03987a90a46 0x1e0c18a807282bf) (w 0x284418680728613 0xc2618487830f52 0x22c2295c40f0aa1 0x48c2464551881e)) (q (w 0x1cc2c4855e8af7 0xf4435a45e18f06 0xf5c08686b48beb 0x1ea42c484c90f02) (w 0x4363c18073029e 0x43434383e70991 0x19ac3f3850f06e6 0x1cc0a785891092)))) (q (q (q (w 0x1af40d7815f0192 0x1ea43c18309039a 0x1a1c37e84aa821b 0x1cc0a7858902b6) (w 0x432338c0ef0f06 0x43633886a30942 0x128435c857b0d45 0x19c61b98491092e)) (q (w 0x1f9c3d2850f1092 0x32408686170c32 0x73435e81af02be 0x4363d487830612) (w 0x1a8c30c84a11121 0x43434b81590bc2 0x32418481cd0d7a 0x3263c187a900e6))) (q (q (w 0x65c11085a30609 0x1d41f385390a7a 0x5a44ae83ca821b 0x57e11782330462) (w 0x434343815d062e 0x212417082e905d6 0x187430c86450f4a 0x1d435980c9050a)) (q (w 0x4362928509142e 0x43a182c589084d 0x117c01b86b701c6 0xc5c17882ef02d2) (w 0x53c184c15f08ae 0x1acc2c484c9098a 0x5a2213ca1700ea 0xbc417780a5006e))))) (q (q (q (q (w 0x57c3ed83170ffe 0x157c18445a3829e 0x1d435980c90b12 0x1ad42d184c7142e) (w 0x1a1c21383d707ba 0x1624284810d060a 0x285c03a86b30192 0xc2622f86b6821b)) (q (w 0x15449f442781c6 0x13ac0bf83d512ba 0x94c1c8852109ba 0x24fa2d1c0750d66) (w 0x8c4ae85cd0256 0x1f6c00482b90056 0x178603a86b3142e 0x148435b84eb08a5))) (q (q (w 0x115c49f805d08be 0x137233ac0750d66 0x94c4ae815302fe 0xac22983088e07) (w 0x19d4381471588ae 0x1f6c38a800903a2 0x1d43598253142e 0x1a5c35e80c9052e)) (q (w 0x19d4213829e8ceb 0x1a5c0868a170192 0x109c1fc8308884f 0xc2634b8a170192) (w 0xfec213c5550d7d 0xc8425a467587ea 0x147430185330cea 0x49c02e86b90fc2)))) (q (q (q (w 0x7443d582df0226 0xa7406980df0012 0x3241fc86b70fb6 0x1a5c08686bd142e) (w 0x236225ac0750d66 0xea438546038726 0x115414f844f09d6 0xfec35b83a981c6)) (q (w 0x1afc1fa86030d72 0x1c4400a467583a2 0xf7430486130cb2 0x152426286550cf2) (w 0x4342c4855d0482 0x94c35f82370d2e 0x1d435980c9096a 0x114c27588e2802b))) (q (q (w 0xa7c20d85a30846 0x5435b80e30752 0x19d40e8825108ea 0x43435e84b504a6) (w 0x1d43598697142e 0x1f2c28e40158192 0xe4c49082dd0fc2 0x74400a86b9024e)) (q (w 0x1acc34b810d0d7a 0x904262401580ea 0xa7c2f086b507ba 0x162400a800901be) (w 0x43435e8133142e 0x94c35f82510d2e 0x1d435980c9096a 0x1eec3c040158612))))))) (q (q (q (q (w 0xf9c2e3884c821b 0x57c35f86870cee 0x24cc129821b0d7a 0xbcc0ac87ab062e) (w 0x285c03a86b30192 0xc2600a86a30d2e 0x1f7435e875d0d69 0x1aec087851b09f2)) (q (w 0x8c40f681e109ba 0xac0118189003a 0xa7414f895d04a6 0x1f6c00480df0572) (w 0xbcc0ac83170ba2 0x285c00a86a30612 0x1d435980c90d2e 0x1ae44648896802b))) (q (q (w 0x148c16e81130246 0x1914426853d0d7a 0x132430b861d0c16 0x162411083e702aa) (w 0x1d435982f30d5e 0x8c4119895c8613 0x1a1c0ad83170753 0x1acc06482f30612)) (q (w 0x904263442380ea 0x1afc07785890dfa 0x1d435980c904a6 0x108c00a86a302a2) (w 0x23c40fa4423802a 0x196c1d4806d0f4a 0xc2423585750d0e 0x83c2ae896512ba)))) (q (q (q (w 0x1afc21182a3056a 0x1d435980c904a6 0x5f414d4309802a 0xbbc1788169056a) (w 0x1d435980c905b2 0x24c2184c3090012 0x174432442385e6 0x157435e86bf0a3a)) (q (w 0x1dec44285230a4a 0x1d435980c90dfa 0x7f4267878c896b 0x26cc1298553008e) (w 0x1bc432286bf09fa 0x1874120855b128a 0x11ac26388850c2e 0xb8435780c90b12))) (q (q (w 0xbbc0b4819302a2 0x1acc29286bd05e2 0xb8425a44eb80ea 0x1a8c0a8830901de) (w 0x1d4c35f44b5802a 0x11ac26382410b47 0x16243518151096a 0x5403a86b30192)) (q (w 0x1d435983090846 0x1d44fc86b28613 0xa7405d82de896b 0xbbc1788169056a) (w 0xc2425ac251096a 0xc2603a86b30192 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(8,6775131975356348764950071230414920),(10,6174531608),(11,59485062437019035034756677438475403335),(35,16309379303),(37,129660024460957366941220875),(57,102816552321087),(58,516155),(69,7674777888649368436870),(71,113261375783055),(72,12618554794363924963398),(84,972895730972352647),(86,6937420966373282454330931436748870),(90,133602609111123),(100,1491007),(104,229255355842634),(106,1058466322915647630),(134,28413151322184753759911950),(148,102265051635847),(150,119859250954395),(151,55617340003333672558272650),(169,129207784276138),(175,1053945129424265361),(176,222104838832168),(198,599232499111764944048062873734),(202,8707921672960638042284),(205,196819494387750),(208,101716571013289),(236,70729023428980979902275750),(244,601695383127058353546542694474),(263,8928926743799055974425),(284,17833685210871661313736710),(285,1666395090622799925),(288,13023919280579532021789),(289,14352080331592878678034),(291,133056342933609),(295,515043812207750698914360205454),(308,940945655312424625848357388345),(309,8523413693231168536710),(310,233653133918246),(311,96768768532615),(314,133605830852786),(317,932349038459986065),(318,121508719665298),(320,34760565381074805980643366),(323,1917037),(332,8671005660219421343883),(348,100616656593031),(357,3468267142023601340442),(358,95),(359,3468267141473241481242),(374,1982581),(383,102266258841655),(384,13355924648408021327914),(386,1585317650597388305),(388,95668920877119),(396,932356186828841099),(397,819750800968704143),(403,262469887906621427404564193294),(404,932341339932188806),(405,911159233831650296156446580776),(409,121510599155912),(410,32039633624114613744893962),(411,50583441104958),(416,102815948423322),(421,108207863961089854363459622),(428,1058466873409249419),(432,1058449279075877039),(442,27506161805062804009533446),(443,846779546028294305),(445,127007620407462),(446,15975159617400802197518),(447,896308694488260742),(459,14362542169),(460,8043694750228364476572),(461,8634058125027780444298),(462,1089987120784113843),(468,842273747646161041),(469,927826745054322822),(472,435806883542358030672054009992),(483,7969961829221534875782),(484,73148055835491134084399250),(485,8633918500243850543278),(496,226506643931216),(500,113811198722191),(503,14027440272),(504,846779546229629067),(508,968375087236792473),(511,34457559077345613054541842),(515,118211795427475),(518,203967192465468),(529,102815746990219),(531,134154512908402),(538,1670892643272114214),(550,7933045819780329840787),(557,35063092001903540909342758),(577,113809252540462),(594,121510733349021),(596,14832844956),(597,1585318751786762257),(600,1094498966815842487),(602,842273747041935423),(604,986403230916870298),(605,968388282986668167),(614,579425458483194356600140841094),(619,73450877442072918235619495),(628,1058466322579603590),(629,57128164934671820575186969),(650,96768768655499),(655,73450877460089516103991465),(660,203417369460786),(661,1099011914909573335),(673,10805714972),(678,8929061902373466046630),(680,1094495120471548039),(683,601702334265679851421704847392),(687,193524852269150),(701,990912328102273181),(703,206715971493944),(709,28454928446),(710,213856219643910),(711,130304678682797),(712,213308745809960),(713,34456525915544702910005266),(714,224851335921670),(715,224853617901608),(716,35063092006408789804073008),(717,2941239),(718,423388947876921376),(719,3547451),(720,8966135548799832473746),(721,846779546565165170),(722,3350797),(724,28991799358),(725,3187043),(726,213310893555784),(727,3187015),(728,932341341542989963),(730,3350823),(731,3186987),(732,3350827),(733,972895730300936330),(734,20334755902),(735,2744623),(736,3547439),(737,916142128071780891859564265587),(738,101716906573977),(740,70730204160228680669446282),(741,3449143),(742,1058466322848465038),(743,3547447),(745,1040445326933483655),(746,1040449725315334286),(747,1711431637256339501),(748,102816485367922),(749,7933036814229268979851),(750,1090000867430719627),(751,3468267139824309649430),(753,222656742391880),(754,1062978716488294539),(755,827035228849805974715711488048),(756,224306009833544),(757,11584965139944509423645),(758,1585381974108504152),(759,8929282601847367581903),(760,4381532844222440085561630317002896),(761,15772475506),(762,114362766442574),(763,32644834475744670043947078),(764,255042247670909146304857948177),(765,3481935),(766,3514703),(767,3187027),(768,3383639),(769,1058466323049701515),(770,3449175),(772,3514711),(774,3416411),(775,128104850071694),(777,3514715),(778,1053937981860438171),(783,3837346154078292672529),(784,1035943925054292115),(785,1053958323832209555),(788,3984965150913935835206),(789,792729753027223687),(790,3449191),(791,8486470663288824971398),(794,936862532081139847),(795,3416427),(797,3481963),(800,203417369329714),(802,3481969),(803,103915594293390),(805,6936818041062713122950),(806,3121523),(807,3416435),(808,3449203),(811,481936842544365616),(814,10469253137),(815,115459191160925),(818,940948081870864000905694904375),(819,900812294585450633),(820,1094498968963571890),(822,25569247294),(823,522476936711864382),(824,12550119499),(827,208914927673436),(828,3383667),(829,55616491349509745386070151),(830,28186492990),(831,133605831188693),(832,34760417753075723381891134),(833,133605831123122),(842,133050571595792),(846,65288783476248604570755208),(853,14631010397),(864,8707921672962785788108),(868,981884786002575423),(884,1094495120471548102),(885,14832836817),(886,113813011112078),(887,968358042658816138),(888,3383655),(889,126454038577241),(890,126454038601817),(891,846779546229465235),(892,1058459725644046478),(893,1094498968963571893),(894,1245273),(895,3449209),(896,121510062260368),(898,73450582456316567458594962),(899,1094503917638443206),(900,111611974123661),(901,119311441690777),(902,4280068014049029718048),(903,3837346154080440352800),(904,206715971493976),(905,83022926962826),(907,27716730942),(908,522469239727571000),(909,12618090910408166268950),(910,968374537145409671),(911,423386748853665824),(912,3837386686476415598630),(913,1278045),(914,126453501706321),(915,1179729),(916,490938543704014888),(917,3481959),(919,522474187932762174),(920,1058466873409683663),(921,15638077608),(922,127008761249990),(923,986399382491603098),(924,111610564853903),(925,129758144512139),(926,977397681265098894),(927,1040432681274695830),(928,24763940926),(929,116562259992721),(930,71334740879533037279838348),(931,1094475876802961555),(932,8486466158039661658246),(933,1058448728514674830),(934,91277699689437103546294314),(935,1094477526137757846),(936,124258908258418),(937,1094478076094898346),(938,28723363902),(939,129204092354606),(940,1585318751786704913),(941,968386083359498375),(943,91277847263391892245962766),(944,11142671185715952746510),(945,1044962120431952007),(946,1094477525801844870),(947,16443408569),(948,208914457518133),(949,202317387653161),(950,118211527385238),(951,481941790346756134),(952,1062978716085379211),(953,183623744045070),(954,837771247731761298),(955,1044962122311065775),(956,12416549017),(957,3984893071327114821661),(958,226506375364664),(959,3514721),(960,193520221151264),(963,120407060603014),(964,102814874558598),(967,1040449725382910154),(968,100063276130355),(969,3948017612972844769342),(971,3481903),(972,6369280803736156874078513518837819),(973,8523413684433464967302),(974,963870386218524806),(975,3468267135425726169102),(976,792729753295634571),(977,2892119),(978,3416445),(979,12081045679),(980,12215238719),(981,103366643826827),(982,842269349062525062),(983,1062978718233223343),(984,6826015962937036996744),(985,94018647244934),(986,118211594018951),(987,3383631),(988,28413151322184754028347406),(990,257522661258232982507863982102),(992,990912328639307915),(993,1044962120432017583),(994,1040432130981970062),(995,196819494158374),(997,15906611372),(998,128650578813027),(999,133056611278947),(1000,13208386729564038815782),(1001,66196252509633430609363084),(1002,842269899086741643),(1004,102816619602090),(1005,842274297670213779),(1007,24361287742),(1008,129206173802669),(1009,15906513068),(1010,14295900304),(1011,3383659),(1012,8670987639222433071242),(1013,1040445877024571527),(1014,1058466322848104590),(1015,101717040799896),(1016,8929070911221921120426),(1017,1040449725315760270),(1018,6494024117452704669832),(1019,3984978662262573760554),(1020,8080646800016091431062),(1021,64987400553562886739443847),(1022,8486484158686758821927),(1023,113809252556943),(1024,1040455773166624934),(1025,986402131404865678),(1027,102816753819802),(1028,522476937382690872),(1029,98967926169768),(1030,8633918497494601515146),(1031,8634067138824709456076),(1032,16443408573),(1034,4280162596238945353778),(1035,91277847263391892178780174),(1036,977380085656101010),(1037,977373487780929670),(1038,8633913992245169733770),(1039,93469629595694),(1040,10201014327),(1041,85222285721734),(1042,6383294111765882896523),(1043,1058470171944542317),(1044,13208332681418425950255),(1045,1040449725651321031),(1046,69823804979453883109982342),(1047,208914994790429),(1048,129207784038539),(1049,202317119217681),(1051,202317119225873),(1052,986406529451647123),(1053,990912328639144083),(1054,96218677321870),(1055,851282596369686674),(1056,3468267142023601340458),(1057,93698170950976262201860146),(1058,186372858675272),(1059,202322018664528),(1060,208914390679612),(1061,1094495120404332698),(1062,202317320814640),(1063,1896072624640639014),(1064,121510599164104),(1065,1878064824006098994),(1066,15975159617400802197542),(1067,93695994050526330485137446),(1068,121510196510920),(1069,1914089222441615402),(1070,69519986937908557633470598),(1071,8486326530506415587462),(1073,1094477526070509718),(1075,977398780709625990),(1076,1099011914909311159),(1077,1094495120471548054),(1078,13356541721272637874250),(1079,1094498968963555482),(1080,1058466322915647686),(1082,118209782145162),(1083,16443449524),(1084,120410617782426),(1085,1094498968359362743),(1086,828762948898046099),(1087,517965640100200504),(1088,423388948413792288),(1089,3468402267056396288026),(1090,4280040976506467647517),(1091,50033282596926),(1092,199018786078794),(1093,109412682498185),(1095,134702725243050),(1097,515043509127709532471063355532),(1098,1040449725517127830),(1099,190221619118106),(1100,114363102093451),(1101,202317388120143),(1102,12986931214640310984736),(1103,1585318752055197721),(1104,27918057534),(1105,1044962121573064870),(1106,423386747645460509),(1107,50033685151776),(1108,226507180834876),(1109,69521130766643865874161798),(1110,102816283861146),(1111,1058459725509836934),(1112,118761685926023),(1113,114363102478471),(1114,968389382498762887),(1117,8486475169637500305608),(1118,9039940540592490430638),(1119,8486331036855090659496),(1120,196819494387782),(1121,100617260703910),(1122,7969961829223346929810),(1123,792729752087707787),(1125,127008760987814),(1126,1053937981860438159),(1127,1058466873409683661),(1128,1094498966815826037),(1129,133605831114962),(1130,4280113051144815247392),(1132,986403780672577675),(1133,98416425255046),(1134,1040450275608510671),(1135,128107534688406),(1136,1612380482799722594),(1138,16443482301),(1140,1040432130444902538),(1141,8523224525002509533322),(1142,1040449725516931207),(1145,226507180703804),(1146,129207784677578),(1147,1058470171944542412),(1148,13060772240176380764199),(1149,792729753094414482),(1150,103915392925853),(1151,481942341042176062),(1152,202317321011279),(1153,118211594076231),(1155,8929206035155875692742),(1157,1094503917571178706),(1158,1094504467595583690),(1159,1044962121573015718),(1160,12322848430735546228806),(1161,1094475326778867880),(1162,222108463186019),(1163,1040449725516685447),(1164,6789226074625692450954),(1165,1058470169796755610),(1166,1715923141249400864),(1169,70124486732194071539032209),(1170,534854176828931903333271257224),(1171,133602609111139),(1172,127008761258150),(1173,73450951463264434129682638),(1174,1040450275608019079),(1175,8929066404872709161106),(1176,846779545692643467),(1177,1058449279075721355),(1178,968358042658750598),(1179,118207768879242),(1180,208914927550524),(1183,129205167038618),(1184,202317119488077),(1185,8929264583050610270409),(1186,64328745680936),(1187,70730278001249820706291850),(1188,1094477526137757862),(1190,224306613878856),(1191,55497418992198156086805039802011418694),(1192,3984920102270660771869),(1193,8560329705972183711912),(1194,127008760782983),(1196,990912328638898323),(1197,127006881423459),(1198,842273747646120104),(1199,8523238035801458966695),(1200,128108541436054),(1201,4206317070399232901192),(1202,12684951709),(1203,202317388111920),(1204,1040455769877831815),(1205,1094478076094898330),(1206,53199119357155448965939336),(1209,1044962122311327951),(1210,1099011911687790739),(1211,127006881923177),(1212,71333560143779537458888844),(1213,1058460275534053515),(1214,1094493471136735379),(1215,1094495119531794579),(1216,1094493471136465043),(1218,1094477525197996179),(1219,121510196502728),(1222,1094495670428213395),(1223,208914994782268),(1224,1040450275608486035),(1225,1040449725315375251),(1226,127008761389254),(1227,130306356682952),(1228,103915929796765),(1231,8965964399367460831366),(1232,101167352037427),(1233,1040428282691043463),(1234,15975159623998677270554),(1235,1089975026156200082),(1236,103916399591592),(1238,12081045649),(1240,206714091937817),(1242,104575551798932480008347677),(1243,1711418440767995944),(1244,1094503917571080390),(1245,116009685147786),(1247,1058448728716075162),(1248,50031940075545),(1249,1094503917571096746),(1250,579421832554398342737652990090),(1251,1711427238203187229),(1252,968387729405624455),(1253,59930430832692),(1254,851283145454321821),(1255,103916399558813),(1256,71032915212461105579409543),(1257,1058459725644292241),(1258,102816485294234),(1259,986391685037899933),(1260,133605831155925),(1261,792729752825897095),(1262,1094503917571219669),(1263,206715904393304),(1264,932356186829086859),(1265,8486322025257252274310),(1266,124807925784691),(1267,120960977551507),(1268,1044962122311000233),(1269,1035947225669755014),(1270,1094478076094881962),(1271,1094478076094660755),(1272,8117414157133615882380),(1273,1711427239075872857),(1274,1040428282691272873),(1275,12685107368),(1276,103366643761299),(1277,1040448076048335047),(1278,85221950218374),(1279,13651113095330943262770),(1280,113259361722383),(1281,113259362000912),(1282,1657381842778980369),(1283,62871706577752443885592712),(1284,1785949),(1285,1585318751786762269),(1287,1058442130840731787),(1288,846779546095444138),(1289,846779546095444141),(1290,6936818043812968784040),(1291,12416393279),(1292,14094090329),(1293,842272098110234792),(1294,70730499218050870479216696),(1295,134155586650226),(1296,32644834516286962831851599),(1297,133605830893746),(1298,65289410570967669760229521),(1300,102816753819818),(1302,995415378779332754),(1303,65289410570967669760229511),(1304,842269349196808334),(1305,7969898747490334834833),(1306,463922442423967761),(1307,4206317070397085155368),(1308,100949253964441708053258310),(1309,73450730012249808406995078),(1310,8634062630277010899082),(1312,73146948904731627220058258),(1313,12416639148),(1315,117655462436947),(1316,119853948723275),(1317,104576031423286146071388186),(1318,990912328639144093),(1319,15638143144),(1320,13355929156955920621615)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2572843,get4 s2572843 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2572843 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1adc23084eb0ef5 0x54415a829d01ca 0xbbc17886a302d2 0x32412882e105e6) (w 0x155a275c0750d66 0xa74151820f08d6 0x2ec35181510192 0x5416d811b0186)) (q (w 0x1d435980c904a2 0x19da107c01509d6 0x13ae2c4846b123a 0x19dc26784b10d7d) (w 0x18643f387a50a1a 0x1d435980c90c2e 0xc444945578a4a 0x155c26283d7014e))) (q (q (w 0x71c0f280090d7a 0x5a423581c503c2 0x3242c482b1056a 0x1a1c0a781af01de) (w 0xc603a86b302aa 0x8cc0e888eb117d 0xc418b815f0752 0x54434386a305e6)) (q (w 0x1acc064814f02aa 0x62414d403180ea 0x1aea0afc95d117e 0x151c38884cf09ea) (w 0x1afc11b80290aba 0x5f44a4829b053e 0x7440e3800902be 0x57e03a86b30192)))) (q (q (q (w 0x160435f84cf11a1 0x1af429284eb0a1a 0x19e43d286ff02be 0x185c30c861b0fce) (w 0x3242c486fd098e 0x6bc07780750d66 0xa414f415f8062 0x1aec27b818909e6)) (q (w 0xa722e3c7110ae2 0x17461298949004e 0x54184820f02bd 0x131c2ab86bc82bf) (w 0xad40b4846b038e 0x83c018815f0562 0x3242c48309035e 0xc600a80750d66))) (q (q (w 0x6bc2358557098d 0x168a0afc0150b12 0x5a406484eb05e2 0x68403a86b31452) (w 0xc400a86bd02be 0x1ad41ee87b882bf 0x13743e2807707d2 0x1ebc28d837303d2)) (q (w 0x28a40d081690b1e 0x3242c4815f039a 0x57e01880750d66 0x137439f87390f89) (w 0x1ebc28d837303d2 0x1acc0e685890b1e 0x1f640b441a180ea 0x1acc0e680c90342))))) (q (q (q (q (w 0x4320f4c03100ea 0x1a1c35a832507ce 0x8b403b83e909e6 0x84410c84dd034a) (w 0x54c0f481771292 0x3242c481cd0342 0x57c01880750d66 0x151420e8268821b)) (q (w 0x18fc33585710ae6 0x18e43f386ff0ca2 0x14943e784f90a1a 0x1aea0afc6bf0d7a) (w 0xa8c26f88cb143a 0xbc416c82950ea6 0x1d435982b102d2 0x1ae41fe858c83d3))) (q (q (w 0x1a8c03181230096 0x17a42d2859705d2 0xe8c27383530b5a 0x8840fe81f903fe) (w 0x1dac29d8539083e 0x1e9432285490b02 0x198433186f10cf2 0x15cc00586590cb6)) (q (w 0x1742ae80091012 0x146c290852306e6 0x1acc27084f909ba 0x44c35f81db00ea) (w 0x146c35d858f0d5e 0x19e42a384cf1196 0x157437e85750cb2 0x27e411b829503d2)))) (q (q (q (w 0x285c15182d905ba 0x5a417887530d7e 0x2e03a86b30562 0x158c01885971299) (w 0x15dc4d884fd0ac2 0x76c34b82a30aea 0x1d435981bf0dfa 0x19c4287404b942e)) (q (w 0x1d435985250062 0x12c32c87e700c7 0x6bc0df81c70d7a 0x1acc15881690016) (w 0xd7c428400b80ea 0x1c8a025c44f08aa 0x15740af41e982b6 0x7fe232871a83fb))) (q (q (w 0x13ca005c2b50015 0x1ca107c4db0692 0x1d4359800b0626 0x8c010829e8017) (w 0x128421186a28613 0xd4e03a86b30062 0xb6416f80550c8d 0x1acc25a80c88747)) (q (w 0x844fe43fd80ea 0x108e1a98008883f 0x32414d829d004e 0x26a2232c3fd0016) (w 0xa7401380090746 0x5dc03a86b307fa 0x2c064829b08ca 0x9143d382108747)))))) (q (q (q (q (q (w 0x119603a86b30192 0xe8a25ac3090011 0x9b4329446588ca 0x1aec0d087cf0a8e) (w 0x5ac0bb818512ba 0xff4005855d08ca 0xe8c12986bf046e 0x68603a86b30192)) (q (w 0xff4064817d0845 0x19ac250893884db 0x246c26785470cf2 0x1afc2ae80750d66) (w 0x7e403144658d46 0x1abc27784f70a76 0x197c01840638a4a 0x1f3c03186ba83f3))) (q (q (w 0x1f9c33c86450a8e 0x14942c1866b0ce6 0x9b423286bd09be 0xbcc178855d12ba) (w 0x94c16986bf0342 0x1d435983a3046e 0x116a031c2e10192 0x5fc35d81a189f2)) (q (w 0x1acc17882ef02d2 0x5ac17080c900ea 0x15740d0426d8aba 0x1acc03182d88343) (w 0x108413443a380ea 0x19ac38885250cee 0x194c33c86450cb2 0x1af43e78547102a)))) (q (q (q (w 0x32403187530d7e 0xe8c11b80750d66 0x7b428d43a389f2 0x157c37e445b82a6) (w 0x1bfc388845b062e 0x162432486430efe 0x1d4c27084dd0016 0x1d435980c900c6)) (q (w 0x88434344658746 0x1abc0f4853b09d7 0x146c47d80310a46 0xb741fe800b062e) (w 0x116c03180750d66 0x138426e83a308ca 0x1acc06480630ea6 0x1cfa018c4f900ea))) (q (q (w 0x32400587c5083e 0x25a414f41e987fa 0xc435d800b0312 0xb740f484230192) (w 0x1acc01886bb07fa 0x171a1d1c06300ea 0x32400580df0dfa 0xb740f48352883f)) (q (w 0x1acc03180310d76 0x107c14f41e980ea 0x19640f480090312 0xe8c26785470cf2) (w 0xc435d82d9046e 0x1d4c35f83fd0016 0x1d435980c900c6 0x18c3a986bf0aba))))) (q (q (q (q (w 0xc603a86b30192 0xa6c14e80271045 0x1d4359805b05ae 0x9e01880c90016) (w 0xb6a031c0e50539 0x9e03a86b3004e 0x24064862103f1 0x5a40bb817f02fa)) (q (w 0x78c16a82f305de 0x32403a86b3004e 0x324005829b0062 0x1aec0c488ca804f) (w 0x24fc26f855d02be 0xc416b81af12ba 0x94400482530d7e 0x1d435980c9004e))) (q (q (w 0x2c3d3891882bf 0x240af817d048a 0x1acc064802704a2 0x19e42e141e980ea) (w 0x107c35186b90cb2 0xa7c24884a1092e 0xc5c2ae814f021a 0x94c35f82d10016)) (q (w 0x9c128800902fa 0x75c03a86b30192 0x57c0b1803103d2 0x196430081fe821b) (w 0x15742f7841f0d72 0x1a5c0b181d70d7e 0x17e435a825309ba 0x1adc15c80310dfa)))) (q (q (q (w 0x1a1c0f486af01ce 0xa427986bb0752 0xa7c069810d034a 0x240af817d0016) (w 0x1acc064802704a2 0x17c1e8402780ea 0xc4013810d80ae 0x257c14f415f87ae)) (q (w 0xf742fa41e9853a 0x9c02b805f07ae 0x7a43a441f98062 0x71400180c90016) (w 0x15c02f80750d66 0x520f4c031004e 0x3ac07788031412 0x16c003800303d2))) (q (q (w 0xc4013805700be 0x9b414d4015886e 0xf2c0b4851f0d7e 0x72c064800b05b6) (w 0x74435e805b038a 0xc403a86b3004e 0x7fe0bf826a83d3 0x1aec27c87cf1441)) (q (w 0x25740fc86b503fe 0x1af4129852509be 0x71421b81e903a2 0x32401880270006) (w 0x5600a80750d66 0x1dbc3e7816b1291 0xc9427c85250c52 0x1fcc1ea86bb02be))))))) (q (q (q (q (q (q (w 0x1af402b805f0016 0x1d4359802703a2 0x32400a86b70062 0x1acc12981e882bf) (w 0x1aea0fcc0c900ea 0x6bc064817f03fa 0x1d4359802703a2 0x7f60fc86bf0062)) (q (w 0x6bc27c87cf0fed 0x1acc01381d10d7a 0x1ad41ee803100ea 0x29220ffc1f902be) (w 0x112427b85f711b2 0x1aec27a84ef064a 0x14940fe829f03fe 0x714005858912ba))) (q (q (w 0x5435b86bd00be 0x57c35a83dd0192 0x9c0e881f909be 0x7a401880750d66) (w 0x144423c85448017 0x19ac3f386790e2e 0x24e200ac49b1272 0xfd424885450c9a)) (q (w 0x5435c88d9091a 0x147c35f87cf0aba 0x2c0e8805f0d7a 0x560bf86bb035e) (w 0x1ae2013c66d1271 0x9d4453851712fe 0xe5c34b86bf02a2 0x128403180db004e)))) (q (q (q (w 0x54166800903ae 0x1a8c170800b05aa 0xa740bb817d05e6 0xbc41778169056a) (w 0x11f405a8584802b 0x1d5438b86130cd6 0x2c05ac2cd0063 0xbcc351849b05c2)) (q (w 0x66e3e7819a82bf 0x1afc0f4c2cd004d 0x44c170800b02be 0x2409386b90936) (w 0x5f415a829d0176 0xb7c17882ef02d2 0xa6c17986a3002a 0xbc41778169056a))) (q (q (w 0x57e4fa86ae802b 0x1afc16684a1004d 0xb84005801504a6 0x27d200ac2f30d46) (w 0x49447d41f98456 0x7fe19686b483fb 0x1992135c71711e5 0x1c5c30b86590cd6)) (q (w 0x19ac4db426d8016 0x64c13684690e2e 0x1ac417882ef02d2 0xb8417986a30942) (w 0x5616680150016 0x1afc0c9c0470d79 0x272c231857084db 0x8fc14742df8e52))))) (q (q (q (q (w 0xd4e2068546851f 0xe8e02d805f1095 0x1b1a1e5c6230aa9 0x1b821fec6db02e2) (w 0xc0c362440d89a2 0x63c28a441f80ea 0x6bc10844238012 0x2164458446382d6)) (q (w 0x11e628a800888cb 0x147e36281b90d95 0x215a2a2c0d3089d 0x454351454980ea) (w 0x15d61b9850e8aaf 0x122a2bbc8550b51 0x12e20788790096 0xc5a2c4c0750b15))) (q (q (w 0x1d4165458d8546 0x168e0e387528597 0xa722d2c23d0525 0x25d22e1c25512ea) (w 0xedc29945c791b6 0x17d621685668bc3 0x51c0a1806f094d 0x15c02689788bef)) (q (w 0x1b2c0b886e48bf3 0x2942300c2050ebe 0xa54108460b8a4a 0x2f4227462185b2) (w 0x28a31cc0c50c53 0x232a321c1f303da 0x5e410b464982d6 0x195624e85e28ca7)))) (q (q (q (w 0x15d232dc3e31281 0x21410a83d1035e 0x10e02181bc8aeb 0x6f6114822d02d1) (w 0x198624f849d0bd1 0x10e10080430409 0x9d44dd81d1111d 0x94c43d874f1292)) (q (w 0x2272331c4b110d2 0x127c32a466588d2 0x62406f829e8cab 0x19b631284d481bf) (w 0x19c62ae8563146d 0x1cfc0c2826f08f1 0x80c007817488f3 0x92c16d400f8402))) (q (q (w 0xf944b141758236 0x19b632a866c8ceb 0x11e439f80bd0535 0x232c0d281a908f3) (w 0x232a33cc777030a 0x1312363c4ef0c1e 0x8bc2ba46cb93e6 0xaa415385968aeb)) (q (w 0x1c5608d80088e07 0xc8a058c0b107fd 0x73c2d843ff9252 0x1c6e20a883a8b63) (w 0x852391c0830fd5 0x1ce6418872d839e 0x4ba3a7c07d0fa9 0x1f43d0412f8a2a)))))) (q (q (q (q (q (w 0x1d7e17083168ebb 0x13223bbc63b0a19 0x60c10b4783892e 0xe3c4dd47858612) (w 0x1e361c688b28f17 0xdda3cac38f07a1 0x1ddc2c44377861a 0x26942d447a18a4a)) (q (w 0x156434184168f73 0xf7e1ef859c8f77 0x5822e2c2fb0b89 0xf9c3c147bf8caa) (w 0x1f1624c89b48f07 0x1c06376870107a1 0x1f2603a84990b39 0x1f3e154816d0519))) (q (q (w 0x1f5652889270b05 0x6dc0b7816d0471 0x11a4262416d8362 0x1d40dc884082df) (w 0x16442d584d2836f 0x1f5e11b81b68b57 0x200a3eeca230539 0x1fae290883100b6)) (q (w 0x1fde0f081ed0a39 0x2223cc18508f1 0x169c03d480581b6 0x9dc14d40018002) (w 0x5dc2a6407b84e2 0x169e1b4810884ef 0x85a404c1cb1261 0x2244d148138112)))) (q (q (q (w 0x71c296851c902b 0x20c604482189047 0x280a1b7c36f0079 0x904182483587ce) (w 0x125c13542418942 0xc16114821484d7 0x14fa420c0d70d2d 0x5c43cf47418e82)) (q (w 0x1a3e24b868e8f3f 0xb2a42ac0550255 0x5fc2a64857846e 0x18341cf847e82ff) (w 0xe7e24a88a10b3a 0x4ae00180050255 0x4c242cc0370139 0xa7a430c003000a))) (q (q (w 0x9241fc4865833a 0x8fc16542b38566 0x21ee01b810690e7 0x1aea446c3b5013d) (w 0xf6c0b7488f82e2 0x10ac219810882df 0x224e12682da9123 0x277a44ec1910359)) (q (w 0x1b7236fc6df08be 0x125c37148b78a4a 0x23261eb80a29173 0x1f42432c865021d) (w 0x66427748d182e2 0x13ac10248d7834a 0x1d8435e48e38b82 0x38c49283f88ec3))))) (q (q (q (q (w 0x5940b3823491cf 0x197632e868691d7 0x1712110c2210d19 0xe41f645c58576) (w 0xfb6051809d074a 0x1a3634383e70e3d 0x23be34b81510d45 0x243234dc46b0d35)) (q (w 0x1a620f3c9c303ce 0x128435448f188d6 0x241623086b691e7 0x131c26483dd0d35) (w 0x24260aa86968d37 0x1ec2a6490d8d0e 0x246645b858680f7 0x50c0a48433019d))) (q (q (w 0x247e1188316923b 0x8c44b6492182b6 0x19bc29a8570924b 0x198a493c67d0dfe) (w 0x153c47a466389b2 0x18ba494c48d091e 0x24c614f84550056 0x1c7a49dc9d911a5)) (q (w 0xc3c0a6493d87ba 0xc3e17d806903ea 0x24824a0c3a700c1 0x1f8c3b8492185f6) (w 0x25264ca84528ee3 0x16c17d80690295 0x20c4e4430f861e 0x59426b88c29297)))) (q (q (q (w 0x1226090848889af 0x131c26583dd11e5 0x23ce1a189489187 0xf4a18cc3910631) (w 0x1e2c3c749498e66 0x1cd439988dd1286 0x232c1a18973132a 0x5fe0b2817e8f17)) (q (w 0x1f6417783f10011 0x1a543884245848a 0x56c18b43f18e4a 0xd0c22947d985e6) (w 0x1df638b877c929b 0x113c22a835f08e5 0x257e27c877c92af 0x258e3698a350d15))) (q (q (w 0x51a4b4c3430e79 0x2c49e496f82b6 0x13f433649718d6a 0xf7447f83370f42) (w 0x138402386bd0372 0xf82336c5410016 0x1cbc19b87170af2 0x1aea1f0c3dd09f2)) (q (w 0x2c35983e10cda 0x272c42383168cdb 0x19640bf857112ca 0xa8c156849d0c7e) (w 0x157443f83370e2e 0xf8435d866d0d7e 0x25c40a788ef07ba 0x19b635a80ef0016)))))))) (q (q (q (q (q (q (q (w 0x19b2423c40f0d7d 0xb94338466d88d6 0x182c3b588490b02 0x18643f386450f4a) (w 0x149426386170c3a 0x1c7c33a87a08b03 0x6e42c0849f093a 0x2c2a080470d7a)) (q (w 0xb940b0458189c2 0x19ac32a87290b06 0xabc15683e5093a 0x21fc38f88810e2e) (w 0x58230cc46b0aba 0xabc4b38655043a 0x158c2bc83e50c7e 0x1c7c44087170efa))) (q (q (w 0x160435d84f90e5e 0x11ac00586190d7e 0x165c10e800e8b03 0x1dac3b486270b6a) (w 0x170431f866b09aa 0x6e42d487170f42 0x150402386bd0a4a 0x11e270800b050a)) (q (w 0x1d543bf89270989 0x1304394853c8b6b 0xc5c10d85b5093a 0x5fc2b8896509fa) (w 0xabc156863f0cb2 0x157443f87170546 0x11ac00580470d7e 0x1acc2c0814f11de)))) (q (q (q (w 0x244c45f45b581de 0xf4c50485ec8c33 0x133c46083250b9a 0x65637c8533032a) (w 0x65435e87d709ad 0x1864119831705c2 0x1afc49085c30ffe 0x15743bf862d0546)) (q (w 0x1d5433e877d0ab6 0x16d435d84f90e5e 0x53c47789090d0e 0x7dc336846b0b02) (w 0x65635980ef0016 0xb6414e80bb0f65 0x174400a84d785b6 0x774007458184a6))) (q (q (w 0x5842c185b3043a 0xf9424e86550e52 0xabc15685c10cd6 0x16a438b871f1102) (w 0xa1437e855d10fe 0x160435f80ef0016 0x23a2007c4e1032a 0x5a414d87ab02ea)) (q (w 0xc5c11882330752 0x23bc48482f30d0e 0x654077800f029e 0x11ac2ae872e801f) (w 0x160435f800f0d76 0x1432007c1950016 0x1af40d785250fbe 0x12c43318753099e))))) (q (q (q (q (w 0xa8c005887f0d7e 0xad4158816905e2 0x876007846b032a 0x1afc2d184db0961) (w 0xbc4235821d10fe 0xa8c15882b502d2 0x3e0ca800b001e 0x656014844710cd)) (q (w 0xc5a0f6c1ed0469 0x192210ec15912ca 0x6e43d08577099e 0x18dc11b87d4850b) (w 0x1c5c45081b70cd6 0xab617e8316836f 0x19404c8805020d 0x36e06d887c855f))) (q (q (w 0x20ca2d1c0e30be1 0x3140c645b389f2 0x114c227829f0056 0x116a0c6c0e307f2) (w 0x259418b823503c2 0x29c3b8809c8b6b 0x8cc00487f500ca 0x1d1c30c82b9006e)) (q (w 0x1d0215cc92102ba 0x7dc15c45ed89f2 0x58c11982ac8573 0x12d41f642ad82ca) (w 0x7bc3f0838d0726 0x14402d814283df 0xbe4065815303a6 0x6de3af81b687db)))) (q (q (q (w 0x12d6349852512cd 0x115c22f818d0d6d 0x1b942ae898e831b 0x11c35946498dce) (w 0x1ae41638896808f 0x5ac1b9838d0aee 0x133c2a687f70a8e 0x23ac0f682350bce)) (q (w 0x1e5c2ae81f70b6a 0x1d5430985890bf6 0xa1435e88a10c9e 0xc5c10d86b30d7e) (w 0x1a5c0bf896502b2 0x16d60058047001e 0x50c0a687cb0bb9 0x36c00483ed055e))) (q (q (w 0x16d449081690196 0x37c10d82850d7a 0x7dc0ac8965062e 0x1acc00786970016) (w 0x9a06dc04702fe 0x36c35184a105ce 0x1acc00580470d7e 0x8cc29281b6804f)) (q (w 0x248415c86190d7a 0x1c5c31f85b30d0e 0x1a5c00581f702b2 0x9c35d86b3001e) (w 0x17ac0f786b8808f 0x1d1c1188237062e 0x1af41568619117e 0x157c2d988490d0e)))))) (q (q (q (q (q (w 0x185c31f866b0b3e 0x128417387170b52 0x2c0fb80470d46 0x1aec359800f0d2e) (w 0x6343974047804e 0x3c34b81f70aba 0x1aec00580470d7e 0xadc34b4027804e)) (q (w 0x230a013c00f004e 0x19ba023c7170c2e 0x47c1a040db8a4a 0x56418b417f838a) (w 0x1c94426418d85e6 0x7be178891e836f 0x1cec0e885dd05b9 0x1aec29180df0012))) (q (q (w 0x18fc35e85b30a7a 0x13ac1f387170cae 0x2c34380150fb6 0x3c34b82b70b02) (w 0x37c1224285804e 0x8cc1d48169117e 0x7bc00a87db062e 0x1a5c14282b702ba)) (q (w 0x3e0fb800f004e 0x20d2013c3e70d09 0x9a122c3d707a6 0x9e440871f0942) (w 0x14c429783af0c85 0xab64b18698850b 0x2740518369007d 0x7ce0f985e0807f)))) (q (q (q (w 0x1d720bac2f502e9 0x1d416442298452 0xae625b8a38855f 0x1c5a164c4af0f89) (w 0x2f437b42f580ea 0xfb625986648753 0x1e0a297c0050b8d 0xd741274581895e)) (q (w 0xf2e12b83ca849f 0xb3a2dac3030f3d 0x1d430042cf80ea 0x177603a87b88b8f) (w 0x1e62211c1630845 0x2c47145e180ea 0xa3e03a828e8bcf 0x5ba2f5c3030f9d))) (q (q (w 0x12dc525416f8966 0x9ae257826a8967 0x251a1f8c3e707e1 0x28f420c84250642) (w 0x1ed401283c88833 0x12be27c861e8793 0x55634581550d31 0xe7614e839d1261)) (q (w 0x1b320ffc1ff0d75 0xbcc4eb44b7865a 0x1dac3b48a368c03 0x54a30cc5250c16) (w 0x8ac357461f83e2 0x5ac4d083528c87 0x6842ae852509a2 0xd4e03a86b28343))))) (q (q (q (q (w 0x1a2a327c1851195 0x198e03a86d3095e 0x1c5c38f865907e1 0x199622f86ce87e3) (w 0x91a331c0750cc6 0x1922123c77d10fe 0x904353466d85ce 0x90603a86d70d16)) (q (w 0x1a9c22f85250ef5 0x19c603a86d50d9e 0x20da33ac7a70d5d 0x1ab225ac4b509f2) (w 0x1c7c452872502b6 0x1a4e255868a8d0b 0xa6a342c14f0d09 0x18fc11b86f111c2))) (q (q (w 0x5ac0cd86ba8d9f 0x1b3c4b3419b8536 0x134427c85250b32 0x1b5c36a86d30aba) (w 0x1bcc342459980ea 0x1b4c33686ac8d0b 0xf5c3ca80088cdb 0x259c502853f116e)) (q (w 0x68436946ad89f2 0x68603a86d70daa 0xa5c062890309cd 0x9c42a6825d02d6) (w 0x19f431684f90336 0x19ac32482e10342 0x66e17081a10e2e 0x23520d0c3e70d1d)))) (q (q (q (w 0x157427c846b07ce 0x1b5c36986990d16 0x9de0b2827684bb 0x1e2a134c72904d1) (w 0x25cc40088f3033e 0x192620784868a9b 0x1a3e15a822b08f1 0x2c34383df0d69)) (q (w 0x9de15a827687bf 0x1b3e35d800b0e5d 0x842257c4af0da5 0x257c35d41d983b2) (w 0x10d42a546e7872e 0xa7c11b83f502d6 0x38c15b83f9089e 0x1b5434c84d109f2))) (q (q (w 0x1f1a21ac6d70da6 0x114c14f832502d6 0x115c34b80e3056e 0x1d433e862d08d6) (w 0x1be600786ae8def 0x1afc2ae845f0d9d 0x1e143d683768e4b 0xb621bbc3150626)) (q (w 0x8ac4ae829b0412 0x286c310473b844e 0xac418882b5060e 0xddc12884d68c43) (w 0xdde39d83170f0a 0x145414d88db053d 0xc2c4fb878502ee 0xdde37c862106ee))))))) (q (q (q (q (q (q (w 0x1b3a26bc7250d6d 0x1b92176c6fd05da 0x6de32284b5036e 0x236a2ccc5990b16) (w 0x73c104829f01ce 0x137410d859908b6 0x18861fc82ec8b33 0x8bc1bb84d70b32)) (q (w 0x1ab434545998df2 0x19143aa80750da6 0x117c21e86070c12 0x2fc20b8183041a) (w 0x156414d80d307ea 0x1e9c12487dd0d06 0x8bc10d83770d6e 0x1ab626d85990df2))) (q (q (w 0x1a2c4788155095d 0x213425a86e482ab 0x8bc10d858b0c8a 0x834122815500ea) (w 0xa742ac829b0892 0x1ab43d382490566 0x8bc10d837709b6 0x244a257c5990df2)) (q (w 0x1b3a356c22b044e 0x10f41fa85550ab6 0x2c06987550c12 0x1be42cc86ad053a) (w 0x20d2367c6b708be 0x1392372c3d712f6 0x1c7c31686f30dea 0x55403a86f58cfa)))) (q (q (q (w 0x54c26786e5121a 0x240b5820d0412 0x1c741fc80630536 0x166425786cf0d5a) (w 0x1be410d8227045e 0x564120415586ee 0x53c03a866504ba 0x53c22f83f08413)) (q (w 0x22104c6b70412 0x115c31c84350e72 0xf9c2ae80ef11aa 0x1a2c36b825d09f2) (w 0x3be26e87850da6 0x1bdc33681590d3d 0x8240a783f108d6 0xddc03a88a10f4a))) (q (q (w 0x18e422b83f0841b 0x1e1410687390012 0x824077807509ba 0x1be40aa8317029e) (w 0x574176420d86ee 0x55418b820d0483 0xc5c3108208841b 0x904106837702aa)) (q (w 0x17e2104c155062e 0x191410a85390a46 0x13e41f3861d0382 0x1b4c345869302d2) (w 0x83403a868c841b 0x90635b845f029e 0xd34202836311cd 0x114c2278159010e))))) (q (q (q (q (w 0x70422b88f1042a 0xa5c0a78169041a 0x2428a81770482 0x824124878504aa) (w 0x1be41bb8155062e 0x10d602f8214841b 0xf5c41a808707a2 0x1a143b788b8895f)) (q (w 0x153c355873902b2 0x114c227886b064a 0x53c38f859d08ae 0xa5c0b5820d00ea) (w 0x92428a81770482 0x242578377062e 0x554104878504aa 0x1914195420d8df2))) (q (q (w 0xf9c30e87bd11aa 0x1a2c349822509f2 0x117c03a86630da6 0x117c0a7868c844b) (w 0xc5c0a78377044a 0x5ac14e80d302aa 0x89635b820d0536 0x185c2ad86f10695)) (q (w 0x23c427c875911aa 0x1d4369868b0d32 0x90437e871e8483 0xfe40318009095e) (w 0x83414d816b044a 0x53c37c878506ee 0x8361048155062e 0x924004822902d1)))) (q (q (q (w 0x1c4435d422584aa 0x197c263861b0dfe 0x170c05f80bb0ab6 0xa740ae839701d6) (w 0x56c0978177044a 0xc5c0a78209041a 0x3ae37c81550f0a 0x1a6c30b800b0e2d)) (q (w 0x1aac2ac844907aa 0x73c1d1805f09b6 0x18c004807d042a 0x5dc112829d01d6) (w 0x8340ad815d025e 0xc5c3c2814f0412 0x1b52075c6f902aa 0x148c29280090bca))) (q (q (w 0x19142ad85390b86 0x13e41f3861d11aa 0x1d4369868b0d26 0xddc34681558f0a) (w 0xc2c26b86b708be 0x1452104c6f901d6 0xbe4004816902ee 0x2592106c74705f6)) (q (w 0x834486422582ee 0x1e1426b82090cba 0x82637c80eb0616 0x3be12e80ef07f1) (w 0x824077807507e1 0x1be41bb80eb0616 0x11ac2d1869681df 0xc34077820d88ae)))))) (q (q (q (q (q (w 0x3ac104807b04ee 0x17c203dc6f906ee 0x23c4071829f10ca 0x1be403a815508ae) (w 0x3ac186830b06ee 0x18a077c07b0412 0x83438f415584aa 0x5dc257830d01de)) (q (w 0x5543c280090a2a 0x3ac185820900f6 0x89414f407b8df2 0x1ec32e890d01c6) (w 0x1ee07586f90412 0x85438f80511191 0x93c1a740e380fa 0x21410a864707a6))) (q (q (w 0xbe40e7867081df 0x8a403e8169042a 0x1a9a104c30b05c2 0x9fc442816905f6) (w 0x82400485c30ab6 0x5dc3c282e100ea 0x11a104c30b025e 0x170c077827f1332)) (q (w 0x38c38f800907ae 0x4bc0bb8785061a 0x11e35b845f0616 0x11a071c07d0e59) (w 0x135c35b845f0412 0x1be41bb80eb00f6 0x5a413d839c808f 0x18e072806304e2)))) (q (q (q (w 0x66a071c0e30012 0x5dc3c280e306ee 0xc2c03d8047025e 0x38e1bb86f901d6) (w 0xfc077c2b302d1 0x8a403e821500a2 0x38c0aac1550012 0xc34023812f02ee)) (q (w 0x1be4075830b0f0a 0x1d2435a404780f6 0x2c35d805f07c2 0x117c185807d042a) (w 0x266447740e38d6e 0x66e2e1874704fe 0x5dc0cd80e30011 0xc2c3c284d7025e))) (q (q (w 0x11c03d86f901d6 0xfc4d383f8808f 0x2403e821500a2 0x5dc3c2830d00c6) (w 0x5dc0aa830b025e 0x1e1403d8047025e 0x1be4075830b061a 0x1aac1ef403f86ee)) (q (w 0x197429983b3091a 0x15402c81430a3a 0x283c0e785b1009a 0x8bc11383150012) (w 0x92426f82730616 0x11e439f80bd0f4e 0x1be40c286790536 0x281434a4047807e))))) (q (q (q (q (w 0x132c30e864511aa 0xf4430d86ff0dbe 0x91426584f70e66 0xe5c35b87c313a2) (w 0xc240738029121a 0x86c347804701be 0x1e9c12484df045e 0x19e414d84790e7e)) (q (w 0xfe01f86f9030a 0x11e01f82b705d9 0x9a031c37706a5 0x23ec0f98075123a) (w 0x7042f282ad121a 0x288c52184db0452 0xa8c0048515052a 0xc1c18983110562))) (q (q (w 0x1c82013c2b7072e 0xab427c8085096e 0x5ac37380750da6 0x136c0e18211042a) (w 0x9c12a8a231486 0x1be435b8397008e 0xadc18882a306ee 0x243437a4027807e)) (q (w 0x290c2678229095e 0x14540b582951446 0xadc18886f90012 0x18e0318047007e) (w 0x3942aa842d12ad 0x1ee209897d04aa 0xadc013804700c6 0xe5c38f4027807e)))) (q (q (q (w 0x1c7a023c075121a 0x9bc023845308ae 0x22441a890d004a 0x85c04082ad00ea) (w 0x9c37c83110306 0xfc15b82a306ee 0x23bc32f870c804f 0x2cc29781430ab6)) (q (w 0xa841cb80bf0176 0xc4c151825500f6 0x79428a8307056e 0x84452181c309be) (w 0x9c3278311030a 0x11e01f82b50df2 0x13dc47683970e1d 0x243441a87c30a9e))) (q (q (w 0x20404480250542 0xa8c023800904de 0x137c10b8515056e 0x6141088a430386) (w 0x1be4013864f0622 0x218a013c03f056a 0x217a01fc25310ba 0x279a023c25101ca)) (q (w 0x23d44f34063871a 0x48439b407b871a 0x2ce03f897a8103 0x37e0638157020d) (w 0x50a071c38d0fd1 0x206c08340e582ae 0xe404f40eb8216 0x55622b8544825f))))))))) (q (q (q (q (q (q (q (q (w 0x1af2023c0470011 0x229a0bbc6b50f26 0x30c2ac41838016 0x12cc35a41858182) (w 0x66e35c8a090d7a 0x129a104c3890e6d 0x12c42e8420d8cfe 0x8a60158452844b)) (q (w 0x123a120c0050791 0xe2424342458892 0x93e4c880088493 0x1902124c249101d) (w 0x734357425187ea 0x9761e3848a84ab 0x1aba137c8410d6d 0x8443574271937e))) (q (q (w 0x234c4c388f484ef 0x1024407427b8cfe 0x20ac374427f8642 0xa5e0e589e2852b) (w 0x146214dc35d0895 0xe9c1ca429d875e 0x940108452853f 0x5de0bb86b8804b)) (q (w 0x143c25982c51091 0x1c5c31d86130cd6 0x149403a85890eaa 0x215c01842a1859a) (w 0x129a018c2cd00ea 0x81a156c31d063e 0x81e16681710b7a 0x24ac26c83b30419)))) (q (q (q (w 0x1af41bc82a0841b 0xb9c08a80308543 0x124415086b48063 0x36c2b588fe8543) (w 0xac616683dd066e 0x1f1a150c2a10d71 0x119c1ba832f02e6 0x1ad435883e102de)) (q (w 0x11f423d81170d76 0x124401388bb07ea 0x1dfc450860d055a 0x83433e862d0eaa) (w 0x1ae416680750542 0x2404192895a82df 0x1f9c32282b90a16 0xf7433586730f6e))) (q (q (w 0x5ce1bc88490a4a 0x1ad2150c3dd0db1 0x124422b8075066e 0xcfc3ad416f82de) (w 0x1dfc44f86a08567 0xad616687550f26 0x113c2d080bd0ab1 0x31c06e8108856f)) (q (w 0xbb61ee86b4858b 0xc1e12c87750d39 0x94e43482531179 0x1e4c31b855b10d9) (w 0xc261bc88a101b6 0xfa186c16f0d65 0xc2201fc8630452 0x5c43444229859a))))) (q (q (q (q (w 0x93450d43098d22 0xcae31488c48627 0x24b2197c809133d 0xb342ce433f81c2) (w 0xd3e16685bc8697 0xc4e16e831305b5 0x5dc0cd84670161 0x61c4ed40b18c1a)) (q (w 0xd4e3b2880c8337 0xf6c44080b11141 0x2c6166834b07b2 0xd76032806d03ad) (w 0x39e0c480e710c5 0x1d4c4b5805b0e29 0x19ac36589008313 0x18f43f3877f0c7e))) (q (q (w 0xdd616683dd0a4a 0xcbe4048715065d 0x2c62a084370161 0x14321bbc3490ec5) (w 0x13d21cac6dd116e 0xf121cec349030e 0x80a1d7c2cd07ba 0x20321d7c3af0b7e)) (q (w 0xf1e462832b000e 0x8a21e4c78906a5 0x1b3436a86af083e 0x2402081ba8453) (w 0xe7431384130b72 0x13540ee867f11a6 0xdd4444850f099e 0x1b541bc852502e6)))) (q (q (q (w 0x13842a084910d9a 0x153c3da417383ee 0x6a418b813505b6 0x13cc283822b0c1e) (w 0xcbc1a48187073a 0x8a20b9c17305e6 0x6ee16686af001e 0x77616687df0729)) (q (w 0x86c1198a01075d 0x112c15e8325031a 0xbcc16e81af078e 0xeba114c7a90d5e) (w 0x8cc22a8a01064a 0x50c0c680f50436 0x10ac2398159057a 0x133c2a781dd0452))) (q (q (w 0xbcc16e81af05b6 0xad20eec7a90d5e 0x632114c14f02b2 0x27bc48e82bd11ae) (w 0x9341e482dd00a2 0x8a4179878905b6 0x19fc46983f50d6a 0xb74028849103ba)) (q (w 0x6243d487890792 0xb740e2816905e6 0x1e2416d824d0792 0xab40b981bb05e6) (w 0x626254849102de 0x6c058809f1219 0x24b401283ad01c2 0x6e24882ad08ca)))))) (q (q (q (q (q (w 0x38422a83f51105 0x4ec00d842b08e6 0xd241568113026a 0x6e16684910d6a) (w 0x115421580e108e5 0x153c39a40b19162 0x1ea4179801b05b6 0x12440b781bb01ce)) (q (w 0x5cc15683490162 0x6240b784a9055a 0x8ac0d78a108037 0x83c26785070a1a) (w 0xbcc1978187073a 0x3c36482b081cf 0xab41ba80e70d86 0x1b6436886e30a4a))) (q (q (w 0x12a40b784910036 0x1914480400f859a 0xde427c847b0c22 0x124436686d50da6) (w 0xaf40c6401b859a 0x1ad40a782b481cf 0x9343d380e7123a 0x11f408982db0626)) (q (w 0x89406488a10c1a 0xb3417984db065e 0x94c06481768277 0x6c25383b50276) (w 0xfd4254816f0922 0x136c33f88d30826 0x1eba007c6b9001e 0x22ea00dc3b3074e)))) (q (q (q (w 0x129c09dc4250856 0x3c156820d0036 0x111c083401b861a 0x2c42398767003e) (w 0x11f41fa88bb0aaa 0x44c09a81390f12 0x4ec179849105b6 0x28041014135859a)) (q (w 0x564073809f0436 0x1ed40588473003e 0x6bc2a781691176 0x4ec13d88230a3a) (w 0xe9c1da83b3075a 0xbcc4998765049a 0x162c3068797026a 0xb343d486af1142))) (q (q (w 0x834156813b094e 0x6c254830d001e 0x11cc0be80ee8163 0x11c43a803f10c6) (w 0xe9c411851d03a2 0xab409d84a70766 0x6c058800f041a 0x220a007c6b9061a)) (q (w 0x292435e401b859a 0x11e1668438807f 0x131a058c2cd0995 0xb3423f40ef859a) (w 0x4ee166847a826b 0x13120b7c2cd0991 0xb3421f4173859a 0x5f6166844082ef))))) (q (q (q (q (w 0x12020c4c2cd0879 0xb3421d41bb859a 0x83616683c283bb 0xf02107c2cd0789) (w 0xb344404225859a 0x93616684aa8453 0x177a129c2cd10fd 0xb3438b427b859a)) (q (w 0xc361668718856b 0x19f21bac2cd0b51 0xb3445043af859a 0xf0e16687548783) (w 0x421e2c2cd0b15 0xb341674011859a 0x2b616680ac859f 0x25421e3c2cd1221))) (q (q (w 0xb344a743c9859a 0xbd616682f487bf 0x23fa1f8c2cd0e3d 0xb3414043f9859a) (w 0x107e166872e8503 0x19ba216c2cd0abd 0xb341654439859a 0x10ee16685888597)) (q (w 0x195a21ec2cd0f41 0xb34365443f859a 0x119616687c88883 0x16d2239c2cd0aed) (w 0xb341cf4479859a 0x11ee16685dc873f 0x91a23ec2cd10e5 0xb344af4247859a)))) (q (q (q (w 0x36e16680da88ff 0x282a1f0c2cd07c1 0xb343be4481859a 0x12a616688a4894f) (w 0x24f2013c2cd004d 0xb342f644ab859a 0x12be30983c2859b 0x63a137c26f0d61)) (q (w 0xe64290418f8046 0x8412044b1839a 0x12de10986ae8483 0xf4a262c025049d) (w 0x19c0fa44c780fe 0x13263bf817280cf 0x135e22f84cb8786 0x13d60a286eb0221))) (q (q (w 0x142e08486eb014d 0x10fa2a2c7a50781 0x1c463455f8016 0x51408080a68aef) (w 0x9cc07e80ce8b13 0x1440a58149085e 0x47c00382dd05b6 0x3f60dc82ce819f)) (q (w 0x21c20a5c46b01dd 0xca2217c36506be 0x17241ea43299062 0x162e1fd801a88d7) (w 0x75c46680031155 0x167651487f08b33 0xa4a2d1c01f07a5 0x1d2c35745a9847e))))))) (q (q (q (q (q (q (w 0x1b4c23c86c48b63 0x19141e245b58b8e 0xc624d80308b73 0x13ba182c1c30609) (w 0x214c1e045bd899e 0x170e1c6848e8b7f 0x3ba2e3c85b0789 0xbcc16e45c9892e)) (q (w 0xbc41138a108ba3 0x18ec1e245dd837e 0x179615a88a88bbf 0x63c10845ed8a4a) (w 0x8c0c8418f842a 0xf4c1c089fa8047 0x96a1c0c74307a2 0xf9c0b745f1818a))) (q (q (w 0x18361ee80b08bf3 0x20c209ac4990269 0xca410c4611830e 0x186e2fe83c28653) (w 0xb622e3c3790b8d 0x6ea30ac2db0c2a 0x1af435f83fb06f2 0x16d21bcc6b50d72)) (q (w 0x1cc362461d8b82 0x12841a5407580ea 0x45608a81348c43 0xcca09ac55d0871) (w 0xd7e1e883d306be 0xf0221cc00b03d1 0x18241e146298016 0x177e2ef85108c7b)))) (q (q (q (w 0x81230ec61d06e9 0xb3a1a7c16b069e 0x10742004647847e 0x1faa0bec17702fa) (w 0x188c51e4401871a 0x2892311c007024a 0xe34376464f82ae 0x8540cc874a8caf)) (q (w 0x14041b8465f839a 0x198e06088548a03 0x41c085836d10a1 0x199608d814286db) (w 0xeba336c15d014d 0xf7421f466f909e 0x1af448086b48ce3 0x19e61c5851c8ce7))) (q (q (w 0x212233eca090695 0xe4426f45458a8a 0x146a342c8010fe6 0x6dc1e24689839a) (w 0x1a2e1b98888836f 0x118623080d702ed 0xf4a346c44713d5 0x1232347c3d5074a)) (q (w 0x117c07741298252 0x1a4e22f80b08d23 0x22a34ac819021d 0xaf418b408b898e) (w 0x1c29746998466 0x1a660ae86988a5f 0x92234dc3030e99 0xc7415942498f82))))) (q (q (q (q (w 0xc762c786888567 0x1a32045c0030115 0xc0c103458f8052 0xc0e0448652840f) (w 0x20540d280891291 0x12ea344c3470ec6 0x25a42dd44bb8e86 0x20044aa83430006)) (q (w 0x265c1e845bb905a 0xb942eb468d8dda 0x1a7e0ff80468baf 0x1a8602a80590971) (w 0x1ae2299c5330d81 0x532353c6971382 0x4b6098812d009e 0x63a356c2ab0619))) (q (q (w 0x95c2ac418f8386 0xdc43a241c38826 0x1b0602a81308ab3 0x1aea064c0c90cf9) (w 0x6e4180457f8afe 0x1ad435c86b30326 0x37e06e80de8327 0x1a9a162c70b0589)) (q (w 0x4b40a343018016 0x19f624b86d8825b 0x222a040c38f0101 0x28605180a102ae) (w 0x103c458839304b9 0xe841ef425d8c92 0x5434c4225844a 0xcbe19786be8743)))) (q (q (q (w 0x1bf4151862b04a6 0x2c0a788ef062e 0x23ba0dec3a1037a 0x5940de43df85e6) (w 0x1bf4151847e837b 0xf7c005814f062e 0x5d415f46a78d76 0x1d3c0048027062e)) (q (w 0x6f40a786a70336 0x66e477822f07be 0x27dc18b82bb1429 0x15120dec22f0742) (w 0x6f40cd42bf8016 0x31c332419b829e 0xe8625886ae837b 0x4221efc4af0965))) (q (q (w 0xb6213cc10f04f2 0x11ea257c2dd0cc6 0xd84357447b8372 0xf4c02c824e8963) (w 0x138a127c0a90f1e 0x212c0074017802e 0x138e0028a3a8967 0x280206cc0d90b49)) (q (w 0xfc22a2c0770e7a 0x6e434d45a588be 0x199604486ae8cc7 0x26fa353c40f0f69) (w 0xbbc44946c38eca 0x1b2617789ec8d8b 0x27821b7c1ab06dd 0x125c26b46cb8722)))))) (q (q (q (q (q (w 0x102c25289588d9f 0x14fe2dc853e8817 0x14622dcc55d0afd 0x22ca0f9c70903e6) (w 0x18d228cc3ad074e 0xecc0a446358042 0x170a36bc07103ea 0xa5a36cc0bf0176)) (q (w 0x2214bc003010e 0x2602094c9e70252 0x119c19b452f8a5e 0x21bc46946dd893a) (w 0x22c236fc185082a 0x61c36346e39276 0x6a446546e592aa 0x9400441a989de))) (q (q (w 0x5cc29a81348dcf 0x146a29ac2b50c2e 0xc740a9461f8c3e 0x20fc472855482a7) (w 0x1bc63478322863b 0x1bc214dc29b1175 0x237420286f18686 0x1cc17f80748deb)) (q (w 0x1d60e6815280e7 0x248a0a9c45f0901 0x48c45641cd8616 0x38e20080e285ff) (w 0xa420abc1570b11 0xf7431044818556 0xf5402f846a8b13 0x107e005841e8def)))) (q (q (q (w 0x103e35f840f0bc1 0x17b22f0c2e703d1 0x10942aa45ed8aba 0x186c15c45558862) (w 0xb2e17382ca8573 0x7a423e84770b7d 0xaba0f4c55d047e 0x16b2231c54908c6)) (q (w 0x1afa23bc493092a 0x272c22044938cd2 0x15cc26184bf08ce 0x196430b855d04a6) (w 0xfc2220c2b50cd6 0x261435f44958016 0x130e27186be897f 0x154c341881113dd))) (q (q (w 0x3ba271c257030a 0x1b40b445499432 0xda4333810a8aa7 0x15ce0b2869d0196) (w 0x12261c784a50911 0x1e6184807907f9 0x1afa2b2c5650d7d 0x15042b344d989b2)) (q (w 0x16b63b286be8acf 0x1afa26fc54109bd 0x150412d454f8a9e 0x106e2a0841a84b7) (w 0x1afa202c4050d7d 0x105435f44098812 0x104e20986be882b 0x1afa12fc54104bd))))) (q (q (q (q (w 0x212c35f425784ae 0x13762a084dc8c37 0x1afa333c86f0d7d 0x242c35f466991a6) (w 0x1be62a089068d07 0x1afa37fc7070d7d 0x15044a1467f8cfe 0x1ba637486be8e0f)) (q (w 0x1afa386c97f0d7d 0x276435f470f9372 0x1c564ee86be8e23 0x1afa2f7c5410bdd) (w 0x1c1435f4717931a 0x1bee37d86be8e0b 0x1afa38cc541125d 0x1504520471d93de))) (q (q (w 0x9d613a86be8e3f 0x1afa2a8c5510d7d 0x168435f452b8a56 0xe8e1d186be8b43) (w 0x1afa05ac0b50d7d 0xf2c35f404b8096 0x1c863dd86be8797 0x1afa392c9c30d7d)) (q (w 0x79c35f471b8e36 0x91e2a0824683cf 0x1afa2a6c5410a99 0x1504120472d9252) (w 0x6160c286be8483 0x1afa007c00f0d7d 0x9fc35f42b7856e 0x192632486be84ff)))) (q (q (q (w 0x1afa189c3130d7d 0xc435f4295852a 0xd4e1a986be8063 0x167220cc5410831) (w 0x15043f8459d8a82 0xde62a083788e5f 0x1a122fac5410be9 0x64c35f46858a82)) (q (w 0x97612e86be8327 0x1afa259c4b30d7d 0x1b1435f41c38386 0x1b2636486be8d8b) (w 0x1afa18ec31d0d7d 0x1bd435f452f8a5e 0x1b0e36186be8deb 0x17c239cc86b0d7d))) (q (q (w 0x1b8c35f45418a82 0x1b7e36f86be8be3 0x1afa353c6a70d7d 0x138c35f45558aaa) (w 0x1c743d682dc89c7 0x2c24d83de8d7f 0x1b8e4238a3c87bf 0x13461e284d10eed)) (q (w 0x18ec2e3840d0a19 0x171a206c00b078a 0x2c1e145c78016 0x1b5414086d28e77) (w 0x1b56393853c8da7 0x4c64f881310291 0x3f239fc4f90fa1 0x5442544741847e)))))))) (q (q (q (q (q (q (q (w 0x178625085e082a3 0x1d16190843306d9 0x109a1b6c77906d9 0x125c1a54747846e) (w 0x2ac13385928e93 0x1e6a055c28d0522 0x151a133c0031056 0x2f4025459391f2)) (q (w 0x2f63828493030a 0x96a0c2c55b0e8d 0xb6c0a38273016e 0x1d2e32883ae8e8f) (w 0x41a231c23f08c5 0xab401e40338066 0x5a4065869d028a 0xc5a3a6c0510382))) (q (q (w 0x16fa2cec0270b3a 0x149426843fb87f6 0x16fe1b9888689a3 0xf3a0c4c63d0311) (w 0x1bd231ec07f0e86 0x622342c68506f6 0xfd4069800b08be 0xf9c1fc41898d6e)) (q (w 0xf5237ac6bd0d0e 0x16fe35c800b0b7e 0x1d0c25d84c70011 0x6242028449017e) (w 0x18fc275853c8977 0xf5c28e8523056a 0x21c02b83cd0d5e 0x2fc00580090722)))) (q (q (q (w 0x62422480e10976 0x1d3c45783d48e9f 0x62422480bf01c2 0x12ec48680c88e9f) (w 0x1d3c07480a907ae 0x62422280bf004e 0x3a43f280a88977 0x12ec37c80bf004e)) (q (w 0x1d3e0c484450892 0x1d223a9c1590289 0x241c883cd07ae 0x1d4a3aac00b0d72) (w 0xe441ea8055009a 0x3843aa865d0012 0x109421480bf0e9e 0x111422484bb0df2))) (q (q (w 0x2fc37743918312 0x842df44298312 0x9c05f842901d2 0xc641fa81890892) (w 0xc660c484490722 0xdec0c581630fc5 0x15c35084dd0a3a 0x17341c684010d96)) (q (w 0x1734010800910e2 0x9c05f8319108e 0x1c4a18cc1890892 0x62422483d5017e) (w 0x1a1c2d986ba8723 0x20b415a863f0853 0xc31e89e10d5e 0x1124013800b0722))))) (q (q (q (q (w 0x62442384df0806 0x1c6435943918632 0x152c288823f035e 0xf043e686510c6e) (w 0x1ac435e86bb075e 0x12141c789bb1002 0x211c26f839106e6 0x9c05f83f50016)) (q (w 0x36a1c8c3190312 0x8423544039412 0x112405f8009090b 0x12ee18c81890722) (w 0x144600584030d79 0x5c435786f70431 0x86611b829302d6 0x144618c83910a21))) (q (q (w 0x34c0058219143d 0x1124288855b0d62 0x1aec1ba85cf09b6 0x2c18c8391004e) (w 0x13ac23c42198312 0x21c3ff86af0a23 0x5c439f45b380ee 0x8fc35982970d5e)) (q (w 0x16cc10c87cd0a96 0x1af405f83f50976 0x1aec1d786510c5a 0x2c18c80270d62) (w 0x13141bd86f08433 0x1124222824f1376 0x98c16382428977 0xa4414980af08ee)))) (q (q (q (w 0x184c2e781bb0276 0x133c1e183750bbe 0xdcc1a8836712e6 0x1a143f986f102d6) (w 0x101435c83f50016 0x6ee1a786ae815f 0x6ec27984f70a7d 0x1dc1f486af09d6)) (q (w 0x10143a184bb015e 0xe4405f80d30016 0xc6435e80270d62 0x1124222824f07ae) (w 0x1532057c1890432 0x62410c80af09be 0x4bc19140af8632 0x1fc31e838500a6))) (q (q (w 0xe3c40140bf8e86 0x2c43d181dc825f 0x8042d4851e8163 0x1aec35881710da6) (w 0x17041d785cb09d6 0x15cc086418986ea 0x1eac16e871f04b6 0xc08f80e902b2)) (q (w 0xe6c1f941bb85e6 0xa401086350d1e 0xc9422541dd8012 0x34c0ee81bb0312) (w 0x62600580af11ba 0x77600480290909 0x5ac3698791055d 0x1d34170822b0a2a)))))) (q (q (q (q (q (w 0x1c043bc83250292 0x14402f81c10dee 0x278c2668159035e 0xc04381bb01d2) (w 0x167c0c486af03ba 0x2bc46e800b06ea 0x2740ce821c8313 0x1440ac822f0a2a)) (q (w 0xada0ddc1c10ef2 0x73c26d81bb0312 0x9c46e829713c6 0x62604380af0006) (w 0x6ee223846d0e79 0x17c37684890311 0x21c0dd88dd13c6 0x6260578003004e))) (q (q (w 0x50a0eec0af0895 0x5640138753063a 0x1acc0b885a88403 0xebc2e586bb0d62) (w 0x1ac40b887c68433 0x9c1d7862d0d76 0x624192800b0d5e 0x3b407480af11ba)) (q (w 0x109a10ec0270006 0x3c40658569060e 0x90e0a481430866 0xbe42b480cd0401) (w 0x93e013883f084e 0xc076821d03b9 0x86418e41dd804e 0x1d4c27a82f30f1e)))) (q (q (q (w 0x1abc0ac80270286 0x87603583850016 0x1c2c10e80550375 0x77407a80fb01f2) (w 0x3b406980af0312 0x626013800301d2 0x4b441f8811084d 0x4b20ddc027001e)) (q (w 0x2741d6823311fa 0x1540358921013e 0x14c20eec11f0242 0x87609683b905f6) (w 0x148410e849102e5 0x2c26e83c30efe 0x265210ec83507de 0x16c1d9867909be))) (q (q (w 0xade23e86b284c7 0x874131812d05c2 0x115c01381bb0d62 0x48402e811300d6) (w 0x5640ee811f00b6 0x132a0ddc70b08da 0x1d4c2488457106a 0x776385806b0016)) (q (w 0x5a40ee82330cd9 0x50c27a82f905f6 0x3e4385806b0376 0x65422280f501f6) (w 0xc074815901da 0x83a07ac189004e 0x3e61e186b50bfa 0x1aba07dc00b1402))))) (q (q (q (q (w 0x112c19280fb0a2a 0x6740d18835032b 0x5a420d8111006e 0xbe417d800f0ef2) (w 0x1ac3e981430ea6 0x12da0ddc1590642 0x1d4c028804d0432 0x9c224842509e6)) (q (w 0x6560ca800b01a6 0xc9410980fb0d5d 0x8042258051009a 0x6ec1918195080a) (w 0x3a407a818901da 0x63441a80270006 0xdc0d5819d0346 0x3a407b81890076))) (q (q (w 0xa0a0cac0270006 0x6ae374825f0ace 0x6aa0ddc41b001d 0x12cc15680270e32) (w 0xf418f83630e12 0x1940ac81470286 0x50c034805102d2 0x3b407b819512ca)) (q (w 0x9c00180e902b2 0x1de2028c0f50312 0x5640288111104a 0x3d4013800301d2) (w 0x656383821880a3 0x9c007829f127e 0x137c133861c8357 0xa5426d41dd8d5e)))) (q (q (q (w 0xe4c2e881dd0e0a 0x1841d383230356 0x1abc04781491402 0x1a40f0892100e6) (w 0xc5c10d8027044e 0x14c12141ab82b2 0x211c30d83a30ba2 0x7720f0c159004e)) (q (w 0x1cc001838909d2 0x12320eec02702b2 0x9141b84201827e 0x8040a484a507de) (w 0x78412d82ff03ba 0x1a6410d80cd01e2 0x32c0b4822b034a 0x9c0ac80f3062e))) (q (q (w 0x1ac4a0814883bb 0x7840ca832283c3 0x170410181af05ba 0x564069802706ea) (w 0x83c1fe8204832b 0xf0c1ba85fd0b82 0xdc4192833d03c3 0x1ac1f788350646)) (q (w 0x7740ca800f0292 0x1cc357808f1402 0x5a434c81a50456 0x34c18b821b0356) (w 0x3d40c4815901da 0x33406580f101e6 0x9c00180e900a2 0x65628886ba80e7))))))) (q (q (q (q (w 0x1abc50080270d62 0x6ac19e85008357 0x1ad20d5c3ef12ca 0xdcc1e185fd041a) (w 0x280404781d500c2 0x75641a800b0d5e 0x144c39a832501f5 0x7541c580610772)) (q (w 0x20d41f7808f0d5e 0x6ac19186b1032a 0xbec01386af1402 0xc94369406185e6) (w 0x14c413a8559047e 0x17e0e7805f09b6 0x1b44135856f07c1 0x15b42f240fb8d9a))) (q (q (w 0x133c2ac84e50a46 0x8fc12782750892 0x17c10a805901f6 0x1ac435d82910526) (w 0xfbc17d82e101a6 0x18b42e5819f02d6 0x8ac28a817b075e 0x32c066813d00c2)) (q (w 0x3b40c480f501e2 0x50400180e912ca 0x2c013883f00a2 0x10d202fc07305e6) (w 0x8ac02f848d00b2 0x3d40c480ed00c2 0xc07480cd01e2 0x4f40a08965004e)))) (q (q (q (w 0x9d202fc05100e6 0x18614d84db0836 0x2c1e086370325 0xbcc41f8275099e) (w 0x19f448c40fb804e 0xc942fe866b041e 0x3ec37c83c3056a 0x20fc170851d00c2)) (q (w 0x1dc179800b004e 0x1f8c1eb8159013a 0x1abc17d82330cda 0x27402c807d091a) (w 0x4f402f82330fea 0x33403989650282 0x3b402880f10196 0x9c00180e902b2))) (w 0x1d82028c0f50312 0x17043578a0109d6 0x2fc00b06ea 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2877773149089082458118),(5,63),(7,995415378846400626),(8,827042477460455760500823244872),(10,1548475),(11,7261360160768925175141195976376392),(13,414381199000584218),(17,1035927981531652239),(18,118761685377159),(19,183),(24,62678270173213),(25,55616823422429918951276679),(31,128657490829387),(33,6126025544605040431963892701560870),(35,1540279456911474758),(37,986406526230118514),(40,707149814027141259),(47,1053955574986031248),(49,1058466873409659027),(51,71333560125763489681776779),(58,129207784399023),(60,69520835506133846053937167),(61,1058470171944542355),(64,986402131270672523),(69,936862535235518603),(71,113261375783055),(72,12618554794363924963398),(80,515043206896254627164032450700),(84,972895730972352647),(85,51509958160858186767807399212435701798),(86,846853145309220565352855535686),(87,14161666199),(88,26599578134329821912891414),(89,1058460275534078091),(90,53801405244881001710583834),(94,8338914727845095194738),(95,64080706283422559432220811),(100,119858981896224),(103,8117544776917985763467),(104,229255355842634),(106,1058466322915647630),(108,93694961032858202682998803),(109,63778855813182),(111,64986551913254707258335368),(113,8670987648569691291822),(114,56825306493165181198278796),(115,842269898684211353),(117,455612715245090992391564951686),(119,193520221224992),(122,977367440936812683),(124,927785508401561614),(126,481917599077490714),(134,114363102224523),(138,1558295503815794717),(148,8117553791813754781834),(149,119857237680263),(150,544759510679549847462585991314),(151,986402128183541899),(152,544759510679549847462585925770),(154,63229167108158),(157,1558296054712647754),(165,193520220766233),(168,48382672609305),(169,193519885221917),(170,118211593576471),(171,4462667441651053929332178511077516),(175,1040428282355720238),(176,222104838832168),(182,2176963526717933445159),(183,193520221159456),(185,193520221225040),(186,102816485187731),(187,1540279456911376406),(190,846853145309220564801958363154),(191,102815948316811),(193,6107627552),(194,115456573587507),(196,932331444663107723),(198,842274297200484505),(199,71032878224385271357874344),(205,102816082436129),(208,119856431865937),(212,127008761127078),(219,1053968766306074672),(221,66801195282514881545879698),(222,56826413324833400894414988),(225,1017931725836279922),(230,70124671235663605653512337),(236,8633913992795529773222),(240,4665464295145146360984609210359822),(243,1058472919582482546),(244,4243160998608175063095),(246,1067450430144184464),(247,842274296999182481),(249,1058470168789909645),(252,127005338452137),(254,8080516174183870578843),(255,126457662332999),(259,463901001343385614),(260,8080597252170094690443),(263,1504246261309030414),(272,927820693310414895),(274,6774587279018832520536411041497158),(276,50583440965664),(284,17833685210871661313736710),(285,1666395090622799925),(288,981902925864427635),(291,1035891142119899192),(292,1053963273782313099),(294,193519952330769),(296,203423812050994),(297,63227824685112),(298,129205167022126),(299,102816350888050),(301,819754100241612915),(302,8670960626972531286130),(303,837769598262722675),(308,63145794013751172247063839162172342312),(310,15503081578),(311,117659959230487),(312,1058448728715903022),(314,124256894992498),(315,96768433111086),(316,7969808679346279465096),(317,279253966913945622),(318,121508719665298),(319,8634067138824910782578),(320,4243233078742872473638),(322,1067481765285863566),(323,1917037),(327,11437499272096421175318),(331,8486434621845811880075),(332,8671005660219421343883),(334,1058470171273437386),(336,119860592590929),(342,14832845001),(343,1414163272303001642),(344,58830046748734),(345,118210990121095),(346,3383358),(347,837732756636491802),(348,3948013103325702045758),(351,7181402172),(354,64987289796530653948436616),(356,1558295504352665629),(357,32438948700186),(358,56630218047536),(359,32438948806682),(367,113643307179340436815118376),(374,1687633),(378,3383355),(383,120409074057373),(384,14630977568),(385,932341891634372743),(386,1058442131310518414),(388,8486322008206566809616),(390,63777580499000),(391,71334740757916602867024011),(393,6936818041063652671602),(397,819750800968704143),(403,262469887906621427404564193294),(404,932341341542989970),(405,7969961829223347151000),(407,6936818041062914310258),(409,121510599155912),(410,32039633624114613744893962),(411,50583441104958),(415,1040450275608043655),(416,102815948423322),(421,50582904094752),(425,70729060313450380912541810),(428,1058466873409249419),(430,8633859946850014077069),(431,995414828620832910),(432,1058449279075877039),(438,66800678579997442506408084),(439,128102769434758),(442,3539006),(443,1044962121572802695),(444,104580717454789895864901658),(445,127007620407462),(446,15975159617400802197518),(447,896308694488260742),(448,8523382166934332252302),(458,13356496664934795034666),(459,14362542169),(460,8043694750228364476572),(462,1040455773166362759),(463,409869901449396250),(464,71032730812568866141732910),(465,986406527370879090),(468,103366643605651),(469,927826745054322822),(471,3440702),(472,435806883542358030672054009992),(480,3407934),(482,3473470),(483,1504253408134668358),(484,486432744180809757),(485,9003065053099081228402),(495,481935193209544730),(496,56630755057726),(502,193519348686880),(503,14027440272),(504,48383880839200),(508,58830852063294),(509,4280162589091381624882),(511,1040455772965273766),(512,1058470171944542347),(513,119854552932414),(515,118211795427475),(516,120410819158130),(517,986405429805555859),(518,69521277926230652866912298),(519,777500097263769103972054827067),(521,118211661160562),(522,120410684416114),(524,579422134970316159343226077299),(525,981901281160478835),(527,7785472088),(529,69519950035413761118060678),(531,134154512908402),(532,202325575729199),(534,23623639193),(535,1058466323519627465),(540,7718273084),(541,3473467),(542,58830449238058),(543,58829241303088),(544,517948045766590497),(550,7933045819780329840787),(557,129207784317098),(560,1540278906014588953),(561,6369444191570174390306302847287351),(562,409871550515511325),(565,8634058125027579117706),(569,279249568330498086),(571,213311497658440),(572,463901001410535438),(573,481918149437284378),(575,56630754918456),(576,11437260579115939078166),(577,113809252540462),(585,1017933926738837618),(586,5906235424),(594,121510733349021),(595,57180510732344),(596,48382672633885),(597,48383813730336),(599,8043627195683057139855),(600,1058449279075876910),(602,1657453315397312560),(604,986403230916870298),(607,842266599142613106),(609,8486470661086043594866),(611,936862535235281035),(612,235851418894416),(616,517972787932413994),(619,50583374004286),(620,129208120270962),(622,15436898419),(623,15705333875),(625,124257364500594),(629,9664077871),(645,4482848325663525781442146834940040),(650,96768768655499),(652,121509928083591),(660,203417369460786),(661,1099002568590942322),(663,1098997070763810930),(665,8670987648019868516524),(666,517971687682801726),(671,57179973861424),(672,950359589014364275),(673,10805714972),(674,8006841799972263157775),(676,1585382527622414368),(678,1040455773166624883),(679,124808731189362),(680,986407080079450226),(681,810740302440702093),(682,121510330515570),(683,85768014356507),(687,7181303856),(690,134704470073458),(691,16443408499),(698,109415461452999943349174379),(699,96768768565387),(701,990912328102273181),(703,206723622010936),(704,193520153657361),(708,43434870308893),(709,4243165518152533000218),(710,103365905481785),(711,126458401448087),(712,213308745809960),(713,7505368049962024103468111245991975),(714,224851335921670),(715,224853617901608),(716,70730646913613844503167147),(717,2941239),(718,6936818041613542752371),(719,3547451),(720,8338874179505261527154),(721,936862531477119111),(722,47834125025312),(723,65289705903524282327285908),(725,3911169165217732329512),(726,842271545871089778),(727,3187015),(728,1058448727910498350),(730,747786514375157185341655736334),(731,3186987),(732,206723622002744),(733,69823804979456633566838958),(734,127558852329571),(736,3547439),(737,1058466323049865370),(738,103916265250969),(739,486447589735653418),(740,193520154116128),(741,3449143),(742,1058466322848465038),(743,3547447),(744,102815746990234),(745,1040445326933483655),(746,1040449725315334286),(747,1711431637256331309),(748,102816485367922),(749,7933036814229268979851),(750,12550791341),(751,481939041164967978),(752,63226079830045),(753,222656742391880),(755,1950137806643052558),(756,224306009833544),(757,1396146124410445865),(758,63229099753532),(759,8670987648570161225843),(760,1017931727379685490),(761,15772475506),(762,16443449459),(763,539805937133561809179447034001),(764,193520220766225),(765,3481935),(766,3514703),(767,3187027),(768,120409073991837),(769,1058466323049701515),(770,3449175),(772,3514711),(773,1630361895557357615),(774,193519952715808),(775,128104850071694),(776,1040445325121503367),(777,3514715),(778,8633923006042299809964),(780,7708226882668541815696266514260012),(781,986406529451376754),(783,129207784415402),(784,43984626122781),(785,8634062628076712738963),(788,416),(789,792729753027223687),(790,3449191),(791,8486470663288824971398),(795,3416427),(796,118761685672083),(797,3481963),(800,203417369329714),(801,11879653422),(802,3481969),(803,517946396431958042),(804,990912328974811250),(805,6936818041062713122950),(806,3121523),(807,65289410557456870878118033),(808,3449203),(809,792729753027199111),(810,27179851848),(811,1058466322848489614),(813,24696913997),(814,10470162465),(815,1058448728514699406),(816,27381178440),(817,91277847448039477437923375),(818,113809051148334),(819,1017933926604423282),(820,124259042738290),(823,468430992672538662),(824,58829174194224),(825,202325844672616),(826,12081045550),(827,208914927673436),(829,55616491349509745386070151),(831,124259646742642),(832,34760417753075723381891134),(833,1058472920253874290),(836,127007485976711),(837,199025228603490),(838,1067469673812541582),(840,193520221216800),(841,193519885615136),(842,3732409073848838952774638649884808),(844,103365435662481),(845,11142297321521979711530),(846,65288783476248604570755208),(847,12618608887587232473170),(851,986406525491798130),(853,14631010397),(854,522465939447799833),(863,6936818041062712983666),(864,981886983751221391),(865,71031291772857637833588850),(866,102816485163122),(867,1040455770481934478),(868,102816485294194),(871,50033618190398),(874,202319804071984),(875,507612242114560930430376452250),(876,1058466322848080019),(878,5704900670),(879,124259511984242),(881,70730241089747271422132338),(882,127008761045127),(883,972895726811078794),(884,986407080079966322),(885,14832836817),(886,113813011112078),(887,968358042658816138),(889,126454038577241),(890,128652524978238),(893,1017933926738862194),(894,1245273),(895,1058473471284658290),(896,995409330659524750),(897,224853953536044),(899,8523377665534265466995),(900,111611974123661),(901,119311441690777),(902,986399381619105906),(903,1058472919448469618),(904,124259378307186),(906,1058472920589443186),(907,990912325082046578),(908,6899902032168378056819),(909,990912327095312498),(910,846779544618819698),(912,8338910223695174844530),(913,1040445877024596103),(914,1058472919582457970),(915,1179729),(916,490938543704014888),(917,3481959),(918,8670956114024571551858),(919,6936818044912748806259),(920,1058466873409683663),(921,15638077608),(922,127008761249990),(923,986399382491603098),(924,986407080079573106),(925,428),(927,1612351895698726950),(928,4243233054552609906714),(929,116562259992721),(930,8154420248466060157078),(931,544750443698991235197847158899),(932,50033148280864),(933,3039294),(936,124258908258418),(937,8117274542246364086412),(939,129204092354606),(947,16443408569),(948,208914457518133),(949,202317387653161),(950,118211527385238),(953,183623744045070),(954,837771247731761298),(956,12416549017),(959,3514721),(960,193520221151264),(963,120407060603014),(964,102814874558598),(966,1058466322915647623),(967,1040449725382910154),(971,3481903),(974,963870386218524806),(978,3416445),(979,12081045679),(981,103366643826827),(982,842269349062525062),(984,6826015962937036996744),(986,118211594018951),(991,418874351254077480),(995,196819494158374),(998,128650578813027),(1004,842274297200484497),(1009,15906513068),(1010,14295900304),(1012,8670987639222433071242),(1014,1058466322848104590),(1015,101717040799896),(1017,1040449725315760270),(1019,129206173704365),(1020,8080646800016091431062),(1021,64987400553562886739443847),(1022,8486484158686758821927),(1023,113809252556943),(1025,986402131404865678),(1027,102816753819802),(1029,98967926169768),(1033,932341891634348167),(1035,91277847263391892178780174),(1038,8633913992245169733770),(1039,93469629595694),(1040,10201014327),(1043,1058470171944542317),(1044,13208332681418425950255),(1046,69823804979453883109982342),(1047,208914994790429),(1050,13825605713),(1052,986406529451647123),(1053,990912328639144083),(1054,96218677321870),(1055,851282596369686674),(1057,93698170950976262201860146),(1058,186372858675272),(1059,120410953375858),(1060,208914390679612),(1062,202317320814640),(1068,53198971783200660266270860),(1072,119859250946183),(1080,1058466322915647686),(1083,16443449524),(1084,120410617782426),(1085,55616823422429918951276689),(1091,50033282596926),(1092,199018786078794),(1094,66800826302568819349110920),(1095,126447528566823),(1096,8154420235271450837128),(1098,1040449725517127830),(1099,190221619118106),(1100,114363102093451),(1101,202317388120143),(1102,4706088536082561923127191480107142),(1105,1044962121573064870),(1110,102816283861146),(1114,968389382498762887),(1120,196819494387782),(1127,1058466873409683661),(1128,108203104088588605979025455),(1132,986403780672577675),(1134,1040450275608510671),(1135,128107534688406),(1138,16443482301),(1141,99517682008208),(1143,10470228001),(1146,129207784677578),(1147,1058470171944542412),(1149,792729753094414482),(1154,14362026009),(1158,10201727009),(1159,1044962121573015718),(1162,222108463186019),(1163,1040449725516685447),(1165,1058470169796755610),(1168,101166680875153),(1170,6383294111765278867592),(1174,1040450275608019079),(1177,1058449279075721355),(1178,968358042658750598),(1179,118207768879242),(1180,208914927550524),(1183,129205167038618),(1186,64328745680936),(1189,968387729405649031),(1190,1040450275608486038),(1193,8560329705972183711912),(1194,127008760782983),(1195,968390482211307670),(1200,128108541436054),(1202,12684951709),(1203,202317388111920),(1204,8523373161384681005198),(1206,53199119357155448965939336),(1207,8117414155484147122321),(1211,127006881923177),(1225,1040449725315375251),(1226,127008761389254),(1238,12081045649),(1250,579421832554398342737652990090),(1251,1711427238203187229),(1252,968387729405624455),(1253,59930430832692),(1254,851283145454321821),(1255,103916399558813),(1257,1058459725644292241),(1258,102816485294234),(1259,986391685037899933),(1264,932356186829086859),(1265,8486322025257252274310),(1266,124807925784691),(1268,1044962122311000233),(1272,8117414157133615882380),(1275,12685107368),(1276,103366643761299),(1279,13651113095330943262770),(1280,113259361722383),(1283,62871706577752443885592712),(1284,1785949),(1288,846779546095444138),(1289,846779546095444141),(1290,6936818043812968784040),(1292,14094090329),(1302,995415378779332754),(1303,65289410570967669760229511),(1304,842269349196808334),(1305,7969898747490334834833),(1310,8634062630277010899082),(1315,117655462436947),(1318,990912328639144093),(1319,15638143144)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2572843 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xadc35c8a090169 0xb8441f86b10016 0x47c0908113004e 0x1ce23c86ba80c3) (w 0x1cc279832501f1 0x280441a80270d62 0xc5c10d800b0d5e 0x694115819900fb)) (q (w 0x56415e8699062e 0x9ec11f86b281f3 0x3cc18780fb801e 0x2c09080d30546) (w 0x8d40f6807d023e 0x3e4001818b02b2 0x3ec096407d804e 0x2c06982a301e6))) (q (q (w 0xf4156812c81f7 0x5060b4869d0196 0x3ec18b807d044e 0x47c03080f902b2) (w 0x62407a80510242 0x9c00180ed01d2 0x50203ec0270d62 0xc10a82270ef2)) (q (w 0x79c02f414182b2 0xfbc1dc83230e0e 0x4e4066816900e6 0x1f41b781110d3a) (w 0xc5c0f6821b009e 0x1abc50086b101f6 0x17407c814102b2 0x16c0c4806101da)))) (q (q (q (w 0x14402a8121023e 0x9c00180e901ea 0xa0c218856680bf 0x5a4096800f04be) (w 0x27c118831101e2 0x13c02a81590146 0x48408f806101f2 0x3b4074818900a2)) (q (w 0x5a2039c0270006 0xc5c490809b0d3a 0x3dc3d8407d82b2 0x1540ac807300fa) (w 0x14403080f9009e 0xc074818901ea 0x1bbc028c05f004e 0xdd403c837c80bf))) (q (q (w 0x35c240406188e6 0x8dc3a5854680e7 0x1b2416c84cf0aba 0x10fc35e875700ea) (w 0x1acc177800b03ee 0x8bc113872702d2 0x1aea03cc21b0456 0x13dc27c84cf13d2)) (q (w 0x1af414386730a1a 0xf0431b82b50c7e 0x5a450881af0016 0x1f600a83611426) (w 0x48c0ef85ed0625 0x19543518161139e 0x13f427f84a11412 0x2c1fc843f0562))))) (q (q (q (q (w 0x1f413081650d7a 0x253203ec2ed0d6a 0x109a04fc8dd015e 0x4740a340a391ca) (w 0x1c442dd40af894a 0x1e3a06bc4d9013e 0x1a0a074c09f0dd6 0x273418940f1882e)) (q (w 0xe3414e878c81eb 0x52c34b40f791ee 0x113c215895681f3 0x4460b1818e81f7) (w 0xa8209cc22d0d5d 0x50611483f10932 0xd244ca854f08a9 0x2c1d7414b925a))) (q (q (w 0x63e005866e8313 0xae20c9c00b0b49 0x2c25e847706aa 0x67e46f890e832b) (w 0x6ae17b81c70e5d 0x1c9426c805d1235 0x374227405d83a2 0x7460058204839f)) (q (w 0xa420eac00b0405 0x2c14641dd8016 0x7b6005822883cf 0x94a100c00b110d) (w 0x2c13d42038016 0x83600582b4840b 0xcda109c00b0619 0x2c1ba42198016)))) (q (q (q (w 0x8a600583c4843b 0x210a116c00b0d01 0x2c14042358016 0x916005834a8487) (w 0x10a127c00b064d 0x2c05a40438016 0x94e0058472816b 0x91a131c00b073d)) (q (w 0x2c23f42478016 0x36e00580da84cf 0x129a135c00b07c1 0x2c254427b8016) (w 0xa3600584aa8503 0x6a148c00b0599 0x2c158401b8016 0xa56005858a8527))) (q (q (w 0x4d214dc00b09ad 0x2c2ef41358016 0xa7e0058620853b 0x1ab20dbc00b036d) (w 0x2c06c42a18016 0xac6005853481b3 0x1b3a15ac00b0db9 0x2c29f42b78016)) (q (w 0xb1e00585888573 0x7a2166c00b0ce1 0x2c22041e98016 0xc3600585ec860f) (w 0x182187c00b0de9 0x2c0f040618016 0xc6600585e083c3 0x100a18ec00b09a1)))))) (q (q (q (q (q (w 0x2c0a843278016 0xcde005874882a3 0x2aa1a5c00b102d 0x2c03940ab8016) (w 0x506005814080e7 0x2232005c00b07f5 0x614102434f875a 0x1c02841858426)) (q (w 0x6ee0dd8a2c80a3 0x6aa109c0270e31 0xb3412741ab82ce 0xb361eb855e849f) (w 0x1fcc001805b13c5 0x200c0138087071e 0x2c21a8c087071e 0x11c413c826f08be))) (q (q (w 0xfd435b83150f4e 0xeb432e803d090e 0xc9437683230e86 0x3b409083d107ae) (w 0x15dc41e8027000e 0x21c1a889e100b6 0x1f92058c38f0006 0x15dc1e880b1045e)) (q (w 0x21c401838f010e 0x1c9c4264087871e 0x18fc058c6bd09d6 0x19142144279841a) (w 0x1abc22f80470c0e 0xfd419286b7010e 0xe3c247812f00fe 0xdc41eb829a808f)))) (q (q (q (w 0x14140a48491094a 0x43c3bc82bd05f6 0xc01386b701da 0x1fc486865d000e) (w 0x11c0a7812f009a 0xc561b4808a809b 0xc5402683650115 0x1fc043865d0102)) (q (w 0xdea023c047025e 0xd9408782bd0636 0x20419d83cd062a 0x3b4023890d0cba) (w 0x9c1c780070006 0x53c097807f010e 0x20b41ac84de808f 0x9c1c7800301d2))) (q (q (w 0x38c13c404d810e 0x1974109804d09ba 0x1fc04386af000e 0x11c30d812f00ae) (w 0x1c9c1224047871e 0x11c097807f009b 0x11e1c7848d0922 0x1f8a02bc45f03d9)) (q (w 0x19242aa825902ce 0x35414c84dd0d1a 0xe3c00384010a3a 0x49c02a805b004e) (w 0xa7c3514081808e 0xcc4006817c8117 0x1adc2c882390bfe 0x8f40ef8609043e))))) (q (q (q (q (w 0x81c12980bd04ca 0x1d04167847b0e76 0x1aec35981b902e2 0x136c23a86b10d7a) (w 0x1abc01380410102 0x11c0938113010e 0x1d143ba84268083 0xe0420482490862)) (q (w 0x484003865d11de 0x1543f9879d024e 0x1c940a78003004e 0x104023805b071e) (w 0x1acc11f82ca8103 0x44c35880810d46 0x9c02381270242 0x147429183c88103))) (q (q (w 0x21c35787410d7a 0xf441eb805b0226 0xe3c01386b10102 0x1acc09086a300aa) (w 0x11ea02ac047024e 0x1acc02a826d05ce 0x44c04386af0d46 0x11c02081270242)) (q (w 0x11e03180088083 0x211c24540558082 0x2060e180bc80b7 0x34c3e3859b03b9) (w 0x21e3748739064a 0x2a044c0891391 0x1e3402a412f8aba 0x81e391800882fb)))) (q (q (q (w 0x80a109c4970269 0x9c358821f8556 0x1aec38a827e8473 0x34c11a895701f6) (w 0x109c0c282370656 0x8742e786b1108e 0x86c03e86b281f7 0x14f42f9840f01f6)) (q (w 0x1aec248857d1412 0x167c2ad85631396 0x9ac10c82b50c7e 0x83410e82a104f6) (w 0x1ac415586fd0d6a 0x9c37e823905da 0x2254101841280fb 0xaac37e82670d76))) (q (q (w 0x3ee01386b100fa 0x1ffc2ea82670d75 0xaac37e890d01f6 0x3ee01386b100fa) (w 0x1aec0ee816b1145 0x9ec13385cf09ee 0x1bf407d80d3043a 0x9c358807d0556)) (q (w 0x34e2e5818880fb 0x3ee01387ef1241 0x1a5a0c2c6890d5d 0x9042f9407d80fa) (w 0x50c13987aa846b 0x2211cc2f900ca 0x282421c423d80a2 0x996504817284b3))))))) (q (q (q (q (q (q (w 0x12e4139c20d0c2e 0x11bc38583d7074a 0x9f409e815708ae 0x17c0838137021e) (w 0x1a6401b82bd01be 0x4f60a7807d0466 0x294037876d0645 0x33407f80f3013a)) (q (w 0x9204ec317025a 0x1b4004814d0206 0x3ce2a98148804b 0x5a20abc13d12c9) (w 0x55c18b82bb027a 0x9213ec07d029e 0xbc159896d094a 0x1db4053427f8012))) (q (q (w 0x5240a184a501fe 0x1b413f80510242 0x55c18b807d04fa 0x11bc519427d829e) (w 0x9f406e80c7015e 0x55e0a7807d02ae 0x142c0618105089d 0x5a4036813101ca)) (q (w 0x39600380dd018e 0x1bc2fb86c10141 0x10940dd83230e86 0x4b422784530c9e) (w 0x4143758a0680df 0x1be096806f0e16 0x4fc0dd8743014d 0x27436080f28143)))) (q (q (q (w 0x40c07f844f0142 0xaec072806f019a 0xaec072805f062e 0x4f40a7807d062e) (w 0x17e09e896502ae 0x24017824112d9 0x1be179859d038a 0x252c4b6800f0049)) (q (w 0x1bc00480e1005e 0x9fc179817f031a 0x5a4036817f037a 0x17c0c682f30576) (w 0x9609e814f00fa 0x8e202fc0e10cf5 0x32c02f8009023e 0x940a789ad0576))) (q (q (w 0x5d40b4406d80fa 0x94118813d00da 0x17d41af800e80db 0x27c40a180c10506) (w 0x25c04c809b015e 0x37406f810b0072 0x226400740398196 0x17d4141406f8dd6)) (q (w 0x534090806f04be 0x144032810b0286 0x32c02f80390012 0x1b40b480270576) (w 0x8c409e814f00fa 0x9609e8965004a 0xe61018155051d 0xafc35e826d0221))))) (q (q (q (q (w 0x285435982e70632 0x21a02fc6a30942 0xc413386b908ae 0x8dc06981e680cb) (w 0x19435981c705b2 0x1b62f986bb02e2 0x128418382e90871 0x1aec34587f280df)) (q (w 0x189c0b887ff09aa 0x1acc2cb80ab0796 0xb9c2e7863b0ed6 0x156c2b1863f0d6a) (w 0xa4c15f821d0452 0x1af414380db041a 0x17c357806f00da 0x1a8c15181db0942))) (q (q (w 0x8c418b80270d62 0x1f434c8169029e 0x5c4032405f804a 0xb9c15f826d0d76) (w 0x151a032c4a100de 0x1b62ae89390c9a 0xafc267851b0d79 0x19a2036c23f00da)) (q (w 0x9d441f84070826 0x30406e804a80df 0x211c2ad8427107e 0xc433586b90b0a) (w 0x1b4018c2e1041a 0x78c0f886b30942 0x1f401386b105e2 0x94351805f05c2)))) (q (q (q (w 0x1b64b0889c8097 0x94025801505f9 0x128409a404b80be 0xaa41f2872880bf) (w 0x1aec2b080650522 0x19ac13685870b0a 0xb9c10682bf0632 0x86c11786af0942)) (q (w 0x128418c8031062e 0x9c358814f0d66 0x1f402582bb04c2 0x1aea018c0250d46) (w 0x18540d785f30d36 0xbbc0b385d90d92 0xa242c940658d5e 0x164431385b70086))) (q (q (w 0x19dc17582a90e06 0x1942ae8439060e 0x62433585c10ca2 0x1ac4250820d043a) (w 0x86c1608261004e 0xc5c11786af0d46 0xaec018814f05de 0x96012807d0096)) (q (w 0xc62f585ab0a8d 0xc5a021c0dd0479 0x9432e82f911d6 0x12e0a7807d0576) (w 0x1960b2893501d5 0x12940dd801f08a9 0xacc04481070e8a 0x192043c00501c2)))))) (q (q (q (q (q (w 0xaec0b280eb00a2 0xb0403c40518196 0x1f415d804b062e 0x9432e82f9029e) (w 0x192426e81f280cb 0x1c240328861103a 0x53400e801906ee 0x21c0838507028e)) (q (w 0x14400180e10566 0xaec06582f90096 0x1f40a7816502ce 0x23ea00ec0250cba) (w 0x1e9c18b877903ca 0x53c0a3814d023a 0xcc0b4404b8cba 0x232019c0e10ef2))) (q (q (w 0x85c28a81d9008e 0x3ac083822b033a 0x10c03e4047829e 0x1972021c0250cba) (w 0xbcc02340518b8a 0xbec019804300a2 0x197403e814f0096 0x1cea023c01d004a)) (q (w 0x1c9c139404b8992 0x1f40a7810b08ae 0x113a032c043004a 0x5a406180710e16) (w 0x51c0a6804f0012 0x10c03282bd00a2 0x9432e807d029e 0x2842043c047003a)))) (q (q (q (w 0xbec0a6812d03ca 0x21c00287a70066 0x197403e814f008e 0x114a023c01d004a) (w 0x1c2c0848087803e 0x226070803300e2 0xaf408381a3062d 0xb141bf844c811b)) (q (w 0x30c046816900e2 0x13c04480430012 0x1f40a78147029a 0x13e00e80250cba) (w 0x1c241db851d04f1 0x30412c84268113 0x21dc04481450186 0x74c15e810b0e16))) (q (q (w 0x11c357800712ca 0xcc02182f305c2 0x9432e804f05f6 0x11e0a7807d003a) (w 0x1ae450482590169 0x1ac0a2811305c2 0x20fc3bc810b0e16 0xbcc01380470012)) (q (w 0x13c17d80330086 0x1f400e80250cba 0x1e1c32e4047829e 0x1d4c3848736809f) (w 0x3ac083803b009e 0xbec019804300a2 0x9432e807d029e 0xc8a01dc047003a))))) (q (q (q (q (w 0x42401a801f0ff2 0x38401980710e16 0xec0a3814d009e 0x197403e814f008e) (w 0x28ba00fc01d004a 0x114a01ac46f01c2 0xd4021810906c6 0x1f40a784a508de)) (q (w 0xee00f80250cba 0xab401e82bd00c9 0xec00f802500fa 0x3041238426808f) (w 0x22641e680090886 0x1bac22b82a301d2 0x224423787670666 0x42438583b50286))) (q (q (w 0x41c028865d003e 0x1f40128043008e 0x80c007404f829e 0x115c151803b009e) (w 0x11c083801f0212 0x11e03e814f0086 0x3c09a81ab050d 0x1b82027c4910cba)) (q (w 0x41c15182670036 0x44c24883d30032 0x3841a2845308ae 0x3a422a83f50dd6) (w 0x3841a284530666 0x50c430804f006a 0xbec01d802703d6 0x7c0a7801d0066)))) (q (q (q (w 0x1f402380250cba 0x146438584528033 0x15fa01ac0e1068a 0x83422b8659125a) (w 0xa8c24886b50432 0xec01a800f0aba 0x6418b80e1003e 0x74023803305f6)) (q (w 0x9403e814f0cba 0x1f40708042801f 0x1aec15f826c8033 0x62431688c11412) (w 0x82420d806f099e 0x39c18b82e1026e 0xd8c191803d0346 0x742278453064a))) (q (q (w 0x640878027019a 0x3c0638009029e 0x21c012865d00fa 0x6403e814f021e) (w 0x16d41c187f6803f 0x5ac01684f3011e 0xb610e85c103a2 0xd1441a8a0103c1)) (q (w 0x9c01283250692 0x116c13c40338d5e 0x9c39782d90a9e 0x89c357880b05f6) (w 0x9400e865d02d2 0xd42a2802c806b 0x9c066803308aa 0x141c080870b0032)))))))) (q (q (q (q (q (q (q (w 0x1abc10d801f08de 0xbec0a78317044e 0x197400e800f02d2 0x1fda016c07d004a) (w 0x83431f80b10716 0xb400482270d5e 0x53c0b482fb062e 0x197400780c7003a)) (q (w 0x9403e801f0e16 0x28044518428805b 0x15e42de85468067 0x1b540b9816d0be6) (w 0x1a1c1f386b30d76 0xcc23c81d503a2 0x18fc2e086510162 0x83410e81890c2e))) (q (q (w 0x115c10d81a50332 0x6b427b82b88067 0x744343816b07ce 0xd6275821d0b82) (w 0x28044e4896900d9 0xcc01a81f700ee 0x33400c80270d62 0x7c08080250cba)) (q (w 0xce016800f00fa 0x47c2d6814b0851 0x6bc16e872f05b2 0x87431f85c103aa) (w 0x64013801d041a 0xd6012865d05e6 0x241c28701019d 0x197403b8a010ff6)))) (q (q (q (w 0xec10d80348077 0xb4019818d05e6 0x31c00c801f0e16 0x9432e807d001e) (w 0x8d428b87368067 0x85c4b0800912aa 0x19740d685150422 0xee41a8264806b)) (q (w 0xec2ed83d704c9 0x31c0bc80090412 0x185c32e807d001e 0xee0138025041a) (w 0x4dc01d803503b1 0x1abc1158317031a 0x40401681630066 0x7c22b846f0e16))) (q (q (w 0x1f400780c7029e 0x7e00c80250cba 0xb628a86e7042d 0x7842fe820f0441) (w 0xd1441a8a010e76 0xc940128027125a 0x3c00f810308a6 0x10a2019c01900fa)) (q (w 0x7d42968323033e 0x83431f80b10392 0x1abc019800900d2 0x14400c80cd005a) (w 0x31c15e81690206 0x7432e807d001e 0xb600f8311004a 0x70419e86d70645))))) (q (q (q (q (w 0x240c584230aee 0xc44229802d0056 0x640668027029e 0xaf40b4810300a2) (w 0x1f400780c7003e 0x3e012801d0cba 0xf4200cc30d0d79 0x115c04f401d8e86)) (q (w 0x1acc23d86bc803f 0xb604286ae804b 0x161a019c0dd0985 0x14ec0b084c103be) (w 0x196c4a285e30a72 0x15e429c40358ac2 0x15c401a83e50536 0x18fc32c82a9054e))) (q (q (w 0x18a4106827b0f4a 0xd1c4e2403588be 0x1aba01dc0030e46 0x6fc357403d8bba) (w 0x11e51886ae8087 0x1aba027c65f0d5d 0xbdc18940518dca 0x8b435c406581ea)) (q (w 0x1a635b86bb0d6a 0x2b2035c49103d9 0xf1c24e83db108a 0x7b424a86050bf6) (w 0x2222036c1890452 0x117c0c1406f877e 0x1f61f2849480e3 0x22a043c4f90069)))) (q (q (q (w 0x7c35b408985da 0xf6424f816e803f 0xcec1f583cc811b 0x25e0428380811f) (w 0x143204cc1930d6d 0x122a04dc1b50a4e 0x160c24882c304a2 0x276089855d026a)) (q (w 0x1e0422b849104b9 0xf5c0be40a18c1a 0x1a443498491014f 0x5ac4bb827a8157) (w 0x243405c85a6815b 0x10bc04785c310e2 0x53c252811d0676 0xdb2047c6d9071a))) (q (q (w 0x274c18280970866 0x23c477865d010a 0x174c02a80090db2 0x1040a784df071a) (w 0x86c2c681dc811f 0x1f2057c66302e2 0x21c35b407d88d2 0x13743f440b1801e)) (q (w 0x1fb43ff8085082a 0x2d6020838d0b86 0x1ada000c00d0001 0x2d4055848d01d2) (w 0xfd42a4400d871a 0xcd4004820101ba 0xf8c35b80a90166 0x1a4422b846707ae)))))) (q (q (q (q (q (w 0x282408c85c9066e 0x142400686b90602 0x292006c1130776 0x1d0c3ff80090b46) (w 0x259c33386df0436 0x2a602086bb09b6 0xf5c3518717040d 0x1a440c981530922)) (q (w 0x115c03540b58082 0x2d435b809f00b6 0x1cec3bf809d0152 0x1944106866b0c7e) (w 0x1652035c1130312 0x17a40f382050026 0x15842b783e30586 0x4642e483371092))) (q (q (w 0x1ae45048327022e 0x3435e828700d6 0x1cec3bf86b300fa 0x834335821d0b9e) (w 0x4e2488244801b 0x21c43ff83d700c6 0x2ac35b40638b9a 0x133c41486bb0686)) (q (w 0x1cec3bf86af01c6 0x1ae19281890c5a 0x241eb840b0115 0x35432b801d0056) (w 0x1ac042822f042e 0x1ae1c6804100c6 0xf4450c80dd0ffd 0xdcc1eb83f50d6e)))) (q (q (q (w 0x172419b801b0d22 0x1ae41808a09112e 0x3439d877f0c26 0x117c133401b80d6) (w 0x2bc05e828b0d6e 0x170401386bb09b6 0x1ae359821d0b9e 0x102c20484cf0b41)) (q (w 0x1d0c323843d0116 0x15d40d783d707d6 0x9c042822f042a 0x21635986290c6e) (w 0xb9430c84e100d5 0x943a080fd05c2 0x1acc14380850d5e 0x18dc106866b0c7e))) (q (q (w 0x6c35e800d0c52 0xf4429787fe804b 0xdcc22b83d70d6e 0xcdc2ad855d0d22) (w 0xc9c50488970b92 0x1cec3bf86130d72 0x3400d86bd004a 0x1cc4248804c801b)) (q (w 0x1484267854b07ea 0x194411f8647035e 0x6e1c686b30312 0x1dfc0f68691003d) (w 0x1604184401f8e76 0x14e42678826804b 0x1aec27c8017061e 0x119c24f86b7013e))))) (q (q (q (q (w 0x9140c9807d08ae 0x18fc1dd8727092a 0x5e0c4862d041a 0x1604343406b801a) (w 0x1cec3bf80858d72 0x9c358806b001a 0xaa4394889a801b 0x16e41f684f9054e)) (q (w 0x18fc32c82450842 0xbd4176828d0c2e 0x1ae35986b50d76 0xf743c0832d0449) (w 0x1aa04ec45d08b2 0x24542a3406b801a 0x914328855d0caa 0xbb411f818900fa))) (q (q (w 0x142400684e10d66 0xbb40c940a980d6 0x282412240af8d6e 0x1c0c01c40b585da) (w 0xfd435b84d30c4e 0x1904005854705ca 0x8fc270855d03d2 0x624328821d0b9e)) (q (w 0xe620881ce8017 0x19542f1841d03d9 0x19042a384d30c4a 0x62432883ed0aba) (w 0x23639d877f011a 0x2e636d855d13fd 0xfc0ca85af0021 0x4639d85fd0d72)))) (q (q (q (w 0xe400482510491 0x1bf4248833f0022 0xa343c0807d08ae 0x1cec3bf86b505da) (w 0x8fc27081890ca2 0x1af403586b3086e 0x34057800d0152 0x1adc05086b88023)) (q (w 0x9140c9877f092e 0x3417686b50e76 0x175c0b040118022 0x13fc2b586550ed2) (w 0xa341f687810a4a 0x1dfc35986b50ce6 0x834335863f0e76 0x4400686bd0073))) (q (q (w 0x189426a829c801b 0x1b432a83bd065a 0xfb40c9845f0d22 0x1ac2008c73b0efe) (w 0x6a006c027001a 0x1234094811302b6 0x241200dc38d0082 0x7b426e869701d2)) (q (w 0x1dfc24888f5085a 0x341c6873b0036 0x1241fb83348037 0xb24323826307ca) (w 0x1a8c2ab8465022a 0x212024c73b0c26 0x1cec3bf804902b6 0x1acc28483bb001a))))))) (q (q (q (q (q (q (w 0x1bca00dc01b0d72 0x271a024c457013e 0xa94231406b8942 0x1984357859705c6) (w 0x86c27581970446 0x1b542fc824d06b6 0x1a8c0ad8687061e 0xa1c216869700d6)) (q (w 0x173c2cf863f0cd6 0x1cec10e820d0efe 0x6e00d800d0d66 0x1bf2035c52500d5) (w 0x1cec3bf800d085a 0x6e00d86b5051a 0x1a5c35d82ab04cd 0x10b42f9806d8dfa))) (q (q (w 0x6c006873b0efe 0xc3c03585428037 0x1aec10684f90cd6 0x6c35e800d0d66) (w 0x1a8c0ad801680fb 0xe400f806b1412 0x83433586bd0d66 0x3603e801b001a)) (q (w 0x5e34b86fd043d 0x125424880a70d55 0x6e39d877f01de 0x1aba00fc049072d) (w 0x7dc0c84039845e 0x1f60c386ae8093 0x75a050c1790d5d 0x72c35740a783ee)))) (q (q (q (w 0x24e0fb80928153 0x1aba057c20b0d5d 0x20f435740bd82f6 0x31e0fb89528183) (w 0x1aba066c64b0d5d 0x15d435740cf8c1e 0x35632986ae81a7 0x1aba06ec1f70795)) (q (w 0xcbc35740df83fa 0x39618986ae81c7 0x1aba074c1f706a5 0x7dc1ae40eb873a) (w 0x3ce1bb86ae81df 0x8a07ac1f70b31 0x7dc311402383ee 0x3fe30886ae81fb))) (q (q (w 0x1aba080c9e90d5d 0x66c35741038606 0x42619486ae820b 0x1aba085c62b0d5d) (w 0xa5c35741118d86 0x1d603a86ae822b 0x185208bc8130d5d 0x1eb4357411983ee)) (q (w 0x48636386ae823b 0x1aba094c6bf0d5d 0x7dc06b407980f2 0x19603286ae81af) (w 0x1aba096c1f90d5d 0x25c357408f811e 0x4c600786b6812f 0x34058c0b10d75))))) (q (q (q (q (w 0x6c417282ae826f 0x167c32882a70062 0x8740c482030b9e 0x15742f7808f047e) (w 0x138400786bd04da 0x102a018c13108be 0x23e069809707d6 0x1b5411187bf0535)) (q (w 0x2204bc6870e4e 0x14940208185011e 0x5dc0228000811f 0x5ac192834b01b2) (w 0x133c28784ef09da 0x1824292860b0372 0x10ec31d87970e76 0x1a8a000c21d0b9e))) (q (q (w 0x254000806b011e 0x13fc3358769012e 0x191431d84f709fa 0x149421d8035041a) (w 0x4c422f83bb0062 0x134c11f85288003 0x1352018c4e104da 0x58404d85d70aba)) (q (w 0x189401885250ed2 0x13fc33586510caa 0x8340c4863b09fa 0x1ad410c843b006a) (w 0xc6098845f09c2 0x2e359800b04d9 0x1c9c335861901a5 0xb94322863b07ae)))) (q (q (q (w 0x10ec15b820d0aba 0x2c1938525057e 0xc400086b91412 0x138400681310d66) (w 0x601386b1026e 0x152005c3250159 0x361c680f711ea 0xaac039800b08c1)) (q (w 0x1cec304821d0b9e 0xc6016830e8017 0x2022c2810d51 0x137403a40558582) (w 0xe4c396406b8002 0x37c050811104e2 0x1b240b4864304ee 0x1ac0008255007a))) (q (q (w 0x12441b9857a80d7 0x18ec29281350a1e 0x17a039c0010452 0x1af403986a30a4a) (w 0x41432e405f835e 0x23e16386da80e7 0x86c25a4095863a 0x5ac40f8277005a)) (q (w 0x275c35140978e7e 0x1574186882f05c2 0x83433580010a4a 0x28630080008137) (w 0x83431f84f90ce5 0x1cc000408f811e 0x17c04d86bc80e7 0xc7435d405f80d6)))))) (q (q (q (q (q (w 0x92c000409b8d7a 0x34e2ec8000815b 0x206cc2ef0001 0x95400040f7838e) (w 0x4462d68000820b 0x2093c1270001 0x48c0004125824a 0x4d616b80008247)) (q (w 0x209bc2d30001 0xbcc000411f823e 0x46e08d8000827b 0x209fc2d90001) (w 0xb6c000414585ba 0x10e0218000828f 0x2054c0a90001 0x95c000414b85e2))) (q (q (w 0x5561688000829b 0x20abc1c50001 0x1eac000416585aa 0x5ce499800082db) (w 0x20bac70d0001 0x20ec0004177927e 0x5ee25f800082f3 0x20bec9f90001)) (q (w 0x236400041879236 0x6364fb80008317 0x20c8c71d0001 0x16c400041958682) (w 0x11e0238000832f 0x20ccca4d0001 0x334000419b900e 0x6763018000819b)))) (q (q (q (w 0x20cfc3a90001 0x5400041a38732 0x37606e8000802b 0x206fc0df0001) (w 0x1e2400041a58e36 0x6c63ec80008357 0x20dac1ef0001 0x39400040e381c6)) (q (w 0x39e073800081cb 0x2074c0e90001 0x1cbc00041b98af6 0x6f61d080008377) (w 0x20dfc5d10001 0x12c400041c1915a 0x13e0278000838b 0x207ec0fd0001))) (q (q (w 0x12bc000403d807a 0x70e0e18000838f 0x20e4c6c50001 0x45400041cb8d92) (w 0x1d603a8000822b 0x20e8c2ff0001 0x275400041d389c6 0x46608c800083ab)) (q (w 0x208ec11d0001 0x4a400041d78e8e 0x15602a80788253 0x2032c0650001) (w 0x17400040799072 0x60bf800080bb 0x5fe1b984910371 0x11c060c0c102d1))))) (q (q (q (q (w 0x2260918088808f 0x72407286750205 0x396091813d01c6 0x47408884150ea1) (w 0x7240b486430206 0x1a92081c0a90086 0x54c35141d982a6 0x4d424986b702a7)) (q (w 0x83430b80e50206 0x39602f806b09b6 0x40e24981350dc5 0x1af2085c1390215) (w 0x6bc23a86b50022 0x136c05481030d6e 0x46035805f01ca 0x211c04085f10011))) (q (q (w 0x72c01e80c08103 0x1a4424881a50906 0x83430b80810d6e 0x4402f806b09b6) (w 0x19fc124405f8082 0x14ac42380810ad2 0xa34022406b8df6 0x22400a8144808b)) (q (w 0x1aea008c01100be 0x2c4358405f810e 0x1a7a008c011010f 0x4cc039408988be) (w 0x40e092800881cb 0x1ada008c0270021 0xac23540898112 0x45e33281170057)))) (q (q (q (w 0x682099c31d003d 0x12540f682a30362 0x4ce0738133048e 0x5a409986ab0a91) (w 0x47406680ad018a 0x10c1068617022e 0x51c0d786bd0152 0x6da066c4dd00ea)) (q (w 0x54066821b0072 0x33626e80750022 0x4ce37085250425 0x11ac057813d062d) (w 0x91c04882a3064a 0x4c407286a308be 0x1cec30480cd029e 0x137403a80a90022))) (q (q (w 0x2e4292840c8123 0x51a057c1890ca2 0x1a8c09e80af046e 0x117c0344095812a) (w 0x254034c00f0262 0x24426e80750d7a 0x4ca048c011035e 0x137403a86bd012e)) (q (w 0x83431f82290e56 0x23c0df86a2812b 0x25403484dd00ea 0x4a2034c0110122) (w 0x5a43218117002a 0x10c08a80110392 0x11a047c069020a 0x5ec0ea80090cca))))))))) (q (q (q (q (q (q (q (w 0x11e0348115011e 0x11c034c0110169 0x190c07386a2811f 0x24602181c902d2) (w 0x117c35d826b0d69 0x11e023808f0262 0xc5a047c55d064d 0x1c9c21687790072)) (q (w 0x10c00883010192 0x11c106861702ca 0x4404a8039810e 0x3040168084812f) (w 0xaa057c1cb007a 0x5f408881090cca 0x185c057402b827e 0xe40088097041a))) (q (q (w 0xb40d5865c812f 0x13e40c7402d8cca 0xb40cb86bb02d6 0x9d2016c075099e) (w 0x136c01581370396 0x25c04a802d0022 0x11c00881150072 0x1832008c08700d2)) (q (w 0xbb4064402b813a 0x460138010805b 0x7240b4867501a9 0x1ae414385c68073) (w 0x5a2023c6bd0d6a 0x1a6021811d0216 0x5a203ac3790d6d 0x49c0044095832a)))) (q (q (q (w 0x540a34097824a 0x661708018813b 0x141a057c0d902d1 0xf4c2788367019e) (w 0x2e603e83470cca 0xc2060c0510239 0x2f4080812109ee 0x14408e80ad02d2)) (q (w 0x137c0088043013a 0x10640234031820a 0x2a40d7811d01d6 0x41401884df0022) (w 0x31451e8046819b 0x4140d78031019a 0x262018c09d0152 0x1a441a854f0f6a))) (q (q (w 0x5340c280510072 0x44018811101a6 0xc604e80a90086 0x2f432181a9062d) (w 0x14408e80ad02d2 0xe60aa80430022 0x444048810b1219 0x1a8c01c84df00ca)) (q (w 0x414018814f01ca 0x5a2018c09d0152 0x4b40ea8039807a 0x632018c0310022) (w 0x28c0d24043825a 0x126c14a4065882a 0x494034c6a30d72 0x24605c811d0236))))) (q (q (q (q (w 0x137c008854d0d6e 0x2660188113020a 0x137c00881250181 0x2a608280310147) (w 0x1a8c22784570281 0x47405d811b0186 0x137c018801101d6 0x1d405481050132)) (q (w 0x26439d86130152 0x1d608280310226 0x137c08980910021 0x28a048c131020a) (w 0x1cec3098379020a 0x44c03a81310122 0x15a03ac1050062 0x264c048c6b70d56))) (q (q (w 0x61408e80e3024a 0x4403a803102ca 0x3cc0678a4e8133 0x49408e85510d4e) (w 0xc40d780470022 0x28e03a8099020a 0x133c1ca845f0c19 0x6bc092811d00a2)) (q (w 0x1cec3bf86b70022 0x26405182290c76 0x6bc02381050062 0x1ca04cc099020a) (w 0x28e008818501c6 0x11a039c12300e5 0x1cc0b281af0146 0x41403a80990062)))) (q (q (q (w 0x4244f283d4808f 0x6f40be81c70346 0x3fc04b81ab0086 0x10e02380310022) (w 0x11c018805501bd 0x4e41d5804e80e7 0xf4057404f82be 0xc40238043009e)) (q (w 0x1540e2403d8022 0x4bc35c403d807a 0x1adc09e813f046e 0x1f4095881f046a) (w 0xc40088073007a 0x3fc004403d808e 0x49c02880088087 0x137c0188011024a))) (q (q (w 0x47c021404f807a 0x153435b80690236 0x11c01881130022 0x10e027803d09be) (w 0xf7c07581ab0d45 0x1ae435a83790d6e 0x10c39d86130d7a 0x4401e84df009e)) (q (w 0xe2018c0310226 0xc4008812d0396 0x13ac0304011808e 0x24e424d86b88063) (w 0xb84106866b0073 0x340e081470d46 0x6bc04d825b09ba 0x18e4523813a807b)))))) (q (q (q (q (q (w 0x23d421586b906e6 0x56c4b785f70922 0x2dc39d861309ba 0x23bc07c4043828e) (w 0x1cec3bf80430d56 0x10e07b81690d32 0x11e26e807b002a 0xb8409e80390d45)) (q (w 0xc0201cc20d0cd6 0x13e0a1814f02b2 0x94a012c0250ff9 0x13c32e802509d6) (w 0x51c05b873b0efe 0x1ec02381f30072 0x26c0d784dd01ee 0x960d78011007a))) (q (q (w 0x12a01cc25b0139 0x29431783d7072e 0x75c0d385410922 0x39c0d881c1033e) (w 0x1c049813d02b6 0x3dc0b48233000a 0x112003c1af0062 0xc7c1a68451072e)) (q (w 0x5e443c84ad0856 0x1c002804311de 0xc407b81690d32 0x51c2a0819f035e) (w 0xe40088025002a 0x61a003c1af0136 0x21ea012c00709ba 0x6ea01cc2bd02ba)))) (q (q (q (w 0x1e00380250032 0x172c00cc88f03cd 0x57400b40258312 0x1a6c10d84eb062e) (w 0x7540cd81af0d76 0x8a43cb800701b2 0x94a003c6b10022 0x86c35d803d82e2)) (q (w 0xd5423382688087 0x13e43e382a9083e 0x1ac40b8855d0b72 0x1964335872b0d76) (w 0x4410682290c7e 0x187c0dd404584c2 0x1a6441085b8808f 0x3dc01e816909d6))) (q (q (w 0x196435d81af02ca 0x1143588047041a 0x1e00384dd0022 0xae2fe877f0055) (w 0x11e429b865502dd 0x90c1ab873b0efe 0x26c0d9816102e2 0x62432887cd0476)) (q (w 0x1cac35e88d109f6 0x4435d80070452 0x7ec16683ce807b 0x22241b9803d00ee) (w 0x1f34114863b0136 0x1c35e8243064a 0x11600886bb02e2 0x11435a806f0079))))) (q (q (q (q (w 0x90c3e682290c76 0x1aec0b880070d7a 0x742003c6b10022 0xbb4046808b046e) (w 0x142427086b5016a 0xfc3b9403d800e 0x22c1b981b8807f 0x17f401f82ed0ee6)) (q (w 0x36c24886b50e76 0xf601e86bd0aba 0x56c01fc12303ad 0x2d40458491027a) (w 0x1dfc35a82ed0f02 0x4401e8a010e76 0x1ae40318726807b 0x27c22b8183092a))) (q (q (w 0x1dfc05540458686 0xf402286b70e76 0x1c435c4047800e 0xf402286b7008e) (w 0xfc3514007800e 0x5400b882f085a 0x157406d8491002f 0x23c106866b0c2e)) (q (w 0x1ac400386bd050e 0x20c01d4007804e 0x127416f80168077 0x13fc15384911412) (w 0x19ac01a82030562 0x1cec106877f0cb2 0x117c2ae80270d62 0x1e2003c0070262)))) (q (q (q (w 0x1c2f94017871a 0x1244091805a806b 0x3626c800c807b 0xfe00488471169) (w 0x83430b86fd0c19 0xd9c1e940458d6a 0xd1c4aa86ff0e1e 0x1740e987210222)) (q (w 0x4406b84d9001a 0x1a8a006c007004e 0x5440f686b7007a 0x7c34b83010016) (w 0x1ac4003804509c2 0x5c01f400b804e 0x5e0038041071a 0x9c358800b00d9))) (q (q (w 0x7e0ab81948017 0x199c1c3818107fd 0x48c069872d02d2 0xf600384d903a2) (w 0xf4299832101e1 0x1c26c81d30012 0x4f40b9800b001e 0x3ec01386b10162)) (q (w 0xf600588ef121a 0x8cc0d882a30409 0x46411b80d302d2 0x1c008803d007f) (w 0x9c007826f0d62 0x23bc48680fb027a 0x3402f403d8016 0x2c01386b10262))))))) (q (q (q (q (q (q (w 0x4f407d803f007a 0x1c008890d11de 0x2c007826f0d62 0xac318400b804e) (w 0x2c49b87388057 0xf60038847033a 0x73a01fc0b30011 0x116003800b0826)) (q (w 0x2162023c7330149 0x16402981690616 0x62c0e48145032a 0x245c00481270746) (w 0x4407e8007108e 0x5a2025c00b02ba 0x1c093804f8392 0xe409e869480a3))) (q (q (w 0x1443bc8699006e 0x2409381c9003e 0x574013800701da 0xf7414d40378016) (w 0x153c24386b50922 0x22240d78373027e 0x18dc29284cf0a1a 0x1c35b86bd0c52)) (q (w 0xe60a580350096 0xe44aa8047018d 0xbc0ae81630462 0x3f40258027006e) (w 0xe60058011006a 0x72c0b480150d31 0xdc0018039014e 0x3f4003800b0096)))) (q (q (q (w 0x92200ac011006a 0x211c48b80090026 0xd407e800b001e 0x1c00a88350022) (w 0x1adc41a81928027 0xa6c0bf87728073 0x197439d85fd0d6a 0x20d400986b70072)) (q (w 0x4e00880151402 0xbc385834f119d 0x674004803d0d4e 0x4c00388470066) (w 0x64200ac00b02ba 0xf6003814d00ca 0x6b4087836b0a05 0x2c00880230042))) (q (q (w 0x6c41d84021804e 0x1de40b482330042 0x2c0ae8003005e 0x8601e80368007) (w 0x5dc0e480238006 0xac273403d800e 0x1aec0ff817109f2 0x4423a86b10d6a)) (q (w 0x1adc28480270026 0x4fc11b80248057 0x52c0da80f70546 0x1ac4005815d0022) (w 0x6bc0214025804e 0xc06c81cb062e 0x49401280370ef2 0x5740088007007a))))) (q (q (q (q (w 0x1ac400a80130016 0xfd40444015804e 0x1cec304801f147a 0x5400384db00d6) (w 0x72401180270026 0x1c00984db00d6 0x6200fc027002a 0x6d413a82a3046e)) (q (w 0x574003801102ce 0x29c0e540198016 0x49c01b80190006 0x1ac410e85cf003e) (w 0x136c035801101fa 0x9c00a80070026 0x179c3198828802b 0x133c0708455064a))) (q (q (w 0x1aec040800902e2 0x1ac44238033033a 0x54500800b000e 0x7e01380130022) (w 0x86c07340238056 0x93c06980f702d2 0x1ad422f81d10142 0x7c35b80230cba)) (q (w 0x54500800b000e 0x5401c401f8022 0x1c00984db00d6 0xc200fc027003e) (w 0x7c32e80a1035e 0x9c0088013002a 0x21c013802d0027 0x52200ac027006a)))) (q (q (q (w 0x574008814501de 0xa4a00fc13d0016 0x5435e86b51412 0x24dc44a40138026) (w 0x211c00b808109b6 0x104013800b000e 0xda00bc013002b 0x22a010c021024a)) (q (w 0x5c010872307ae 0x128c0cc40238026 0xae0688628804b 0x1d0c20480250045) (w 0x4c00380210e46 0x22443984023802e 0x1d0c2e684090052 0x243c6802f0106))) (q (q (w 0x574003838d02ea 0x9600980410016 0x1c008810301d1 0x3d40e580028053) (w 0x10400380290032 0x173c01284db0026 0x5c0088023043a 0x48c248801e8033)) (q (w 0x1dfc00c81d90d22 0x5c01386b70e76 0x133c0154019804a 0xf541f583730e6a) (w 0x841a387230106 0x9435e80170026 0x9c0438018802f 0x264c0744017802e)))))) (q (q (q (q (q (w 0xd0c23680bf0012 0x2c0ae8011013e 0x1ada00cc00d000e 0x64048401f80ae) (w 0x5c009800d0076 0x3a40ab81688033 0x1a640d581c9037e 0x3401d8019027a)) (q (w 0x4c00580070022 0x11401f4019802e 0x6c122845707ae 0x6e00b86ab0026) (w 0x6c010c0e11295 0x73200dc00b0026 0x51404a85030ef2 0x22640e58339032a))) (q (q (w 0x124003810d098e 0x9c008800b0042 0x8c1eb80c88047 0x6c26d81c30012) (w 0x64009800b0042 0x6e0038027002e 0x444004811b0381 0x2c0b980210047)) (q (w 0x9609e80070026 0x1c08f8001009d 0x401080088003 0x1a6401284db0386) (w 0x2c003801b027a 0x7c00dc0190026 0x8a00fc0170d56 0x163c1ea4021800e)))) (q (q (q (w 0x1c8408c8517020e 0x34c0e580cb0d3a 0x20c49280030ef2 0x40108005005e) (w 0x6c00f813d0d32 0x4c00380110032 0xe00b800b02ba 0x5a4118815700cd)) (q (w 0x1fc0b6828501a6 0x156c34c80dd0012 0x1af415f80db05c2 0x4c0038011001a) (w 0x21a004c00b02ba 0xec0044019804e 0x4c3558019001a 0x72004c0170006))) (q (q (w 0x46428b82830aca 0x34c0e580cb0e42 0x20c49281690ef2 0x40108005005e) (w 0x3c004813d0d32 0x440ae80170006 0x6009800b000e 0x1adc39d877f02a5)) (q (w 0x132001c013002a 0xe00186ab0002 0x1dfc0a484910d21 0x44053873b03ca) (w 0x2840208159027a 0x4c00a86b70246 0x1cb2002c0030016 0x48c0028009871a))))) (q (w 0xc009800703a2 0x439d877f010a 0x413c80108007 0x1c0e881230012) (w 0x4001865d0026 0x2824393829a800b 0x1400180010262 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  intro h15 h55 h59 h61 h79 h96 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u48 := (R (R (R Z3972 u15 15) u79 79) u112 112)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u56 := (R (R (R Z3977 u15 15) u79 79) u120 120)
  have u60 := (R (R (R Z3979 u15 15) u79 79) u124 124)
  have u62 := (R (R (R Z3980 u15 15) u79 79) u126 126)
  have good : Claims4 f s2572843 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1151 u55 55),(R Z2089 u33 33),Z3716⟩,⟨Z332,(R u82 Z1334 82),(R Z2302 u61 61),Z3885⟩,⟨Z606,(R u63 Z1568 63),Z2683,Z606⟩,⟨Z953,Z1880,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z953⟩⟩,⟨⟨(R u65 Z125 65),(R u56 Z1192 56),(R u34 Z2128 34),Z3763⟩,⟨Z402,(R (R Z1393 u95 95) u123 123),(R u62 (R u48 Z2345 48) 62),Z3935⟩,⟨Z653,(R u98 Z1739 98),(R (R Z2752 u119 119) u125 125),Z653⟩,⟨(R u82 Z1007 82),(R u34 Z1910 34),Z3341,(R u82 Z1007 82)⟩⟩,⟨⟨Z194,(R Z1256 u17 17),(R Z2196 u59 59),Z3827⟩,⟨(R u65 Z449 65),Z1447,(R u48 Z2450 48),Z4018⟩,⟨Z716,Z1782,Z2912,Z716⟩,⟨Z1052,(R Z1979 u55 55),Z3543,Z1052⟩⟩,⟨⟨Z244,Z1288,(R u48 Z2230 48),Z3862⟩,⟨Z547,Z1500,Z2594,Z4127⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1828 98),(R u62 (R u60 Z2977 60) 62),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1103 82),(R u56 Z2021 56),Z3632,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1156,Z2096,Z3722⟩,⟨Z345,Z1343,(R Z2324 u111 111),Z3901⟩,⟨Z613,(R u96 Z1646 96),Z2700,Z613⟩,⟨Z963,Z1887,(R u63 Z3246 63),Z963⟩⟩,⟨⟨(R u65 Z129 65),Z1211,(R u98 Z2152 98),Z3784⟩,⟨(R u1 Z417 1),(R u60 Z1403 60),(R (R Z2378 u112 112) u126 126),Z3949⟩,⟨(R Z665 u79 79),Z1752,(R u62 (R u56 Z2767 56) 62),(R Z665 u79 79)⟩,⟨(R u82 Z1011 82),(R u98 Z1937 98),Z3488,(R u82 Z1011 82)⟩⟩,⟨⟨(R u1 Z213 1),Z1265,Z2211,Z3831⟩,⟨Z489,(R Z1469 u61 61),(R (R u48 Z2459 48) u64 64),Z4040⟩,⟨Z721,Z1792,(R (R Z2935 u59 59) u61 61),Z721⟩,⟨Z1059,Z1991,Z3574,Z1059⟩⟩,⟨⟨Z281,(R u18 Z1299 18),(R u60 (R u48 Z2240 48) 60),Z3868⟩,⟨(R Z559 u79 79),(R u62 Z1519 62),(R (R Z2620 u55 55) u59 59),(R Z559 u79 79)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1838 98),(R (R (R Z3017 u114 114) u124 124) u126 126),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1113 82),Z2041,Z3641,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1177 u95 95) u119 119),Z2103,Z3738⟩,⟨(R Z351 u79 79),(R Z1366 u59 59),Z2329,Z3912⟩,⟨Z617,(R u128 (R u96 Z1650 96) 128),(R (R Z2726 u55 55) u61 61),Z617⟩,⟨(R Z969 u81 81),Z1894,Z3321,(R Z969 u81 81)⟩⟩,⟨⟨Z174,(R u96 Z1222 96),(R u98 Z2160 98),Z3791⟩,⟨(R u1 Z424 1),(R u96 Z1421 96),(R u63 (R u48 Z2388 48) 63),(R (R Z3964 u15 15) u79 79)⟩,⟨(R Z670 u79 79),Z1766,(R (R (R Z2801 u114 114) u120 120) u126 126),(R Z670 u79 79)⟩,⟨Z1025,(R u98 Z1944 98),Z3496,Z1025⟩⟩,⟨⟨(R u65 Z226 65),Z1273,(R Z2220 u123 123),Z3837⟩,⟨(R Z510 u66 66),Z1478,Z2499,Z4055⟩,⟨(R u48 Z790 48),Z1799,(R (R Z2959 u123 123) u125 125),(R u48 Z790 48)⟩,⟨Z1069,(R (R Z2008 u111 111) u119 119),Z3589,Z1069⟩⟩,⟨⟨Z293,(R u82 Z1319 82),(R (R Z2270 u112 112) u124 124),Z3876⟩,⟨Z593,(R u96 Z1528 96),(R Z2643 u119 119),Z593⟩,⟨Z935,Z1850,(R (R u60 (R Z3092 u59 59) 60) u64 64),Z935⟩,⟨(R u82 Z1120 82),(R (R Z2062 u112 112) u120 120),Z3661,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1181 u95 95) u119 119),(R Z2114 u97 97),Z3759⟩,⟨Z391,(R Z1388 u95 95),(R u48 Z2333 48),Z3924⟩,⟨Z638,(R u34 Z1719 34),(R (R Z2747 u119 119) u125 125),Z638⟩,⟨(R u82 Z997 82),(R Z1901 u97 97),Z3333,(R u82 Z997 82)⟩⟩,⟨⟨Z185,Z1236,(R Z2191 u59 59),Z3805⟩,⟨(R u65 Z441 65),Z1428,(R u63 Z2399 63),(R (R Z3971 u15 15) u79 79)⟩,⟨Z704,Z1777,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z704⟩,⟨Z1038,Z1955,Z3525,Z1038⟩⟩,⟨⟨(R u65 Z233 65),(R Z1282 u81 81),(R u48 Z2224 48),Z3858⟩,⟨Z528,(R (R Z1495 u95 95) u125 125),Z2525,Z4104⟩,⟨(R u96 Z815 96),(R u34 Z1810 34),(R (R Z2964 u123 123) u125 125),(R u96 Z815 96)⟩,⟨(R Z1074 u81 81),(R u48 Z2013 48),Z3601,(R Z1074 u81 81)⟩⟩,⟨⟨Z310,(R u82 Z1328 82),Z2287,Z3881⟩,⟨Z600,(R u96 Z1538 96),(R u60 (R u56 Z2652 56) 60),Z600⟩,⟨Z949,Z1866,(R u62 Z3194 62),Z949⟩,⟨Z1131,Z2074,Z3683,Z1131⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1153 u55 55),Z2091,Z3718⟩,⟨Z333,Z1337,Z2311,Z3886⟩,⟨Z607,(R u63 Z1571 63),(R (R (R Z2694 u114 114) u120 120) u124 124),Z607⟩,⟨Z960,Z1881,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z960⟩⟩,⟨⟨(R u65 Z126 65),(R u56 Z1198 56),(R u98 Z2145 98),Z3765⟩,⟨Z403,Z1394,Z2362,(R (R Z3940 u15 15) u79 79)⟩,⟨Z654,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2753,Z654⟩,⟨(R u82 Z1008 82),(R u34 Z1916 34),Z3368,(R u82 Z1008 82)⟩⟩,⟨⟨(R u1 Z206 1),(R Z1260 u17 17),Z2198,Z3828⟩,⟨(R u65 Z450 65),Z1453,(R u48 Z2453 48),Z4024⟩,⟨Z718,Z1789,Z2920,Z718⟩,⟨Z1053,(R Z1982 u55 55),Z3553,Z1053⟩⟩,⟨⟨(R Z273 u2 2),(R u18 Z1290 18),(R u60 Z2231 60),Z3863⟩,⟨Z548,(R u62 Z1507 62),(R (R Z2615 u55 55) u59 59),Z4128⟩,⟨(R u82 Z906 82),(R u98 Z1829 98),(R u62 (R u60 Z2978 60) 62),(R u82 Z906 82)⟩,⟨(R u82 Z1107 82),(R u56 (R u48 Z2025 48) 56),Z3633,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨Z88,Z1158,Z2097,Z3733⟩,⟨(R Z347 u79 79),Z1344,(R (R Z2325 u111 111) u125 125),Z3902⟩,⟨Z614,(R u128 (R u96 Z1647 96) 128),(R (R Z2721 u55 55) u61 61),Z614⟩,⟨(R Z964 u81 81),Z1888,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),(R Z964 u81 81)⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1213 96),(R u98 Z2154 98),Z3786⟩,⟨(R u1 Z420 1),(R u60 Z1404 60),(R (R Z2379 u112 112) u126 126),Z3951⟩,⟨(R Z666 u79 79),Z1754,(R u62 (R u56 Z2768 56) 62),(R Z666 u79 79)⟩,⟨(R u82 Z1012 82),(R u98 Z1938 98),Z3491,(R u82 Z1012 82)⟩⟩,⟨⟨Z218,Z1267,(R (R Z2217 u111 111) u123 123),Z3832⟩,⟨Z497,(R Z1470 u61 61),(R (R u48 Z2460 48) u64 64),Z4045⟩,⟨Z722,(R Z1794 u97 97),(R (R Z2938 u59 59) u61 61),Z722⟩,⟨Z1063,Z1997,Z3575,Z1063⟩⟩,⟨⟨Z282,(R u18 Z1303 18),(R u60 (R u48 Z2242 48) 60),Z3873⟩,⟨(R Z560 u79 79),(R u62 Z1520 62),Z2636,(R Z560 u79 79)⟩,⟨Z917,(R u98 Z1839 98),(R u60 Z3085 60),Z917⟩,⟨(R u82 Z1114 82),Z2044,Z3642,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1178 u119 119),Z2106,Z3739⟩,⟨(R Z352 u79 79),(R Z1367 u59 59),(R u48 Z2330 48),Z3913⟩,⟨Z618,(R u128 (R u96 Z1651 96) 128),Z2733,Z618⟩,⟨Z970,Z1898,Z3324,Z970⟩⟩,⟨⟨Z175,(R u96 Z1225 96),(R u98 Z2161 98),Z3792⟩,⟨(R u65 Z434 65),Z1423,(R u63 (R u48 Z2390 48) 63),(R (R Z3965 u15 15) u79 79)⟩,⟨Z671,(R Z1768 u33 33),(R (R (R Z2805 u114 114) u120 120) u126 126),Z671⟩,⟨Z1027,(R u98 Z1948 98),Z3505,Z1027⟩⟩,⟨⟨(R u65 Z227 65),Z1274,(R (R Z2221 u111 111) u123 123),Z3839⟩,⟨Z512,Z1479,(R (R (R Z2511 u17 17) u33 33) u50 50),Z4059⟩,⟨(R u48 Z792 48),(R u34 Z1800 34),(R (R Z2960 u123 123) u125 125),(R u48 Z792 48)⟩,⟨(R Z1070 u81 81),(R (R Z2009 u111 111) u119 119),Z3591,(R Z1070 u81 81)⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1322 82),(R (R Z2275 u112 112) u124 124),Z3877⟩,⟨Z594,(R u96 Z1529 96),(R (R Z2645 u119 119) u123 123),Z594⟩,⟨Z937,Z1852,(R (R u60 (R Z3093 u59 59) 60) u64 64),Z937⟩,⟨(R u82 Z1121 82),(R (R Z2063 u112 112) u120 120),Z3665,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1182,(R Z2115 u97 97),Z3760⟩,⟨Z398,(R (R Z1389 u95 95) u123 123),(R u62 Z2339 62),Z3928⟩,⟨Z650,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2748 u119 119) u125 125),Z650⟩,⟨(R u82 Z998 82),(R Z1903 u97 97),Z3335,(R u82 Z998 82)⟩⟩,⟨⟨Z187,Z1239,Z2192,Z3806⟩,⟨(R u65 Z443 65),(R u96 Z1432 96),(R u48 Z2440 48),(R (R Z3975 u15 15) u79 79)⟩,⟨Z706,Z1778,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z706⟩,⟨(R Z1044 u17 17),Z1958,Z3536,(R Z1044 u17 17)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1285 u81 81),(R u60 Z2226 60),Z3859⟩,⟨Z541,(R (R Z1496 u95 95) u125 125),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4108⟩,⟨(R u96 Z817 96),(R u34 Z1813 34),Z2965,(R u96 Z817 96)⟩,⟨Z1076,(R u48 Z2016 48),Z3609,Z1076⟩⟩,⟨⟨(R Z322 u15 15),(R u82 Z1329 82),(R Z2297 u61 61),Z3882⟩,⟨Z601,(R u96 Z1540 96),(R u56 Z2654 56),Z601⟩,⟨Z950,Z1867,(R u62 Z3195 62),Z950⟩,⟨Z1132,Z2076,Z3684,Z1132⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1154 u55 55),Z2093,Z3719⟩,⟨Z336,Z1341,Z2320,Z3896⟩,⟨Z611,(R (R Z1574 u15 15) u32 32),(R (R (R Z2695 u114 114) u120 120) u124 124),Z611⟩,⟨Z961,Z1882,(R (R u62 (R Z3200 u61 61) 62) u64 64),Z961⟩⟩,⟨⟨(R u65 Z127 65),(R u56 Z1201 56),(R u98 Z2148 98),Z3773⟩,⟨Z404,Z1397,Z2364,Z3944⟩,⟨Z663,Z1746,(R u62 (R u56 Z2755 56) 62),Z663⟩,⟨(R u82 Z1009 82),(R u98 Z1932 98),Z3380,(R u82 Z1009 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1262,Z2200,Z3829⟩,⟨(R u65 Z452 65),Z1455,(R (R u48 Z2456 48) u64 64),Z4034⟩,⟨Z719,Z1790,(R (R Z2933 u59 59) u61 61),Z719⟩,⟨Z1057,(R Z1983 u55 55),Z3559,Z1057⟩⟩,⟨⟨Z275,(R u18 Z1293 18),(R u60 Z2233 60),Z3864⟩,⟨Z554,(R u62 Z1509 62),(R (R Z2616 u55 55) u59 59),Z4153⟩,⟨(R u82 Z907 82),(R u98 Z1836 98),Z3001,(R u82 Z907 82)⟩,⟨(R u82 Z1108 82),(R u56 (R u48 Z2028 48) 56),Z3635,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1161,Z2100,Z3735⟩,⟨(R Z348 u79 79),(R Z1363 u59 59),(R (R Z2326 u111 111) u125 125),Z3906⟩,⟨Z615,(R u128 (R u96 Z1648 96) 128),(R (R Z2722 u55 55) u61 61),Z615⟩,⟨(R Z966 u81 81),Z1892,Z3317,(R Z966 u81 81)⟩⟩,⟨⟨Z139,Z1214,(R u98 Z2157 98),Z3787⟩,⟨(R u1 Z421 1),(R u60 Z1410 60),(R (R Z2381 u112 112) u126 126),Z3955⟩,⟨(R Z667 u79 79),Z1763,Z2789,(R Z667 u79 79)⟩,⟨Z1021,(R u98 Z1942 98),Z3493,Z1021⟩⟩,⟨⟨(R u65 Z221 65),Z1268,(R Z2218 u111 111),Z3833⟩,⟨Z498,(R Z1471 u61 61),(R (R u48 Z2461 48) u64 64),Z4053⟩,⟨Z723,(R Z1795 u97 97),Z2948,Z723⟩,⟨Z1064,(R (R Z2005 u111 111) u119 119),Z3577,Z1064⟩⟩,⟨⟨Z287,(R u18 Z1306 18),Z2253,Z3874⟩,⟨(R Z564 u79 79),(R Z1521 u32 32),(R (R Z2641 u119 119) u123 123),(R Z564 u79 79)⟩,⟨Z922,(R u98 Z1840 98),(R u60 Z3086 60),Z922⟩,⟨(R u82 Z1115 82),(R (R Z2058 u112 112) u120 120),Z3644,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1179 u95 95) u119 119),Z2109,Z3756⟩,⟨Z353,Z1369,(R u48 Z2331 48),Z3915⟩,⟨Z628,(R u128 (R u96 Z1652 96) 128),Z2736,Z628⟩,⟨(R u18 Z981 18),(R Z1899 u97 97),Z3327,(R u18 Z981 18)⟩⟩,⟨⟨Z176,(R Z1231 u120 120),(R u98 Z2163 98),Z3801⟩,⟨(R u65 Z437 65),(R u96 Z1425 96),(R u63 Z2394 63),(R (R Z3969 u15 15) u79 79)⟩,⟨Z701,(R Z1769 u33 33),(R u56 Z2871 56),Z701⟩,⟨Z1032,(R u98 Z1949 98),Z3506,Z1032⟩⟩,⟨⟨(R u65 Z231 65),Z1277,(R (R Z2222 u111 111) u123 123),Z3840⟩,⟨Z515,Z1481,(R (R (R Z2512 u17 17) u33 33) u50 50),Z4060⟩,⟨(R u48 Z795 48),(R u34 Z1801 34),(R (R Z2961 u123 123) u125 125),(R u48 Z795 48)⟩,⟨(R Z1071 u81 81),(R (R Z2010 u111 111) u119 119),Z3594,(R Z1071 u81 81)⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1323 82),Z2276,Z3878⟩,⟨Z595,Z1532,(R (R Z2646 u119 119) u123 123),Z595⟩,⟨(R Z941 u17 17),Z1854,(R (R u60 (R Z3094 u59 59) 60) u64 64),(R Z941 u17 17)⟩,⟨Z1126,Z2064,Z3670,Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u56 Z1186 56),(R u34 Z2119 34),Z3761⟩,⟨Z400,(R (R Z1390 u95 95) u123 123),(R u62 (R u48 Z2341 48) 62),Z3929⟩,⟨Z651,(R u98 Z1735 98),(R (R Z2750 u119 119) u125 125),Z651⟩,⟨(R u82 Z999 82),Z1905,Z3337,(R u82 Z999 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1247,(R Z2193 u59 59),Z3808⟩,⟨(R u65 Z446 65),(R u96 Z1437 96),(R u48 Z2446 48),(R (R Z3976 u15 15) u79 79)⟩,⟨Z714,Z1780,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z714⟩,⟨(R Z1048 u17 17),Z1959,Z3540,(R Z1048 u17 17)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1286 u81 81),(R u48 Z2228 48),Z3860⟩,⟨Z542,(R (R Z1497 u95 95) u125 125),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4109⟩,⟨(R u96 Z820 96),(R u98 Z1826 98),(R u62 (R u60 Z2966 60) 62),(R u96 Z820 96)⟩,⟨(R u18 Z1081 18),(R u56 (R u48 Z2019 48) 56),Z3613,(R u18 Z1081 18)⟩⟩,⟨⟨Z329,(R u82 Z1331 82),(R Z2299 u61 61),Z3883⟩,⟨Z604,(R Z1551 u126 126),(R u60 (R u56 Z2664 56) 60),Z604⟩,⟨Z951,(R Z1875 u33 33),(R u62 Z3196 62),Z951⟩,⟨Z1134,Z2083,Z3686,Z1134⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1155 u55 55),Z2094,Z3721⟩,⟨Z342,Z1342,(R (R Z2323 u111 111) u125 125),(R (R Z3897 u15 15) u79 79)⟩,⟨Z612,(R u128 (R u96 Z1645 96) 128),(R (R (R Z2699 u114 114) u120 120) u124 124),Z612⟩,⟨Z962,Z1886,(R (R u62 (R Z3201 u61 61) 62) u64 64),Z962⟩⟩,⟨⟨(R u65 Z128 65),(R u96 Z1210 96),(R u98 Z2151 98),Z3774⟩,⟨Z405,(R u60 Z1398 60),(R (R Z2376 u112 112) u126 126),Z3945⟩,⟨Z664,Z1751,(R u62 Z2762 62),Z664⟩,⟨(R u82 Z1010 82),(R u98 Z1936 98),Z3385,(R u82 Z1010 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1264,Z2205,Z3830⟩,⟨Z486,Z1464,(R (R u48 Z2458 48) u64 64),Z4038⟩,⟨Z720,Z1791,(R (R Z2934 u59 59) u61 61),Z720⟩,⟨Z1058,Z1985,Z3572,Z1058⟩⟩,⟨⟨Z276,(R u18 Z1297 18),(R u60 (R u48 Z2235 48) 60),Z3866⟩,⟨Z558,(R u62 Z1510 62),(R (R Z2619 u55 55) u59 59),Z4155⟩,⟨(R u82 Z910 82),(R u98 Z1837 98),(R (R (R Z3012 u114 114) u124 124) u126 126),(R u82 Z910 82)⟩,⟨(R u82 Z1109 82),(R u56 (R u48 Z2031 48) 56),Z3639,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1167,Z2102,Z3737⟩,⟨(R Z350 u79 79),(R Z1364 u59 59),(R (R Z2328 u111 111) u125 125),Z3908⟩,⟨Z616,(R u96 Z1649 96),(R (R Z2724 u55 55) u61 61),Z616⟩,⟨(R Z967 u81 81),Z1893,Z3318,(R Z967 u81 81)⟩⟩,⟨⟨Z172,(R u96 Z1216 96),(R u98 Z2158 98),Z3789⟩,⟨(R u1 Z423 1),(R u60 Z1414 60),(R u63 (R u48 Z2385 48) 63),(R (R Z3963 u15 15) u79 79)⟩,⟨(R Z668 u79 79),Z1765,(R (R (R Z2800 u114 114) u120 120) u126 126),(R Z668 u79 79)⟩,⟨Z1023,(R u98 Z1943 98),Z3495,Z1023⟩⟩,⟨⟨(R u65 Z225 65),Z1271,(R (R Z2219 u111 111) u123 123),Z3835⟩,⟨(R Z509 u66 66),(R Z1473 u61 61),Z2488,Z4054⟩,⟨Z777,(R Z1796 u97 97),Z2958,Z777⟩,⟨Z1065,(R Z2006 u111 111),Z3579,Z1065⟩⟩,⟨⟨Z288,(R u82 Z1316 82),Z2258,Z3875⟩,⟨Z565,(R u96 Z1527 96),(R (R Z2642 u119 119) u123 123),Z565⟩,⟨Z934,(R u98 Z1841 98),(R u60 Z3087 60),Z934⟩,⟨(R u82 Z1119 82),(R (R Z2061 u112 112) u120 120),Z3651,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1180 u95 95) u119 119),(R Z2112 u97 97),Z3758⟩,⟨Z385,Z1381,(R u62 (R u48 Z2332 48) 62),(R (R Z3919 u15 15) u79 79)⟩,⟨Z637,(R u96 (R Z1653 u95 95) 96),Z2745,Z637⟩,⟨(R u18 Z983 18),(R Z1900 u97 97),Z3328,(R u18 Z983 18)⟩⟩,⟨⟨Z184,Z1235,Z2170,Z3803⟩,⟨(R u65 Z440 65),(R u96 Z1426 96),(R u63 Z2396 63),(R (R Z3970 u15 15) u79 79)⟩,⟨Z703,(R Z1770 u33 33),(R u56 Z2878 56),Z703⟩,⟨Z1037,(R u98 Z1950 98),Z3517,Z1037⟩⟩,⟨⟨(R u65 Z232 65),Z1280,Z2223,Z3854⟩,⟨Z522,Z1490,(R (R (R Z2513 u17 17) u33 33) u50 50),Z4062⟩,⟨Z814,(R u34 Z1802 34),(R Z2962 u123 123),Z814⟩,⟨(R Z1072 u81 81),Z2011,Z3596,(R Z1072 u81 81)⟩⟩,⟨⟨Z300,(R u82 Z1325 82),Z2283,Z3880⟩,⟨Z599,Z1534,Z2647,Z599⟩,⟨Z948,Z1855,(R (R u60 (R Z3096 u59 59) 60) u64 64),Z948⟩,⟨Z1129,Z2070,Z3680,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u56 Z1189 56),(R u34 Z2122 34),Z3762⟩,⟨Z401,(R (R Z1392 u95 95) u123 123),(R u62 (R u48 Z2343 48) 62),Z3934⟩,⟨Z652,(R u98 Z1736 98),(R Z2751 u125 125),Z652⟩,⟨(R u82 Z1000 82),(R u34 Z1906 34),Z3339,(R u82 Z1000 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1248,(R Z2195 u59 59),Z3826⟩,⟨(R u65 Z447 65),(R Z1444 u124 124),(R u48 Z2448 48),(R (R Z3978 u15 15) u79 79)⟩,⟨Z715,Z1781,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z715⟩,⟨Z1051,Z1971,Z3542,Z1051⟩⟩,⟨⟨(R u65 Z239 65),(R Z1287 u81 81),(R u60 (R u48 Z2229 48) 60),Z3861⟩,⟨Z546,(R (R Z1499 u95 95) u125 125),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4111⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1827 98),(R u62 Z2972 62),(R (R Z825 u79 79) u112 112)⟩,⟨(R u18 Z1087 18),(R u48 Z2020 48),Z3620,(R u18 Z1087 18)⟩⟩,⟨⟨Z330,(R u82 Z1332 82),(R Z2300 u61 61),Z3884⟩,⟨Z605,(R u63 Z1566 63),(R u60 (R u56 Z2665 56) 60),Z605⟩,⟨Z952,(R Z1877 u33 33),(R u62 Z3197 62),Z952⟩,⟨Z1137,(R Z2088 u33 33),Z3697,Z1137⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
