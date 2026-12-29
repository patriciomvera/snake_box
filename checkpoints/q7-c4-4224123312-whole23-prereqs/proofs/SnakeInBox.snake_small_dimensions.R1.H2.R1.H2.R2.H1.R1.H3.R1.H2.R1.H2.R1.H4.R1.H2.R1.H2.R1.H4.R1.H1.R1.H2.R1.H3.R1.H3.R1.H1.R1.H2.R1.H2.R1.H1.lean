import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2568399 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 8855234388183685070992) (lf 9298167940976811344028) (lf 136349106503696)) (node (lf 936836693155233928) (lf 1630279) (lf 129758144512202) (lf 12886237248)) (node (lf 120957017759892) (lf 936862535504150670) (lf 843863) (lf 126456722931776)) (node (lf 127005338427527) (lf 5973401623) (lf 3227973) (lf 136355146301546))) (node (node (lf 13355786375) (lf 35737953558553) (lf 63229100089443) (lf 15369175064)) (node (lf 117108525670547) (lf 5973286983) (lf 139104396091565) (lf 105564793733166)) (node (lf 53328528793617) (lf 123709085573321) (lf 16980541676) (lf 119860592590926)) (node (lf 58827831894059) (lf 53332287234073) (lf 3473755) (lf 58827831894059))) (node (node (lf 13624500363) (lf 483371) (lf 128108608643239) (lf 15033663584)) (node (lf 118208171548823) (lf 58829979639883) (lf 132506990739632) (lf 13825065014)) (node (lf 123705863938193) (lf 8855446076609906966672) (lf 3383707) (lf 133055269191766)) (node (lf 1360113478899417102) (lf 123709622395033) (lf 3244397) (lf 1360113478899417102))) (node (node (lf 113811198697611) (lf 12953460897) (lf 132506789159081) (lf 117658348077086)) (node (lf 101715631349909) (lf 7315497035) (lf 139104664576213) (lf 119859250413626)) (node (lf 19596607522) (lf 1089990970819895442) (lf 3359023) (lf 136354475212896)) (node (lf 62126769446929) (lf 139103322218715) (lf 10470162448) (lf 62126769446929)))) (node (node (node (lf 1204363) (lf 133602810945683) (lf 1585320401323098192) (lf 10200834072)) (node (lf 936845490254913672) (lf 127007486189767) (lf 129207784521898) (lf 14631067738)) (node (lf 120957017759892) (lf 1712209) (lf 8121032793) (lf 136352327729216)) (node (lf 11879653543) (lf 119311441649815) (lf 3342663) (lf 16913399920))) (node (node (lf 11208417415) (lf 106115288703129) (lf 1089997568963535010) (lf 133051108442136)) (node (lf 954862087250813074) (lf 14027399367) (lf 9298226494919463764140) (lf 119858445107246)) (node (lf 53330676293657) (lf 123709085573265) (lf 139104597410012) (lf 128656685744206)) (node (lf 129205167055019) (lf 136903762043093) (lf 3473761) (lf 129205167055019))) (node (node (lf 25840603766799) (lf 2588736) (lf 127558852591782) (lf 16107405424)) (node (lf 711652314142883974) (lf 129207314784459) (lf 1990771) (lf 827446)) (node (lf 123708011454617) (lf 102158438002440724053245970) (lf 3277083) (lf 15369715802)) (node (lf 11879702699) (lf 9150562459341049888920) (lf 3375473) (lf 11879702699))) (node (node (lf 6420178585566483398790) (lf 680003) (lf 9150634525732254580904) (lf 126454441230366)) (node (lf 119309428007049) (lf 15906480331) (lf 139104933028021) (lf 126456320278586)) (node (lf 1417385) (lf 6241853525) (lf 3522863) (lf 16241279077)) (node (lf 132503030849705) (lf 139103053766861) (lf 9664118800) (lf 132503030849705)))) (node (node (node (lf 1105927) (lf 12148170901) (lf 123709890961617) (lf 102264782405656)) (node (lf 12013707411) (lf 127008023109831) (lf 1639371844329701452) (lf 16107044899)) (node (lf 10805829775) (lf 62128917192783) (lf 136905641238713) (lf 14630469699)) (node (lf 12416589993) (lf 118761685926038) (lf 3490127) (lf 12416589993))) (node (node (lf 84122371432583) (lf 136902151184553) (lf 893029) (lf 1335452)) (node (lf 17044108140551) (lf 14564335817) (lf 1657386792527921200) (lf 128654538260526)) (node (lf 123705863954589) (lf 132505178579089) (lf 3219847) (lf 16913121358)) (node (lf 8633913991695816810658) (lf 123709622509721) (lf 3195235) (lf 8633913991695816810658))) (node (node (lf 43433863667727) (lf 1532079) (lf 13282196222757368004680) (lf 10603487262)) (node (lf 84628054252200188107210772) (lf 120410416439435) (lf 133605898215603) (lf 16107044918)) (node (lf 8265006124671624741008) (lf 133605361361107) (lf 3473695) (lf 133055537627226)) (node (lf 96218744414351) (lf 121510733439179) (lf 3539313) (lf 96218744414351))) (node (node (lf 7600842271574514024582) (lf 11953940565911115726914) (lf 1630362445917470794) (lf 136350046027806)) (node (lf 7969822190145161576584) (lf 1695823) (lf 9298276040562678857908) (lf 136351925076026)) (node (lf 1876141) (lf 14295916693) (lf 3375425) (lf 2064485)) (node (lf 132504104607917) (lf 123709890928797) (lf 113259361976336) (lf 132504104607917)))) (node (node (node (lf 4765048839) (lf 3825655847) (lf 123709823844512) (lf 117657945423896)) (node (lf 945853788350218387) (lf 963883583378350214) (lf 139104127639757) (lf 16644333688)) (node (lf 18144022437905) (lf 62128917192721) (lf 1121530463204868280) (lf 16107044931)) (node (lf 15637881001) (lf 1777753) (lf 3342675) (lf 15637881001))) (node (node (lf 900812294115631238) (lf 1116998273120764056) (lf 2007269) (lf 12886179904)) (node (lf 47832447049751) (lf 14564270217) (lf 132507057856689) (lf 16912859182)) (node (lf 88521223381137) (lf 132506252353681) (lf 3350935) (lf 15369683030)) (node (lf 15906250925) (lf 136904298930389) (lf 3391851) (lf 15906250925))) (node (node (lf 113809185431687) (lf 1581121) (lf 136904835915977) (lf 102265185058846)) (node (lf 101715094462613) (lf 981897982156300426) (lf 133605831098546) (lf 105565599039546)) (node (lf 1368227) (lf 133605092909203) (lf 3227941) (lf 126458870415456)) (node (lf 1450033) (lf 14698561738) (lf 3219847) (lf 1450033))) (node (node (lf 88520417992841) (lf 1745101) (lf 130307900334283) (lf 442403)) (node (lf 6107389983) (lf 1504245711217672206) (lf 991287) (lf 117660629778496)) (node (lf 30239724199943) (lf 14832803989) (lf 3522881) (lf 133056342933606)) (node (lf 132503030800529) (lf 139103053717661) (lf 126453501706256) (lf 132503030800529))))) (node (node (node (node (lf 1138823) (lf 8855301943827497320592) (lf 9298167940976811278492) (lf 16912613392)) (node (lf 936845489248256136) (lf 56630687948871) (lf 129758144512170) (lf 548899)) (node (lf 120957017759892) (lf 114363102478478) (lf 843831) (lf 128655746220096)) (node (lf 783718705347707014) (lf 5839052823) (lf 3293509) (lf 16913350762))) (node (node (lf 10134610055) (lf 66524816023607) (lf 106994141352965631956762658) (lf 126454038577176)) (node (lf 99516339658901) (lf 7047094345) (lf 132507057627309) (lf 11677491246)) (node (lf 53330676293663) (lf 132505178595529) (lf 16980541660) (lf 123159127523406)) (node (lf 129204361732267) (lf 66526963769369) (lf 3539291) (lf 129204361732267))) (node (node (lf 111062084075659) (lf 12550824107) (lf 127558852821190) (lf 1876124)) (node (lf 118207768879239) (lf 120410416455883) (lf 132506990543024) (lf 14362001462)) (node (lf 123708011454621) (lf 8855446076609906933904) (lf 3490065) (lf 136353804124246)) (node (lf 1360113478899384334) (lf 136904298930329) (lf 3309933) (lf 1360113478899384334))) (node (node (lf 113810124955783) (lf 106115221553312) (lf 136904835670185) (lf 119857371365406)) (node (lf 101715094446217) (lf 7315628109) (lf 139104664576181) (lf 123157785346106)) (node (lf 1384611) (lf 1089990970954113170) (lf 3408175) (lf 16913268832)) (node (lf 106114751783085) (lf 123709890977949) (lf 86871082516496) (lf 106114751783085)))) (node (node (node (lf 1335435) (lf 133603213598867) (lf 1585320401323098144) (lf 10939990040)) (node (lf 172051) (lf 113812943986823) (lf 1941613) (lf 15033720928)) (node (lf 1302559) (lf 53331750412365) (lf 8121032761) (lf 16913006656)) (node (lf 12416524455) (lf 118211661586583) (lf 3359055) (lf 136355683172466))) (node (node (lf 13355901063) (lf 136902151184565) (lf 1089999767986790562) (lf 136349643374616)) (node (lf 954862087519248530) (lf 14564270279) (lf 9298240007367613317292) (lf 123156980039726)) (node (lf 53330676293649) (lf 132505178595473) (lf 3162371) (lf 131955220676686)) (node (lf 129204361715851) (lf 119311441764505) (lf 3490145) (lf 129204361715851))) (node (node (lf 43432789811215) (lf 1581243) (lf 127008761233574) (lf 16241623154)) (node (lf 963853893275631750) (lf 120410282221707) (lf 134706483716307) (lf 1876022)) (node (lf 123708011454609) (lf 120410953392339) (lf 3359007) (lf 126458467762266)) (node (lf 97318524510351) (lf 9150593986187708924056) (lf 3457393) (lf 97318524510351))) (node (node (lf 7600842263877932630150) (lf 811075) (lf 9150666052578913616040) (lf 128653464518686)) (node (lf 6789122479188201341064) (lf 14832771277) (lf 136905641074869) (lf 128655343566906)) (node (lf 1482921) (lf 14564368595) (lf 3244349) (lf 16242221170)) (node (lf 132504104607919) (lf 121510733389981) (lf 102264245534736) (lf 132504104607919)))) (node (node (node (lf 1006706695) (lf 16443154611) (lf 123709890896033) (lf 105563317338136)) (node (lf 12013723795) (lf 118211393151111) (lf 139104396091627) (lf 16241279011)) (node (lf 10671546511) (lf 53331750412305) (lf 136905574121688) (lf 15033172035)) (node (lf 11879653513) (lf 972895731106496662) (lf 3539279) (lf 11879653513))) (node (node (lf 92919001391241) (lf 136902151184537) (lf 1876195) (lf 11678220334)) (node (lf 30238650343447) (lf 15638077641) (lf 1657386792527724592) (lf 131953073193006)) (node (lf 88521357598865) (lf 132506252353737) (lf 3252619) (lf 119861129461846)) (node (lf 8633859947400709554314) (lf 136903762043081) (lf 3309929) (lf 8633859947400709554314))) (node (node (lf 87420906365067) (lf 1532063) (lf 136905372803303) (lf 10940039198)) (node (lf 84628054252200188107210760) (lf 129206509461643) (lf 134156727894226) (lf 16241279030)) (node (lf 319523) (lf 133604958691475) (lf 3490079) (lf 136354072559706)) (node (lf 11745452175) (lf 120960977617098) (lf 3252619) (lf 11745452175))) (node (node (lf 1187857) (lf 1679561) (lf 1630362445917470762) (lf 16912728094)) (node (lf 7969822190145161560200) (lf 1504246261309063238) (lf 991347) (lf 16912957498)) (node (lf 1876149) (lf 14832836821) (lf 3440961) (lf 2064613)) (node (lf 132503030833297) (lf 139103322218701) (lf 117657408552976) (lf 132503030833297)))) (node (node (node (lf 9597689991) (lf 3825655831) (lf 123709823778976) (lf 119856968712216)) (node (lf 1220629) (lf 1035941177416278150) (lf 139104127639725) (lf 2064419)) (node (lf 35736342749209) (lf 123709085573325) (lf 136904768684216) (lf 16241279043)) (node (lf 15637749897) (lf 66526963769431) (lf 3211609) (lf 15637749897))) (node (node (lf 900812294652502150) (lf 1116994424494424216) (lf 1892455) (lf 13825704014)) (node (lf 87421443301523) (lf 15638012041) (lf 132507057660081) (lf 12482723894)) (node (lf 106113677893785) (lf 8855446076609906966728) (lf 3482023) (lf 126458199326806)) (node (lf 129754184655018) (lf 123709622493337) (lf 3457387) (lf 129754184655018))) (node (node (lf 113810124972175) (lf 1441187618644951072) (lf 136904835915945) (lf 105563719991326)) (node (lf 119307280507029) (lf 1053962173263995018) (lf 139104933028083) (lf 12482797626)) (node (lf 1400995) (lf 133605361344659) (lf 3260709) (lf 128657893703776)) (node (lf 35737416622097) (lf 1810525) (lf 3416479) (lf 35737416622097))) (node (node (lf 114909770817679) (lf 1876173) (lf 130307900334251) (lf 1335350)) (node (lf 6107389971) (lf 114912858300615) (lf 942183) (lf 119859653066816)) (node (lf 56628540203047) (lf 9003002018649834406036) (lf 3547567) (lf 136354877866086)) (node (lf 132504104607889) (lf 139103053652125) (lf 128652524994576) (lf 132504104607889))))) (node (node (node (node (lf 1204359) (lf 8855301943827497287824) (lf 9298154428528259072156) (lf 10470227992)) (node (lf 936845490254913678) (lf 98531217821732469624815622) (lf 1062978719843958954) (lf 13825761358)) (node (lf 14765260957) (lf 114363102445710) (lf 712759) (lf 131954281152576)) (node (lf 1035923583082487970) (lf 119311441748167) (lf 3162439) (lf 133057014022256))) (node (node (lf 11208351879) (lf 66524279136281) (lf 133606435250403) (lf 128653061865496)) (node (lf 117108525703317) (lf 7047159881) (lf 139104127393965) (lf 113261375242286)) (node (lf 35736342700049) (lf 114912858284177) (lf 16980476124) (lf 15369617486)) (node (lf 102815948431499) (lf 103972048106303450790821912) (lf 3318163) (lf 102815948431499))) (node (node (lf 1171471) (lf 12550815914) (lf 127558852821158) (lf 15436316774)) (node (lf 118208171532435) (lf 129206509478091) (lf 132506722107568) (lf 14630469686)) (node (lf 106113677861009) (lf 8855446076609772716176) (lf 3424537) (lf 16913186902)) (node (lf 1360112928808026126) (lf 136903761928345) (lf 3342701) (lf 1360112928808026126))) (node (node (lf 113811198697607) (lf 581699) (lf 9150666052579048063144) (lf 123155906297886)) (node (lf 119309428007061) (lf 14027432139) (lf 134706483601589) (lf 12483076154)) (node (lf 1417379) (lf 5973385299) (lf 3457327) (lf 15436914790)) (node (lf 132503030849709) (lf 139103053766869) (lf 10939924496) (lf 132503030849709)))) (node (node (node (lf 1335443) (lf 837768498751226002) (lf 1585320401323032608) (lf 95667712540696)) (node (lf 188435) (lf 127008023060679) (lf 62129722712141) (lf 1876131)) (node (lf 1288047087694561294) (lf 53331750412361) (lf 8120901689) (lf 13825065027)) (node (lf 11342766217) (lf 118761685926086) (lf 3408207) (lf 16913416306))) (node (node (lf 13356032135) (lf 136901614280857) (lf 827491) (lf 16912678936)) (node (lf 1237015) (lf 15638012103) (lf 1974385) (lf 15369355310)) (node (lf 88521357631641) (lf 132506252353741) (lf 3187075) (lf 133054732320846)) (node (lf 129205167022219) (lf 123709622509769) (lf 3514795) (lf 129205167022219))) (node (node (lf 43433863553039) (lf 1581231) (lf 1908841) (lf 16644276344)) (node (lf 963857191810515078) (lf 129206375243915) (lf 134706483716275) (lf 15435874358)) (node (lf 7084274890716363292816) (lf 133605092925651) (lf 3408159) (lf 128657491050586)) (node (lf 11879702695) (lf 1794139) (lf 3482023) (lf 11879702695))) (node (node (lf 7600842271574581174410) (lf 630851) (lf 1925227) (lf 131951999451166)) (node (lf 7969714099905612644488) (lf 15906513101) (lf 9150688575524852891828) (lf 131953878499386)) (node (lf 1876137) (lf 14832804051) (lf 3277117) (lf 16643981413)) (node (lf 132503030849681) (lf 139103053766813) (lf 105562780467216) (lf 132503030849681)))) (node (node (node (lf 4764852231) (lf 12416622741) (lf 123709622460577) (lf 10201096216)) (node (lf 14161207443) (lf 127007486173319) (lf 132507057873101) (lf 16241680498)) (node (lf 87971601760398) (lf 62127843434513) (lf 136905574121656) (lf 15435874371)) (node (lf 15637815465) (lf 118761685827734) (lf 3162451) (lf 15637815465))) (node (node (lf 110511187435657) (lf 136901614182553) (lf 1908965) (lf 1278006)) (node (lf 47830836387863) (lf 14027399305) (lf 1657386792259289136) (lf 133052584837166)) (node (lf 123705863954585) (lf 123709085524113) (lf 3260675) (lf 123159664394326)) (node (lf 11879686315) (lf 119311441666201) (lf 3342697) (lf 11879686315))) (node (node (lf 113809185431691) (lf 1433759) (lf 132506789404873) (lf 95668115193886)) (node (lf 88520954929301) (lf 129207314768011) (lf 134156727894194) (lf 16643981366)) (node (lf 352291) (lf 133605361377491) (lf 3522847) (lf 16913219674)) (node (lf 11745419407) (lf 14765744338) (lf 3449251) (lf 11745419407))) (node (node (lf 44533509398537) (lf 1745097) (lf 1630362445917274154) (lf 11677319203)) (node (lf 3959676947) (lf 1504246261309063182) (lf 991335) (lf 12885450816)) (node (lf 1026919682631073954) (lf 16443449557) (lf 3473729) (lf 128658296356966)) (node (lf 106114751733905) (lf 123709890863261) (lf 119856431841296) (lf 106114751733905)))) (node (node (node (lf 10134560903) (lf 3691307031) (lf 123709555343520) (lf 123155503644696)) (node (lf 86321931657363) (lf 1035945575462789254) (lf 130307900154029) (lf 2064547)) (node (lf 53328528793625) (lf 132505178595533) (lf 139104664527069) (lf 16643981379)) (node (lf 8560118009301034123400) (lf 53332287348761) (lf 3359067) (lf 8560118009301034123400))) (node (node (lf 11476787339) (lf 1116998273120665752) (lf 7047274535) (lf 14362574934)) (node (lf 118207768879251) (lf 8560262142083443769480) (lf 132506789224625) (lf 12885426230)) (node (lf 123705863938201) (lf 8265082710607389065360) (lf 3514795) (lf 128657222615126)) (node (lf 1433647) (lf 136903762026649) (lf 3506539) (lf 1433647))) (node (node (lf 113811198713999) (lf 12953526449) (lf 136905372803273) (lf 10603749406)) (node (lf 101715631349911) (lf 1679437) (lf 136905641320661) (lf 113262180548666)) (node (lf 1466531) (lf 981902380739747986) (lf 3309861) (lf 131956428636256)) (node (lf 62126769446959) (lf 123709890978005) (lf 3383707) (lf 62126769446959))) (node (node (lf 114910844559497) (lf 1876181) (lf 130307900137643) (lf 12482723875)) (node (lf 155035032076306) (lf 114912858300559) (lf 942167) (lf 123158187999296)) (node (lf 127005338443943) (lf 1761367) (lf 3178821) (lf 16913317990)) (node (lf 7084346957107568115856) (lf 9298167940976811344076) (lf 131951059927056) (lf 7084346957107568115856))))) (node (node (node (node (lf 1335431) (lf 133603213615283) (lf 1843297) (lf 86871619387416)) (node (lf 7674638256168252850312) (lf 118211393167559) (lf 129758144315562) (lf 14362001443)) (node (lf 14765236372) (lf 113813011087502) (lf 2039929) (lf 133053792796736)) (node (lf 1035923583015338118) (lf 119311441748119) (lf 3211591) (lf 136355548954736))) (node (node (lf 13355835527) (lf 66524816023577) (lf 1053968771944571042) (lf 131951596797976)) (node (lf 117110136348821) (lf 7047028745) (lf 8855504637150434525356) (lf 117659421818926)) (node (lf 53328528744465) (lf 132506252353743) (lf 139104597410012) (lf 126457662455886)) (node (lf 129205167038635) (lf 123709622509781) (lf 3375457) (lf 129205167038635))) (node (node (lf 43431850270727) (lf 2588730) (lf 1044962122311188646) (lf 15704752234)) (node (lf 118208171532423) (lf 113813212455051) (lf 1085497268139327664) (lf 15033172022)) (node (lf 123705863905425) (lf 1728595) (lf 3522841) (lf 123159932829786)) (node (lf 97318524510375) (lf 8265118743802991411352) (lf 3285391) (lf 97318524510375))) (node (node (lf 113811198828687) (lf 614467) (lf 8855486620552901755048) (lf 15369224222)) (node (lf 101715631349897) (lf 14832738507) (lf 139104933028053) (lf 15369453626)) (node (lf 1482915) (lf 5704933397) (lf 3506479) (lf 16107044965)) (node (lf 106114751783081) (lf 121510733455517) (lf 95667175669776) (lf 106114751783081)))) (node (node (node (lf 89070240874630) (lf 12416622771) (lf 1585320401054597152) (lf 10200989720)) (node (lf 679955) (lf 118210990497927) (lf 1639370194860933196) (lf 15436374118)) (node (lf 10805829783) (lf 44535523123217) (lf 136905641238745) (lf 14362001475)) (node (lf 15637749927) (lf 972895731106496662) (lf 3457359) (lf 16913465464))) (node (node (lf 7305658333200028598407) (lf 106115288604825) (lf 860261) (lf 10604478494)) (node (lf 17044108140563) (lf 13490512009) (lf 1657386792527921232) (lf 126455514972206)) (node (lf 88521357631633) (lf 123709085556881) (lf 3195139) (lf 136353267253326)) (node (lf 6862972516324592599178) (lf 136904298930391) (lf 3539297) (lf 6862972516324592599178))) (node (node (lf 43432789794823) (lf 1581215) (lf 66528037642343) (lf 2064540)) (node (lf 1253401) (lf 129207314800843) (lf 134706483585203) (lf 15704342582)) (node (lf 8265006124671624773776) (lf 118211795902611) (lf 3440927) (lf 131956025983066)) (node (lf 11745452199) (lf 1558296054712647754) (lf 3506545) (lf 11745452199))) (node (node (lf 7600842271574581174406) (lf 696393) (lf 59930564976683) (lf 133051511095326)) (node (lf 7969822190145161576596) (lf 15906611405) (lf 9298262528114529304756) (lf 133053390143546)) (node (lf 1482925) (lf 16443416787) (lf 3350935) (lf 16644874360)) (node (lf 106114751766673) (lf 139103322218709) (lf 9664225296) (lf 106114751766673)))) (node (node (node (lf 2617434119) (lf 16443187381) (lf 123709823844560) (lf 113259898847256)) (node (lf 14161436819) (lf 127008023044231) (lf 132507057873069) (lf 16643981347)) (node (lf 1318945) (lf 62128917192781) (lf 136905573990584) (lf 15704342595)) (node (lf 12416524425) (lf 118211594469526) (lf 3277139) (lf 12416524425))) (node (node (lf 756688309946753158) (lf 864792845361676440) (lf 1941733) (lf 12483526714)) (node (lf 47832447000599) (lf 15638143177) (lf 132507057856721) (lf 136351119769646)) (node (lf 123705863954577) (lf 132505178546321) (lf 3326211) (lf 14362124374)) (node (lf 15906218155) (lf 136903762043033) (lf 3359083) (lf 15906218155))) (node (node (lf 87420906365063) (lf 105565599940766) (lf 132506789404841) (lf 10603642910)) (node (lf 84122774184073) (lf 1053962173398221003) (lf 134156727763122) (lf 2064438)) (node (lf 811043) (lf 120410953375891) (lf 3178789) (lf 15369764960)) (node (lf 792729753094504590) (lf 14765744330) (lf 3187075) (lf 792729753094504590))) (node (node (lf 82209907429036952849072136) (lf 1876169) (lf 1630361895557480490) (lf 11678277678)) (node (lf 6107160595) (lf 1504246261309030414) (lf 991319) (lf 113262583201856)) (node (lf 1368103) (lf 16443482325) (lf 3506497) (lf 131956831289446)) (node (lf 132504104607913) (lf 139103322218653) (lf 123154966773776) (lf 132504104607913)))) (node (node (node (lf 11208302727) (lf 1515577) (lf 1859683) (lf 10201374744)) (node (lf 99516339626131) (lf 1646665) (lf 139104396091597) (lf 11677384750)) (node (lf 35736342749201) (lf 114912858316945) (lf 139104597410012) (lf 2064451)) (node (lf 1400875) (lf 53332287332377) (lf 3391835) (lf 1400875))) (node (node (lf 13624270987) (lf 1531963) (lf 128108608643271) (lf 14631010394)) (node (lf 87421443301511) (lf 1663051) (lf 132506990739664) (lf 548918)) (node (lf 106113677893777) (lf 8855378520966094717072) (lf 3547567) (lf 131955757547606)) (node (lf 1360113478899417126) (lf 136904298930377) (lf 3539307) (lf 1360113478899417126))) (node (node (lf 113810124955787) (lf 12953526433) (lf 136905372803241) (lf 113260301500446)) (node (lf 101715094462601) (lf 6241755211) (lf 136905641320629) (lf 117660227125306)) (node (lf 1859747) (lf 1089988771796639890) (lf 3326245) (lf 133055940280416)) (node (lf 62125695688721) (lf 123709890977997) (lf 83572547584016) (lf 62125695688721))) (node (node (lf 792721505079378056) (lf 125358554317000) (lf 129207851638955) (lf 12483584058)) (node (lf 10738704532) (lf 114363102478534) (lf 942135) (lf 15369502784)) (node (lf 127004935774343) (lf 5973401671) (lf 3195205) (lf 131957099724906)) (node (lf 8855301943827497320616) (lf 8265136760400524181660) (lf 133050571571216) (lf 8855301943827497320616))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1aaa3c8c3550719 0x123a3c9c5f703be 0x78435047958862 0x7742f6479783be) (w 0xbca3cbc7970bce 0xac413f47998622 0xc1c15483028f37 0x1e7e140838c8f3b)) (q (w 0x1ba22a5c5dd0a95 0xf403447a181f2 0x15e629f85788f47 0x14f42bb47a584b6) (w 0x110a3d3c55304b6 0xed413f47a9884a 0x1eb62ee85608f57 0x169a3d0c7a10e95))) (q (q (w 0x178a3d7c10d0a96 0x15723d8c66d0632 0x9c40b085830b4a 0x1ece16783d28abb) (w 0xc123dac18f08d5 0xb943cd47b78046 0x17223ddc3050f73 0xc9413f47bd8bba)) (q (w 0x27408447bf863e 0x1f0e163827e8f83 0x17022aac53f0aa9 0x9c424785810ba6) (w 0x150e2d68542891f 0x1564299856b048d 0x77412d424782c2 0x15942e685508a67)))) (q (q (q (w 0x15ae07c86648ab3 0x3e433445818e8e 0xc64093840e8b83 0x1f1606183948ba7) (w 0x1f1e35b84f70d4d 0x1f2627b85050da9 0x1f243a184f90d85 0x1eee3dd83068e87)) (q (w 0x1f2e27a84f90d99 0x1f2c36a85030ef5 0x1f2e0d081c08ef7 0x1f36091811f0bed) (w 0x1f3e0ae820b001d 0xe523e8c01f0075 0x4323e9c2a90562 0x8323eac11d0166))) (q (q (w 0x124c25f47d7841e 0x1f6e1b587b88fb3 0xf5c1ea84190836 0x1f7e26d84d68fbb) (w 0x19523f0c3c10839 0x16aa3f1c24f049a 0x1f9e2bb87e58b5a 0x10722c7c5cd0b1d)) (q (w 0x16b42c847e98666 0x16723f5c5670b23 0x1fb62d3859d8bba 0x3a344c689001d) (w 0x1a0400747ef8d3a 0x1a2e345800e8d03 0x9fa33fc67f001d 0xfcc1f787f18642))))) (q (q (q (q (w 0xbfa3f9c419083a 0xf7c3f847f58522 0xfcc18d841a8fe3 0x1fcc1e083bb04fe) (w 0xfcc1f7827e8fef 0x1fee16183d68ff3 0xeac3d547fd87d2 0x70c29d85648f57)) (q (w 0x10e429045658aea 0x15840e147ff886e 0xc6c13f45418a82 0x9fc346800e8ac3) (w 0x10dc21c851e8d1b 0x12d429f85d09003 0x1cbc27c86c09007 0x1be428286bc900b))) (q (q (w 0x195c2828660900f 0x19ee33d800e9013 0x1b5a29fc53f0ad1 0xfa413f480b8a0a) (w 0x1b0c1cd86d4901b 0x14f42a9439b8d8e 0x154e1db85168a7b 0x1b1c37e82230ec1)) (q (w 0x1dcc34e8174901f 0xec41e187428d3b 0x195c27c86709023 0x58429c855e9027) (w 0x157e26d85168a73 0x1c220d4c1a9090d 0x1d8240ac6bd09f2 0x2066363881789f2)))) (q (q (q (w 0x120a40dc4db09a9 0xf841ea481d884a 0x20862ee858a903f 0x176c2cf48238b4e) (w 0x1ae40f587888b3f 0x209e26d8512904b 0x130a414c58f0aa1 0xfc034482b893e)) (q (w 0x10a416c30505fe 0x1e9c086482f85ce 0x19de33b800e8f4f 0x134a342c685001d) (w 0x432418c4330872 0x1212419c1c30ab2 0x68e16281a3093a 0xe42242c3fb020d))) (q (q (w 0x63c2624835869e 0x13ec3a048378312 0x10e428a48398a02 0xadc262483b886a) (w 0x14ec2e5483d8562 0x10dc17684aa907f 0x9d413c83449083 0x16de2ee85b69087)) (q (w 0x8e22eec2950609 0x8ea11cc23d02d6 0x96a11dc16902de 0x159412d423d83b6) (w 0x211601e807e8acb 0x612423c19103f9 0x5ec3a541858316 0x10dc25448498d8a)))))) (q (q (q (q (q (w 0x155c2eb852a9097 0x2426c1610002 0x712297c5310a5e 0xae401c45318342) (w 0x14b42958000909f 0x14b601583048a57 0x18aa428c5db0ac5 0x1ada429c2210446)) (q (w 0x9fa42ac6f10342 0x10cc21448578646 0xb3c183442982be 0xf401f848890b3) (w 0x88e111825a90b7 0x162a42ec4930905 0x14ec2ba458b8f7a 0x172e12d853b8b96))) (q (q (w 0x124c28f47bd8966 0x20361f2880c90bf 0xdd4276486187a6 0x21961f683d490c7) (w 0x11d2433c2130a45 0x176c2dc48698342 0x21ae19183048bb7 0x1492436c4bb094d)) (q (w 0x115425f486f8916 0x16e642885b890e3 0x15f62be85d70b29 0x105a2cac3dd0fe1) (w 0xb3c1ec47f1864e 0x21ce273852290a3 0x21d635981db0bf9 0x21d243bc1bd03ba)))) (q (q (q (w 0x89438448758f2e 0x21e61448304844b 0xe4414383a704fd 0xa1c1ca487b872e) (w 0xf6243fc3ad10fb 0xa44183488186aa 0x22161ef827e9107 0x221e014802d072d)) (q (w 0xe44444c37304fd 0xc0a445c2eb0fa6 0xa1c17f488d80ce 0x22461558390911f) (w 0xb9c1ea48938536 0x225e1598416912b 0x11a23edc7db0729 0x226625f84c3032a))) (q (q (w 0x9fa44dc37504fd 0xe5a44ec3a7075a 0x4c420d489f8526 0x9fc1b983d49143) (w 0x22961df827e9147 0x13ba453c36d04fd 0x22a6289851b042e 0x80a455c3dd1109)) (q (w 0xf52101c20502d2 0x43c20c420586aa 0x22be1078236915b 0x144c28b819908cd) (w 0x158619085609163 0x3a2b4c8030ad1 0xdb420c460b8c16 0x58e0b1800e9007))))) (q (q (q (q (w 0x1062459c33304fd 0x106245ac41d05d6 0x147a45bc41b0562 0x10cc21348b986ea) (w 0x22ee1558298884f 0x100620082790805 0x452201c319081d 0x16b42e748bd80be)) (q (w 0x173e1aa83908b5b 0x22fe1f482c907ad 0x134a3e2c7ab0f89 0xd441ea88c186ee) (w 0x231616782fe9187 0x231e23183b30a25 0x66628981990a2d 0x17a2448c891072d))) (q (q (w 0x1ae2464c69f0092 0xbac04148cb8a46 0x225644a83d8919b 0x233e0a5832f0835) (w 0x234615982a90891 0xe42469c42509a5 0x50419f48d5875e 0x9e413a84170832)) (q (w 0x12a617784a891af 0xc4417a88230811 0x84157803a91b3 0x131246dc197055f) (w 0xeec13f48dd88a6 0xee445248df8782 0x22ce19688b2914b 0x131425f81b90951)))) (q (q (q (w 0x16ec2e685a08953 0x16ee1608477079e 0x224042801b0075 0x238614883968b9b) (w 0x16aa471c4990901 0xd5435445ab8b5a 0x239627086b88b5b 0x103c473c82305e5)) (q (w 0x23ae18884ae91d3 0x1aca476c4570889 0x239426948ef8622 0x12ac0bf88ec91e3) (w 0x140c35748ed82ea 0x140c34f48f38d3e 0x23de27a86ae91eb 0x144a47cc5010d5d))) (q (q (w 0x140435348fb896e 0x1ae43fc852291fb 0xe34015839091ff 0xc0c01382fe9203) (w 0x23e647c86a69207 0x12ba47fc6ad11fd 0xc443cc858b8b16 0x23cc21288f0920b)) (q (w 0x240414d838c91e3 0xbfc481829c920f 0x242618884b2853b 0x105a485c3af1161) (w 0x126435c490d875e 0x1ab4478827f121f 0xdbc1b688ca91e3 0x1ab4487827f1197))))))) (q (q (q (q (q (q (w 0x62c28d48f191e2 0x1a7a487c45b088a 0xb414c49118a0a 0x24562218913888a) (w 0x112a48bc2950895 0x144a3dac4430f6a 0x136c35c491988a6 0x247629086b89237)) (q (w 0x147a48fc4db0a41 0xfec319492189b6 0x1f8e3f186a09247 0x9c2492c12b0242) (w 0x84c27845838b06 0x1492493c4d309b2 0x248c29249298ff2 0x23c4356827f0d72))) (q (q (w 0xbd4411840c9247 0x9c2496c04b1257 0x23c448e457d8afa 0x248e4728922923b) (w 0x1f8e08e81290fc5 0x24721bdc0a506f5 0xf9428f491d9246 0x120402082d89247)) (q (w 0xfbc28f492f8906 0xdcc20e493189c2 0xfcc35c49338836 0x24de148838c926b) (w 0x1ae249cc453097d 0x24a647886ad1252 0x96a49dc1430c65 0x6343e8493d8442)))) (q (q (q (w 0x109e0af84268fa3 0x61a0c1c1590305 0x10e4276418782b2 0x13be21c84ee89db) (w 0x6ba215c15f0855 0x56c0d841af82b6 0x6ce0ad81b28363 0x13c2106c15d0419)) (q (w 0x10dc25344f18872 0x119621a8464894f 0x11aa233c43508cd 0x10dc255446b886a) (w 0x11a621a84688957 0x21d23ebc15d0fad 0x5640c2487584b2 0x218e21c8862830b))) (q (q (w 0x1142142c2650509 0x10c42484451885e 0xd2613483488923 0x21b20abc1570845) (w 0xfc446b4423886e 0x235e00388ec90db 0x229bc5370001 0x155c0b040018a6a)) (q (w 0x5862ad81608a6b 0x1512138c57f04e1 0x15ec2a345458baa 0x155e2eb85848a8f) (w 0x9c22adc5d90b61 0x171c00042718bb2 0x5862e381608003 0x14da2bdc5a50b05))))) (q (q (q (q (w 0x56400745378ade 0x59e0b3800e82b3 0x3a0afc15f001d 0x574007415b82b6) (w 0x5960b2800e82bb 0x3a2b7c653001d 0x1a54007457f8d1e 0x1616318800e8b07)) (q (w 0x3a2d2c699001d 0x1c0ba400f8bca 0x2e0058174800f 0x55a006c00d02e9) (w 0x10aa0abc42d04d6 0xbb421141758866 0x10ae21b88d68847 0xd72216c2e7082d))) (q (q (w 0x16c604b815d052e 0x171e494842709a5 0x232c356827f11ca 0x5722eac6ad04fe) (w 0x105a2ebc00b000e 0x23dc35b45d9926a 0x22c419685d88bcb 0x13522ecc5d50d5a)) (q (w 0xebc318c35d012e 0x109c2f285c70bb2 0x171e49485d504f2 0x14922ecc2ef0985) (w 0x246c2f24653893e 0xd5447e45c78b8e 0x1abc2e385d5112a 0x17561aa88948b8f)))) (q (q (q (w 0x22622f2c4e10a45 0xdb4460468f893e 0x13541b784d88d2b 0x230601f82da8d33) (w 0x212a465c30505fe 0x235e25f84c50372 0x1ab413f88e511fd 0x23b626e891891cb)) (q (w 0x12ca47bc34d126d 0x107c23848fd907e 0xc543de48ff8b6e 0x18342f38797044e) (w 0x45c350813d0282 0x246e1a388e08f7b 0xfd419781410835 0xb043fa86a49253))) (q (q (w 0x1c33b4935857e 0x112249fc00b001a 0xa044a0c44d02ee 0x251617685249287) (w 0x1f1c4a3c4db0a45 0x1f1e47286b907e6 0x239435c83f31289 0xfcc49d841a9293)) (q (w 0x1ae41f985249277 0x1ef4319494b91ca 0x122c17487f50d4a 0x171c49d841b1296) (w 0x23941f989490d6e 0x194c35987c70d72 0x171e47286b907e6 0x171c49082ed1219)))))) (q (q (q (q (q (w 0x239435c83f30f8e 0x12a622984a88b8f 0xf4a3dec2e90a49 0xf7c486835505ca) (w 0x23961dc88ec8f8f 0x12aa49dc58f05f1 0x252e2448949836e 0x2b41ca494d8902)) (q (w 0x25460128158929f 0x24ba4a9c57b0b65 0x12c08649558926 0x256601f867692af) (w 0xf5a4adc2cf07ad 0xd2c1ea495d857e 0x2536167894c92bf 0x12d24b0c8fb0a51))) (q (q (w 0xe5a29dc25b0a76 0xf6c2914963804e 0x259e173848092cb 0x24fa4b4c3db0a49) (w 0x127c290493f8d5a 0x15f62be834892d7 0xa124b6c2c1079d 0x124c292496f802a)) (q (w 0x25ce060839092e3 0x25d61fc83fb04fd 0x25de35686330a4a 0x164a4bcc4f90d3d) (w 0xd341bd497b8af2 0x66c078437b89c2 0x171629c85c492fb 0x148a45cc3731171)))) (q (q (q (w 0xdc4081497f86e6 0xa041a3838c9303 0xd824c1c799079e 0x26161ca838d012a) (w 0x11542214987851a 0x9d44c34989851a 0x262e1468442930f 0x1ada4c6c28d0729)) (q (w 0x10944c4498f92f2 0xab415484be9323 0x130c15984c09327 0x265e0608394932b) (w 0x25be17a896f05e5 0x249a4ccc1fb0989 0x9bc4b7499b884a 0x14bc2cb85870692))) (q (q (w 0xf3c00a808f0002 0x20842ce82f305ea 0x1202137c4090b4e 0xf6c0824597884a) (w 0x13841a684d2933b 0x26861468448933f 0x12024d1c4e309a9 0x123a4d2c4950592)) (q (w 0xfb4319448f85c6 0x26a629c85b4934f 0x12fa4d3c9a70a45 0xa341c649ab8a3a) (w 0x26be3f3840a935b 0x1ab44cd82751239 0x26ce40683d49363 0x4124dac28d1019))))) (q (q (q (q (w 0xf6c1eb49b787da 0x26ee15f82f49373 0x2fc4dec0570229 0x112c1568444937f) (w 0x165c173892e9383 0xa5c1ca49c3884a 0x264e4c9838c938b 0x271e15882b70fb1)) (q (w 0x13524c9c4931326 0x106a4e4c4e3040e 0xe9c20c49cb9166 0xaa44c249cd9396) (w 0x115446b49cf84ea 0xfdc31949d184e6 0xfac1f3827e8c67 0x1224177894893a7))) (q (q (w 0x31c4e249498902 0x1ad427f869e93ab 0x254e4a9845093af 0x147a4ecc02d0305) (w 0x276422149db893e 0xecc1ca49d9888a 0x87c12d49dd851a 0x278648789d893bf)) (q (w 0x9fa4f1c4950901 0xea413f49e588ba 0x116422149e78766 0x262e22c898a93d3) (w 0x27ae22182ab1229 0x9fa4efc57913bd 0x22a21dec3c5077a 0x114c48c89ed86ee)))) (q (q (q (w 0xdcc175879a93df 0x149424c827e8f37 0x27ce119851a93e3 0x60a4fac4a50a49) (w 0x111c01489f78316 0x111e146851b072a 0x148a471c2c911c5 0xacc45449f989d2)) (q (w 0x126429248a984ea 0x13040c8851a93f7 0x7f24fec49308be 0x16744c149ff836a) (w 0x280624c85209307 0x102a501c1170209 0xaac48e4a058fc6 0xab41c64a078f52))) (q (q (w 0x2472504c355123a 0x28044f34a0b856e 0x281c35785010d4e 0x281e26d86ad1416) (w 0x2482505c49b0a41 0x23cc22c88f11386 0xbc41e68a070a26 0x20344904a0789b6)) (q (w 0x23e2506c6ad11e2 0xaac15b83b30f52 0x282422c88f8941f 0x1aa45068a0f0a26) (w 0x275c35c84db140e 0x114c47748f9931e 0x19d435186af04de 0x16bc4ef851491df)))))))) (q (q (q (q (q (q (q (w 0x4a449f840b09be 0x1a840ec81f303f2 0x1acc2f38999098a 0x9bc18483110626) (w 0x275c26486750d46 0x2594477426f931e 0x19d44b2826e8ceb 0xdf41db860d11ea)) (q (w 0xe6435882c10992 0x9be4eb898f09b6 0x9bc33ac9110d4d 0x9be35588f90d72) (w 0x1a52477c8211305 0x12bc13f85c911fe 0x148c290848b05de 0x1a7c28186af08b2))) (q (q (w 0x113416086ad0622 0x263c4eb84db0a26 0x267c4b5827e8d5f 0x1acc229845d084e) (w 0x144c35886ad0d5e 0x263c4eb86b909b6 0x23e4355826f0cea 0xbbc17483d284df)) (q (w 0x23d61f489208d5f 0x263c35c84db134d 0x9be4eb826f0d52 0x1aa61aa86af13cd) (w 0x148a357c2eb04fd 0x81c26b48f9901a 0x1aa447a48ff89be 0x127c49046a993ce)))) (q (q (q (w 0x18c426948f584fe 0x24fe212898a8c63 0x105a4c1c42513c1 0x136c28982b30c66) (w 0x263c4eb85c7077e 0x9be35c826f0b8f 0xf5a319c47b0489 0xa4422149a79292)) (q (w 0xbfc155829c93bf 0x1ece1b587b2853b 0x1fee40687fb04fd 0x6ba503c2c504fd) (w 0x1edc1ca4a09836e 0x139c45847b78526 0x283e1fc8872941b 0xc1a506c2751419))) (q (q (w 0xdbc13f4a1180aa 0x16402a86769427 0x2856273827e8cef 0x1482502c39d1409) (w 0x21cc13f4a1789d2 0x1edc4ac830490e7 0x19524acc2910fea 0xb3c4d34a19821a)) (q (w 0x28764e983d69437 0xa444ac80950729 0x44c50c4959926e 0x261250cc045015a) (w 0xc0a50fc275050e 0xb4c2448a21807a 0x1ece1b987b29447 0x60a4f1c2c513c5))))) (q (q (q (q (w 0x9d41ff4a25804a 0x28a605c810c944f 0x1f8c4ac83b70c19 0x9fc16285969457) (w 0x1ab449f899f11e2 0x23cc33a8a2d884a 0xf3a517c26f0d4a 0xc1449a8a191236)) (q (w 0x169c2ce85af0aaa 0x28643dd491b8522 0x1ab449b88e10752 0xbb44bb49358522) (w 0x286433b87d3068a 0x246c1e782bf060e 0x169c2ce85af0aaa 0xd1c1ac85ad0522))) (q (q (w 0x16b62d78555126a 0xc941db88f704fd 0x28ac2f3860d063e 0x246e35689250fc6) (w 0x23cc2d6c6ab0b5a 0x28bc358826f0d4a 0x24964eb86b70d72 0xaec1ac86770101)) (q (w 0x109c28988b109a6 0x183451585e7076e 0x45c3f183090632 0x1ab4492840b0812) (w 0x136c359826f0d4a 0x275c35b86b9145e 0xb9c44445e78d56 0x25e42f386748cef)))) (q (q (q (w 0x1ea415982fe8bcf 0x19d6167891d0512 0x2564184891b0819 0x246e16983028d67) (w 0xd3448ec4dd09a5 0x18c41b68920924b 0x28b433a88d311e2 0x23cc26d8459084a)) (q (w 0x136c289826f0d4a 0x179c1cc89d70d72 0x16b435946758d6e 0xe64355826f0d4a) (w 0x275c35c86b70bce 0x1a9c47986750d62 0x12fa137c9791222 0x114c3fa85ad85d2))) (q (q (w 0xb1417f45e7863a 0x1ac618e88568ceb 0x223a359c45d11ad 0xd641c848578646) (w 0x24462298982911f 0x24d6356896b13cd 0x124c4e388b904fd 0x1e963d285ae9173)) (q (w 0x9743f18a050d42 0x14540ec860d043e 0x183622e883d078a 0x9fa350c1910989) (w 0x136c356896b12fe 0x136c49a86a70c1a 0x136c48c88f28c1b 0x1aac35b86b90c1a)))))) (q (q (q (q (q (w 0xc12137c26f13ae 0x183614887f51182 0x9ba2d6c5ad11ad 0xb9c453426f92f2) (w 0x1ab62d5840e8d57 0xd8235bc35b07a9 0x11e429347e386d6 0xe5404a89368a4f)) (q (w 0x4e408148c18522 0x24d6273896091e7 0x256622182b70f69 0x258622d82350a35) (w 0x60a4b5c28913d1 0xbb413f49778312 0x263c26d896492f3 0x9be13789d70d72))) (q (q (w 0x100c4bfc5ab0969 0x29408149838632 0x265e3d58996931f 0x275e14383590719) (w 0x27a614387b71059 0xd54502c2870719 0x12fc28785289433 0x271c4654529893e)) (q (w 0x1ae24e3c2730556 0x145a137c26f0b8e 0x143c29145c789d2 0x148c24f8a149457) (w 0x147c3cd8512942b 0x106c1df87f8945b 0x16442de4a2f883a 0x9fc17784be9463)))) (q (q (q (w 0x28d60dc85209467 0x56251bc4250f69 0x1dea51cc029012a 0xe5251dc7430522) (w 0x89c36a4a3d8762 0xe8c060860e844f 0xe6e20386d50736 0xb6a51fc4250911)) (q (w 0x1eea520c307063e 0x227c149839506d6 0x291616086c49487 0x291e1fa83f104fd) (w 0x146a415c3311055 0x236e15788db0336 0x1b2c006800b0cf5 0x292e07c86ba9493))) (q (q (w 0x2922526c5230dad 0x7342244a49800e 0xdd41b584d2949f 0x1b1407c865694a3) (w 0x29562128a5094a7 0x1b1252bc2550cad 0x1841834a5987aa 0x29761b5835c94b7)) (q (w 0x1b1252fca4b0cad 0x298e35d8a6181f2 0x195a442c3731109 0x299e35e8a65849e) (w 0x1112534c12b0242 0x19c1824a6b82fa 0x29be17282da94db 0x1fb620587ed079d))))) (q (q (q (q (w 0x2922538c82305e9 0xca420d4a498d96 0x29d61fb86d694e7 0x2040428193055d) (w 0x66c15d85cc94ef 0x6e42924a798112 0x16402a867a94f7 0x165c212894a94fb)) (q (w 0x29fe15b827e9297 0x2a062128a5513d6 0x2a0e10384df09a9 0xc442f4805b0d81) (w 0xa2413f4a858632 0xf62544c7fd150f 0xedc30e4a8b8716 0xc12546c221101e))) (q (q (w 0x912547c29300b2 0xfb43174a918366 0x257e406895e9527 0xbfa4f6c9ed0a25) (w 0x28e41ca4a958646 0x15a40e14a97871a 0x2a66063868a8ad3 0x1aba54dc09302b9)) (q (w 0x2a761ec83d706da 0x134c54fc2130419 0x29bc1824aa189b2 0x1f6e3ed830494df) (w 0xe5a551c2ab0535 0xd5426c48939126 0x134c10984d8954b 0x83426c4aa786aa)))) (q (q (q (w 0x228a554c355154e 0x63c0c148a3912a 0x1b1a555c4430896 0xdac1ca4a8d951a) (w 0x2aaa556c293113e 0x28242404aaf851a 0xadc2244a098912 0xe4444888a29563)) (q (w 0x1864062860a9567 0x2ade148844a956b 0xc1c18182a91539 0x2aee146827e9573) (w 0xffa55ec2911555 0x2afe291852105de 0x1dba560c1df0bd5 0xbac1a24ac39076))) (q (q (w 0x10d44ef8764958b 0x77449e4ac78866 0x220c3ed88e09593 0xa4422447db8522) (w 0xadc15683949597 0xe440138aa2959b 0xfa43294aa3872e 0x94013844a959f)) (q (w 0xe4414688a295a3 0xdb41eb48a3872e 0x32a1afc3d906be 0x1d62569c0030012) (w 0xa2c4354ad582f6 0x21ae22984448517 0x106420e83f10ac1 0x2b661448ab095af))))))) (q (q (q (q (q (q (w 0x12fa56dc2890ff1 0x126c2eb4add88ba 0x83c21a82430906 0x145c0cc85130fae) (w 0xf444f3863095bf 0x120c2448523086e 0x136c26984d50486 0x5cc53f851495c3)) (q (w 0x2b8453fc20d0fae 0x1354269809715be 0x282c2eb4adf89b6 0x664289820f086a) (w 0x294456f4ae18a2e 0x134c04b8a0115c2 0x12aa500c4db09aa 0x8dc0b48191098a))) (q (q (w 0x9fc3dc82b70a2a 0x120c2448437077a 0x29fc1218a830496 0x135426980971402) (w 0xba42444a7f94a2 0xe1414c4adf8906 0xc0d58a231556 0x112c1eb85b09447)) (q (w 0x5bc0d7815b0302 0x288c04b8243041a 0xbb4174849508ce 0x8340b5827305de) (w 0x16c604b8adf0486 0x73c261844b08cd 0x18c40d783850392 0x120416482cd05ca)))) (q (q (q (w 0x5ac0b785150b62 0x2b7c121820d0fae 0x134c04b8a7f04e6 0x178a2d8ca5109aa) (w 0x17c2511c04d00a2 0x288e511865f0092 0x12d418c83110be1 0x2b8618a84b494ff)) (q (w 0x103a56acad50d8d 0x17b2538c31114e2 0x2b8e37e865b0242 0x120a572c0b30f4d) (w 0x14143994ae7892e 0xa645554ae98d8a 0x172a575c2d90006 0x201c25785cb83ba))) (q (q (w 0xc14184844d0c92 0xb4c0ae829515a2 0x28e400f80ed022e 0xb4c0ae82950896) (w 0x23c411b810715d6 0xd441b882510496 0x22c413f89250d2a 0x122456f8ae7043e)) (q (w 0x1f5c0d384830916 0x66428b820f0bae 0x25c2d88513086a 0x2412257c4d509a6) (w 0x197c33282838506 0x23c6330866d0cd2 0x45c04487cd15c5 0xbc05687a6920b))))) (q (q (q (q (w 0x87c511806d10ea 0x1b44514873e805f 0x15d42a5883f0962 0x1dda492c25b0ae2) (w 0x24940ee873f0a02 0x87c0178083008a 0xbe482818504de 0x1bdc37c82830df9)) (q (w 0x23c401787050e02 0x944125841702ba 0x25341e882d504a6 0x134c04b87d70c62) (w 0xbe24582bf09aa 0x1c1437e879714fd 0x20c43a87a68107 0x24140868551107e))) (q (q (w 0x27a41378a230ce6 0x2b406e841d0112 0x9441258acd046e 0xaec226821f04a6) (w 0xaec159802f0566 0x12bc13a8459055a 0x2b7c24484830372 0x69c573844d1402)) (q (w 0x145c10785d70fae 0x16c428984350332 0xbe26a84d3012e 0x1462041c31105e9) (w 0x196a0c2c2b10566 0x160a141c6f700a2 0x12be3b5800b000e 0x1b9c00580070cfd)))) (q (q (q (w 0x2c2b745b1801a 0x199c0068667000e 0x2c006868091e3 0x212a492c6ff000e) (w 0x253626084c505da 0x11124f4c4250895 0xdb41ae4a29884a 0x2bae24d848294ff)) (q (w 0x2bb618983190e55 0x3f2577c8b30989 0xbd2000c0010a92 0x124c26040fd9042) (w 0x2bc616082f48a93 0x224a579c21501fd 0x24ec2d04af586b2 0x129a49dc3cf0502))) (q (q (w 0x28c07f44a785de 0x9cc13a840495ef 0x14842538522880b 0xe4448080c8894f) (w 0xb04243866a95f3 0x1340e082f5033e 0xcd413f4afb8caa 0x20341ff4afd865e)) (q (w 0xddc4ba82eb0ff2 0xd04139834295ff 0xcf613c833c8683 0x15ba1a1c1910981) (w 0x1032580c05500b2 0x1fe43394b038622 0x1a5420b4b058cce 0xd40764b0794a2)))))) (q (q (q (q (q (w 0x198a585c1451613 0x22cc4e84a939526 0x62447849d184ea 0x2c3625f84c50942) (w 0x2c3e0c5818904c5 0x2bfe2908aff0a49 0x2bfa588c4530981 0x25d43174b138cce)) (q (w 0x20844dd8afa962b 0x10342d785a70a7e 0x195432d8a230256 0xc240ec81e503e2) (w 0xc8c32f83330cca 0xf6c4ca83370bc6 0x149454984a10a4a 0x12843338aff0942))) (q (q (w 0x4a43d2840a8cab 0x87c11586070cb6 0x144c28a8399077a 0x26561ed84e90cce) (w 0x66428d851d0685 0x117c350434388be 0x26ee333879b0d43 0x1e6c4dd89ab0a29)) (q (w 0xd0e22f86670686 0x195a4d5c8b3082d 0x2a4e33789bb89fe 0x66257dc19909b6) (w 0x13a42894b1789ce 0x199c58a85229633 0x23c458c845d09d2 0x2c545154afb95f6)))) (q (q (q (w 0x28ae57d866708ba 0x199426281d91329 0x199c3cd849f114a 0x2656333879b097e) (w 0x2bec4ca834311e1 0x20e433443439456 0x14a4586844513ce 0x1f6429184db02ea)) (q (w 0xac458945298cce 0x130225dc5290976 0xac433384bb142a 0xd0c5158afb0a52) (w 0x9fa1a1c34313f2 0x1414d44bb866e 0x2972294c361130a 0x1094017499593ce))) (q (q (w 0x11ce0d08472942b 0x28ae15b82ab0f51 0xd7257dc45b0889 0x2802586c299000a) (w 0x204c3398b13884a 0x2c6622c827e962b 0x241a58dc2b308d5 0xe258ec38d055a)) (q (w 0x237c3f44b1f856a 0xce45114b2184e6 0x24c54f4b23864e 0x29441a6839109a6) (w 0x8ac4784a9f8d32 0x2c543374b258462 0x1e72594c669164f 0x2532595c27305b6))))) (q (q (q (q (w 0xab428d4b2d88be 0x4ac3324b2f871a 0x1b023e6c7cd0bc6 0x2922598c6d10622) (w 0x1582599c1ef03ea 0x107259ac41b074e 0x28c0794b37913a 0x2cee02886c09673)) (q (w 0x1b1459ec3ed0c69 0x92c35d86d701f2 0x984082824f0cae 0xbb444d42618c6a) (w 0xac43cd8aff0a46 0xef41168b389137 0x22161d68884967f 0x2ee05d80bf0cf5))) (q (q (w 0xf1a5a0c1370835 0x108a5a1c27304f2 0x1f3457144238372 0x2b8e02d8b008f9b) (w 0x175a491c4e11245 0xeac1bd45d7801a 0x273e15889ce86f7 0x2a324e3c2b1138d)) (q (w 0xecc5974a8d84b2 0x249e41889269603 0x2832134c2690af9 0x42c482457d84fa) (w 0x28360b48b2c920b 0x1ba596c173167d 0xdea036c06d0006 0xecc50f406f87f2)))) (q (q (q (w 0x16c637385b086f7 0x1b9e34c84f109a9 0x244a4b1c02312c5 0x2ae2489c7a9084a) (w 0x1f942054b2f859e 0x1cc41898602967f 0x2d1e21b892e968b 0x2d2621a84370981)) (q (w 0x11aa14dc29b0729 0x6ba5a5c4451382 0x2d3624184810082 0x1c8a4d4c9a908a1) (w 0x15ba5a7c5f7062a 0x12aa5a8c06500c2 0x1692241c48315be 0x1dbc003800b001a))) (q (q (w 0x2d56160847696a7 0xea5abc36f0721 0x12842924b598576 0x2d761fa889c96b7) (w 0x1c005800d02bd 0x340ac4b5f8866 0x13be1b784ee96c3 0x2d8e2ff83150e59)) (q (w 0x24025b2c35509a5 0xb541ec4b6786aa 0xe5c155888896d3 0xdcc28b4b6b8722) (w 0xac428d4b6d89ce 0x77c2f14b6f8566 0x19bc58a866a96e3 0x2dd61f0862c96e7))))))))) (q (q (q (q (q (q (q (q (w 0x2ad25bbc2370a2d 0x56a55ac37d018e 0x1a125bcc00d000e 0x1c94006800b000e) (w 0x146c44d84c48d0b 0x5b40fb845f16f7 0x141c5618b7a96fb 0x127c57f84c296f7)) (q (w 0x9fa5bfc4e704fe 0x1484291849f16da 0x2b0c5bd845d16fe 0x12e428a4ac38a0e) (w 0x3e431f4b6d8a42 0x2db65b68ac296f7 0x9825bfc45313b1 0x13a400684af09fe))) (q (q (w 0x2df45b6843909b6 0x1452561cac303e2 0x14442904b6d89b6 0x144412e84c08a23) (w 0x13fc2c1425d9586 0x34003881b0a23 0x29245af800b0bae 0x8c411584370942)) (q (w 0x229c48045839586 0x9762c1825c914f 0x1de22c1c04d0e59 0x2cc30c4ac38a06) (w 0x6843674b7d8172 0x1c2c24b818d76 0x1a2a5c1c00b001a 0x2e16005800d000e)))) (q (q (q (w 0x2e1e31b80f90c5d 0x2df430780b50d85 0x1b3c57886c096fb 0xfdc32187f89713) (w 0x46408e85f69717 0x2e163ab8b84971b 0x2c00680070afd 0x342574b8f8eca)) (q (w 0x2e460bd8832895f 0x1ba432c80b30092 0xbd25c9c6110bd6 0x13125cac1c10fd6) (w 0xd545594b978656 0xaa415887909733 0x2c0c02887ae9737 0x2e7654d83908f5f))) (q (q (w 0x1142575c1a715d5 0x8b4064443d887a 0x1d1a5cfc0090006 0x1444194ba181f2) (w 0x76c02487a69747 0x13fc2828740974b 0x10e421a85128e83 0x21dc3cb8704974f)) (q (w 0x21de004820c8f2f 0x1f825d4c0930721 0x6e404247e1826a 0x6060c089169757) (w 0x177248bc0f90e65 0x6244ec4bad80b2 0x2ec61688a38975f 0x145a5d9c4530a29))))) (q (q (q (q (w 0x5f457d4bb58786 0x121a5dbc42515f7 0x2eee24a8bb9858a 0x2bf25dec3290839) (w 0x2efe20e841907e2 0x18f45e0c92911be 0x48c08f87350be6 0x46c30c8739022e)) (q (w 0x2b860f08ae08be7 0x2f0e26c869906b9 0x18f41f181430fb9 0xc9c46e47dd8e72) (w 0x3e43ee8732978b 0x137c11585168e67 0x245e1f689168fbb 0x1d0a5e3c09d01fd))) (q (q (w 0x1b7c48b852309b6 0x105a48bc7450cc2 0x245c31e4bc98ac2 0x245c3a086c2922f) (w 0x2f2e22e8aee922f 0xee64e583b90831 0x2bf248bc255122d 0x2f3620c841b0776)) (q (w 0x2b163ce8ac50605 0x2ae25e7c49b123d 0xbbc13f4bd190b6 0x14aa5e9c4c3107a) (w 0x229207ac53501ea 0x14ae20d841d07ea 0x11cc0948b3f0b79 0xe641de873d0c32)))) (q (q (q (w 0x18c4289841f084a 0x25d41fd83ed08b2 0x251c24583db07f2 0x1cd439c84db123e) (w 0x18f428187410e76 0x1b0c36f86f90e86 0x1a9e3a289170d4e 0x92237cc0970419)) (q (w 0x1a1c39b81610ada 0x926353825902c3 0x19822b6c4930985 0x52c53946a796fa) (w 0x1ce61b98bd28e6b 0x1312399c7330cc1 0x245c12b4a73864e 0x2cfe0988104922f))) (q (q (w 0x106231ec63d07ee 0x18f448b4bd38ff2 0x2ed231ec2490e8a 0xfcc4a349178466) (w 0x93c3994bd5914a 0x92612486df0c7a 0xe9231ec5590381 0x121a1d2c2710b36)) (q (w 0x27922cdc1b50372 0x128e26184c50946 0x128c25dc3310975 0x251c15b89748947) (w 0x124236fc55f16da 0xb045ca44918b8a 0x115419b84c48b8b 0x279627484a68e67)))))) (q (q (q (q (q (w 0x11ca5ebc5db08ed 0xb044344bd98bb6 0x2f6e452841890d3 0x2f325eec3350ff1) (w 0x1340e04bcd828e 0x88e0ed822297bf 0x71608685590389 0x145a24ec49d090d)) (q (w 0x134401745598996 0x69c24e44cf899e 0x2f862828634893b 0x2f8e36684530da1) (w 0x17f201cc2bb0071 0x17f657685f10622 0x1b32576c45b0891 0xf1a5f2c5050a02))) (q (q (w 0x145c28a8373056e 0x117c0fc84c497cf 0x2cec32b4be98656 0x214c113860e9677) (w 0x214c1128612844f 0x2df405b8606844b 0x14408640b786fa 0x2de205ac0b510a7)) (q (w 0x8b428b4b798016 0x12645dc4beb89d2 0x2fb650384809773 0x2fbe4ba865304fd) (w 0x14fc11e82190385 0x7e42eb4bf18af2 0x1dac2574bf383e6 0x24260ee8908895f)))) (q (q (q (w 0x2c0a5fac2d5090d 0x2c0a2d5c9090b56 0x14ca4bfc31112fe 0x1bca5fbcb030fce) (w 0x2fee3aa8bf981f2 0x18da2f5c0f90bd5 0x3e43aa463796f6 0x1bec07c865a97fb)) (q (w 0x1b9433e824697ff 0x18d427c864c8cfb 0x2ffe5ff86d88dcb 0x91a600c4530a35) (w 0x1a1c1234c03847e 0x84c2eb46878e6e 0x301602887308e6f 0x1e02603c0f90ea5))) (q (q (w 0x138c5a9485590aa 0x86c5d14c098a46 0x8742a04c0b8432 0x115c26245418ae2) (w 0x19e43648c02981b 0x1d9c34882469807 0x23c0004691847e 0x23e09585e08003)) (q (w 0x1d9e28184ff1651 0x6fc20f8bd70ac5 0x137c28b4b2982ee 0xde40764bd7845a) (w 0xacc57f4c0f86e6 0x15b62a4856d0926 0x1b0a3a2c80b0e89 0x1b0e5f2873b0a06))))) (q (q (q (q (w 0x8d611a845b0a29 0x20e439d84fd0ef1 0x19c427a86688e77 0x202e01a80808ef3) (w 0x134c26a80970fad 0x20e6280877c812f 0x2fb25f2cadf04fd 0x14525f6c27f0932)) (q (w 0x3e436c4c1189be 0x27960b789e49827 0x2de260ac49f1271 0x30660ca8c17836a) (w 0x1c005800d0a21 0x13ec36645119492 0x2b0c3694c1b89fe 0x3e43394ac39836))) (q (q (w 0x21a64378868983b 0x2f0a60fcc1d0de5 0x197a610c5d7001a 0x7c45af4c2381f2) (w 0x1d4c27c86c4984b 0x30a606c80fe984f 0x129a615c1210bc1 0x60c5a54c2d82de)) (q (w 0x2dc65b8866c985f 0x18fa618c5d71785 0x13e43c7463f983e 0x30ac3174c1f8dae) (w 0x30ce02886729857 0x195a560cac10dd9 0x2dec31747678ece 0xbd40268602986b)))) (q (q (q (w 0x1aec27c86f0986f 0x30ee16a81629873 0x1b8a603cc070de1 0x2ff43394c3d8b02) (w 0x129a620c6f3187f 0x1c12621c16f09c6 0x184a622c6270252 0x1842623c123023a)) (q (w 0x4a43034c4981f2 0x3e43034c4b8246 0x1b4427c8786989b 0x183c2818622989f) (w 0x345af8c3098a3 0x2c00386889863 0x4743024c53801a 0x1d246294c558c5e))) (q (q (w 0x304c37d474981f2 0x48409386069827 0x178c08e85de98a7 0x1342fa4c5398a6) (w 0x6843c14c578e42 0x316e0ef81c298b3 0x2a25c1c6431705 0x317607f810506f2)) (q (w 0x317e09f81ef04c5 0x1baa630c5d71035 0x7641314c6381f2 0x319e4ac839498cb) (w 0x193a634c2eb07f9 0x4243274c6b820e 0x191427a864c98db 0x31c613c83ca98df))))))) (q (q (q (q (q (q (w 0x31ce39683130bfd 0x29c263acc230e41 0x2b1c6334a7180a2 0x31643794c678522) (w 0x31de188873098b3 0x1fd2508c2d31421 0x2c6c49b89871762 0x2b1c4ef89590f6a)) (q (w 0x1ed65a5843b0522 0x40a5d8c43b18cd 0x10d422140918122 0x169c18980fc98cf) (w 0x24dc1b7898481fb 0xa441ca4c798522 0x31f60d6848898f7 0x2d86005800716c1))) (q (q (w 0xf2a51aca35094d 0x31fe1c883970556 0x32061aa88311731 0x1bba641c2910f75) (w 0x2d5c2764c8581f2 0x115c4a644ed90c6 0x25360b481f710c7 0x1fd426182e91195)) (q (w 0xe2445d4b578522 0x6e410048bb8056 0x322609d8262990f 0x186a645c0710109) (w 0x13d43b24c8d81f2 0x21415a803a991f 0x1343974c9180fe 0x160c2ff4c938c02)))) (q (q (q (w 0x2d660cd8b588b07 0x1e5a5a8c06716a1 0x30455a4797837a 0x274613b89d0956b) (w 0x22a264ac3ef0a45 0x10bc4d448a984ee 0x26a613a8bca885f 0x2f02247c431091d)) (q (w 0x47c5d24bc18272 0x10c62188490974b 0x2c82248c1710945 0x138464a44a384ee) (w 0x22a615888a89643 0x124239ccb490e71 0xc4c17a449183e6 0xcf613a833c9797))) (q (q (w 0x2de264ac0530b09 0x24cc1e44c97836e 0x4642f043c9883a 0xeec4e549338c0a) (w 0x30ac32043bb8832 0x107458f80f29857 0x253e140894e963f 0x72e24381cb0605)) (q (w 0x2adc5d8818f0f69 0xd541e947b593be 0x26b64d6827e87a7 0xc3e2c4830f0509) (w 0x1352493c695124d 0x14845af84370bae 0x24cc3174bb19416 0x1d6427a87609267))))) (q (q (q (q (w 0x1494176889c9933 0x327616a88809937 0x196a241c15b0905 0x17b264fcc471896) (w 0x4a43084ca1824e 0x48c3394ca38db2 0xa1c3fd4ca58e16 0x329e2bc85328ff7)) (q (w 0x246a356c6ad0969 0x142c653491b80aa 0x77420786ad0b5e 0x14342e584b48a17) (w 0x1c02286c1dd0a12 0x328430945cb89ea 0x214642884269943 0x135a653c12d0c91))) (q (q (w 0x48c3174ca9869a 0x48c3344cab8c72 0x213c0754cad8e02 0x48c2b7484f81de) (w 0x8440834caf8d02 0x32c61d0855c8423 0xd8413a836b0535 0x28860208a208537)) (q (w 0x40a14dc29b1125 0x1a3c13f489382a2 0x32ce07c87788d1f 0x32d633f80f90add) (w 0x59c0ae885d0dcd 0x226265bc15f02b6 0xbfc139827b05d2 0x1ac417f4cb99196)))) (q (q (q (w 0x4ac09485de9977 0x32fe08b80fe997b 0x9fa660c69507f9 0x23c31c4cc386d6) (w 0x199c09186fe811f 0x1804097864c8ccf 0x331605688528dff 0x2312663c2c31149)) (q (w 0x227a664c2cf153a 0x227e0028aad06c2 0xc12556c4e11951 0x13744854ca9807e) (w 0x15841a6887a9997 0x4c4327487b8636 0x22a6454833e999b 0x333e21a8437097d))) (q (q (w 0x2ada4accc6712b1 0xa444608a9702be 0x319e1a585609183 0x11da668c2c31139) (w 0x2dc3534cd38342 0x1a9e5908560816f 0x1edc3fa82d31181 0x73400f818299ab)) (q (w 0x131422482bd106e 0xf441804cd788aa 0x1fd4173860c99b3 0x3742af840499b7) (w 0x4943024405827a 0x291c3274cdd8bc2 0x3144474cdf8ee6 0x120e0b28482911f)))))) (q (q (q (q (q (w 0x33861f186431155 0x338e0ac81631695 0x120a1c7c28f071d 0x2aec3c8448382be) (w 0x66445784d49577 0x8dc41d4ce58a2e 0x1b42673c17302da 0x33a636085e915c2)) (q (w 0x27aa675c2210dad 0x6245064ced88a6 0x28365bf8453088a 0x114c27582370a35) (w 0x1fca677c919121e 0x24dc48547f3913a 0xebc5d3836d06ee 0x33ce12a8abc99e3))) (q (q (w 0xe3267ac8ab07a9 0x10945504cf78552 0x8843164cf9920e 0x316402685c499f7) (w 0x1e0c30187310eaa 0x89611286bc8b8b 0xe5216bc2e705ad 0x178267ec0270046)) (q (w 0x140c38045e1823e 0x13e42f44cff8d7a 0x14fc3e5804d1926 0x340616083cf0b46) (w 0x340e36784f90f01 0x1032682c1170819 0x341e3b1870b0256 0x314c30e8b8d0cc9)))) (q (q (q (w 0x1b3c2818774971b 0x314e09186fa8eeb 0x1c8c37b812b0be1 0x314e62986629a13) (w 0x181266fc3ad19bd 0x10c423a4d0b8236 0x102c2d385b70482 0x90634d87830732)) (q (w 0x1fa223ac8230815 0x193c3b98a470262 0x2d1e2198b469a1b 0x592686cd0d187d) (w 0x212c4538bab00a6 0xff2453c4c305de 0x3fa5d5c27304ea 0x229c17583fd06f2))) (q (q (w 0x223c5d584011692 0x13407e840c914f 0x137c48c40fd8626 0x187409285f69a1f) (w 0x223c67c45f7997a 0x180c0ed85c4997b 0x1df22e2c23f168a 0x343c60f4cf98a06)) (q (w 0x229c0fc81f30d3a 0x171409786d719f2 0x1c2c68687630802 0x33e22e2c25504de) (w 0xdb41fe82ef1386 0x8fc2e286d7197a 0x180a2e2cd0d1756 0x229e3b18b451a0e))))) (q (q (q (q (w 0x30de3988b45186d 0x195a2e2c24f0b89 0x1d1a65ec6690a06 0xbbc6604c5398a6) (w 0x1762660c9c3084a 0x23b463445d985d6 0x166c2ec4c698952 0x140c3624cf985ce)) (q (w 0x17162e28c3e9a0f 0x1c224d6c8311359 0xcd420e45cb8b96 0x34361ac820c987f) (w 0xfd45d38b190a25 0xc341344b1987e2 0x1b02134c3650616 0x1f5a185c7270a06))) (q (q (w 0x2e9c45843658126 0x144c21f84d29163 0x47405987ae9a23 0x13541158d0c8f5f) (w 0x9ba686c51709a6 0x50c2954d1380a2 0x1ddc28186d09a2b 0x346628185e89a2f)) (q (w 0x262a68dcd110719 0x26b460f8b190996 0x193c1f883f5148e 0x33ac12d4d1d8ee6) (w 0x180c2d781e10af2 0x4b40978d050c5a 0xc4407c8673022e 0x33ae3aa87630e62)))) (q (q (q (w 0x4a408a80c10c59 0x169c4538b0300a6 0x27543f78ceb11de 0xb0407c8673111e) (w 0x10043b18cc10f06 0x1d5439883db1a3a 0x17162e287890e16 0x229e3be84f50f1d)) (q (w 0x33ae3be85030dad 0x93c60e45c58b8a 0x17162e28c1d8eaa 0x1d3a4b6c96d0cd5) (w 0x1d2a390c7210622 0x2d74327474b9a0e 0x902682c7730b8a 0x1cc43c182c1095a))) (q (q (w 0xedc31681290eaa 0xd9c1a4424187b6 0x2b42cc822101a2 0x541cb85370dae) (w 0x1e2446c87990502 0x3ec1e783470482 0x13241be87830582 0x1d54398871f0d36)) (q (w 0x167441085af0a8e 0x18b4094840b0b4e 0x9061ed8399076e 0x307c1208cc119d5) (w 0xdcc1fe82dd0e16 0x307468285c50ec6 0xe5414687f88483 0x31bc20e810f199e)))))))) (q (q (q (q (q (q (q (w 0xfbc459824107ee 0x340a16ec2410ffe 0xd263cb8c271a02 0x26b412a834704de) (w 0xd9e09b863b18de 0xd242ccc25504dd 0xaa41c683470c76 0x1ffc1b3841d15fa)) (q (w 0xfbc1f983db05ba 0x9041fb87ff0ff2 0xd261468cd685bb 0xb7412083f71869) (w 0xd9e07c881285bb 0xcd42e2c1470839 0xa3e14787c48c77 0x9fc12d81d91691))) (q (q (w 0x107c2d189890af2 0x68416085bb079e 0x309c40a82271a06 0x5b421a89d8983b) (w 0x16ec37d44358866 0x307468185f70342 0xd244cb841f066e 0x10d44ba828d1312)) (q (w 0xf6c4d68347100a 0xfe41fd825504de 0x1dec12082dd0dca 0x2c0c47785a6983b) (w 0x313c68188190582 0x18aa680c3db18df 0x3041cd8d0589f2 0x10243cc8281072a)))) (q (q (q (w 0x23bc2d085a70b1e 0xc441608129079e 0x313c40a8d031032 0x26b41a383db1a02) (w 0x309c40283fb07f2 0x9043728c1d05ba 0x32ac32048ef8ef6 0x32ae4778c34983b)) (q (w 0xd261a48ccf12e9 0xe44550809309b1 0x25b607c896c9a03 0xc2420685a70b3a) (w 0xf6c4d68349068e 0x15ac65983f907f6 0xb744778cab1846 0xd246594c238482))) (q (q (w 0x15ac3338975066e 0xb743e68cab0482 0x199e6138c2311de 0x308e1ed8c6f18e9) (w 0x31be40981231029 0x48c64c4cab9032 0x308a2e5c7790b96 0x199c47782dd1956)) (q (w 0x7b439942dd984e 0x27405e80ec8ccf 0x2abe557827e91df 0x10dc177899f04aa) (w 0x32664e1842513aa 0xffa58ac0f91629 0x270c21282ef133e 0x289e1398a269957))))) (q (q (q (q (w 0x90416e8c990ef5 0x2c5658a8c269933 0x1dea647cc8f0edd 0xb7616e8c99162a) (w 0x1de258accdd0c71 0x10146724c998246 0xacc5668427145e 0x144c5d387f908b2)) (q (w 0xdb455f4cb389b6 0x32cc26d8d079a36 0x2afa68ec24105ba 0x136c68e8427133e) (w 0x347612082dd1966 0x2c7426a83590fad 0x34744ba8459084e 0x144c5d3855f047e))) (q (q (w 0x347612082dd09b6 0x2b34517810f1869 0x144c5d387f90566 0xdb426d8abf09b6) (w 0x17dc65086fc9a3f 0x43c57982369943 0x3e43b34997932e 0x140c3634af38e96)) (q (w 0x2b344cb8af29a43 0x347c1fd8975055a 0x157c68e8b13163a 0x136c2898199174e) (w 0x30d216ec24105ba 0x2afa4cbc2dd049e 0x26b42134af38ff2 0x9d413984d3186b)))) (q (q (q (w 0x60c09d8b0e9a3b 0x1f4c46880290192 0x2c3e12684270692 0x2c3c68fc9890ef5) (w 0x25d468e8359049e 0x90416e8521086e 0x30a411d4b0f932e 0x129c611811704c6)) (q (w 0x1354213828d072a 0x25d468e8359041a 0x28d41278521086e 0x2c3c616899707ee) (w 0x309c11f824105ba 0x129e61a8d008477 0xb041268d130105 0x20646818813189e))) (q (q (w 0x309c4b685a10b1e 0x132c1278d1f18ea 0xb741ed84a7068e 0xfec1fb84e1047e) (w 0x10e4120899712ea 0xa4555423b8476 0x109414689c1072a 0x16860a58c3e894f)) (q (w 0x5cc0b684391761 0x8343eb8b3882e7 0x9fc253877a92db 0x265c1fd83f902e6) (w 0x90416e823b049a 0x124c57f889882e7 0x9fc1b6838c8477 0x109c1778459087e)))))) (q (q (q (q (q (w 0x8ac5af8a0b123e 0x2e9c28981991a1a 0xb740b984db0abe 0x1fe20b9c241047e) (w 0xfdc40c42dd875a 0xd9a4cbc2410dca 0x2ca4224436784aa 0xadc155898903b2)) (q (w 0x10d43cd89750e72 0x340c40281a10582 0x9041b3826f0ef6 0x22e215bc6e502e6) (w 0x16dc2394367968e 0xd9c15b8c269417 0x5cc12086e507f6 0xd9e3ff82dc856f))) (q (q (w 0x14bc0ab815508ed 0x542c380fb0ab6 0x16dc3cc896f04ca 0x236420485a71042) (w 0x313c21d82c10622 0xa7c3bd8d03100a 0x13241ed837d0796 0x256200ac3730732)) (q (w 0x10cc4188c8f070a 0xadc0b980150f56 0x90437283fb07ee 0x28ac3bd4015932e) (w 0x323a07dc3730796 0x3ec3d584371386 0xfec1fb8173002a 0x5661382410dca)))) (q (q (q (w 0x2afa07dc22704b5 0x136c0b983af06e6 0x25d20aac241002a 0x9040aa81578ffe) (w 0x560b980150766 0x55631c8d0b0c5d 0x1bca0b9c1e10c05 0x8843684241802a)) (q (w 0x140c35e429f8c4e 0xff413d84a8856f 0x10265d583730796 0x2be2297c3131259) (w 0x5a4431455b9752 0x23665d38c6890c7 0xbd41e780470001 0x10342d388210b3a))) (q (q (w 0x19442f182c10626 0x902000c66b0cba 0x10d413f404784a2 0x19461f883f513a2) (w 0x2c418685570509 0x214c17a82f90a6a 0x16bc2d385551042 0x14430783a30816)) (q (w 0x102a186c6c90cf2 0x169c1e782f504d2 0x15442a5859f0b1e 0xd1c49d42698a9a) (w 0x10221d1c391072a 0xdcc1db83fd05d6 0x193c3288c1f11b2 0x14d64538409808e))))) (q (q (q (q (w 0x2e9c52388b30d65 0x1d622a6c3f5075e 0x94c12045579a42 0xe8c2aa8cc48ca3) (w 0x1fb402885a30732 0x17a21d1ccbd079e 0x155451180010faa 0x314426385af17e6)) (q (w 0xe641db850f0816 0xd1c48384d909a6 0x1dd416080fd0746 0x9bc3988557084e) (w 0x2eac541801507b6 0xff417782eb04f6 0x193c29a82410a9a 0x194420484270d2a))) (q (q (w 0x48c15b4001808e 0x42ab8cad197a 0x1a5432785350a9a 0x1d543288409084e) (w 0xade1d8841c8003 0x41d1c24b0481 0x1026188877e8003 0x2e9c265898b148d)) (q (w 0xfd41d78b19135a 0x5f457644c787e2 0x136448087ce8a6b 0x2be40048a908a9b) (w 0x30a22d1cb5f12c2 0x5a411b865181ba 0x346c28d84cd0b46 0xe441c6843f04a6)))) (q (q (q (w 0x193c02386f311fe 0x2b22266cc1f002a 0x1b0430b8129135e 0x168e39186f70e56) (w 0xbe417b82c10811 0x169c4108c330813 0x45c14087630816 0x168c0648c5d072e)) (q (w 0x1fac0e046b38732 0x1e5c51187630812 0xec22488cd0502 0x6cc0da81690306) (w 0x135c122850f033e 0x1acc004820b00e2 0xf6c13785a304a6 0xedc1cc88ff098e))) (q (q (w 0x19ca359c43313ce 0x102c2d7855510a6 0x168c62e81170ec6 0xe5c05680c704de) (w 0xedc3598005052e 0x2eac47f84cd0732 0x307c26380470de6 0xf6c00a80010c9e)) (q (w 0x2d7c5cf8394899b 0x144c0cc8517087e 0x1dfc3d786248d67 0x16ec3ad866b0d9e) (w 0xe641db85a30b77 0x94c0cf81a50d66 0x107c0af824504de 0x145c0b782368d67))))))) (q (q (q (q (q (q (w 0x30c12281b30332 0x16ea395c003138a 0x168c1228253033e 0x9bc3958399076e) (w 0xd6426884cb0d66 0x107c37984cd068e 0x193c60f84c7008e 0x13361ed80150002)) (q (w 0x1f3c1ac815b0489 0x86412d454d8a9a 0x32944bf87050da2 0x164c2bc853f0386) (w 0x10c0ec80450812 0x153400581a50376 0x2aac487844d0502 0xbbc129876313c2))) (q (q (w 0x131c37987311506 0x1536137827b07b6 0xc14b8a970895 0x144572454d8a9a) (w 0x2a34332861d03ba 0x16ee37e86c70eba 0x189c359c0b310a5 0x1022395c6d10cda)) (q (w 0x45c02285bb08ea 0x90c3e78c5d0086 0xa041c284d90416 0x9bc2d182531556) (w 0x11d61db83991506 0x199430e811b0b75 0x76446645bb8dfa 0x2b44226801f0d5a)))) (q (q (q (w 0x1cac18884430896 0x54420585af0aaa 0x317408b82530b76 0x1414b826f0b46) (w 0x2a0c26383db08ea 0x1bcc2a683b70732 0x11c266869507fa 0x193c00a8c1f098e)) (q (w 0xe8c3aa800105ae 0x7e090852e8003 0x33aa023c2a90a55 0xb9c0d440018002) (w 0xdcc483415185de 0x9f41fe41a986da 0x125c423427b84f6 0x2b744d4851b0282))) (q (q (w 0x2e9c459845d0fd2 0x87c2ac8b0085af 0x1eb44a4857104b6 0x6b467f81c105b2) (w 0x9143cb8a23033e 0xebc1fa81170282 0x12ac0db824488eb 0x144c1c684cb125e)) (q (w 0x11d429582b30552 0x94c13784c707ea 0xebc5d38a4705ae 0x4120825107e2) (w 0x101402342d78c9e 0x133c448855b071a 0x2e9c523825305ae 0x460f8241075e))))) (q (q (q (q (w 0x11e120824b0c9e 0xb5e37485030d75 0x1eb40e080510ecd 0x3fc08b825b0ae2) (w 0x33fc10f82150616 0x14fc02881c0880b 0x312c20585af0ece 0xe641db830b0aae)) (q (w 0x137c67f84050a2e 0x94c22f819f16f2 0x12fc24e848703b2 0xbac13d83db0bb2) (w 0x54413782e705de 0x5ec368427b87fa 0x132c45844058eee 0x8845fb4475920e))) (q (q (w 0x11d44a4449d8252 0x1b5c24e862d076e 0x1e24398870b0ec6 0x307c32783db04f6) (w 0x9040a8826f05ce 0x2eac66081a907fa 0x61d18001008e 0xddc47f819916ed)) (q (w 0x5433e404786da 0x54651584a6802b 0xcd4120c1370839 0xe8e0f087a684f7) (w 0x15142b944758096 0x9440a8827e894f 0x270c4cf83f3086e 0x5400084251956)))) (q (q (q (w 0x1f54147862a898f 0x1ccc0fc82690306 0x14407e860101ee 0x1d4c3c086710582) (w 0x112440c84f90eda 0x13241be825308aa 0x9441378805051a 0x302c5fb40f787b6)) (q (w 0x13e43c3867103ba 0x201407b8253102e 0x25d41fb83fb07b6 0x9bc00086e50ffe) (w 0xc3207bc01504a2 0xcdc32b8349076a 0x1ffc4ba837d04a6 0x3f42f486d50876))) (q (q (w 0xfdc363825104de 0x143453840fd87b6 0x94c36886570622 0x1b1c36782c101fa) (w 0x3dc36286c10daa 0x541fb825104de 0x3de3bd80010dca 0x3dc12881510ef5)) (q (w 0x1b9400a87ff12ea 0xae404040f78002 0x1d84091867081fb 0x1b1c091865682a3) (w 0x94c0a884f904d3 0x1b941fb801501ee 0x5412588150002 0x8ee3ff823a81ef)))))) (q (q (q (q (q (w 0x11a186c3af1965 0x136c00a8abf06e6 0x11e00080f7061a 0x136c19bc1a9157d) (w 0xd26513800101ee 0xd22266cb5f18c1 0xc3402383b71a0e 0x11e00080f709b6)) (q (w 0x2c742678633123d 0x136c00a83af0a26 0x3dc0238a01098e 0x289c19b430d8002) (w 0x11c26384db061a 0x54125800101ee 0x33943288acc808f 0x144c22c86df084e))) (q (q (w 0xc3626d87ff13ce 0x11ec5af82070489 0x231c1868a010936 0x1ffc4ba84db07f6) (w 0x3dc023891f0496 0x247a000c001002a 0x1784317401585de 0x241c0d48528808f)) (q (w 0x13fc3c540f78002 0x13cc36a41a989f2 0x261a186c1a90da6 0x1e3219bca4716ba) (w 0x22ac07b434984ba 0x131e40088f481ef 0x2de5be80b70cad 0xc9c14e8ccf198d)))) (q (q (q (w 0x2e4c35d429d875e 0x14be21988b28a53 0x153631884df1841 0x146c26f81911861) (w 0x2b7422e81b90a26 0x130a2abcba71352 0x135a2acc4970b36 0x13741b68517115e)) (q (w 0x1fe445285568ae7 0xf8431884330a5e 0x14be26d83ef07e6 0x2e9c289845d0ff1) (w 0x14be26d852f075e 0x2f1414e88ab0fe1 0x12dc497429d9352 0x251c3274557865a))) (q (q (w 0x168e16187f48b37 0x230209fc13f0c95 0x1fd418f805513ce 0x92c37745bb9106) (w 0x2a4c3a885d981f2 0x31c2ec8a928bc3 0x17663a08751113e 0x279c0ba8a97156d)) (q (w 0xa443b582c3059e 0x7740eb826e8c67 0x114c3c2853b03b2 0xc240ba847f089a) (w 0x112c224811b0442 0x1c1c5498629060a 0x31c06180230052 0xc319889f0bb2))))) (q (q (q (q (w 0x2b0c3a082910352 0x17fc05983a28bb3 0x2aac536805d1526 0x4a4110878502ea) (w 0x18a42f382c5008a 0x279c3af8c830f72 0x1dac1d783a9076e 0x2b0c3a082910352)) (q (w 0x94464246338bb2 0xb4c3a881751556 0xa4431985d91182 0x19ba328cac30e82) (w 0xa44555865104aa 0x18cc46082d302ea 0xb443a08ac30bb2 0x1d0456186331182))) (q (q (w 0x93455546338bb2 0x279c162865182ea 0x1ba6148876b1182 0x1c1c37482d30ca1) (w 0xa440d485d90c66 0x17822eccac30e82 0x1d042ec888300be 0x32447045e19586)) (q (w 0x18ce1d483b706c2 0xd145d2821f1769 0x9e448c80ad0192 0x18cc4c28c79072a) (w 0x2a4c2ff85e10e0e 0x296c02f80550d6a 0x1fd414880030012 0xdec56185d91106)))) (q (q (q (w 0x23021a2c7410352 0x25040e1437b99fa 0x19c35a81df0d5a 0x14fc2aa87d50cde) (w 0x17fc09385d30b5e 0x32ec314831f0f0a 0xea41db89e70ebe 0x6a43b58399075e)) (q (w 0x1143fa83090522 0x1d0456185d91106 0x4840bb88328ba7 0x1e143af88d103be) (w 0x5d465d85611992 0x1ad455e8a930696 0x296c02f83450bfe 0x33f41bd80ad0b76))) (q (q (w 0x1142e98937072a 0xa442ec87f51106 0x2b0c3a081a90ed6 0x14cc2a087a6868b) (w 0x1440ee8c0b03ba 0x17442aa88528b77 0x174e2b484b5043a 0x1442ff8b6303be)) (q (w 0x1d7a2ecc3450e5a 0x17861848311083a 0x178463280510ba5 0xd1439685d9028a) (w 0x30043c289f3089a 0x2b0c3a083b70466 0x5e407a45d38352 0x1c6c3b481d90ad2)))))))))) (q (q (q (q (q (w 0xd1439680510d26 0x113412586ef04c6 0x174c08b85e113e6 0x30043c2824f1526) (w 0x6a41db8ac30466 0x3d63a083450e5a 0x3d40bcc24d04dd 0x86c2aa895681eb)) (q (w 0x784570853b0ba2 0x192c09c85ff16c6 0x1e1422682551526 0x1cb45618c010a36) (w 0x6a43a083b7068a 0x174e08b80f50e0e 0xd2c13f84850f19 0x1d441ca8391051a))) (q (q (w 0xedc561876b01f2 0x1bba242c1a90e82 0x4b4549848504a2 0x174c06e80e10c96) (w 0xbdc5f8859281c3 0x1d7c140831303b6 0x4d41ca85ff0b06 0xd1439680c10266)) (q (w 0x1c1c0d48741076e 0x96a099c11701ea 0x15063d384858a82 0x144424b8b1103b2) (w 0x2dfc10b821f02ea 0x16ec3c289191802 0x1ad40998a9300a2 0x2b0c3b5896101c2)))) (q (q (q (w 0x1d041db83450e5a 0x45c07a87070352 0x3d64a782f681c3 0x2464600821709dd) (w 0x13be1f089ce8267 0x1dac20c841d0ff2 0x261c1f6864a8b07 0x2b0c0d483b70f1a)) (q (w 0x25d432545d38e82 0x174e3c6876b0ba6 0x174c07081050c95 0xcde1f1833681c3) (w 0x1e7c17b45d38ed6 0x24644d5858f06de 0x11d44ab87850aa2 0x50418485ff0096))) (q (q (w 0x1dac2e98419082e 0x2cc1a2872d1586 0x384314811b0442 0x192c3a081a9075e) (w 0x2464273878c8c67 0x131417689e704fe 0x114c0ec87331622 0x2e943c287a70bfe)) (q (w 0x6a43b585bb00a2 0xd143968ac30e82 0x18a408d82210166 0x1ec082465181c2) (w 0x11ec0be81d70c96 0x33bc2758175046e 0x9fc48c8c0106ee 0x2c4426282ed13ce))))) (q (q (q (w 0x1dac229866703da 0x38412c87410352 0x2b0c549865104de 0x26c083864a80f7) (w 0x103c2d7854701a2 0x2cc3b583990f36 0x384314811b0442 0x75e1cf8cb082fb)) (q (w 0x344027808b1099 0x16bc2aa85470faa 0x254a027c0b3081e 0x11ee171839f0742) (w 0x18cc3af869303ad 0x1da438d80e10c52 0x25bc17088ea83af 0x169c2d48821107e))) (w 0x2e18622 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1094496220117393614),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(10,1139547611231658189),(15,3579082724901046706193),(23,1121530463943221474),(28,1049431081818857606),(35,711654512695713825),(39,1115169304108027223217451987952672788816584729),(54,927837191354318991),(55,9335146994218279608473),(61,73148904128977056442097719),(65,12322934001327489499150),(71,864776900026572833),(72,990890335050899603),(75,1099011914909302969),(90,86441406191725022686732313),(91,117658348617751),(93,716156463526002742),(112,133051175551031),(122,100953275899579284265820174),(123,569521335145023207765188395208),(125,11807033183448947097632),(126,8006823787224095662222),(153,76171514204273961841918163),(159,1089977223501455474),(168,9150593953745940783137),(170,864778000343957537),(171,139103053611165),(172,91819019944070),(173,94018043199622),(174,98416089710726),(175,124804368777350),(176,14362001472),(177,92918531571846),(178,95117554827398),(179,99515601338502),(185,1134986278518399025),(186,16242262243),(188,1581102),(190,4908880453231334467040869869871135),(192,1040455772629491847),(193,95668787273862),(194,1121530461661241528),(195,126455515504774),(204,136905573990569),(209,8670987641972487217325),(212,16644980791),(215,837765199746654346),(216,1053944579064430763),(217,1053937981860438154),(226,14206428078128464511811598),(229,71335294263840300300902575),(235,73144218345196023487848479),(257,1080969475564880016),(258,133605428519127),(262,102266662445202),(264,120958427226269),(273,96718529974000387191210001),(274,1116998270905221177),(275,136349642924089),(282,1121530463137374361),(284,136352328261784),(285,9335169526511544615112),(286,11806208971939372072977),(288,1013428677374107793),(291,6711361570),(292,14362820694),(302,139104932995265),(304,12953460790),(308,1008893182312103969),(311,1425454),(312,14499591248083033849922),(317,1013428676904345745),(321,7600923336362504347663),(322,12027736550504451858438),(325,1085481323139809415),(327,8412683683695116361863),(333,599232500292500697545736077446),(334,75264524628598618926473392),(335,1080947480969355321),(343,109412682498185),(347,1013428127618302105),(363,15436562490),(366,9335079445721964552407),(368,58658797659346088049817303309439574088),(389,15436726350),(390,2031858),(391,1010189902838475293044974428166),(411,73148535509391543813988509),(414,1008923428546789520),(416,1080987069898670224),(417,9335174030106943537182),(418,133054799429687),(420,1121529364297031794),(431,1089991520709853330),(434,102266997989527),(435,1139534415615697111),(445,8523368657784717566090),(455,7969961829224621981831),(461,9150301215920327696438),(465,279794095989244148338743451662),(466,2434136767347830231678982132613144),(476,9187564041576979857568),(477,8892357587952867737753),(478,1121521666105114777),(484,74961702814824861019668632),(489,1094495670428688586),(512,1135030266232520860),(513,12987016787981636993041),(514,1080990361922691111),(516,827016490425324027076103684110),(529,130307833077937),(531,15705358563),(532,16242229475),(533,623993417178057513059625566343),(534,1013428677374484683),(535,540489686490611746),(536,61579966644258),(538,15504023726),(542,1621361843598065703),(547,616564265785070719723181252782),(552,1621361843598311496),(562,1117024664621465768),(563,1080992019110232232),(564,1117020816129196200),(565,1117024664621220008),(569,13355929156955920621615),(570,279798327561762279809043578897),(573,19940630979418775673749061966395621401),(577,9298240006262598221958),(578,160949132097932087276167421966),(583,4021867640762111950914),(584,1121528812594897041),(590,279803768724178326555627741209),(593,1085491218744606873),(595,2629913),(596,623997044324487282064988283088),(597,1135039063399170220),(599,1089970077414260850),(605,1085492868750647441),(611,76473745663681218024734920),(614,76473745663674068514472104),(615,1121529913650340019),(630,9150688575523980214422),(631,76473487328188397346496713),(632,1135043461982617780),(645,299615645240530850851462701088),(646,36574175408367542557073440),(648,1089996466230231208),(659,9335151508813963296971),(660,4665414770292676692496625774747680),(661,9187505493131415257245),(662,936862532081139847),(663,9335174031211086225629),(664,11142315338119445266446),(665,11806425149669892284448),(666,1121523314097250473),(667,1842008533760098310),(668,27448344610),(669,34155991687204313848217632),(670,3514655),(671,3547439),(672,160949132097932087276167487502),(673,3514641),(674,3449113),(675,3547417),(676,1139543212648366256),(677,3383583),(678,5050921699085469258634026959601832),(681,1121530462063755417),(682,3547423),(683,596758131924656327539518218446),(684,1085496716772851885),(685,7969961829223145652376),(686,3689727158896883679266),(687,1139547611231617208),(688,1026944424327389391),(690,19647110820272602746191886),(692,34155991687194967395319822),(693,1008893184392781883),(694,1139543212648333488),(695,711649014735487006),(697,616567589962094740832135741592),(700,3547457),(701,14942313105852063088706),(702,9335174029561080512725),(703,1035908187906162790),(704,1008926173902405691),(705,76473487328185648567025778),(706,85771705991302),(709,1508768004824694864),(711,3481935),(712,3514703),(714,8412728729038447321295),(715,1094504467595583690),(716,1302574),(717,136905506914460),(718,3383643),(719,3416411),(720,1013428676904624273),(721,8523382168583667310797),(722,1116972981198831736),(725,279807093454708262015361998880),(726,9298244509318241714379),(728,837768498281513018),(731,3383659),(732,2973999),(733,34155069282441135797829663),(736,1035914782559658043),(738,1013428677374058641),(739,1139547609419415733),(741,9150621011632421322785),(742,62871522110316105037971601),(743,1094495120471548054),(745,73148535495878545505493106),(746,133605361377485),(747,1026919683100868776),(748,4908699685273573723696596567457823),(749,3416427),(750,1040445877024571527),(752,73147981800763527722049615),(754,139104530170069),(755,9187564043225576104141),(757,837748701635272720),(761,963817603619627039),(763,1008889889078911009),(766,1080977169931051089),(773,684627416971264024),(774,70730683825120790760251596),(792,9003105606939157643476),(793,8929237504268106653727),(795,119859250954271),(797,1013428676904296593),(798,1292559484488859662),(799,1135026965348335772),(808,8928737577770762493983),(809,139104395952333),(810,9335137983717805637662),(826,1058460275534569670),(827,1026942225639629000),(829,80273610948662),(830,1523770),(831,837749804301860922),(832,864771402066083904),(834,927840490828922958),(835,14362001466),(836,981864992377716826),(837,1008886590141939808),(838,7822338331537795268742),(839,626472622171585122908642083016),(840,16107659376),(842,133605831188693),(844,133605831123122),(846,138550546104488),(848,1121528812326559913),(851,9335147001365910921423),(852,76473745663674071132086487),(853,1026942225236975816),(855,1026942225304133832),(856,1085492868750647503),(857,86441110935733452277014553),(859,133605428519059),(865,1884374),(879,9335174031210213474461),(882,2031772),(883,9298276039463032750258),(892,116010960453811),(895,1116981228945211408),(912,8855419053355559501905),(921,1085494517279621265),(922,1013430876330533009),(923,1103507265045233832),(924,1085489020795486384),(925,16242229462),(928,16242098231),(929,2031830),(930,2064598),(932,8043591158639565955103),(933,15436824666),(954,15705358442),(956,136354878177310),(957,2031846),(968,1094495120471548102),(969,8264925050529462878257),(970,200118431989836),(971,1080969473349263407),(972,12322934001327489499206),(973,125359158403281),(974,113813011112078),(976,1035947773545725983),(977,6420237140058287759494),(978,1589806406348177440),(979,19647110820264355939139598),(980,1094503917638443206),(981,1026940026482163865),(982,3383599),(984,8855148803293056737310),(985,1058466323519676623),(986,74962330121229603585056975),(987,972895730972352647),(988,1026940026280878283),(989,8412692695292820635790),(990,139102986543307),(991,1026937277300465809),(992,990879889489076371),(993,8412670174545636294795),(994,8412683683694915035271),(995,9187573047126564462797),(996,2031703),(997,11142315338119512449038),(998,1008911880251637793),(999,1094477525801844870),(1000,109962371203209),(1001,118211527385238),(1002,10551974489564368805902),(1003,102266997989522),(1004,1139543212648366288),(1005,8523422700980246069390),(1006,1121529912375124149),(1007,1139547611231568050),(1008,1013424278857834649),(1009,1089990971155439762),(1010,3514721),(1011,2892097),(1012,1085491219751575712),(1015,138548264124550),(1016,1085491220020134095),(1017,76472970819351034407256224),(1018,1040449725382910154),(1019,9335079445721024561305),(1020,1139536065151606984),(1021,76472970792329436978602183),(1022,139102919450829),(1023,2072805),(1025,1013428677710078112),(1026,16644685902),(1027,14362869824),(1028,14362591262),(1029,7674750846159474008206),(1030,1139536064883155144),(1031,1117015865775882297),(1032,15101272217),(1033,16644292638),(1034,16644571200),(1036,16644833376),(1037,1139547611231699122),(1038,1094504467595583658),(1039,139103322202322),(1040,3383631),(1041,2892111),(1042,1135013220848631854),(1043,1139547611231748312),(1044,2744607),(1045,1139543210634641553),(1046,62871780463815627174445190),(1047,995408229000396939),(1048,16309330130),(1049,14508844000472858901004302),(1050,972895731307430035),(1051,132505111175335),(1052,16913317975),(1053,16711983288),(1054,132505715417264),(1055,3481969),(1056,1135039063399211180),(1057,1080987070167130256),(1058,6494024117452704669832),(1060,1035947767102824487),(1061,1135037413930401964),(1062,450396248902615046),(1063,455612715245090992391564951686),(1064,1035952723563528399),(1065,10551893420373096783894),(1066,9150639005139001606187),(1067,1085485721589465289),(1068,1058466322848465038),(1069,129207784038539),(1070,1139543212648317098),(1071,1139544862318485724),(1072,9335079442422691348680),(1073,9298244509318174343337),(1074,139102919475357),(1075,139102986346675),(1076,896345061117755271947678605359),(1077,1121528813870399654),(1078,8855450584058294812829),(1079,16980344941),(1080,1085497268072218825),(1081,9335174022963339559112),(1082,1080959577744744497),(1083,102266662445195),(1084,1040445877025054862),(1085,73450656270314461604733078),(1086,972895730905194646),(1087,1013428127551529110),(1088,133605361377482),(1089,1040449725315760270),(1090,8412728729038447386839),(1091,118211594215559),(1092,1026942225639637192),(1093,8412710711340798976150),(1094,936862535503962271),(1095,1094493471136538771),(1097,554663635604190547126873391248),(1098,14698561741),(1099,1049462423001170121),(1100,74962293209726508034818248),(1101,139103523512529),(1102,1026944424662982860),(1104,1013430876397363357),(1105,8523422703179806687382),(1106,1121521666642092236),(1108,623997044361407779714067169424),(1109,1026944424931451080),(1110,1013430876934234263),(1112,9187577558973267247304),(1113,1085492869623087313),(1114,123709555318944),(1115,123709823721632),(1116,9335137998015148269772),(1117,119310837670039),(1118,932333094467453067),(1119,139103993290957),(1120,8523368657784717525126),(1121,133605831172309),(1122,1058466322915647686),(1124,783705503623798799),(1125,8634058125577939419334),(1127,1013430876196315281),(1128,127007620407462),(1129,1099011915513651410),(1130,1121520016703504534),(1131,9298244509318241714380),(1133,1121515067826962569),(1134,1121528813870252208),(1135,1026944424662892697),(1136,1040449725517127830),(1137,1139539913509396685),(1138,9187573055923462873301),(1139,1589814654229102662),(1140,29319698112943136233275424),(1141,13577312604388730871887),(1142,9187573055923462799573),(1143,65289927079803932852248712),(1144,810742502202261534),(1145,990878239953158289),(1147,8966158070098450620623),(1148,1139544861445939400),(1149,9187577559523492823249),(1150,1914091971287842864),(1152,118761685926023),(1153,114363102478471),(1154,67707520608741791562473503),(1155,8486475169637500305608),(1156,111225344855148633803726895),(1157,616567892894588977933727752392),(1158,1121520017039089872),(1159,1121523315976634537),(1160,75264598474127207284015278),(1161,73450914556265487358607560),(1162,8560329705974331457736),(1163,1121530462734917785),(1164,1121530463808970968),(1165,1058460275534078091),(1166,1121529913046376658),(1167,139104933011692),(1168,1139547611231781084),(1169,1139544312226996437),(1170,864790096045736000),(1171,9298276039463033086162),(1172,123708816728209),(1173,29319845686895725909377038),(1175,8707921672962785788108),(1176,1139544312227045589),(1177,711654513233231905),(1178,76473745654662473629475025),(1179,1040450275608510671),(1180,1121528814205984976),(1182,11806208971389683367961),(1183,9187573052624927908041),(1184,127006881423399),(1185,127000640020519),(1186,139102986576077),(1187,139104933011676),(1188,9298240006267967611082),(1189,76171292834334579537576138),(1190,9298244509318174482601),(1192,91819019985034),(1194,76473450479738995181469900),(1195,10551893412126692392977),(1196,9150666051479267909830),(1197,129207382008015),(1198,14765744203),(1199,9335079442423026983112),(1200,1121523315305160857),(1201,118211594018951),(1202,16980541533),(1203,1062978719844114637),(1204,16980475997),(1205,1121523315976560841),(1206,534846318626551399663375892616),(1207,827042477460455760500823244872),(1208,139104396075228),(1209,972895731106177177),(1210,1139536064882999453),(1211,97318457368710),(1212,1067478470241165512),(1213,2744641),(1214,70427898814747242860322966),(1216,990909030171148445),(1217,34155991763778151360233489),(1218,8929206035155875692742),(1219,8929264583050610270409),(1220,1085494518957662409),(1221,1121523315976626377),(1222,1040450275608436886),(1223,990909026748571801),(1224,8966203116541158547657),(1225,9335137998014275797193),(1226,75264044968212307621019794),(1228,1085495067505336465),(1229,623996742166823858302160109778),(1230,10738704477),(1231,1139544311555875029),(1232,1044962121573015718),(1233,1139544311555596466),(1234,1085496717980950733),(1235,9298240006267967594698),(1237,8892357587952868196564),(1240,623996742166823858300951838766),(1241,1139536064748863688),(1242,76473081513329574886957255),(1243,139102919065757),(1244,14698496093),(1245,10604142622),(1246,720663361621205127),(1247,720663361822531719),(1248,127008761258150),(1249,73450951463264434129682638),(1250,1040450275608019079),(1251,9335137988668561154249),(1252,1139544311555645621),(1253,8892357587952868163744),(1254,8892357587952868188320),(1255,1089990971021205705),(1257,1026942225773822109),(1258,1040450275608092807),(1259,8966090515553747280019),(1260,1044962122310992040),(1261,1139544862318362829),(1262,1121523315238314134),(1263,1044962122311327951),(1264,9187523510829668040878),(1265,1085496717980852429),(1266,1139547611030438069),(1267,1121521666105204940),(1268,1094503917571063974),(1269,8560329705974532849870),(1270,76171514204269013838307544),(1271,623997044361412295409798979800),(1272,9335110972568556437704),(1273,1121523865061171353),(1274,139102986543277),(1275,101716503879814),(1276,139104932823221),(1277,139103993299149),(1278,9335174030111171870889),(1279,7084346957107501006992),(1280,1139547611231772898),(1281,14765236257),(1282,972895731106570441),(1283,8670996651920655474888),(1284,8670987639222433071242),(1285,15237497052474294886447),(1286,76171514199766513923932334),(1287,139104932765853),(1288,1058459725174284427),(1289,1103507267192979656),(1290,1121530463943221479),(1291,139104932954293),(1292,8966104026902922125513),(1293,9298240006267967594703),(1294,1026941125121343645),(1295,8929206035155875651785),(1296,114363102224523),(1297,927828394320977935),(1298,95668787273871),(1299,1008927827197239452),(1300,1094503917638443174),(1301,1094503917571219657),(1302,76473745668182069678473425),(1303,9335174022963675136160),(1304,2974031),(1305,72846340947973834312122568),(1307,614091710584585833374241325254),(1308,116009685147786),(1309,16644694215),(1310,1013428126947156118),(1311,1094503917571096746),(1312,579421832554398342737652990090),(1313,8412683685340961161351),(1314,981843547941068854),(1315,1026944424931295389),(1316,98967590600758),(1317,102260688732191),(1318,16376365110),(1319,1044962120431968431),(1320,133605831155925),(1321,119857371111478),(1322,1094503917571219669),(1323,11744493598),(1324,120960372654134),(1325,932356186829086859),(1326,981904030141407378),(1327,102265185329206),(1328,119850727292959),(1329,119859250118687),(1330,12952453150),(1331,4295409694),(1332,53329938096145),(1333,1044962122311000233),(1335,70730204160228680669446282),(1337,1085495068646301872),(1338,123709890469942),(1339,7674741838960152158350),(1340,8597119583838906024081),(1341,139102986313901),(1342,932325396946477110),(1343,995415378779332754),(1344,601709892008019875145216278732),(1345,1121529913046163637),(1346,5866708692315268587574),(1347,8523422699330979070151),(1348,76473081513328474905501895),(1349,986406529451745431),(1351,968388282986668167),(1353,16241639454),(1354,1085481323207401670),(1355,972895730300936330),(1356,67707778714526292569571424),(1357,98416425255046),(1358,1026941125591122120),(1359,1094498968695120058),(1360,1094498968359354514),(1361,8486470663288824971407),(1362,1094498968963571890),(1363,1094498968963571893),(1364,8966135553749580988562),(1365,1040455772025503878),(1366,1139544310817661106),(1367,571997215260460432664879808646),(1368,1040450824424702118),(1369,1026941125993840790),(1370,968361341193633816),(1371,1040455773166624934),(1372,1026941125456904334),(1373,601708682971479263127449272524),(1374,8523413693780991524998),(1375,9335151502766045298844),(1376,8855274904080005603375),(1377,1982694),(1378,72543814313632103021019278),(1379,125908511481958),(1380,96718234826095207838384153),(1381,1044962121573064870),(1382,128107534688406),(1383,139104395944141),(1384,127008760782983),(1385,117657945956491),(1386,1035951066040360999),(1387,8412728726288862544029),(1388,1040450824827379878),(1389,76473081513331774044364999),(1390,1121528814205796553),(1391,129207784546474),(1393,932325396946477086),(1394,160949132097932079029763121166),(1395,1085496717980573866),(1396,14631485530),(1397,1139539913509134509),(1399,8892375604000980631728),(1400,12322906976431257542670),(1401,626471412766109624468814495900),(1402,73450730012249808406995078),(1403,99516541018265),(1405,1121523315976298665),(1406,1026944424327389329),(1407,1139540463399346376),(1408,1121514518809747640),(1409,12987016787981905813536),(1410,1013431425616298014),(1411,1094498969366208720),(1412,65289410570967669760229521),(1413,65289410719586457463455889),(1414,65894353330339971014918343),(1416,1121528814205984944),(1417,1139547611231772903),(1418,864776900563828769),(1419,1139547609419653289),(1421,1117024664621293736),(1422,8597218685024632193230),(1423,4564077006535383658608659358941318),(1424,139104530211029),(1425,8892344068353730928655),(1426,9187347845151808798750),(1427,1058472916629209118),(1429,8634058125027780444298),(1430,75263159357832243644145800),(1431,1058471271456170126),(1432,1080977166776803382),(1433,869293696008462390),(1434,68917073743778261719703712),(1435,8412728725739174199456),(1437,927828388281180175),(1438,139103053766710),(1439,123709823377565),(1440,1013430876397363345),(1441,1008925627905581208),(1442,1135020365459497041),(1444,16175112368),(1445,9150666051479267508390),(1446,8707921672960638042284),(1447,8265069165717538734161),(1448,932341339932188702),(1449,1116991675178483832),(1450,13355924648408021327914),(1451,596757829619378413292138127536),(1452,128103306305670),(1453,139104395952301),(1454,8412728729038313152669),(1455,124806650757288),(1456,1026919682631073959),(1457,8929151952371149840465),(1458,1099011914909573335),(1459,1094495120471548039),(1460,129207314825355),(1461,8412710711340798935190),(1462,1139547611231748280),(1463,136903225057464),(1464,8855148803289835233310),(1465,1040418382992457758),(1466,1013431426891317272),(1469,119857236893727),(1471,9187564043226314031272),(1472,1053944571010342955),(1473,98967590600860),(1474,1008905284121591904),(1475,102265185861723),(1476,100953939941839588544659470),(1477,139103322218696),(1478,1008893188151312417),(1479,1035926881885814886),(1480,255032272593907155633241767950),(1482,24181431311148993462222862),(1483,1085495067438088337),(1484,1094500068475199638),(1485,1094495120404390089),(1486,7969961829223145488518),(1488,1008926169741352991),(1489,23878056036510077672480790),(1490,2398328957001978265617),(1491,16711983320),(1493,1135030266232520905),(1494,1040445877024596103),(1495,8560329705971848167591),(1497,1121530463808970936),(1499,9187573052624927580329),(1500,1139539912234213546),(1501,1085496716705767594),(1502,1013428677307007121),(1503,8412728726285708402833),(1504,1026944420635943057),(1505,8966135553199758000274),(1507,87971467567251),(1508,8412728728488490205391),(1509,12322861933837510909966),(1510,1026944424863801489),(1511,1139547611231772845),(1512,71032804635591001771688075),(1513,9335079445721628868768),(1514,9335174031210213810393),(1515,1121529912375025817),(1516,15385071005063971299375),(1517,9187505493132220924064),(1518,9335079445721964486801),(1519,11142189231282564972561),(1520,1278039),(1521,1121524407836917814),(1522,8670996659617572389034),(1523,75264635291046463315312792),(1524,1121528812259319953),(1525,1139547609419391129),(1526,76473229087284912872612040),(1527,9335137994165783691421),(1530,1062978719373934731),(1532,138550948093983),(1533,138553096355871),(1534,138553095315487),(1535,981890284366577728),(1536,1121528813870317752),(1537,1531958),(1538,1135020358949396495),(1539,1117012566838542367),(1540,76473708770181522511954040),(1541,23878388113937700028153887),(1542,1085494517749383337),(1543,8154420235271450837128),(1544,1121529913448792245),(1545,981890284365807647),(1546,9335174030110903369933),(1547,1026919682966642856),(1548,1049464069583937707),(1549,1884275),(1550,1008911880251736097),(1551,2064632),(1554,8892353066758370107560),(1555,16644784218),(1556,833253902531109015),(1557,1008893188419747873),(1559,74962256293718159831400582),(1560,73450656238788712510881960),(1563,100954604024655380287668271),(1564,16644522042),(1565,8670956114573656211590),(1566,1008926175781961824),(1568,138553096355998),(1569,1139544312495554741),(1570,8855301930079440609313),(1571,864774697848676383),(1572,837753099681783832),(1573,711652310518341665),(1574,711652310115639320),(1575,16644964464),(1576,15436283928),(1577,8265123235304366096417),(1578,711654513232846881),(1579,8043708236831480209423),(1580,1135035761440448555),(1581,11142342353119535570958),(1582,810735904394248338),(1583,869295894763380881),(1585,1053944574500364319),(1587,68917073739273562312286415),(1589,16913236116),(1590,138553230360724),(1591,1116998271308144673),(1592,9150593986187239162008),(1593,8929151952371149709393),(1595,1135020363379122257),(1597,1040450275608486038),(1598,1058470170803527819),(1599,74961665925842512922214550),(1600,133605361377430),(1601,69823878775441777262977166),(1603,8855504605810728960144),(1604,869295894964707481),(1605,4219251282054889275498432847495302),(1606,981868285610156056),(1608,53198934889711963091353734),(1609,9150512881256066572303),(1610,5866767257255587995782),(1611,1067478468093370536),(1612,9150620975342161502241),(1613,76472970819353783857504465),(1614,1094503916765896843),(1615,864778000075071521),(1616,1008911879848984609),(1617,7084387477404552478753),(1618,1135012669817626657),(1619,1080952431926517872),(1620,936862535571259531),(1623,58034269170230913495998497),(1626,6862900444434688688219),(1627,74962367019223544285446278),(1628,614091105900292572028834799814),(1629,8892357580805170086086),(1630,15436333086),(1631,10537304097),(1633,1026940026213728456),(1637,5050921702712394336472547949453512),(1638,138553565913247),(1639,16175112400),(1640,68917073739274662092333259),(1641,13355924648406880313391),(1642,8671010164919097753807),(1643,8892371093803142553798),(1644,66801232157986431163744398),(1645,70730683838633239379574991),(1646,702645114417717281),(1647,1135030815988326615),(1648,123709890977992),(1649,74962256293718157952106630),(1651,136904567160984),(1652,111230030769521959713120310),(1653,2064614),(1654,75264524642109967430238414),(1656,616566683415326501548989210824),(1657,8523413693780991402118),(1658,1026944424797159624),(1659,972895731106586825),(1660,1085496717645291693),(1661,1134990673343619127),(1662,118761685377159),(1663,15436611648),(1664,8966135552100313743546),(1666,136349642842136),(1668,8265069192107898028065),(1671,9187573055923462799541),(1672,75264635376620353927921863),(1674,9187505493131415527581),(1675,16108011632),(1676,9664520208)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568399,get4 s2568399 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568399 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb7c171858b12dd 0x16d422882e11606 0x46c29c83110b12 0x1d7c3c286930a0a) (w 0x1cb407086290c66 0x1da428184f9068a 0x18cc3af83a103ae 0xc4402780e10c52)) (q (w 0x1c6c3b4807b0f0a 0x8841a2872d0d26 0x1d7c07086290236 0x8da027ca930c66) (w 0x300429a807b842e 0xbdc0be82811232 0x764229858f098a 0x255c3d387850aa2))) (q (q (w 0x17fc639804b08ea 0x1d7c328826f009e 0x964110811b0c66 0xd143968ac30352) (w 0x3843148a930166 0x5f61a481a8809f 0x75e383805102f1 0x4fe027813f0e0d)) (q (w 0x1144475846f0f29 0xa1400c8179038a 0x9c42d985c30b0e 0xb7c1cf83a10af6) (w 0xbdc17a8b03081e 0x152c41f858f0b4e 0x1d7c3ea811d0aa2 0x4fc2c185e103ae)))) (q (q (q (w 0x140c38d87690f1a 0x1cb428284f90e82 0x38431480b3068a 0x13c383817d0f0a) (w 0x5e200cc5ff1526 0x103c2d7855510a6 0xebc3af811d0622 0x1d040d480190732)) (q (w 0x18a405983450e5a 0x1c1c0be878501c2 0x1c1a00cca93009e 0x2e8a09fc04f049a) (w 0x1ad40ef85d91282 0x163c17b8281027e 0xc5408c810d0aa2 0x1e1400c80730096))) (q (q (w 0x2b0c027870702fa 0x2a4c05983450e5a 0x103a00cc0e10c52 0x20fc3f2890908f6) (w 0x12742ba85770a76 0x1c1c1108ac903ba 0x1da412a86b5049e 0x18a427c85030e36)) (q (w 0x1cb4188801901c2 0x1342cc404f868a 0x4fe00c83450e5a 0x17fc09b85830f19) (w 0x13c3af83af027e 0x13e3a080190352 0x9543838ac90d69 0x6845ca413f849e))))) (q (q (q (q (w 0xebc120417d8582 0xc245b183110ebe 0x250c17b41d78e5a 0x1eb4410853b0386) (w 0x1ad42b8822103ba 0x93c12a813f0e0e 0x18a43968ac3009e 0xd1400c81d701c2)) (q (w 0x1062027c1a90e82 0x1d7c32583af0ba6 0x1c1a09fc1170252 0x6a4027813f049e) (w 0x6407086291586 0x1f9c207404f8e82 0xe640ec830904b6 0x4fe4fe85490fb2))) (q (q (w 0x6244f3849f1621 0x4fc0ba8445121e 0x1e3411084530ed6 0x1c1c07086290252) (w 0x640278785049e 0x4fe0d487411586 0x1f946008399081d 0x96c2748577046e)) (q (w 0x1f640ec8309145a 0x2dfc0ba84930a92 0x884094878d027e 0x1dac12782550e0e) (w 0x114c00c80e10c52 0x2b0c0d4804f0f0a 0x8dc0c88aee827f 0x75e10b825d09ce)))) (q (q (q (w 0x4cc4f788ad0721 0xebc48c8c0103ae 0x1e14229813f0ebe 0x2b0c0708019009e) (w 0x663b581a90e82 0x13e10f844d0a75 0x3861908cf10ac1 0x43209fc0550609)) (q (w 0xb8c25941a981ea 0xc5c2d385c9081a 0x145c22e8a1283af 0x14417b42418a36) (w 0x1de18c807685c3 0x119a171c44d1305 0x18f40864317959a 0x103a228c0490693))) (q (q (w 0x342233c54b0b4e 0x2132237c533094e 0x4340e1808d002e 0x14da23dc5550a7e) (w 0x214c0e1808d002e 0x5e028854b0f5a 0x2372046c4e71231 0x142a24ec9390372)) (q (w 0x22c06844a78a1a 0x64369408b815e 0x4043cd80f28033 0x34602a8080815f) (w 0x11aa275c5550219 0xae401d450b82d6 0x14de09781048a1b 0x14e6207882305ed)))))) (q (q (q (q (q (w 0xaac462453b8622 0x29bc18345498562 0x13243b989ec8b07 0x162e56d88ca8b13) (w 0x16d627383e50a45 0x8922e1c6a10a35 0x2bf420d4225844e 0x50420c4227826e)) (q (w 0x9ec5e945d387ee 0x27dc5b7427b826e 0xacc154844904aa 0x45412a806a8bb3) (w 0xfdc09884188bc3 0x18a658e85128bff 0x1fa45e946339232 0x24e421c88b28c7b))) (q (q (w 0x243c4fe81748c97 0x192a328c45f104e 0x1032325c919011a 0x8f42bb87e512d2) (w 0x1c8c68481e50d4a 0x192c58883090be2 0x1a14250849d0922 0x13a4328808d0dee)) (q (w 0x199e600821f1232 0x1c24f896b0d19 0x24e45af800d0016 0x13a433386b1093a) (w 0x246404686510872 0x12bc27d8b8e8ccf 0x144c25086a109d2 0x19be41384bf0a36)))) (q (q (q (w 0x2e3c40d84fb095d 0x333c2508b5f0bae 0x2b0a257c66f08be 0x240a257c4af123e) (w 0x25d4579468585ce 0x23e456189470ae6 0x117c25784e917d6 0x199c667866f08ba)) (q (w 0x5c42508afe895f 0x24d22b9cb830646 0x1ffc19186b112ea 0x1ac22b9c4af0ae6) (w 0x12bc2b9816d162e 0x13a447d8a1682db 0x2bfa0b6c4af02da 0xb9449744af8926))) (q (q (w 0x199c18545738902 0xaa4221466782da 0x944137466f922a 0x92412986608d27) (w 0xeea0b0c1610be6 0x1a1a1ddc4a3148e 0x2aa251c249047e 0x141436745f386f2)) (q (w 0x10fc28946878e7a 0x96c10c81be8d43 0x1212352c5790a7e 0x5bc0ff44858436) (w 0x8ac60841ff82d6 0x144c03d851a8d5b 0x1ad61de855e80f7 0x103415383690ab9))))) (q (q (q (q (w 0x75c03b84030ad2 0x159c3f285430632 0x1de0ef81c30f5a 0xc0c18282c3150d) (w 0xc6420641d78f7e 0xf061e0863a854f 0x103a201cbcd0ff2 0xdcc1e345438622)) (q (w 0xeee09e83ba8abb 0x1af231dc05b0609 0xfdc31a46d399d2 0x1bbe45584188dd3) (w 0x1b5a383c2e705fd 0x1cae65d871b87ca 0x1cb636582751539 0x23442f4817718b5))) (q (q (w 0x14fc396827f0f7e 0xf6c368840d0b5e 0x165436382eb0612 0xc1c022872b0d96) (w 0x1efa395c6cb05fe 0x1b1c53485e90e36 0xbfc39586cb0b2a 0xc1c030869f07ae)) (q (w 0x23441ad89508b2b 0xbfc1838a9d07b2 0x1414251471b886a 0x1c6c2ca88810e57) (w 0x22c009884c8b2b 0x3da009c10d01a6 0xda045c90d075e 0x62c03c801b01ce)))) (q (q (q (w 0x146c15e8449060a 0xefc22c8289083a 0xde62386fc8037 0x6fa03cc3551585) (w 0x22e433340e783ba 0x9ac238871681ef 0x6ac24441bf84ce 0xa2454a43bf85a6)) (q (w 0x1cb61678bd08e37 0x2c2239ec2e50101 0x21b419d47418272 0x1d4609d81028677) (w 0x106a3a9c22115c9 0x22223afc3f7027a 0x3be07580ef0572 0xbe23b3c7bf10f1))) (q (q (w 0x124419476980a2 0x1dde0a280888ed7 0x20e3b180830e61 0x188a39cc79b0e71) (w 0x1e163348759023a 0x1874332811b006d 0x5045ed4037993e 0x27d23c5ca471252)) (q (w 0xdbc1b0478d87e6 0x1e7e3f185170f2b 0x1ebe42988290ed1 0x17f62fe8b4f0eb9) (w 0x2adc44182d302e9 0x1fa60018c908fcf 0x9fa1bfc37f05ed 0x1fae19a83290e4a))))))) (q (q (q (q (q (q (w 0x13aa151c2a3085d 0x22cc1e347ed808a 0x300446e8375107a 0x19ea1bacb491766) (w 0xc121e3c02300c2 0x1992400c30705ca 0x1e4e3ae87931066 0x191a40bc27512bd)) (q (w 0x10dc64b484787da 0x21e609f882c909b 0x22260fa822f04c5 0xd12023c0470c71) (w 0x136c269434589fe 0x199e12e86669123 0x2b9a00dc3210035 0xcbc3f541a7834e))) (q (q (w 0x5160a288888fd7 0x1d4a147c273051d 0x2d2439c47538236 0x1fa60b487e88e73) (w 0x226240bc27d102d 0x9d46654889999e 0x3de12e80f69133 0x21e23b3c2750ecd)) (q (w 0x9d419d48798006 0xa3e13b828e8677 0x11d213ec27d1131 0x9dc3b34475823e) (w 0x155e193855684ef 0x326a19dc2790675 0xedc5b344118822 0x226629985988ecf)))) (q (q (q (w 0x148a00ac0150a45 0x1efc547489f8002 0xc6418a96914f 0x2af455b8ad10522) (w 0x1e744bc8302915f 0x231e265838c8f3b 0xf3a466c1430831 0xb043aa48d9933a)) (q (w 0x140433048eb8f06 0xfc54e46618cd2 0x23e61b284d691eb 0x344247dcca30dc5) (w 0x315432048ff89ba 0x245643385d69207 0x24ba496c4db0ef9 0x306425f49358956))) (q (q (w 0x2b7c24a85730986 0x186c05986c49277 0x112c01483929283 0x6244314393852e) (w 0x34642fc48638306 0x21de43b81ae9287 0x253e1ac820b09b1 0x18fa4a8c7ad0f95)) (q (w 0x2e24362463f9126 0x1e2447580829127 0x41460e40838e62 0x54438448eb822e) (w 0x6845aa873082a3 0x1d2c07c82d692a7 0x11c451882f492d3 0x301c27c8a4a92df))))) (q (q (q (q (w 0x4e44774979984e 0x1b5c3a9862c91df 0x26605e809892ff 0xe341548b2104fd) (w 0x31dc25a4983882e 0x12044268488932f 0x21361688a1c8903 0x26761ed885f0e15)) (q (w 0x26a613782550ce5 0x26b61b9879b1465 0x19024d7c7ff1019 0xc4437b408f811e) (w 0x25d455f47058e0a 0x1094487848093a3 0x27be26f802e93db 0x330c26b49f78902))) (q (q (w 0x1a32509c4e310ce 0x1c5af800d0d32 0x1a36509800b0bae 0xa1c3588ca910ad) (w 0x14ac19a878a90af 0x2bf419c833a8f17 0xcee4948b37113a 0xcec4948329166d)) (q (w 0x28c61fb86729427 0x856078821501d9 0x1b82006c1910019 0x21c2370cb7b170e) (w 0x11643fc48718942 0x66626d81989467 0x186a51ac3c31801 0x4f40824a4b989a)))) (q (q (q (w 0x1bec08f85f494db 0x2a1e0cc84cc94e3 0x1fd4182803f1181 0xa1c5034a8d8f6e) (w 0x335418283030afa 0x2503c2f10cce 0x1457a4a919102 0x22544f386329527)) (q (w 0x2c4417688dc952b 0xb3c1918a9c9587 0x10f6284843c95b7 0x14261a683ab0721) (w 0xa345158a971381 0x29445ce4ae1884a 0x227a572c34d0d32 0xe3466b84cb0646))) (q (q (w 0x9cc14689891576 0xfe42f2489f97de 0x9bc505857095db 0x734094848b04b6) (w 0x12fc224841f03b2 0x20f415887810ec2 0x26441d684551312 0x2bb45f7889f051a)) (q (w 0x1c243b7864d0f1e 0xb9c3fa80008563 0x12fe24f852507d2 0x60a505c60d0001) (w 0x148c5058355110e 0x20dc0e68b5f09c6 0x262441e88710892 0x9fc45c828d08aa)))))) (q (q (q (q (q (w 0x12fe3ff889b097e 0x1cc4385805112fd 0x269449d483d8ce6 0x16fa45cca0d110f) (w 0x1cc40948b550d4a 0x18b462c86d70f06 0x25364a68c249277 0x145a49dc93b0ea9)) (q (w 0x4a431c4097812e 0x9fa320c6050c82 0x22823d9c7b30a92 0xd544b148a1948e) (w 0x2bce1e088aa92ff 0x259e249896712a9 0x21ac588818916fd 0x157c4528be695eb))) (q (q (w 0x1df257cc4db0d6a 0x66c01c4aff87c2 0x66e1698a5a8073 0x9fa584c8c10522) (w 0x1f62587ca551456 0x12423d44af895e 0x29c43314b1783b6 0x5626d801494e3)) (q (w 0x1a1258cc2c51411 0x20e4124468585d6 0x14b6011852c9073 0x32e258ec9470ef9) (w 0x28842434b298d62 0xb1c65d4a2185a6 0x20ec1c6824106de 0x554201864e9077)))) (q (q (q (w 0x2ce60238c1d0c86 0x16921e0c3c10ddd 0x2a82377c0c7018a 0x313a5a3c35504a6) (w 0x128c56482b18562 0x1dec27f80190a0a 0x1802564c4f90e12 0x49440c864d0676)) (q (w 0x16fc2bc8ac90252 0x2154384822508ee 0x43c12a824f04de 0x2d1c20f82530de2) (w 0xafc16a82d10f02 0x314377862b07b2 0x128c1aa8b990182 0x1dbc27f80190a0a))) (q (q (w 0x284c300433b89f2 0x4a409288190c9a 0x13e43b785050946 0x420c46ef822e) (w 0x1414251881118f6 0x452408c4ff0032 0x1f042d24b4780a6 0x1f060608b47137e)) (q (w 0x193409586010002 0x1dec19d88111032 0x1c24377862b0182 0x128c08b84f9049e) (w 0x2d3e27f80190a0a 0x2d3c5b1c05b0fb5 0x204440c812b0c02 0x45c377862b0182))))) (q (q (q (q (w 0x1dbc3bd85050946 0x13e412787090676 0x43e086e48ddf 0x13e43b780c116c6) (w 0x1414251833b0ef6 0x16923e0c4ff0032 0x2d3e212885b15a2 0x1dc62784bf113d)) (q (w 0x15c4326823d0432 0x1e043e58c1f0f5a 0x13fc00c85050946 0x1c743b6876f0ef6) (w 0x76c27c86f10d2e 0x2b44035407784de 0x1dc212885b115e 0x1f043008115008a))) (q (q (w 0x1dbc3bd88111032 0x1c2412a82530676 0x142437784f9049e 0x128c06084ff0032) (w 0x4b437240778a0a 0x67c51f407780ee 0x1f2c0e082bf0f02 0x180464981db1796)) (q (w 0x1cbc3bd84ff0032 0xf2c4ea412d89f2 0x1bfc5a385a515c2 0x109454f8c7f06b2) (w 0x1ce039840704a6 0x14263c08869183d 0x309c3bd812d00e6 0x16dc41087ad0e12)))) (q (q (q (w 0x1bbc1128ac90ae2 0x1bc4127825504de 0x1cbc03b862b04a6 0x128c19d800109f2) (w 0x1ce27f80190a0a 0x16dc19d8509184d 0x1bbc1128ac90ae2 0x1bc4127825504de)) (q (w 0x13e403b862b04a6 0x67c4e08be4825b 0x76c2b281c102ee 0x2a7c11386011926) (w 0x1cc40c812d084a 0x128c3ed872f0002 0x1dec27f80190a0a 0x1eb4384833b0ede))) (q (q (w 0x1bbc1128ac90ae2 0x1bc4127825504de 0x13e403b862b04a6 0x2aac1c58aa080e7) (w 0x1cbc15f8882825b 0x1e0442a8b5508ee 0x314096841f084a 0x14142518073018e)) (q (w 0x309c3bd84ff0032 0x2b242b885b70676 0x95413786ef044a 0x18ac12986f1049e) (w 0xac2039c4f900ee 0x128c3c087cb03ba 0x1dec27f80190a0a 0x13e4384826f0de2)))))))) (q (q (q (q (q (q (q (w 0x1ac11383ca8383 0x2b44570888f0002 0x216c5a78a9f115e 0x1cc02281c1084a) (w 0x89456485710f5a 0x9bc37780770c56 0x94c12a824f0de2 0x13fc00c85050946)) (q (w 0xcec27c876f0ef6 0x1de27c867100e7 0x2754488886311a1 0xbb44f3827f128e) (w 0x2aea0e0c435067a 0x225454a89e709ba 0x24f4385422786aa 0x15e44108c37104a))) (q (q (w 0x49c20785af0b4e 0x49e0ec8603168a 0x9bc506841f1275 0x49c0fd81ed0e16) (w 0x11b4160862d0ec6 0xebc1cc84ad047e 0x426381d9076e 0x13fc00c82f1079a)) (q (w 0x141425183b30752 0x27bc45c412780e6 0x1dcc21289e704aa 0xa5c4bb42b18f06) (w 0xcee3d48a2904aa 0x426381270561 0x1cc1d483b3079a 0x141425184ff0032)))) (q (q (q (w 0x20c4113412785e2 0x131c3aa422786aa 0xbc409382270002 0x6403983a90766) (w 0x49e28284a309fe 0x1c944d684c70e61 0xac622983a90766 0xcf62f38ac713cd)) (q (w 0x49c5a48ac313cd 0x128c281833d0562 0x1cc27f80190a0a 0x12ec12a81c0824f) (w 0x89c0008b1111ba 0xaa446389888383 0x1ea113c8d704fe 0x24644a684cb12e6))) (q (q (w 0x114c19d88271a1e 0x2d82158cc010322 0xac42228a0d03ca 0x343c600833b0322) (w 0xac65d38453104e 0x2bbc46e86b10381 0x49c4768ba70562 0x1414251807308a6)) (q (w 0x89a093c4ff0032 0x2464413827f127e 0x2d2456189e711da 0x2d7c43541c188a6) (w 0x7c412b422796c2 0x2e9c0c8822703ca 0x9ba158cc011a1e 0x1ab44a6433b907a))))) (q (q (q (q (w 0xedc0ec84250676 0x26b42638503067a 0xecc1d48453086a 0x8fc09381c10562) (w 0x141425184ff0032 0xcf65d784448677 0x640e084530676 0xcee28284a309fe)) (q (w 0x83c26b8385149d 0x339c11384df1766 0xcec0f481e503d6 0x114c0e082b1076e) (w 0x13fc00c85050946 0x309a158c127047e 0x268413f433b81f2 0x138c29289db0972))) (q (q (w 0x73448a8b53155a 0xf2e53d876f03d2 0xf2c12b81f71811 0x122c5ec43cb94f6) (w 0x138c3e585210ac6 0x9bc3008b530092 0x9340fd81f703e2 0x26d4505443583b2)) (q (w 0xbbc25c84230892 0x7345a984e30a42 0x10d412b81e903ca 0x8fc28284a30796) (w 0x107c3b781270ce2 0x13fc00c84250f02 0xac460f84f90562 0x128c1e58c1e8847)))) (q (q (q (w 0x8fc27f80190a0a 0xf2e09384f90562 0x10d61aa880d124d 0x2af41a683730725) (w 0xf2c21a8001115e 0xac43b784ff0032 0x128c211898909f2 0x2a9c19d43938a0a)) (q (w 0xe4c0f481e516a6 0x6428284a30846 0x13e4158867109fe 0xcec3384393824e) (w 0x49e09384f90562 0x2af451280291485 0x200413f433b956e 0x128c10281268797))) (q (q (w 0x49e27f80190a0a 0x2a3466d8a2b0ced 0x108e000829105fe 0x108c358879b11ed) (w 0xe4c39c44358002 0x274c3724393824e 0x10d41c98791051a 0x13e4158876f024e)) (q (w 0x13fc00c85050946 0x15fc0dc800c824f 0x109c64e8add098a 0x144c10b8b671a02) (w 0x274c22e8b010766 0x1072006c3550eca 0x3432241b9875e 0x49c3bd8503047e)))))) (q (q (q (q (q (w 0x13fc00c85050946 0x241c56d8426801b 0x343cd8b9b1a02 0x6428284a306aa) (w 0x140c3b2823f09fe 0x23e428b400d824e 0x222c35884dd0563 0x199c3be43938f36)) (q (w 0x140c006800105e2 0x13fc00c81270ef6 0x1df225cc5050946 0x13fc00c84271122) (w 0x1316093877b0a06 0x33e40e58a21035d 0x1ce417784c51776 0x12e41d989e70cee))) (q (q (w 0x140c3b2823f0726 0x3400081270ef6 0x13fc00c85050946 0x1a144f387b68727) (w 0xc0c02f85c08973 0x12e42bf88570d56 0xe4c1ac834d0d62 0x128c006874b0002)) (q (w 0x1d9427f80190a0a 0x36093877b0a06 0xd3426e82b10721 0x130c0e581ae8607) (w 0x2eec16284950ab2 0x117c2e141af863a 0x13fc58e80188727 0x140c093877b001a)))) (q (q (q (w 0x13640498a92801b 0xd3448341279542 0xcce1d788b30666 0x1df222fccf7120d) (w 0x140c3b284b98d52 0x128c27f80190ef6 0xafc47344c58a0a 0x2f43c28a911606)) (q (w 0xf6c64e857f111e 0x1e445b382050502 0xc4421384c50b9e 0x345c11f8727024e) (w 0x14142518355001a 0x140c3ac84ff0032 0xd544288d00824f 0x1dec11f81270972))) (q (q (w 0x6428284a30eca 0xac2093c50309fe 0x49c1d788d5125a 0x6428284a306aa) (w 0x140c3bd823f09fe 0x42818b1c824f 0x13fc00c877b024e 0x251a158c5050946)) (q (w 0x128c1d983a913a2 0x49c28187650a0a 0x1dec27f801909b6 0x44c33444b9880e) (w 0x13162138a0701f2 0x22c404b8acd0566 0x141425184b9104e 0x140c3b2800d047e))))) (q (q (q (q (w 0x136c15881270e96 0x12e63bd84ff0032 0x242c04b84c510fd 0x1d641d7827d0ac2) (w 0x141425184db0972 0x3411f84ff0032 0x1d2c28187650ef6 0x140c3be82b1024e)) (q (w 0x49e06288e0812f 0x254c394804d0bf5 0x42cd427d98ae 0x1414251810b00ee) (w 0x49a158c4ff0032 0x18c02f815f06b2 0x832093c4331906 0x1f2c3c142118422))) (q (q (w 0x169c29f85b704fa 0x17f43cb840f0b5e 0x4bc5a3427d801a 0xe6429b827c8973) (w 0x420f824f075e 0x279c2ea82b1084a 0x1dc1d481270866 0x141425180970216)) (q (w 0x44a384ff0032 0x49c21989e70baa 0x128c08580770752 0x25c27f80190a0a) (w 0x5cc3c4427d8b32 0x1c2c0068cfb04b6 0x17f420785af0af2 0x2b1c0338c8282e7)))) (q (q (q (w 0xd6404884d880cf 0x1fc0ff820c8123 0x143c3e8802509aa 0xe14221844b1556) (w 0xecc11f80911542 0x4327812f076e 0x25c00684ff0032 0x1414251810b00ee)) (q (w 0x9612a827d049e 0x2aa441880c51145 0x2b1c457409186aa 0x44a380248563) (w 0x140c1d482550562 0x1dc13e80970122 0x13fc00c823f0216 0x251c0b985050946))) (q (q (w 0x95404882b10002 0x64281824f04fa 0x25c006823f09fe 0xea41db83af0732) (w 0x1414251810b00ee 0x44a38762804b 0xea428182b102e7 0x6411f80970122)) (q (w 0x1dc1d7802509fe 0x9f628284a30216 0x24413e806702e5 0x8fc27f80190a06) (w 0x1dc1d783a9012e 0x9428284a30216 0x49c2ea817280cf 0x25c27f801900ce))))))) (q (q (q (q (q (q (w 0x943ab89e70752 0x1dc28284a3075e 0x2b1c1e540258216 0x24dc1a680678522) (w 0x5ce350838c8123 0xe3213ec8f90a31 0xf2e4f3827f11fe 0x10ce1c6843f1a01)) (q (w 0x135c21f8093072d 0x10fc4a744c589a6 0x1314287838d0866 0x131e0a08a128867) (w 0x142620c88cf1149 0x24aa29fc139178d 0xf641ea82bf07b6 0x159608c89568ab3))) (q (q (w 0x1f2a2bcc82915e1 0x13d4315459b8f2e 0x18ac27c860e8b4b 0x117a2e0c3af0b6f) (w 0x1fc420b89ab069a 0x275c42b860a8b87 0x17f613a88568bf7 0x19161bb836d09ad)) (q (w 0x7ae0f5888d0299 0xc9c33bc2911519 0x1a5e1f084348d0b 0x26ac196834d1305) (w 0x17ea34bc697082e 0xfbc20980010f6e 0x1a5c2e187f907c2 0x1704310862d0c7a)))) (q (q (q (w 0x17ee1fb86048827 0x1704310862d1356 0xb04437896e8d43 0x186c4aa86250842) (w 0x9e420984290032 0x181c02586230612 0x185c20b83390bbe 0x18b435083ef0fe2)) (q (w 0x9d4310895f0b82 0x181219cc62d0d42 0x18b419c83ef8bfe 0x205c4d543398b82) (w 0x18b42e0862107c2 0x234279862a8843 0x18844c387f91356 0x6419c85c10c5a))) (q (q (w 0x18b219cc4130842 0x209a1f7c5c107de 0x18b4209c9471466 0x1a865cd88aa8843) (w 0x644ea888f0c15 0x1062356c4ff012e 0x45c0aa86ef87ee 0x6427f860e8de3)) (q (w 0x1bfc31084208dff 0x292a210c5b70b82 0x33d22dbc61107de 0x18842db83551432) (w 0x188a2dbc6ff0b82 0x18b2210c4210b4a 0x108621086ff128e 0x16dc2108b750001))))) (q (q (q (q (w 0x17ec31645a58dfe 0x17042e986048b6f 0x174458b86928ba7 0xc2443781e10966) (w 0x174c37884170bbe 0x184c30f86150c12 0x16942db83ef0c0e 0x18b42e083390c4e)) (q (w 0x22d2c24b07df 0x3d44ab45b78d42 0x233430240f58096 0x170431085b70ba7) (w 0x13bc19f45fb87de 0x1812277c2eb1152 0x17ec21084ef098e 0x1812210c3390c42))) (q (q (w 0x188421084ef9a2a 0x1884277442187de 0x3842e944ef87de 0x188419c842109de) (w 0x183c68283ef0b82 0x10944d28a8081c3 0x10860f68b968673 0x26f2277c9e90031)) (q (w 0x2b4c25c45c1818e 0x5600a80188ba7 0x1cc35684ff13ce 0x312c28286190c42) (w 0x13fc00c45fb8c1e 0x187e08286098002 0x312c30785fb0ba6 0x23ec17883cd022e)))) (q (q (q (w 0x312c12c860504a6 0x96631685f70c3a 0x9dc16389e70121 0x18643ed8883156a) (w 0xd14628850300e6 0x16c30786210a0a 0x279c181827e84ef 0xc7c53b8800868b)) (q (w 0x9fc143863a879b 0x280400c45fb8f7e 0x96413b86168c33 0x96630e85f71896) (w 0x186c13bc9b70c59 0x96608b860504b2 0xfac1f389e71575 0x181655280188bef))) (q (q (w 0x184c12782771205 0x966646811704b2 0x9de2f4804b0d81 0x19c430081210ec1) (w 0x162e1f0858a8c37 0x141434381a10d75 0x22cc29546218946 0xb744e643f187e2)) (q (w 0x2cc2d242dd8c7a 0x77c5c845a5816e 0x188e02487890efa 0x1b82313c4390e6d) (w 0x6231dc24f0496 0x179400c44d989b2 0x9d41568b288bcb 0x2e2c292446988d2)))))) (q (q (q (q (q (w 0x77c08c84508c7b 0x28bc5ee850888a3 0xf8c082414b8296 0x14a656085288a13) (w 0x62350c9c30031 0x449046ad8fbe 0x1bfe4f385c68de3 0x2f322c5c3f30b15)) (q (w 0xec45de83c10002 0x127468782268783 0x1a04095800e8e13 0x159402585788d03) (w 0x178c08d85de8acb 0x49408f86068af3 0x155c48941258af2 0x13944694579884a))) (q (q (w 0x207400c44e59336 0x178e21289ee8bbf 0x621aac3550031 0x82400c4207840e) (w 0x137e26f80188413 0x62271c4e30031 0x134c00c44d589aa 0x135e26b801889a7)) (q (w 0x62212c4250031 0x13240ba47258f9e 0x1346268801882eb 0xd82265c4cb0031) (w 0x136c00c43618992 0x1386270801889b7 0x621a6c34d0031 0xd4c00c435186a2)))) (q (q (q (w 0xd8e264836286a7 0x621adc35b0031 0x137400c435986b2 0x82e105801889bb) (w 0x10a2393c8810031 0x230c00c44298992 0x1cde49080188e5f 0x6239cc9310031)) (q (w 0x1f1c00c474b9642 0x1d964cd80188eaf 0x623b6c4c91309 0x239400c476f91da) (w 0x1e164cf80188f03 0x623e0c9910031 0x1bc00c47a98f52 0x1f1e4d8801880df))) (q (q (w 0x6234ac6950031 0x248c00c46998d32 0x1f4649f80188f9f 0x623efc9110031) (w 0x247c00c45978b2e 0x204626489868ff3 0x623c8c7910031 0x13244e746a98d52)) (q (w 0x18c63188018903b 0x62412c4c9143d 0x294400c4829946e 0x20f64eb80189063) (w 0x62428ca190031 0x1adc00c485594aa 0x215e55480188d6f 0x62017c02f0031))))) (q (q (q (q (w 0x2a0c00c48639296 0x21ae50a801890d3 0x62437cb070031 0x1b9c00c481b9036) (w 0x220648980188dcf 0x62445cb670031 0x2a7c00c488d96ca 0x228e4d18018913f)) (q (w 0x62454cb6d0031 0x2e6c00c48b99542 0x231e5cc80189187 0x62469c9c90031) (w 0x157c00c48d5928e 0x1b7e36f80188abf 0x6246bcbc30031 0x28fc00c48e59626))) (q (q (w 0x23b65db801891cf 0x1cea288c4c90a21 0x13243da473b8992 0x13b626484ec8f6b) (w 0x6247bcc810031 0x32dc00c48f9955a 0x21ee43d801891f7 0xc3214dc4c90535)) (q (w 0x400c430d8992 0x23fe68080188003 0x621e9c3d30031 0x2aec00c4907979e) (w 0x223e44780189223 0x4ca267c4cf0031 0x30c400c41338992 0x15362a680189227)))) (q (q (q (w 0x62448c8910031 0x14bc00c4827904e 0x1f763ee80188a5f 0x6235ac6b50031) (w 0x165400c49159452 0x1e7e264879e8b2b 0x623f1c4c90fc5 0x13243f347678ece)) (q (w 0x1e5626487948fcf 0xd7a48ec91d0031 0x133400c435f8992 0x247e5438018899b) (w 0x62102c2050031 0x27b400c49219522 0x6660cc80189247 0x62493cc9d0031))) (q (q (w 0x1a3400c492b929e 0x24b64fb80188d1b 0x6221ac4350031 0x2bb400c44bf897e) (w 0x24ee57080189263 0x6249ecaf90031 0x131400c44238846 0x24fe5878018898b)) (q (w 0x62093c1270031 0x4b400c43cb8796 0xcce1998018825b 0x6213ec27d0031) (w 0xc0c00c40918122 0x251e57280188607 0x622e7c5cf0031 0x1a9c00c41c18382))))))))) (q (q (q (q (q (q (q (q (w 0x17562ea80188d4f 0x624a5cbd50031 0x25fc00c44338866 0xcde2648336929b) (w 0x62264c5c30031 0x1a5c00c45c38c8a 0x104e20980188c8b 0x622dbc5b70031)) (q (w 0xd1400c43398672 0x17de2fb8018868b 0x6234bcc430031 0xf0400c46f18de2) (w 0x1c2638480188783 0x624a7cbd70031 0x139400c45798af2 0x662f1801889cb))) (q (q (w 0x12ca2f1caf31799 0x1ec633686650f62 0xa8e25982a30961 0x1aea259c31111d1) (w 0x13fc36848e989fe 0xb743f9886c92a7 0x9cc63842dd84f2 0x21b613082628fe7)) (q (w 0xebc4aac4fd0945 0x4c4284495f861a 0x25de12586bc92df 0x183c35e823310d9) (w 0x1b5a4bfc11d0246 0x2c5c4bb4983967a 0x1ba637486c692ef 0x2d605a839d08cd)))) (q (q (q (w 0x1ba408e812914cd 0x29a436341298c1e 0x19ea233c63507ee 0xed44778b47051e) (w 0x19ea374c0350182 0x1d065a38741013a 0x13dc36a8c2916dd 0x1d0405d80530102)) (q (w 0x25d437484a3006a 0x1d0a05dc9bf0d96 0x25d437480bb078a 0x13d436640bb8d96) (w 0x1fc3bb8a2511a2 0x21b436a82291666 0x1af44bf824d028a 0xd405d865704d2))) (q (q (w 0xfdc36384670bd2 0x1b2c094863512ea 0x2ee31a8a03022e 0x3be13c837901dd) (w 0x2282094c0bb0dad 0x5045df42698d96 0x2bf449886d6878b 0xf1636583c512be)) (q (w 0x5041e28a750835 0x50c59a88cc878b 0xfd41908b3688cf 0x119e0a18467148e) (w 0xe34546834d0ac1 0x2b442658a4c89ef 0x1b42366c3590cf6 0x1e9c0ec81e116ae))))) (q (q (q (q (w 0xb1c3668397015a 0x22843fa865719a2 0x320c18d8675008a 0x22745ae83ad074e) (w 0x119c35e822509ee 0x1d0c3bd830d1476 0xf142f481290d96 0x1a7c04d846e89ef)) (q (w 0x273412a86d10202 0x2b409486cb0262 0x1d41e988928137 0x130c06982e9092a) (w 0x7642a2858f065a 0x1e9c2a785510da2 0x195c13b895708ea 0x4a435e82250136))) (q (q (w 0x1b0430783c50bd2 0x22744af839909ee 0x2b43a186cb16ba 0x1b142b28a6480eb) (w 0x1ee441483d30d9e 0x50c20d89cd0612 0x17a41cb80ad00ea 0x13dc360860f078a)) (q (w 0x1b2c5ae877b12be 0x1d63a183a7075a 0x1b3c04dc04d02f9 0x954414869f10ea) (w 0x273435d83090d7a 0x4c41298269049e 0x2362069c5e90d96 0x2e24160858d0b3e)))) (q (q (q (w 0xcb420a88290d9e 0x1dec4af86c10612 0x1d0c1d686cb113a 0x2e244bd80fa84d3) (w 0x1b44414831503c2 0x3ee36081290d96 0x5c5c4830f05f1 0x2c5c2b880b10b26)) (q (w 0x1a7c0ed823d174a 0xb0407c86bb04a2 0x1afc33c86c90d9e 0x27fa00bc6c10252) (w 0x2b7c41b84c30392 0x5c21284ef092a 0x50c35e822501f6 0x17a413b82690836))) (q (q (w 0x1f2427b860f078a 0x227436a84f50ef6 0xd1c1d686cb16ba 0x257c03a83550d8a) (w 0x34c32b40178e86 0x1d41aa86c5002e 0x257c27b86c1078a 0xeb43658b5d0ef6)) (q (w 0x25dc34f40178e86 0x195c07c86bb04a2 0x1b2417c8593167e 0x17a409486bf0cf2) (w 0xa043658b5d078a 0x1b041608743002e 0x4c408a407589ee 0x12e022804b0cae)))))) (q (q (q (q (q (w 0x2d74367807514b1 0xe2402583850d96 0x13dc3608743002e 0x1d92025c3c50bd2) (w 0x5c1c2804b13f6 0x1dec44e8b5d074e 0x5e4af86cb0e86 0x2025ca570d3d)) (q (w 0x1b5a03ac743061a 0xfd408240b18bfe 0x1b2c058801711be 0x1cdc36b40178262) (w 0x14ac452879b05da 0x2c43658131002e 0x5c4af80b0802f 0x144c0f0804e802f))) (q (q (w 0x2f241b786d10a2e 0x4a436589370d0a 0x3d2027c90d0612 0x1b4a058c54b1042) (w 0x1b5a069c44d08a6 0x96c0f086d10ca2 0x34c28d807b043e 0x1b0405885710b92)) (q (w 0xc2435e813d009e 0x24342f488cd0832 0x13f425183c5066e 0x195c09486cb061a) (w 0x13e60d895f002e 0x13c36b83f711a9 0x34e1f180008163 0x34c4d587810991)))) (q (q (q (w 0x2c43e440f5875e 0x1aec1028a608163 0x13c1fb80170cae 0x5e05884a30dae) (w 0x2762058c9450ebd 0x300c00b40fb84a2 0x4f646a86d6802f 0x2d6a0e4c00d1871)) (q (w 0x13fc0b8877b086a 0x12843fc85050946 0x12843fc425b89fe 0x2034461887084d3) (w 0x96c134877b16b6 0x5c427f85050946 0x96e29788d482e3 0x9de01b8117178d))) (q (q (w 0x21a160c1f30111 0x118415d846900e2 0x2fbc25d87331332 0x7ec1268b490ada) (w 0x1c612e8009000a 0x9dc0388bc71719 0x1c608b83f907da 0x12ec13f80350eed)) (q (w 0xf9431d408783f6 0x7ec4154277810e 0x190c13b89028577 0x1c460e8c2b0576) (w 0x2a038c0710c5e 0x98c13bc229045e 0x303c011807e861f 0xc3c2c28031010e))))) (q (q (q (q (w 0xaec05d81711206 0x3074615864303f6 0x3a038c071022e 0x98a007c68b0242) (w 0x92c0e4408783ee 0x24120fbc25d0176 0x7ee3e68037006a 0x7e44928b2d18dd)) (q (w 0xb041fd812303f6 0x1c43e68037006a 0x2bdc5c241fb822e 0xd4160890503f2) (w 0x12ec0fd8117006e 0xfe41fd827f0f9a 0x31ba0fdc1f700e2 0x12ec01a82c10686))) (q (q (w 0x199408b87cd006e 0xfe41fd81fb04fe 0x1c63ff81f700e2 0x2aba05dc4ff0175) (w 0xaac55841f78006 0x29dc15c838c83f7 0x31454c42ab8102 0x15d441f84b08573)) (q (w 0x181404988c68577 0x5c31a409390ae 0xc3e4c182048583 0x13f418689e70945) (w 0x2b3c36b43158d96 0xcde3658a1c865b 0x18d419b83fb0f79 0xcde36b831504e6)))) (q (q (q (w 0x13420788231711 0x10ec15886c10626 0x1a7c09481751836 0xf141fd89fa878b) (w 0x306a1e2c6d704f2 0x26ea1f2c4fb0562 0xf142f480f90a6e 0xe6435d83370d8a)) (q (w 0x1b5c1fd895f0d8e 0x300c4aa83150c6a 0xf1652f8251066f 0x1442196c32d0629) (w 0x2bec29289e5094a 0x18d41f586cb02ea 0x1b1436b8315065a 0x22fc19b8c1b078a))) (q (q (w 0xf1436283150dae 0xc5619b8255061a 0x89a196caf70015 0x7946008919042e) (w 0x194403d41e583d2 0x14843b941e98dae 0x25ca19bc4370872 0xcdc20143c58762)) (q (w 0xfe6657868a87eb 0x32ea1fdc7cd00aa 0x100e19b85fd0f86 0x105602a87bf0601) (w 0x24221bc4cd0fdd 0x10e621d87e711a2 0x105a230c41d006d 0xd4413f446999b2))))))) (q (q (q (q (q (q (w 0x14b4400817511a2 0xcdc011844b10b2 0x105619b84148897 0x11be36b86230c05) (w 0x1b0a23ac13b0209 0x33401580290896 0xdb408044b1812a 0x77e0ef876a8993)) (q (w 0x1b0a237c46f0ce5 0xb6c01484f589de 0x8c001830704f2 0xd8c1ae80cd0056) (w 0x1f32258c4b1012a 0xb6c18344f78496 0x217426684648a57 0x9fc01a82bd0fde))) (q (q (w 0x58c0af816502ce 0x4fc33a80c902b6 0x2543df88a70cee 0x12c41a6838b070e) (w 0x4840ef4465866e 0x198c2fa874f1092 0x154447e840483bf 0x17e2202c10d1066)) (q (w 0x101409481210a06 0x113c2b444cd808a 0x19a4336867102f6 0x5ee02284cd0cae) (w 0x113e58484251555 0xe1c1c580c30ef6 0x1e9c33944cd8962 0x209c3e6879719fe)))) (q (q (q (w 0x614159821f0466 0x121c26582ed04fe 0x1e8c169885b0806 0xd341378069105a) (w 0x14be19b8045089e 0x1840b18165086d 0x25405684cd0a5e 0x30c232838b070e)) (q (w 0x2afa21bc3370962 0x9de19b82771912 0x1e5c202817b0cc9 0x210424582770f9a) (w 0x321c137852f0612 0xf417f84870996 0xb4c42d840300c2 0x10dc0b5816f02ce))) (q (q (w 0xd3404a80ad008a 0xe2c061844f08ca 0x19fa0bdc4b1070e 0x2a6c34480f9048a) (w 0xc1c169856f02b6 0xe2c04a80c302f6 0x3e40ef417b8962 0x1de45c68529187a)) (q (w 0x674575800683bf 0x92c46982030472 0x67619b861903be 0x9bc5c680ad08dd) (w 0x132c23c852083bf 0x2b413781df033a 0xa4277801d08ca 0x9fc15986b1060e))))) (q (q (q (q (w 0xd341c580231002 0x2540bd80c90f6e 0x7619b84b1070e 0x13bc62088270ef5) (w 0x200413f82b30052 0x1edc1a6838b0046 0x7412884b1070e 0xcdc04a817b0192)) (q (w 0x944126863e803b 0x5ee04a879510be 0x19cc5fc84ff0d89 0x76c11087a6833b) (w 0x1b5c301870b0092 0x19cc0ce824b0c5a 0x210c42f817b04de 0x2b40648b8d0f6e))) (q (q (w 0xdb41b880950f2a 0xe1c1c5801d0eda 0x88c3c7417b8962 0x904407840d133a) (w 0x10320cec337043e 0x1b5a0efc6fd133a 0x77c0ed87a7033a 0xc242a585710b4e)) (q (w 0x6f4024882d021a 0x9441378603033b 0x1db413c87950496 0x6743a886e083bf) (w 0x1fba0cec7950c06 0x77c0ce826f0336 0x1db41b6837104f2 0x210c33b8c1a833b)))) (q (q (q (w 0x19cc3b6819d03bf 0x3e007856e833b 0x80e3e687511855 0x80c0ce885f03bd) (w 0x1e54056817b0186 0x1db41b68371012a 0x12c41c3838b003a 0x5940b3851082f7)) (q (w 0x254061819d82c6 0x77e19b84b1003a 0x74101c4ff0dad 0x15f42938ab68447) (w 0xcac1838223061a 0x77c0648a8f0046 0x1db41b680950f2a 0x12c41c3838b003a))) (q (q (w 0x184200eca3902f6 0x720efc659023a 0x12c41c5817b1422 0x4345b887b0803b) (w 0x16bc2d48555107e 0xfb46158793081a 0x5dc0c181691082 0x121c46883db0916)) (q (w 0x23d4214826f07ae 0xb3c396819b007a 0x23141848859008a 0x57c244417b866e) (w 0x32ec3df817b02b6 0x216416788c50046 0x2b400e83550696 0xcdc258838b012a)))))) (q (q (q (q (q (w 0x5ee281857e803b 0x2adc60d419b8cf6 0x5d411cca390447 0x9de258801d06aa) (w 0xe2c13b8a5b07c9 0x12c41aa81750696 0xb4411c4277803a 0x12c41aa817504ee)) (q (w 0x8c2c14239803a 0xf96281866884ef 0x28e41bd88d100cd 0xe2c1c38a8d0876) (w 0x1dc4138672880b 0xd3421d80670566 0x62c28c8076886f 0x19ca220c1830882))) (q (q (w 0xbb417580770e6e 0x132c22088d104fe 0xc21b8b51157a 0x195c04a834d080a) (w 0x32f41c58387151a 0x19ca21bc3370962 0x5d441287b510e6 0x19ca220c33704f2)) (q (w 0x110c22084b70a3e 0x1db43ca817506da 0x25465e8a8d086e 0x74258838b070e) (w 0x147c5fd44378472 0x110c55e84b704a2 0x9e44658c1b02ea 0x2af40c344418eda)))) (q (q (q (w 0x23cc370802904a2 0x32446584411086 0x2543ca84370052 0xdc413c801d02ea) (w 0xe1c1c5876d06da 0x31b20c3c2390962 0x88a220c1170a46 0x742588175030e)) (q (w 0x1dec46a864e830f 0xcdc3df813e8447 0x62c1288182827f 0x24421c82b501e6) (w 0x3ce546843b0006 0x2af4227c4d10489 0x53c0798061007a 0x4fc111824b0006))) (q (q (w 0x61c1a68387020e 0xc06484b10716 0x2c6c22440f3812a 0x2a34128894f0306) (w 0xc055816b0446 0x354082834d0806 0x61c1c5838701e6 0x25400180c90962)) (q (w 0x4e440586aa8157 0xcdc3df8055082a 0x7dc020844e81ab 0x944413877b1106) (w 0xbac13f83fd0566 0x3ce19b834d060a 0xcdc54688d10d5d 0x345c1538ad4820f))))) (q (q (q (q (w 0x20cc0bb81071286 0x92c2a587970b4e 0x114030810d04de 0xd3420180d501e6) (w 0x136c45840d587b6 0x289c17586770ef6 0x2ac06a840107fe 0x10dc11c8387015a)) (q (w 0xe2c0c3834d0806 0x25400180c90962 0xacc41389788157 0x2a34175827f07fa) (w 0x35619b834d12d2 0x35461388d50ea9 0x8e421b81870156 0x3ce25883870716))) (q (q (w 0x30e4083c8d50de5 0x2ac06a80f301f2 0xe2c11c8437030e 0x9fa055c4b1070e) (w 0x15420a82c71016 0xb5a02ac3370f7e 0x93455e40d5812e 0x8cc28b84cb01aa)) (q (w 0x1f3427b84f90c36 0x2ac08b812900aa 0xe1c04a80030192 0x12c40c3834d0716) (w 0xcdc358852c8157 0x25413b819a81e7 0x101400e82390716 0x12c40c3834d0156)))) (q (q (q (w 0xdec0bd83c6803b 0x12c41c380950046 0x160c63383048157 0x74258838b0156) (w 0x158423440ab866e 0xb6a09cc3370696 0x14aa09fc301085a 0x4e609c813f0636)) (q (w 0x32403483290b89 0x25405581390046 0x74258838b070e 0x1a4128867e8157) (w 0x1a2459b814701f2 0x12c41c588c50cea 0x2ac011856f0192 0x1a619b8095003a))) (q (q (w 0x57c03482fd0911 0x2ac04a802302b6 0xd3404a819c8047 0x8c00e83050ac2) (w 0x1a619b84b10716 0x97c0a684ff002d 0x145c18640ab8652 0x1a406184190156)) (q (w 0x1584355834d06de 0x8c18283070642 0x74258838b070e 0xc341a64023866e) (w 0xe2c43c83370ac2 0x1a6258801d0046 0x12c4011838b10f1 0x1e7c06e84188157)))))))) (q (q (q (q (q (q (q (w 0x15841a5834d06da 0x12c41c380690156 0x8c00180c9003a 0xc32034c337012a) (w 0xdbc20c80dd0aa6 0xc842b086ab069a 0x1a40308a5b060a 0x7401180030192)) (q (w 0x25425883870716 0xdac456401d866e 0xcdc00e856106da 0x106c4558a5c8047) (w 0x32c09a87e1083a 0x1072034c337012a 0x8c00e8387021e 0x2ac29680688157))) (q (q (w 0x1d8a011c023003a 0x1414363406991aa 0x3761e88a7e8157 0x1a2055c0230155) (w 0xf3c27f807307b6 0xd1c44c85710b3a 0xd3427f86c680d3 0x1d1c034875d0806)) (q (w 0x128c1c582b905a2 0x1bf430e82210156 0xafc011801d0d8e 0x2ae039801c80d3) (w 0xc1433b803f02f5 0xdc41b68c6a826b 0xe2c33381350d62 0x25417880c7070e)))) (q (q (q (w 0x1cac19b80ab003a 0x4d633386d68157 0x4e63f2840f0736 0x4e42bb823d0b31) (w 0xc14184832b0bd2 0xe1c1c5867b00be 0x7404a82f1018e 0xb6c27e83508273)) (q (w 0x18c01580f31002 0x4e425180cb15a6 0x1a400e80950156 0x20041b582408157) (w 0x32c031802b01e6 0x3ce19b801d012a 0x20ec33d82210c15 0x31c1c3838b0a2e))) (q (q (w 0x2ac10f822501e6 0x1c2a055c01d012a 0xbc41c388150cce 0x2ac35e872b0156) (w 0xd8c01584f48157 0x28e416780950196 0x1fba079c0ab05a6 0x31c0ad815f10ba)) (q (w 0x25405582d301e6 0x23040cd40ab803a 0xe1c00e80c7012a 0x4e625386d481e7) (w 0x1dc627813f902a 0x9bc0c1818b030a 0x132c04882550612 0x19dc21c8cf302ea))))) (q (q (q (q (w 0x24602f810b0876 0x1dec159882719d5 0xd3413f83051836 0xb4c16380911836) (w 0xe1c1c580f300be 0x2ac034801d018e 0x112c5374069866e 0x7403180290d86)) (q (w 0x2b4c04a80cb0056 0xd8c27a409180d2 0xa40158091059e 0x93c04a80690196) (w 0x4045f0402b803a 0x128c1ae8371021e 0x7401580c101ba 0x141433d4069812a))) (q (q (w 0x2fc251806905a2 0x7404a802b0182 0x740898ab88057 0x1e43614069866e) (w 0x246015806880f3 0xd8c3e485050279 0x2541c584a314fe 0x44c18340918122)) (q (w 0xae00e802b0122 0x5842bf834d115d 0x57c27f85050a06 0x4a400e809504aa) (w 0x1caa048c3370056 0x4a400e8091018e 0x1aac4c040918056 0x328432083250bf6)))) (q (q (q (w 0xc1c1828801049e 0x45c0118ad30716 0x74048805f0056 0xdbc2204023866e) (w 0x2541ae8a7f06e2 0xac00e80230182 0x741688068803b 0xeac3dd401d8122)) (q (w 0x2812011c3370712 0x741c6402b803a 0x7449b8c1a80d3 0x135a048c003019a) (w 0x35c05184f112da 0x25608280ff06f2 0xd1417782eb1441 0x23fc2138095020a))) (q (q (w 0x2ae19b801d126e 0x2ac4ba806f13e1 0x24412588ff084e 0x7401589370276) (w 0xcdc00180cd0192 0x24609d80fe8057 0x32401580ab81b6 0x2ac064402b8006)) (q (w 0xd8400040ab8006 0xc04880c8817f 0x44088c1a8197 0x5d40fb8c1a81b7) (w 0x244421340dd866e 0xb5412580dd10ae 0x10c173827f01b6 0x6d462f806d020a)))))) (q (q (q (q (q (w 0xcdc09d826303c6 0x21944f9809480db 0x25609d83550496 0xc1658c3b01b9) (w 0xd0454582bc81b7 0x36c08283e313a6 0x51405280d7012a 0x28c00581e7032a)) (q (w 0xcdc09d80d904c6 0x35e4f9830c812b 0x41206dc82f0209 0x65404a80d70002) (w 0x334131806d0016 0x364055802b0276 0x32406580a50146 0x131a015c3370006))) (q (q (w 0x8bc043406d866e 0x7c419640878276 0x30a419b813b1912 0x32409d802b010e) (w 0x364048402b8006 0x2460618164810f 0x25613c83eb017d 0x2ae4f18337110d)) (q (w 0x9fa065c1431169 0xcdc3fb40cd866e 0x36619b87aa81af 0x1f1206ec3370ac1) (w 0xcdc44e40f3866e 0x4f619b88b28203 0x242a0a6c3370f75 0xcdc452414f866e)))) (q (q (q (w 0x61619b876482f7 0x2a0c3c3370951 0xcdc003400b866e 0x65619b89e6800f) (w 0x27320cdc33710e5 0xcdc354419d866e 0x79e19b89ca83c7 0x274a0f8c3370f35)) (q (w 0xcdc51641f7866e 0x8be19b8a2e8447 0x20a211cc3370779 0xcdc559423d866e) (w 0x97e19b8a428483 0x2a7213bc3370fb5 0xcdc55c427f866e 0xae619b85d68567))) (q (q (w 0x26ca163c33710c1 0xcdc54442d7866e 0xc0619b8afc85fb 0x1ac2183c3371355) (w 0xcdc4ca431b866e 0xcb619b8aee864b 0x2daa1a0c3371135 0xcdc36f4347866e)) (q (w 0xd8e19b8bc086c3 0x320a1b5c3370a21 0xcdc347436f866e 0xdee19b887a86e3) (w 0x1fea1c4c3370821 0xcdc668439b866e 0xf1e19b8910877b 0x291a1e7c33716b9))))) (q (q (q (q (w 0xcdc25d43d1866e 0xffe19b891287fb 0x9ea057c337015d 0xcdc2a6427b866e) (w 0xa7619b829c8803 0x1ad21ddc3370775 0xcdc59b4403866e 0x104619b8c16880b)) (q (w 0x1efa045c3370115 0xcdc0eb4415866e 0x3de19b80f683af 0x229a21bc33717d9) (w 0xcdc5b04439866e 0x112e19b88f48883 0x1e72227c337115d 0xcdc48f4465866e))) (q (q (w 0x11be19b8bee88d3 0x1e2a23cc3371359 0xcdc4264489866e 0x12c619b8b2e8953) (w 0x284a25bc3370d19 0xcdc21a44bb866e 0x131e19b893c886b 0x24fa211c3370845)) (q (w 0xcdc19d44cd866e 0x12be19b84ae8677 0x89a1e5c3370795 0xcdc5944227866e) (w 0xcce19b833289a3 0x1eca27ac3370d4d 0xcdc4a544f7866e 0xee619b83b88a23)))) (q (q (q (w 0x52a209c3370825 0xcdc2f1414b866e 0x148619b86448a33 0xd121e0c3370781) (w 0xcdc2fb4345866e 0x14a619b85b68a4f 0x1c22272c33709c9 0xcdc1f8452b866e)) (q (w 0x14b619b858a87e3 0x1bfa19cc3370671 0xcdc16e452f866e 0x3be19b80ee85bb) (w 0x2b5a233c33708cd 0xcdc07a4537866e 0x151619b85fa81eb 0x2212049c3370125))) (q (q (w 0xcdc0f2454d866e 0xcde1ed88d483cb 0x1bd4299821b0d7d 0x11dc0d086db0496) (w 0x176c29e8571021a 0x99c2b185670f5a 0x87435f41a184d6 0x1e9c10c86be8437)) (q (w 0x70c12586f50436 0x6860d087cb0db6 0x1c7430a83b718f5 0x2b4059870d0e2a) (w 0x4343b4850309f2 0x16fc2de85550b22 0x994282870f04ce 0x77412586f48387))))))) (q (q (q (q (w 0x9b421841a18342 0x70c0df81a10d06 0x7463d41a188da 0x3436d41bf926e) (w 0x86a136c24b0437 0x3d4389421b84a2 0x1440d08b390246 0x1c7438782530cba)) (q (w 0x13fc27c85050db6 0x86c13786f5001a 0x6fa07ac26d0e1a 0x9b62f381a1832a) (w 0x13e4282871d0e1e 0x7dc08140f581ea 0x10944f184cc8863 0x3341bb82048a7b))) (q (q (w 0x10943e089a5111a 0x114c19e81c086ef 0x1414212871d0e1e 0x3d438b84ff09f2) (w 0x3e432e40f58436 0x140c38a421b8db6 0x122438940f581ea 0x2ce408f81230bde)) (q (w 0x153e08b86f50cba 0x6fc386456184a6 0x5432e81950b76 0x1c642b0871f04a6) (w 0x140c38a86f501ea 0x141438784f90e3a 0x239438f456189fe 0x15a60bf84ee8acb)))) (q (q (q (w 0x8ba2b0c5610d45 0x1c4c18485ef026e 0x1e64179865d009a 0x99c132876905f2) (w 0xfa40f183c6826f 0x122c28f86f10f9e 0x4dc2c685db08e2 0x1c34135826709b6)) (q (w 0x92c2b041378e3e 0xbce6698716845f 0x3d438c81370d45 0x4dc2b28716826f) (w 0x35427f84f90e3a 0x1c3a09bc2f1045e 0x6fa09bc1370a0a 0x49c15842f9875e))) (q (q (w 0x1dc38781bf0752 0x35428184ff0a0a 0x4dc386822f0216 0x10940e182f288e3) (w 0x2004158811d008a 0x6541d487130c2a 0x6fc14883af076e 0x13e4282871d0e1e)) (w 0x99c06a850309fe 0x8bc36d86a304d6 0x11c432e81370e1a 0x26f)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,995415378846400626),(3,98967590600839),(5,98967590600843),(6,16173719607),(7,67705675727151245697269793),(9,389329552765864932019075665589778470084630),(10,139104932700274),(11,15100780598),(12,1121525515335147634),(13,1121523315909451977),(14,14161666199),(15,3579082724901046706193),(17,8006855315719552426126),(18,977368534273679392),(21,7121154867514808877195),(23,1121530463406276722),(27,1008911880251703329),(28,128102769434758),(35,864778000343892001),(37,3624255518),(39,123705595158582),(42,64080706283422559432220811),(51,69823399137573463825432678),(52,972895730905170071),(54,123709487816849),(55,9335020892325443477618),(56,9335137991967364071457),(57,16644300855),(58,136354274689230),(59,16643448862),(60,15436832979),(61,9187523502581048737944),(65,827020117424760866123944673294),(67,869296443445420183),(69,75264118786712700137881800),(70,9335174030110903435477),(71,1008911880117420065),(72,7932879158553416450186),(73,1017933926738903154),(74,66801084584032741841150098),(75,15435522103),(76,7933045805483658739859),(77,264946674421302480245042307089),(85,1085496717980836020),(87,63173163197345761804320904),(88,9335065932173229138073),(90,240186664709775253519741476889),(91,117658348617751),(93,16979484705),(95,66801195282514881545879698),(101,1013428677173059741),(102,14228750536),(104,7674777867756701311112),(105,8302030246898272804978),(106,15436562487),(107,1139534414675706009),(108,119311441690777),(109,7563930770129036624011),(110,123709286916303),(112,123709487775768),(115,11142342363015744405542),(119,8154420248466060157078),(121,968386083359498375),(122,16173785143),(123,9335174030111171772494),(125,1044962122311098536),(126,8006823787224095662222),(128,123709622509772),(131,1121517265977491514),(146,711652313672458273),(147,571996912696964135681015406706),(148,442401),(150,4685796232327918636607165634232434),(153,76171514199764863649734771),(154,1121528812862554166),(155,11677491255),(156,614052415218981403631745884192),(158,132506252378321),(159,614076292094291172356654489632),(162,106114214731921),(165,1139547610023469201),(166,977397681265098894),(167,75264635363109005894017224),(168,9150593972440189042721),(170,864778000343957537),(171,139103053611165),(172,91819019944070),(173,94018043199622),(174,98416089710726),(175,124804368777350),(176,14362001441),(177,92918531571846),(178,95117554827398),(179,99515601338502),(182,76473745654660274002067534),(184,139104395567159),(185,75264635322574959376261330),(186,15705333875),(188,1581102),(189,136904298930380),(190,264946674421302480245042307086),(192,1040455772629491847),(193,95668787273862),(194,76171477279255118197964914),(195,76171514199766513923891408),(202,136903762043084),(204,1139547609419292786),(205,1139547609688015048),(206,1085491220020125856),(208,1121523315238363340),(209,8670987641972487217325),(211,1085496717980688557),(212,6775032974612055878588697816588302),(215,8892389103253648261258),(216,1053944579064430763),(217,1053937981860438154),(220,1121520016703488160),(223,127008090284239),(224,9187564043225575850098),(226,14206428078128464511811598),(228,136355616604215),(229,71335294263840300300902575),(235,8523382166934332252302),(239,6862900447730471485473),(241,9335174018015335997554),(242,9187564043225642967215),(243,1085491220020101280),(244,616566985905080858782836391990),(245,40047212626786383767648961849900335248),(248,14832836817),(251,121510733349021),(253,127008157278374),(255,1080969475833340078),(257,2064499),(258,120960977657970),(259,102816485367922),(260,99517816004722),(261,102816350888050),(262,102266662445202),(264,990894184616665234),(266,7969808679346279465096),(269,102265185329219),(273,9335174031760506552529),(274,136352327991353),(275,9187564043223227007144),(282,1121530463137374361),(284,136903761952921),(285,9335169526511544615112),(286,74962256311735308865028210),(288,120410953367702),(291,6711361570),(292,14362820694),(300,8264825924603047305240),(301,1139547611097473138),(302,139104932995265),(303,968387729405624455),(304,12953460790),(308,1139547611097047154),(310,1121528813870309583),(311,1425454),(312,14499591248083033849922),(315,1040449725315334286),(317,1139534415279677585),(318,616567892599378012461369319538),(319,120410550649032),(321,7600923336362504347663),(322,12027736550504451858438),(325,1085481323139809415),(327,118210990121095),(333,569518312461471699435135221875),(334,9187564039927309656240),(335,1080947480969355321),(337,111225603132089712731619362),(339,12987016787981905428497),(341,532377693172994132397702389902),(343,109412682498185),(345,120410416431246),(347,1013428127618302105),(348,98968060395688),(349,1445717610041507888),(352,1843254),(355,1139531116342493384),(363,139102919475400),(366,76472860098354195905904797),(368,12322785372643577421855),(369,70424098393610353373347857),(380,1121523315909517519),(382,9335092953221707718855),(384,123709286916241),(385,9187451444438664429682),(387,1085491220020134100),(389,15436726350),(390,2031731),(391,120410952581174),(394,14563565622),(395,8855486620552029077654),(397,132505379938511),(402,9187460452737296728210),(406,1085495068646342832),(409,616566985831266860341619441778),(411,139104931954781),(412,596758131850837821648973447282),(413,8523413693780991525032),(414,1044962122311016622),(416,16980320465),(417,9335174030106943537182),(418,9187446934790850691186),(419,995413729243398294),(420,14508844018487257410486286),(422,118211795902578),(424,120410819158130),(425,117112149532786),(426,120410953375858),(428,118211661160562),(429,120410684416114),(431,986405979695497331),(432,1139547607271710834),(433,123705595469969),(434,102266997989527),(435,1139534415615697111),(437,98967590600819),(439,8523373161384681005198),(440,76473708761179823500034248),(442,75264524642103368145567896),(443,8892389116448727556210),(445,8302003222002040750194),(447,12322825909438941618190),(452,1139534415347245265),(455,7969961829224621981831),(457,1121528812863619241),(461,9335038907827156017351),(465,279794095989244148338743451662),(466,2434136767347830231678982132613144),(476,1121528813467697312),(477,132506251927705),(478,8302021240799134081227),(479,1058470171138973835),(480,8302003195060381950066),(482,1013428127752511641),(483,69823546729544850863652978),(484,74961702814824861019668632),(485,75264155635162102235725938),(486,7637875372410497278094),(487,1013431426757615773),(488,123709890822301),(489,990912328974811250),(498,126454440845342),(503,1013428126544494616),(504,9187564039927443488925),(506,139103321661585),(508,67706930159792552986853409),(509,554659706595276793534137548833),(510,132505379938449),(511,8043744285425212391538),(512,616562451916671906465533198450),(513,9335174009766783688818),(514,1013428127618662560),(516,827016490425324027076103684110),(520,98967926169768),(521,9335174024612942643314),(522,116562259992721),(528,1085495067438080145),(529,8523391177432659263602),(530,129208120270962),(531,15705358563),(532,15436898419),(533,623993417178057513059625566343),(534,1013428677374484683),(535,540489686490611746),(536,986398280295620756),(537,75264229494198740293148786),(538,8892371096552592826482),(539,9335110971468507898056),(540,968390482009923719),(542,1621353596187115559),(544,98967590600871),(547,616564265785070719723181252782),(549,986403230782185611),(551,8523413693781327339694),(552,34153888587224431340994577),(559,8486475169637500330190),(560,65289668969503738597408801),(562,1067469673812541582),(563,1013428127551463581),(564,9335174016363585175666),(565,1117024664621220008),(567,1139543211104600221),(569,13355929156955920621615),(570,120959232352409),(572,1085495068377948360),(573,8782530966338077492384473463119886),(576,1058470170803470504),(577,9298240006262598221958),(578,19647073926784454924361742),(580,1121520013012082833),(583,4021867640762111950914),(584,1121528812594897041),(590,1121528813870252205),(593,1753174),(595,36574175444396339576037408),(596,986402131270672523),(597,1135039063399170220),(599,1139543212648366280),(600,129207314800782),(601,34155733468823776722993184),(603,626464158805286995980201558130),(604,716158662482206859),(605,1013428124397052049),(607,76473450461719648668385394),(610,73753072219680453824766066),(611,76473745564587181741637746),(612,959382729845350548),(613,134705409843314),(614,1058472920589369458),(615,1121525513992953970),(616,614091105900292572029103235270),(617,134155586912370),(618,134155586650226),(619,134154512908402),(620,124258908258418),(621,139104933027954),(622,136905641074802),(623,136905640812658),(624,139104664330354),(625,139104664068210),(626,76171477279255118063509618),(629,1950076232918024206),(630,9150688560678224183411),(631,1058472919313989746),(632,1135043461982617780),(634,1139534414810308722),(635,1058466323519627468),(644,123709756276893),(645,1117024664621220021),(646,977373488317800582),(648,1139547610023665778),(652,123709756219537),(656,76473450461724046782029938),(659,75264155662188648540119154),(660,8302030246898474532978),(661,75264524642104469267742834),(662,76473192207307015183794383),(663,9335174015815440072885),(664,11142315338119445266446),(665,11806425149669892284448),(666,1121523314097250473),(667,1013428677307007133),(668,29319698112943135964528654),(669,34155733468823776454246414),(670,8892389116448593272946),(671,86321931640977),(672,160949132097932087276167487502),(673,12987016787981637378080),(674,7933054828629254725777),(675,3547417),(676,1058466323519627465),(677,3383583),(678,1013431426891849943),(679,1121501870935269409),(681,1121530462063755417),(682,3547423),(683,72846451650959024357851345),(684,66196436693305054948753422),(685,7969961829223145652376),(686,8265136759850902552728),(687,1139547609419415666),(692,8671010155020405497970),(693,1008893184392781883),(697,8707921672962785812686),(700,40047760311273757084720126559883165810),(701,14942313105852063088706),(702,9335174029561080512725),(704,1008926173902405691),(706,85771705991302),(708,9298280537015010918515),(711,3481935),(712,3514703),(714,69823546689005306451968114),(715,1062978720179503218),(716,1302574),(717,747788326361744865268194467854),(720,1013428676904624273),(721,8523382168583667310797),(722,68008977147258766149017623),(725,279807093454708262015361998880),(726,9298244509318241714379),(728,837768498281513018),(730,139104932815061),(732,2973999),(733,34155069282441135797829663),(736,968361891486376071),(737,121510330515570),(739,1139547609419415733),(741,9150621011632421322785),(742,62871522110316105037971601),(743,986407080079573106),(745,7895922622210304516235),(746,120410953326706),(748,9187518995133734576262),(749,3416427),(750,1040445877024571527),(751,1062978720179241074),(752,62265583384411803342684294),(754,139102986608754),(757,837748701635272720),(761,995394484165582994),(770,1017933926738837618),(772,995415378846400567),(774,70730683825120790760251596),(781,9150593953747551846433),(783,8043748803317685526583),(784,1053959973031501867),(787,134702188298408),(788,75264635318065312367788238),(792,9003029041347177382002),(793,75264635367604908268863694),(795,119859250954271),(797,119859720716319),(798,139104060448968),(800,1008911880117485601),(805,76473745654671270729228504),(808,9335174030110903435433),(809,139104395952333),(810,9335137983717805637662),(816,126458199785502),(819,1139547611097399374),(823,8560329705974331482318),(826,1058460275534569670),(829,80273610948662),(830,1523770),(831,837749804301860922),(832,58033826439365945212018721),(835,15705227370),(836,981864992377716826),(837,1008886590141939808),(840,16107659376),(841,1531950),(842,124259646742642),(843,1139542662825025650),(844,124259109585010),(846,138550546104488),(848,71335294367430789385797746),(850,130868618297737561342558240),(854,1139547609016713330),(857,86441110935733452277014553),(859,120960977100914),(865,1884374),(882,2031772),(883,9298276030114096889970),(887,1139534415279685789),(892,116010960453811),(898,8855365002463449587776),(899,995409880751382726),(909,1085494517682487497),(912,8855419053355559501905),(914,842271545871089778),(915,120410953302130),(917,1753143),(919,124259512524914),(921,1085494517279621265),(922,1013430876330533009),(923,1139547610761887858),(924,1139540463198052466),(925,15436791923),(926,7564079388915934544008),(929,2031830),(930,2064598),(932,8043591158639565955103),(933,139103322153074),(937,2398324453952106733582),(939,9187491979034468393074),(947,9187464955233519591538),(948,12322780866295170981919),(951,9187564043225643262066),(954,15705358442),(957,2031846),(960,9187564043226247241842),(962,1139534964968824946),(966,139103322087597),(968,986407080079966322),(971,1080969473349263407),(976,1035947773545725983),(978,1589806406348177440),(979,19647110820264355939139598),(980,1058473471284658290),(982,3383599),(983,23879015370789649801011222),(986,74962256293718162583183475),(990,139102986543307),(995,623996741871657927175801028654),(998,1008911880251637793),(1000,9187537021627811831922),(1001,118211527385238),(1002,10551974489564368805902),(1003,102266997989522),(1004,1139543212648366288),(1006,1121515067424546930),(1007,75264524660127114651353202),(1009,981904029939548275),(1010,3514721),(1012,53199119357152700186869899),(1013,1013426478417846350),(1014,1950137255880548374),(1015,138548264124550),(1016,1085491220020134095),(1017,1117015867454496920),(1018,1040449725382910154),(1020,139104932954226),(1022,139102919450829),(1024,113813212414094),(1025,1013428677710078112),(1026,16644685902),(1027,14362869824),(1028,14362591262),(1032,8523377665534265466995),(1033,16644292638),(1034,16644571200),(1035,139102919516373),(1036,16644833376),(1037,1139547610090455154),(1038,981902930294153331),(1039,139103322202322),(1040,3383631),(1043,1139547610493419634),(1048,124259378307186),(1049,14508844000472858901004302),(1050,972895731307430035),(1051,132505111175335),(1052,138553901891770),(1054,7969961827575354515570),(1055,3481969),(1058,6494024117452704669832),(1059,1139539363418038378),(1061,1135037413930401964),(1063,455612715245090992391564951686),(1064,8080646800015688802418),(1065,10551893420373096783894),(1066,1058472920589443186),(1069,129207784038539),(1073,76171182131349938308202610),(1074,139102919475357),(1075,139102986346675),(1076,1121520564580032626),(1077,1121530463406317682),(1078,106115221422134),(1079,1017937225139748978),(1083,6862999541770848927915),(1084,7674777888649368551563),(1086,972895730905194646),(1087,1013428127551529110),(1088,71032952232058840738758770),(1089,1040449725315760270),(1092,9150670557827942711496),(1093,986407080079450226),(1094,1099002568590942322),(1095,972895727683526770),(1096,1139547610090717298),(1098,14698561741),(1099,1049462423001170121),(1103,1017931727581429874),(1105,1139534962686836850),(1108,1139547610493157490),(1114,123709555318944),(1115,123709823721632),(1116,1017928976990093426),(1117,119310837670039),(1118,932333094467453067),(1119,139103993290957),(1121,986406529921523826),(1124,783705503623798799),(1125,8634058125577939419334),(1127,1013430876196315281),(1128,127007620407462),(1129,1139534963089514610),(1130,139104932823154),(1131,8338910223695174844530),(1133,1121515067826962569),(1134,1121528813870252208),(1136,1040449725517127830),(1137,1139539913509396685),(1138,1139547610694869106),(1139,1058472919582457970),(1140,12483190842),(1141,1008927275696242721),(1142,9187537021625127215218),(1144,810742502202261534),(1147,120410952876146),(1148,1139528917520367730),(1149,74962293205176722878677106),(1151,8338901217047823728754),(1152,118761685926023),(1153,1008893188419813409),(1155,1139547610694393970),(1156,111225344855148633803726895),(1158,1121520017039089872),(1159,1121523315976634537),(1162,1058473471284396146),(1163,1121530462734917785),(1164,1121530463808970968),(1165,1058460275534078091),(1166,1121520566325100658),(1168,995413728974946418),(1169,75264303281175584350568562),(1171,1058466323384852594),(1172,123708816728209),(1173,1017931725836279922),(1174,9187537018878160076914),(1175,8707921672962785788108),(1176,139102516387954),(1177,711654513233231905),(1178,623994324019996184319509495980),(1180,1121528814205984976),(1181,8671010164368401842290),(1184,981868287690530839),(1185,15436218384),(1187,8338896712343852466290),(1188,9298240006267967611082),(1190,986406525491798130),(1191,1121515066619011186),(1192,15237492522483032907790),(1193,16107069552),(1194,1753203),(1196,9150666051479267909830),(1197,129207382008015),(1198,14765744203),(1200,1121523315305160857),(1201,118211594018951),(1202,16980541533),(1203,76473450479738995382894798),(1205,1121523315976560841),(1207,123709756268701),(1208,139104396075228),(1209,972895731106177177),(1212,136354073100319),(1214,70427898814747242860322966),(1217,14832853046),(1220,1085494518957662409),(1221,1121523315976626377),(1222,1040450275608436886),(1223,990909026748571801),(1225,9335137998014275797193),(1227,111230473491362686312390704),(1228,1085495067505336465),(1235,9298240006267967594698),(1236,16911810590),(1239,139103053766856),(1243,139102919065757),(1244,14698496093),(1248,127008761258150),(1250,1040450275608019079),(1251,9335137988668561154249),(1258,1040450275608092807),(1260,1044962122310992040),(1261,1139544862318362829),(1262,1121523315238314134),(1263,1044962122311327951),(1264,9187523510829668040878),(1265,1085496717980852429),(1266,1139547611030438069),(1269,8560329705974532849870),(1273,1121523865061171353),(1274,139102986543277),(1276,139104932823221),(1277,139103993299149),(1278,9335174030111171870889),(1281,14765236257),(1284,8670987639222433071242),(1286,76171514199766513923932334),(1287,139104932765853),(1291,139104932954293),(1293,9298240006267967594703),(1296,1062978718636040331),(1297,927828394320977935),(1304,1013431422797717534),(1306,9187564043226247004313),(1310,1013428126947156118),(1312,579421832554398342737652990090),(1314,981843547941068854),(1316,98967590600758),(1321,119857371111478),(1326,981904030141407378),(1328,119850727292959),(1329,119859250118687),(1330,12952453150),(1333,1044962122311000233),(1334,123709823361177),(1335,70730204160228680669446282),(1336,8043645194136902647841),(1337,1085495068646301872),(1340,8597119583838906024081),(1342,932325396946477110),(1343,995415378779332754),(1346,5866708692315268587574),(1351,968388282986668167),(1355,972895730300936330),(1357,98416425255046),(1361,8486470663288824971407),(1365,1040455772025503878),(1371,1040455773166624934),(1374,8523413693780991524998),(1375,9335151502766045298844),(1378,72543814313632103021019278),(1381,1044962121573064870),(1382,128107534688406),(1384,127008760782983),(1388,1040450824827379878),(1391,129207784546474),(1393,932325396946477086),(1395,1085496717980573866),(1396,14631485530),(1397,1139539913509134509),(1400,12322906976431257542670),(1402,9187564045975429071022),(1403,99516541018265),(1405,1121523315976298665),(1407,1035951624186191974),(1409,12987016787981905813536),(1410,1013431425616298014),(1413,65289410719586457463455889),(1414,65894353330339971014918343),(1416,1121528814205984944),(1418,864776900563828769),(1420,71032730763038616022532234),(1421,1117024664621293736),(1423,4564077006535383658608659358941318),(1425,8892344068353730928655),(1426,9187347845151808798750),(1427,1058472916629209118),(1429,8634058125027780444298),(1432,1080977166776803382),(1436,105563720744993),(1437,927828388281180175),(1438,139103053766710),(1440,1013430876397363345),(1441,1008925627905581208),(1443,720663361621205131),(1445,9150666051479267508390),(1446,8707921672960638042284),(1450,13355924648408021327914),(1452,128103306305670),(1455,124806650757288),(1460,129207314825355),(1463,136903225057464),(1465,1040418382992457758),(1471,9187564043226314031272),(1472,1053944571010342955),(1473,98967590600860),(1474,1008905284121591904),(1477,139103322218696),(1478,1008893188151312417),(1488,1008926169741352991),(1489,23878056036510077672480790),(1490,2398328957001978265617),(1493,1135030266232520905),(1494,1040445877024596103),(1497,1121530463808970936),(1500,1139539912234213546),(1507,87971467567251),(1519,11142189231282564972561),(1521,1121524407836917814),(1523,75264635291046463315312792),(1524,1121528812259319953),(1530,1062978719373934731),(1533,138553096355871),(1534,138553095315487),(1535,981890284366577728),(1536,1121528813870317752),(1538,1135020358949396495),(1539,1117012566838542367),(1541,23878388113937700028153887),(1542,1085494517749383337),(1545,981890284365807647),(1546,9335174030110903369933),(1549,1884275),(1550,1008911880251736097),(1551,2064632),(1557,1008893188419747873),(1559,74962256293718159831400582),(1564,16644522042),(1568,138553096355998),(1570,8855301930079440609313),(1572,837753099681783832),(1575,16644964464),(1577,8265123235304366096417),(1578,711654513232846881),(1580,1135035761440448555),(1582,810735904394248338),(1583,869295894763380881),(1585,1053944574500364319),(1598,1058470170803527819),(1599,74961665925842512922214550),(1605,4219251282054889275498432847495302),(1610,5866767257255587995782),(1612,9150620975342161502241),(1616,1008911879848984609),(1618,1135012669817626657),(1619,1080952431926517872),(1626,6862900444434688688219),(1631,10537304097),(1638,138553565913247),(1643,8892371093803142553798),(1646,702645114417717281),(1647,1135030815988326615),(1648,123709890977992),(1649,74962256293718157952106630),(1653,2064614),(1654,75264524642109967430238414),(1662,118761685377159),(1663,15436611648),(1675,16108011632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568399 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10940df8831089d 0xb1c2a488508387 0x532117c355059e 0x97a135c0650526) (w 0x209c38f406580ca 0x94412a821a8527 0x22540ca421b826e 0xa4a163c1bf0563)) (q (w 0x12cc1cc8791087e 0x24c2a782c70e1a 0x994128824d04aa 0x4dc07a871904ce) (w 0x13e438e85030e2a 0x1c3c10d871106aa 0x24a07ac4ff0a0a 0x1c7a09bc42504a2))) (q (q (w 0x141438783af0826 0x1c5427c871d09fe 0x3d607a87130a06 0x1e441468ce107a9) (w 0x2254080421b86aa 0x247210dc3550436 0x14f419c426586a2 0xe9c0a642678fbe)) (q (w 0x1afa149c291037e 0xeec19f40f581ea 0xfd406b80b10836 0x2c6a058c3f7116e) (w 0xb642ee80dd09ba 0x12042ef8adf092e 0x22e410982430572 0x1ea40c784d309b2)))) (q (q (q (w 0x109456880050006 0x155c11e40d789de 0x9d434c886f099e 0x10b2109c7a9084a) (w 0x137428780cd05ca 0x307c0178459125a 0x13bc3d4818f084a 0x24ec4b8823c858f)) (q (w 0x84c1ae82930002 0x2b4416388e501ae 0x35e2128003000a 0x13340668001112d) (w 0x75444f8adf0526 0x1ea42778251039e 0xa4e06b84251556 0x2c6c163c3531239))) (q (q (w 0xb6418280dd0aae 0xd72172c18f02b2 0xb9400488b90426 0x73c0ea88e715be) (w 0x2aac3d484ef04a2 0x35e14980d7084a 0x3ea109c51d082d 0x22e41098185121e)) (q (w 0xb64318800906ba 0xa2415482ad051a 0x133447385df019a 0x84e06b842515be) (w 0x94610984dd10d5 0xb40ac82d31101 0x12ac0b48b4b08d6 0xc14c402d884a))))) (q (q (q (q (w 0xd3401687f105b2 0x133447385df06a6 0x1a5413a80d715be 0xb612884250426) (w 0x15442c787691009 0x45c5938b23021a 0x6741298417015a 0xa6445c87c70722)) (q (w 0x189c215845714d6 0x177c1408ae70fe2 0x2b7c26688e7057e 0x1a6434a827501ae) (w 0x139421284d30426 0x22e20cec251005a 0x12ac0b4846b01f6 0x9d456f85df033a))) (q (q (w 0xb412884250426 0xb6417d886e805b 0x2b7c473802d0012 0x1794212821301ae) (w 0xb621282130d2a 0x105c15485e50199 0x1474000863081f7 0x179207dc0fb0d2a)) (q (w 0x3ec14480cd1716 0x35c24c84cd084a 0x67606e857281f7 0x332109c3851619) (w 0x1492128c289058a 0x1ce42cb82510d42 0x220207dc0d701f6 0x134c0c2890d0a1e)))) (q (q (q (w 0x3ec06b84250426 0x1a841398213882e 0x10940ce8251125e 0x105a0cec59701ae) (w 0x20c434a892f05f6 0x10942cb819d04f2 0x1094437419d81ae 0x15e4121889e84a3)) (q (w 0x1a5443187f104a2 0x9d413c88310d32 0x67423e80fb084a 0x5ac4ec4243805a) (w 0x84a128c20d084a 0x67406682ef05da 0x71c4ec42138486 0xab4431832d0312))) (q (q (w 0x35c21282731382 0xb40ce847d01f6 0x2dc0e241898486 0x106c0888117164e) (w 0x5ac278890f0786 0x5dc0e886b90306 0xa5417780fb033e 0xa4431880cd05da)) (q (w 0x84c2328045084a 0x67423e80d70312 0x13c20e2c243005a 0x2d2a0e3c16b08b6) (w 0x18c422281c70802 0x84c4f18291038a 0x6dc1218189019a 0x35c01680fb033a)))))) (q (q (q (q (q (w 0x446a402d884a 0x3ee16480cc81af 0x4920c4c3570481 0x67601b815500da) (w 0x184c2f681190cb5 0x1e941534125824a 0x233c08041b78256 0x1d8c0368602838b)) (q (w 0x19cc327811d0232 0x71e4b7864e8233 0x74606684cd1319 0x307a109c50f005d) (w 0x2fc109823d12e2 0xdbc3d4839706aa 0xa5c568893b10aa 0x10940018005138a))) (q (q (w 0x165c17389fa847b 0x10943c281d10932 0xd644a381848483 0x9420c2c4250012) (w 0x30ba121c20d0a16 0x6ac12186e702d6 0xd340e8827315be 0x61424184251172)) (q (w 0xd341c84243847a 0x90a0e8c4cd03a2 0x125424182e918fa 0x8f40c281d1084a) (w 0x6140ad80410b2e 0x10940e88adf047a 0x1354108864e8083 0x22e41c2892309be)))) (q (q (q (w 0x6b413b89211556 0x2442d82cd0356 0x10940e88adf047a 0x21da0c2c2410082) (w 0x8240e7818302d2 0x24ac21984d9122a 0x1040c2815b06b2 0x10940e88adf047a)) (q (w 0x94c37640418482 0x616097811482b7 0x1e0a0e7c96712e1 0xdfc20741d191aa) (w 0xe7420742118b26 0x90e20a891a8483 0x8f4014829709dd 0x8f653788828053))) (q (q (w 0x1cfa128c29112b1 0xa4e2828025111e 0x192214bc0bd068d 0x223a153cca7178e) (w 0x42c03b84ff076e 0xb960628040855b 0x254c1ac88e11a2d 0x1cfc28286d085e7)) (q (w 0xbea179c2f305f7 0xa4a179c2f3018a 0x31408a811709fe 0x1d7217dc6d105f6) (w 0x1cc1498489188a 0x1b4412782a709fe 0x1412a82f300d6 0x192417d81110012))))) (q (q (q (q (w 0xfcc20d406b82b6 0x37419f4111880a 0x22d45b784dd0602 0xf0c1198917083a) (w 0x2f41c841498292 0x2661ac809882b7 0x9c2149c0f50af5 0x3d4247427181ea)) (q (w 0xbce07a847a854f 0xe92009c0f50025 0x151c00940f581ea 0xaa009c5af0aaa) (w 0x2fc53f402b8012 0xbee08585a4817f 0x2d2196c3f10771 0xc9c19940b5823a))) (q (q (w 0xce6254864e8667 0xaca1a3c2fd0512 0xd4e03082b385a2 0xce6143839b0671) (w 0x112a090c1210ce5 0xb4400e82ff0fa6 0xf641a583390566 0x1e41ec42b385a2)) (q (w 0xd1c2ca42ff85a2 0x241af835305fe 0xf641eb836d0566 0x24c36142b385a2) (w 0x12ec2e942d19836 0xce60ed8bde85ff 0xc7424a8a21035d 0xa4e14985b2835f)))) (q (q (q (w 0x18b21a3c1f10ce9 0x66418b411b8236 0x109445c4317904e 0x1b64091865886a7) (w 0xd7e18885588247 0x10ba0d5c1ab17e9 0xdfe2d38543054a 0x12d21cdc1f91819)) (q (w 0x2f8c0f4437f86fe 0xe8415341e98da2 0x150c2068909073e 0x102439082f6854f) (w 0x18ac08e8670873f 0xe86127812909f2 0x1734286883d15c5 0xe965478089010a))) (q (q (w 0x1054181c3a90605 0x2c940f784ff074a 0x2e3412581290462 0x118c06643a5822e) (w 0x145c28d88f109ba 0x135a1dcc1950fba 0xf92104c20909be 0x22453c818d1596)) (q (w 0xd6410488f103ea 0xee418f83cd15c6 0x31541d28c5f09fe 0x101c0948117171a) (w 0x63612783a1023a 0x13fc59283610ce5 0xe8408e8c550252 0x222c645411d849e))))))) (q (q (q (q (q (q (w 0x109c0ca88c3124e 0x24c29383eb03ee 0x13fc1d2c1050002 0x92c126811d03de) (w 0x6341278b8d18aa 0x101c09481170742 0x181c2038258823b 0x92c0ef411d823a)) (q (w 0x187208ec24f023a 0xf3c082418d81c2 0x209c4288baa83bf 0x22453c85cd0a1a) (w 0xc0c21c8415020a 0x92c40c84ff074a 0x474127824d022e 0x8c440c42598252))) (q (q (w 0x96408e811704c6 0xd843b1423180da 0xd8627f812884b3 0x13fc40c822b04b1) (w 0x7d40f7806d170a 0x7d608e81290462 0x233a115c42513b1 0x8c61d68101160a)) (q (w 0x8c420c85a11609 0x9661d685a08463 0x4620e2c1c50831 0x96408b81c51716) (w 0x4740c681f51206 0xfdc08c41c5849e 0x2e34499811d031a 0x4620fac24f038a)))) (q (q (q (w 0x7d420c841b0712 0x63412781c5171a 0x34a08ec117023a 0x119c0c6c3d1103a) (w 0xec420c83e3083a 0x71405d864e838b 0x2c7a0e2c117023a 0x92c3eb820d02d6)) (q (w 0x2f406183790b86 0x1064294837b01ba 0x4740e283b1083a 0x18ec11841c5822e) (w 0x45c08e81c50a32 0x71608e81c506c6 0x58e061802b02c5 0x33f20fac1450239))) (q (q (w 0x4260b2810901ca 0xfb4291808709d9 0x7d45af80930d3a 0x45c13182290466) (w 0x7dc0844087823a 0x594018828f00fe 0x38c3e980888213 0xac08280ff03ee)) (q (w 0x98c08e80870212 0xed45854087822e 0x21c05e809d0862 0x222043c117023a) (w 0xe4408280bf082a 0x3fc05280e501c6 0x1a22071c2630a7e 0x38c061802b196a))))) (q (q (q (q (w 0x21c08b811d0a7e 0x13fc04940878496 0x1d245af80e38252 0x92c57b85b111e2) (w 0x7bc0fa8117023a 0xd040444087810e 0x129406640e581d2 0x211404481bb0552)) (q (w 0xe441c6816501be 0xd5431b40899202 0xd9447c808881bf 0x2ec06f8391017a) (w 0x7bc131864f01ca 0x5145c181170496 0x21c3178087023a 0x37e043864e8113))) (q (q (w 0x2ec27185530dc9 0x474044822901be 0x343714087810e 0x5ac100824b0252) (w 0x45c114826302de 0x22608e81c5010e 0x8e13b8023037d 0x40a05dc1210c05)) (q (w 0x80404480bb00e2 0x98c051816f02d6 0x8a40e280871856 0x59a038c117023a) (w 0x2260b5884f017a 0x7dc05f8021072d 0xa3c03280eb01de 0x222032c0050186)))) (q (q (q (w 0x8a40b5884f0056 0x19408140898146 0x8a405180710112 0x21c615811d022e) (w 0x32fc6154065838a 0x3a038c1c5010e 0x332003c0070016 0x58c4be400f851a)) (q (w 0x2261db89f30466 0x3c41ca80210071 0x8401580908043 0x8cc4f98089000e) (w 0x2740328117076e 0x21c615811d00e2 0x13e430d4007838a 0x1c0e280870252))) (q (q (w 0x4ac3b14007849e 0x412010c70b0c06 0x28f4047802b812a 0x9c03180f312c6) (w 0x31c002800700ae 0x1f8c1cb4027822e 0x4ac3ac4039872a 0x452032c7010bf2)) (q (w 0x9e0638117004e 0x652038c1170229 0xebc03b4087802a 0x15c0948ca10113) (w 0x42c0038117022a 0x9e4ea8027018e 0x94c01380d50251 0x15e2a6841c804f)))))) (q (q (q (q (q (w 0x45c0188cfd0101 0x24420e87cc8123 0x11840138007022e 0x2460138007022e) (w 0x1402c802b12c5 0x36408b80310102 0x2441d887cd183a 0x1b8a015c007004e)) (q (w 0x77c0aa40598246 0x45c048802b006e 0x1062015c027000e 0x1f3402383b107a2) (w 0x9c0038117024a 0x552048c02b056a 0xc4051c03700da 0xc601380070122))) (q (q (w 0xc041d382dd0231 0x45c0aa812501c2 0x2460158027000e 0xf8c1e880bf071d) (w 0x1405280dd0832 0xec406180ed0056 0x2ee01881170122 0x3b405d85f30831)) (q (w 0x24406183b1042a 0x2460188005022e 0x9c048800711d5 0xa3c48080cd012a) (w 0x3b40528415000a 0xdc01881170186 0x9c04887cd183a 0x23aa018c02b000e)))) (q (q (q (w 0x9c018802b03e2 0x412013c0070122 0x32943b1402b83e2 0x307408b89b70063) (w 0xf8c5014091800e 0xfd432740958122 0x1c04a8155008e 0x3140c440918122)) (q (w 0x2ee40f81c6812b 0x37e04a80270b09 0xe5420e82a904fd 0x3041d88115007e) (w 0xc0402b8b4081cb 0x45c06f80e519ba 0xd2c28480070c72 0x38a02bc1170176))) (q (q (w 0x24404a802702be 0x3041b088f68177 0x230c07e83c681bf 0xf9c1f581f7084e) (w 0x13fc1028093124e 0x37c65080530252 0x15c08b80070176 0x325408a40bb8122)) (q (w 0x2ec320808f0182 0x45c04a8027000e 0x161202bc09100ae 0x19040138129055a) (w 0x23c0608b47000e 0x23e00381170c82 0x4a427f830300e5 0x6c40da87e88123))))) (q (q (q (q (w 0x12e402980c10086 0x1c602d80708177 0x20404281930075 0x15c038861e8077) (w 0x1c608b808f0252 0x41430483cd0a89 0x24403880c10226 0x23c02b81170252)) (q (w 0x5d41a380d880e3 0x2af40df829106b2 0x9c281806511c2 0x4a4032c0071942) (w 0x22f412a80270d16 0x45c0038ca10182 0x4a40328680810b 0x45c12a88bd010a))) (q (q (w 0x1c65080c1004e 0x9c08b85e080cb 0x2160038ca10182 0xe414681570041) (w 0x404280090536 0x3284060802700ca 0x1c402b8105000e 0x22d2010c08f022e)) (q (w 0x8408581170112 0x63420c40398252 0x332032c1010a6e 0x3041e287d306da) (w 0x10640038065162a 0xe420281170202 0xe60108057022e 0x2d02038c1170839)))) (q (q (q (w 0x1c408b811119be 0x2261d6803a810b 0x9ec3f780c51069 0xcbc08080270602) (w 0x21601c8021010a 0x9ec08b82ff0c9d 0xe4042832f0202 0x200c4b9408f8042)) (q (w 0xcbc1808101011e 0x23e01c8021022e 0x9c15b80890839 0x214047811700a6) (w 0x2ce2010c0210072 0x12ea01cc021000e 0xe601c8085822e 0x15c538811f0bd5))) (q (q (w 0x22600380210072 0x45c0448a310831 0xe409280470762 0x15c5ff80070042) (w 0xc401cc0070042 0x542044c021000e 0x1c27c84ff11aa 0x840948c1d02ae)) (q (w 0xe41548089000e 0x149400380308113 0xdc06c82ed03e2 0x23e0108039000e) (w 0x24608b84c90719 0x23c1c680bf11d5 0x22400380210072 0x29404840bf80ae)))))))) (q (q (q (q (q (q (q (w 0x2240478c1d017e 0x1c0108039006e 0x24405e83948123 0xe401b8089011e) (w 0x304a01cc0070042 0x84003865b00ae 0x32642be80308113 0x2242b58007037e)) (q (w 0xc7c195841501b2 0xdc3e6805918a6 0xe40108057000e 0x3741e8898e80b3) (w 0xca41908125008e 0x1c08b803900b2 0xadc3e640398042 0x1660038117024a))) (q (q (w 0xc2038c03900e1 0x174137408982ae 0x8403885ca811f 0xd641c84091800e) (w 0xec400385ca817f 0x16405180210122 0x16601c8021000e 0xdc07081110231)) (q (w 0x34401a80888123 0x1f3460e8037022e 0xfe405e80be8147 0xedc01380010146) (w 0x1c08b81b9006e 0x307402b810506c2 0x8408b80390372 0x22202cc059000e)))) (q (q (q (w 0x15c60e80011022 0x1640df800700e2 0x1c03888eb0042 0x22447540578042) (w 0x15c1d88c1d076a 0xe404880070042 0x8600381170042 0xe60aa806d0249)) (q (w 0xd4461803f0101 0x225414b81f707f2 0x45c1aa82050e4e 0x1f3460e8037004e) (w 0x27404c4035800e 0x8401383f90e4a 0x15e0038c1d006e 0xfec02cc00111d5))) (q (q (w 0x2401a80270086 0x162013c00700ae 0x64405780a5082a 0x2c01988450102) (w 0x2bdc01a81a5007a 0xdc60e80570f9a 0xce08b8021000e 0x29402a82870199)) (q (w 0x41407f80db0002 0x15c0198027007e 0x307401b8117006a 0x9e1b080070f9a) (w 0x1c01380cf0071 0xd604280268067 0xcc1f783f50e15 0x1c2a01cc027000e))))) (q (q (q (q (w 0xe4023803d8162 0x1c08b803307de 0xd43014033804e 0xcc3278673023e) (w 0x2c41fa8046806b 0x9c0038117033a 0x1012003c0350066 0x94c003402780ca)) (q (w 0x23543f740078042 0x1cc27f80930002 0x25a010c15f0cf6 0x19fc0af8021157a) (w 0x170412a82530cf6 0x7e41134021825e 0x31fc1fe88dd0922 0x3fc04e809f0142))) (q (q (w 0x1b02019c0c5025e 0x1b1a01ac6dd004a 0xd429d86e3004a 0xe441cb83990502) (w 0x55c4fd4035800e 0x5f406686d70d9e 0x2a1436089dd03ba 0x1af435d86c50d8e)) (q (w 0xd3c27f8c1b061a 0x93c129803506b2 0x11404a825504de 0x84062818500b6) (w 0x4cc24f80cc806b 0xff418a89dd1272 0xd3c27f8c1b061a 0xcc551403986b2)))) (q (q (q (w 0x16c01a806b0072 0x8601080c5030a 0x212a019c2ab0075 0x1304106835311f2) (w 0x1f40b58169061a 0xcc415788db16b2 0xd61c6832b08be 0x7cc00580a701fd)) (q (w 0x2401a807f03f2 0x12e4060803307fa 0x2e097800300a6 0x2ea015c12f0055) (w 0xd4c1a288db0e7a 0x244a98d17189e 0xcc015838d0552 0xc02984b90182))) (q (q (w 0x7fc62e4035825e 0x12e40608009025e 0x2064039813e8073 0xd401c807f11b6) (w 0xc24015838d0016 0x94c09780070066 0xc12a826f049e 0x8425c80c100a6)) (q (w 0x201418884a68017 0x1cc62788150daa 0x65c03d402b9032 0x1fa019cb590a36) (w 0x1c01580330072 0x954137824f025e 0xe1c06080530006 0x8425c800b003a)))))) (q (q (q (q (q (w 0x7e425e807a8057 0xd6019807f0102 0xc3418780750209 0x74015803500e6) (w 0x93c097800b070e 0x12e406080530006 0xa54520400b8042 0x1a1a001c003175a)) (q (w 0x1442ac4021800e 0x19ac1258c628057 0x191a01ac74d049e 0x1e0c01a884708ea) (w 0x1e0c1748736806b 0x103c1ed83090fea 0x4342a585a70816 0x5d4093866b0166))) (q (q (w 0xea4400844f008a 0x6fc14881a10732 0xd431286cf0042 0xd63438775049a) (w 0x6541e58275078d 0xee1aa88950073 0x13fc01285d5078d 0x10c015866a8087)) (q (w 0xd543bf83030622 0x1bac27f8775001a 0x1b3c01086870496 0x93413780350e52) (w 0x13fc00081d08043 0x8434380350d9e 0x209c22c89ae8043 0x4c120402b91aa)))) (q (q (q (w 0xd621281ce8027 0x1d6a021cbe711a9 0x114c21040218042 0x14e1398298808f) (w 0xac46a83e90471 0x15542d3821080ab 0xe0c29c40578a96 0xe9c25f40598702)) (q (w 0x10412440658a42 0x2ada035c0ad0172 0x1c1c465407182b2 0x13e027863480e7) (w 0xdfa03ac0450045 0x9440df407d8622 0x8f400480c880ff 0x17400182770046))) (q (q (w 0x1762e4807c8007 0x25e421280930e85 0x14141244081861a 0x226212872e810b) (w 0x11dc02285b90a61 0x112415f830502ee 0xa2422a871b0646 0x1e3c1f682048123)) (q (w 0xc344bc87430c9a 0x5740af8604812b 0x27639982d68133 0xa3446184bf19ad) (w 0x1d0c27c830e813f 0x28e18787428143 0x138423740a58392 0x252053c5230c6a))))) (q (q (q (q (w 0x2564bc830d0142 0xf741ef854d078d 0x2ee10d8742815f 0x6fc05783bd07a5) (w 0x2fe0f081b6815f 0xf22068c3f714d9 0x1b40a08301116e 0xdc2036c3f707ea)) (q (w 0x1e1418d84d1050e 0x264c44440db884e 0xa2c1b840dd8926 0x1364269815d09c2) (w 0x1e1c1af876081bf 0x36443e80cc81c3 0x88c27383fc81c7 0x7f2072c4930fb2))) (q (q (w 0x127446e8837039a 0xe6c0f68b7e81d3 0xea404640eb91ba 0x114c07583fd0cde) (w 0x243c24b8440811b 0x245405584cd125e 0x3ae2298019084a 0x6440fd8479096d)) (q (w 0x127446e8c1501d2 0x3a622988a9104e 0x1452076c3930a55 0x332077c4df045a) (w 0x13f412440f189ce 0x3f627f8a6281e7 0x3e435d80d70109 0x3fc06b8ae881ff)))) (q (q (q (w 0x3f604a80fd17f6 0x20842d785550351 0x408340ff8b4e 0x41e19b86f2820b) (w 0xaa084c3b3088d 0x15c086411183c6 0x1404124405780b2 0x136c0f1863280b3)) (q (w 0x78c314411386aa 0x235208ac35509b6 0x5d4046411987da 0x2922046c45301ca) (w 0x1ec1168b110942 0xc543288c0103ca 0x80c12b84ff08a6 0xb4203dc0950216))) (q (q (w 0x3f403d80e58852 0x4762da80cc80f7 0x6aa090c175117e 0x13a454b84410936) (w 0xa3428984490a6a 0x5d412b812108b2 0x472090c4ff062a 0xdaa091c8e31316)) (q (w 0x26bc0cd89f913ea 0x42c0908afb1316 0x254402e412b812a 0x4ac13781dd00a2) (w 0x1b4409081230d9e 0x141c27f86c10cf2 0x23a421d810b012a 0x39407980fd00f6))))))) (q (q (q (q (q (q (w 0x1ee27f86d701fa 0x9f426e8895078d 0xd542e78791087e 0x3f41aa82b10126) (w 0x2352049c09500f6 0x1414072c6d7167a 0x1ec07e80930492 0xc3c3614093812a)) (q (w 0x50c06580268243 0x13e460340278c6e 0x25e418680ba8197 0x9241d780268177) (w 0x9e53180bb0a0a 0xe61aa87570071 0x2e0405b84510c1d 0x23941e185e90da2))) (q (q (w 0x1b5c209814b04ba 0x9bc01c82490a0a 0x9c05d810b049a 0x9c02784ff004f) (w 0x15442c78082804f 0x934137885300a2 0x2aaa027c00d004e 0x109447f824d0716)) (q (w 0x20e02780410052 0x109410988bb0885 0x1cc4041804f0082 0x16441cf8580809f) (w 0x42c02885310ace 0x2b41ca828102f2 0xedc31640218042 0x2cc10e87310042)))) (q (q (q (w 0x9c006804f00d6 0x214082800111aa 0x8627f8a630196 0xc4c22989990bd1) (w 0x13e36083091662 0x2572010c02114c5 0xa041468769135e 0xe541a5800e80d7)) (q (w 0xd54070400f8722 0x28461c800d0e86 0x9c126826f00a2 0x1102041c02109fe) (w 0x20c40240bb82fe 0x141401d82488107 0xee27f80830042 0x2cec07f89b90819))) (q (q (w 0x19ec165824d04de 0x2714007839106ae 0x20e02786c10216 0xc5401080ad01e6) (w 0xec01386c7061a 0xa1400880c881c3 0x3d41ab8587019e 0xa8416f838d04e2)) (q (w 0xda417082f50502 0x1544206840f0b1e 0x9bc59d885301fe 0x42c1be8083049a) (w 0x1b2436080210876 0xc340278507062a 0x38401d80270d8e 0xec051801181e6))))) (q (q (q (q (w 0x2cec02b40838042 0x20c027824d04de 0x1b04008830f0492 0x9c010803b0d8e) (w 0x57c03840118216 0xedc62489408043 0x2e40598249037e 0x6fc1d48066804f)) (q (w 0x4ec436403b8876 0x3ca027c2330c6a 0x13fc02bc315037e 0x2982038c01100cf) (w 0x1aec0388743061e 0x2322027c04f0107 0x2da051c04503ae 0x522067c10b009e))) (q (q (w 0x298a070c233146a 0x1c406780f5861e 0xc645d685e8819f 0x237435b86d10cf6) (w 0x904205830907b6 0xf5207fc39d0566 0x434051835107ce 0x18d407f85af0aaa)) (q (w 0x924067804f0c1e 0x20c0388261049a 0x1884228404f8022 0x1cd41eb85e9059e) (w 0x38467086d10c1e 0x13c363801b053a 0x44126826104de 0x2984067808300e2)))) (q (q (q (w 0x6e03880f50d76 0x102c1b787ed0b5d 0xe6410283db06e6 0xd5447080ad037e) (w 0x1d0c057804f9032 0x6a041c0710022 0x6a041c0830196 0x17540d040a38a0a)) (q (w 0x1c400880a30492 0x21400d40a38106 0x28c013801a810b 0x2ff2013c0110106) (w 0x169c20583db11aa 0x1c4013810d0a96 0x1140df83990146 0xa4404181a11002))) (q (q (w 0xebc5d08011010a 0x20c04280a3037e 0x41c20540278022 0x18443ea854b0b4e) (w 0x200402280270dc6 0x6841cc83af076e 0x20c04281bf0522 0x4600880710036)) (q (w 0x6e05e80c30041 0x9e00e8a9b09b1 0x3e42d7894109d5 0x22dc19f4071881e) (w 0x14140b040838836 0x28e0948085800e 0x2be60d80118022 0x298a05ec01101a9)))))) (q (q (q (q (q (w 0x4405e80af0242 0x36403480e28023 0x108a034c0cd050e 0x2be46a81e305d6) (w 0x168c16182eb07a5 0x93c0088672817b 0x9240d081bf015e 0x35403b850509fe)) (q (w 0x2be0088a650022 0x2022061c35702b5 0x4403b80d50222 0x2022065c0110ce6) (w 0x19cc008807701ae 0x13fc12780110196 0x4453240af815e 0x1be44484011815e))) (q (q (w 0x57c67140af9036 0x33e0de81828197 0x95a06cc1bd0365 0x74c13740e1837a) (w 0x3d60ea826e81c7 0x9ba030c06104dd 0x6f43ef40f98346 0x4160de89e081ff)) (q (w 0x2aaa083c1bd1411 0x6f455e4123837a 0x4be0de8b7e8257 0x9ba09dc1bd1699) (w 0x72c137413f91da 0x50e0de8a0c8283 0x21e20a2c3bf04dd 0x6f42274149837a)))) (q (q (q (w 0x5460de8af48297 0x4b20acc1bd0675 0x6f458c412d837a 0x5760de833c82b7) (w 0x9ba0afc1eb04dd 0x6f40e141618302 0x4de09b826e82c7 0x9ba0b2c1bd04cd)) (q (w 0x11c137416784d6 0x5ae0de822a808f 0x9ba084c1bd0211 0x1a5c05740038006) (w 0x1164078851682ef 0x11cc24587f881e3 0x48c02982d882f3 0xc8c11d4053820e))) (q (q (w 0x5fe008870a82fb 0x60608b86ef1671 0x60e483894f08d1 0x45646a81150001) (w 0x1fe20c2c01101c1 0x24a40aa41898932 0x6041e1817b024a 0xc6008803082ab)) (q (w 0x130a0bdca1b1881 0x125418e82c50282 0x60624987f88283 0x20606a808100ed) (w 0xa402082e50259 0x3c428d412d884a 0x116408e40f18472 0x116c4f5890e831b))))) (q (q (q (q (w 0x30409983908323 0x122c1514133876e 0x100407c80cc8327 0x120c0138041058e) (w 0x286c09f8161028a 0x5ea013c42512d6 0x13fc040842511ca 0x4dc39540f981aa)) (q (w 0x3e407e80d509fe 0x35427f846d16e6 0x1d742dd8722826f 0x3e409b817f0126) (w 0x2394236801116e6 0x3e606a84ff0102 0x3e2096c12d0e55 0x13fc07c812d0b32))) (q (q (w 0xe439540f981aa 0x35404080f9005a 0x56c06640f989fe 0x4ea096c009058e) (w 0x5bc13c81378956 0xd4c46b820d06ba 0x286c4b58027025a 0xc2013c42511ca)) (q (w 0x35404084ff11ca 0x20a018c59901f2 0x2ce416483e30912 0xc40168599125a) (w 0x45c2128011027e 0x13fc07c8007004e 0x269a018c0d50102 0x5a409b408385aa)))) (q (q (q (w 0xb24066845902d6 0x23940448083020e 0x5bc49a4083884a 0x235c1ae820d04f2) (w 0x14a044c42506a6 0x109404480050012 0x1c01380310106 0x35404088e501f2)) (q (w 0xaa4076400789fe 0x2ac26e84cd019a 0x114c00c802f0f52 0x20427f8425000e) (w 0xedc061400781aa 0xc63fe811c8033 0x14e27f800702ed 0x6fa040c0150341))) (q (q (w 0x122c2d54083824e 0x22646a87f907b6 0x6fc13c81270295 0x25403b40ab8342) (w 0x2fe19b80be8187 0x131207cc3b7037d 0x3d40108acb06b2 0x6fc0b3880100c2)) (q (w 0x44407e81a10522 0x136c28284a30606 0x1c029842709fe 0x20406b40618186) (w 0x166403088090222 0x13fc0038053084e 0x42c07040618186 0x1caa07ac0610022))))))))) (q (q (q (q (q (q (q (q (w 0x13fc00880e10156 0x1840618053084e 0x22432f40e1800e 0x41e32d86650cda) (w 0x128c46a802b0001 0x3840838505004a 0x13fc33e801101ea 0x1840618053084e)) (q (w 0x176c0bc4053800e 0x14e042805281c3 0xe8c30140f582fe 0xc11080b3008a) (w 0xa4431680bd1002 0x19cc04980f90342 0x14c27f80070022 0x166406a80f50186))) (q (q (w 0x14c3c485050946 0x1d4a001c0530ec6 0x18b43398801008a 0x3e405581a10522) (w 0x39c149843c8167 0x12343d682a506d2 0x242402e85431606 0x17440598731132e)) (q (w 0x1dc462c86a50b5e 0x14c27f87830d36 0x10ec00380c30a0e 0xc07a81dd01aa) (w 0x14c3c485050946 0xe04280530ec6 0x204a003c3af0825 0x104a029c0950b32)))) (q (q (q (w 0x2544d440bd8a22 0x18462040c380c2 0x19f404b80390b32 0x13fc00185050946) (w 0x1062030c1850186 0xe417c8001199a 0x1dc01284a30826 0x1840858505012e)) (q (w 0x214001867d09fe 0x9614480cc8007 0x219c00a852f098d 0x18640d80af041e) (w 0x62c078819506e9 0x4bc0ae849f0ca2 0x216229844502a2 0x9b404bc11301ad))) (q (q (w 0xc006867c815f 0x9cc23c89da8007 0x30e098832c801b 0x35604a80030cad) (w 0x294a073c0030dad 0x18421386bb0962 0x3d602980031836 0x1c2085c01d062d)) (q (w 0x157c201839909ee 0x2ee418c80bf043e 0x11404780e30bd2 0x306c030842701ea) (w 0x1aec00886bd00a6 0xc32b86c70da2 0x1c62cc80030dae 0x1b5a071c98312b5))))) (q (q (q (q (w 0x38c0ba896b0062 0x1c4029865714c6 0xea018c5990006 0x53201dc1a104e6) (w 0xae01585b505fa 0x38e00186bb14c2 0x157c454839905c5 0x17a40f080bf043e)) (q (w 0x4435e80e3011e 0x1c401886c70da2 0xc36b800300a6 0xc09480030096) (w 0x14e00182c08063 0x3dc36b40318062 0x195c04a82f10282 0x1c62cc80030062))) (q (q (w 0x4d2047c0950095 0x25400180bf862a 0x38c03086d681c7 0x109c01882f1012a) (w 0xc02580710006 0xbc405f808e8097 0x4a047c0030062 0xc2410f860f016e)) (q (w 0x22a41cc800d0472 0xbc40b684db01d2 0x2f8c04786c90cf2 0x924023843b095a) (w 0xc32b809504da 0x1b5c02580310022 0xf0c0af40138006 0x61c07685ad03ce)))) (q (q (q (w 0x5c3c08a7301d2 0x11c00986c7064e 0x4432b809517c6 0x1c40018031095a) (w 0x1664047804b0876 0x166a009c0030252 0x1d0a00bc04500b6 0x4c001805702c6)) (q (w 0x15c3bd40318ef6 0x9e430640458006 0x1fc25380830612 0x52a023c6d50da2) (w 0x11c21a85e50106 0x1143a180a1183e 0x4435e86d50d8e 0x3543bd80130006))) (q (q (w 0xc09480530062 0x9e0b180268063 0x11a2022c1850025 0xc400a8195120e) (w 0x12e19b840a808f 0x53a02dca7f11a9 0x2244318801d10fe 0x1c626d874b084e)) (q (w 0x1fe17881af01ed 0x1af2041c53d01fd 0x2b12047c0030022 0x17e169805f0486) (w 0x97a04ac3590411 0x19ea05fc063018e 0x2354023805f012a 0xc405f80030606)))))) (q (q (q (q (q (w 0xc36186d7008a 0x5dc36b40479836 0x109c60d80310006 0x19c0134047808e) (w 0x9e02380310026 0x19ea02fc9e50419 0x16c159802b00c6 0x114055805f0d5a)) (q (w 0xae00180310026 0x17e1ad88650c69 0x2cac31a815711a9 0x5c070856280c7) (w 0xac004805f00c6 0x1b5c02b8061083e 0xc00886bb0d9e 0x9c02380450062))) (q (q (w 0x1fc01840098026 0x29a00bc0030dae 0x109c048845308f2 0x199c18a8061083e) (w 0x2e0435d803105e2 0x1b5c00980030d9e 0x14c0048003002e 0x195c03d86c68013)) (q (w 0x2400180110d7a 0x3f404981208027 0x4435e86570d8e 0x4e00980090006) (w 0x4a00bc4590211 0x2c31a40278b32 0xbdc026802b8bd2 0x2436083950502)))) (q (q (q (w 0xa3415e40318006 0x1164ea85d908b2 0x55c0818a0f0151 0x14cc10f86350b8e) (w 0x20fc3f282a6808f 0x11402385750aee 0x304087860f0066 0x20844ea8031018a)) (q (w 0x2436084fb00ba 0x306c236867903ba 0x4435e83150daa 0x2cc425386d70006) (w 0x4435e86d10012 0xc60018013004e 0xc45c083390055 0x19e427d805d0f5a))) (q (q (w 0x129c0ee86c10026 0x1af400480271662 0x3cc00186d10022 0x4e2009c0030d8e) (w 0x24001802b9662 0x39a018c027011e 0x2400186c10112 0x4c013808f0062)) (q (w 0xc36380030da2 0x117c486401380a6 0xc0948012804f 0x1b1c03d81208027) (w 0x24001801101fa 0xce184890c8063 0xfdc022c45d0b11 0x24486808b01a6))))) (q (q (q (q (w 0x1c2a023c3af0026 0x1c0400984fb012e 0x4406a80090062 0x44018870100b2) (w 0x22c1f080448063 0x241a5813d060e 0x9a022c3af0026 0xebc004804515fe)) (q (w 0x193a013c4fb0f42 0x9c04b8333008e 0xc4004801301aa 0x20e2022c73b004f) (w 0xc4013804504b6 0x19ca013c0d50026 0x19a400484fb012e 0x198400980d5004e))) (q (q (w 0x24c3634027804e 0x23c00480030022 0x1272018c053004e 0x19cc00983430caa) (w 0x9e01880d5004e 0xd0c41383410939 0x116339803188a6 0x9e0018129004d)) (q (w 0x4cc14c40478b32 0x127422488d1095e 0x41411380cf02ea 0x85c229800912c2) (w 0xc18a8c011232 0x306c21d81e90026 0x9c02384ad0022 0xc18a8013061a)))) (q (q (q (w 0x9244ea8c1a809b 0x9c27e8003062a 0x76c04d404d809a 0x18d400585e90626) (w 0x307c01a85990d9e 0x1b1c05287430d8a 0x4435e86bb0d82 0x13401380090006)) (q (w 0x2e02980130ef6 0x13400581190dad 0x25c36b40118006 0x24005804d0026) (w 0x3ac36140538006 0x2c02680130012 0x16f43f2804a80af 0x209c20f839916aa))) (q (q (w 0x1b0c22986d7010a 0x14c02b86cf1702 0x4c00886c5008e 0x1b04094800b009a) (w 0x18d400186c70012 0xccc36140098006 0x18d2008c13d0f02 0x4c00180090186)) (q (w 0x2242001c00b004e 0x8fc001400980b6 0x4e34980028017 0xa013c24b0005) (w 0x6b40014047840e 0x13639280028097 0xa029c2450005 0x82c001405784a6))))))) (q (q (q (q (q (q (w 0x16e434800280b3 0x91a02fc8d30005 0x31f4001400b8016 0x18e575800280c3) (w 0xa033c1a70005 0xbec001407b9256 0xe348800280ff 0x1af2005c69b0015)) (q (w 0xec3da408b804e 0xec568812a8077 0x29143b4403b8026 0x4c1ca828100d6) (w 0x306c042830c80d7 0x1aa047c01302ea 0x164c36086cf062a 0x1b1c245863c80d7))) (q (q (w 0x4342a5805d0546 0xbcc2e8806b015a 0x1b2433c843b03ba 0x4c0ba801709e6) (w 0x1b0418684fd0946 0x255200bc08b0da2 0x306c04780170076 0x5e27f865702ea)) (q (w 0x2cec01dc1bf12a9 0x4c27f8315002e 0x63428d40179836 0x3c05687a7043e) (w 0x1e341b5400f917e 0x139c22d86c7019a 0x145c2e3851b00fa 0x214c3d3854b043e)))) (q (q (q (w 0x174428383150876 0x1b2433c81dd05e6 0x2e2c486405d8026 0xb8418483110d8e) (w 0x17405683950502 0x164c18a800f1022 0x9c35e81dd05e6 0x255400986c90cf2)) (q (w 0xafc00f400f8d82 0x1b1c292848707b6 0x27f450b84110bd2 0x124c588808d0c96) (w 0x1b0459d800f0da2 0x195c18a80170026 0xc5401d8c1b09fe 0x3e1868c1b09fe))) (q (q (w 0x2e00787710015 0x2adc4ef818f02b1 0x5e1698060801f 0x14a005c3610015) (w 0x15c005401f88fe 0x4c04281428017 0x239408a86c28077 0x7c03d405d8016)) (q (w 0x23dc5b480c91536 0x7e00583550e4e 0x4c212828d0245 0x3343bd806b8016) (w 0x148c29284e10932 0x1ec064407d8016 0x1f2042c4250082 0x7c02e800b0002))))) (q (q (q (q (w 0x7c014877a803f 0x1743a1800b00ba 0x1760148084803f 0x2ce4092893100d9) (w 0x1c1405a406d8016 0x1f637e86f70c26 0x2dc0ee8c050f4d 0x64c2ef40858f12)) (q (w 0x15440a9819f107e 0x1444298ba30692 0x4c0ee843b0016 0x185c11086c08117) (w 0x234045829e811b 0x7c009807d010a 0x17405b84a3164e 0x3fa03ec0370016))) (q (q (w 0x4c283807d19da 0x1d0c005805d084a 0x3ea03ec00b00ba 0x6440b5892d08b2) (w 0x10940098265010b 0x1f43a1800b005a 0x7c675800b00ba 0xe643c886fa803f)) (q (w 0xb842078af10502 0x2c40a80970e0a 0x163c141801f0e06 0x1acc2a585a70aa2) (w 0x184c37b86bd0cb6 0xdc37e88070026 0x1d4c363402d8e16 0xc0ee80890c3a)))) (q (q (q (w 0x4c028800b012e 0x10e26d804280bb 0x1742dd802b1031 0x442015c0030026) (w 0xac40280d70016 0x274300402b8016 0x15643a9831303b2 0xc3c05083550c56)) (q (w 0x2c04b880500a2 0x132c1c6407d8026 0x12fc237828d1312 0x1b9449880898a46) (w 0x25c40c807d086a 0x102a015c00b0056 0xe742a585a712ca 0x2cec30786c7021a))) (q (q (w 0x2dc3a1850509b6 0x4c005802b0946 0x1b5a015c02d006e 0x1f600980030b76) (w 0x1460288c0b0a81 0x2c0e081d90dae 0x1cc403e8c1f0026 0x1d14015802d006e)) (q (w 0x174185402b8056 0xac01680370ef6 0xac361802b19d6 0x4c04b81068057) (w 0xdc40986730016 0xae01588090056 0x140c1d784130e01 0xac00586bd102a)))))) (q (q (q (q (q (w 0x25c032877a805b 0x2c00985bb0006 0x1c402405d8582 0x2c016805d0616) (w 0xcc57840078056 0xe42c780010df6 0x140c35987010aa2 0x1bdc3818283102a)) (q (w 0xb600580130d7a 0x76460f81c10ef9 0x16ec28180510006 0xce36b800b0026) (w 0xcd4197834d0795 0x42f8890d0fd6 0x23403f8039174a 0xcc360830b100a))) (q (q (w 0x2c1f78007005a 0x1e0158013003e 0x7e25185050581 0x1c2a003c02b000e) (w 0x494244806d0236 0xac00381171672 0x19a42098672800f 0x204c4048503075e)) (q (w 0xac00386570016 0x2c12d400780ae 0xe1433a83248057 0x741ac831703e2) (w 0x2354117801302c6 0x21c2ad402d8016 0xb6005802d0d5a 0x2c00981630ef5)))) (q (q (q (w 0x48a016c007005a 0x10dc14489c10176 0x1094451869900c6 0x15a2019c00b0026) (w 0x18c02682b9052a 0x1094019805f002e 0xb436140338016 0x602016c0070066)) (q (w 0x74566405d8016 0x124c44487d901ba 0x1b0c019805d02fa 0xb60038033005a) (w 0x8202fc00b0101 0x52418286b7129a 0x102c18483db1196 0x20642bb87e5081e))) (q (q (w 0xc3f988150a66 0x6fc1cc82910026 0x860058007044a 0x4041b387bd0fe9) (w 0x6fc02f802109ea 0x86005802d000e 0xecc46a8157157d 0x223400e8071062e)) (q (w 0x1e1400384db1122 0x2c0168021084e 0x1da00ec0210ef6 0x1fcc306830f009e) (w 0xd04005826d005a 0x86003801d037e 0x14b41de865305b5 0xd043fa81490042))))) (q (q (q (q (w 0xb400981bf0522 0x1ca010c01d000e 0x235444881e3070a 0x1e1418d82f102da) (w 0x258c026404f8016 0xacc1aa860501be 0x1ec18d804f01b6 0x7401084270f0a)) (q (w 0x7601680070016 0x2b645a1855d0335 0x10c11b818b0332 0x2f400589e5000e) (w 0x1d0c016800b003a 0x8600e86c3003a 0x2fa411b804700a5 0x201c5d285050bd2))) (q (q (w 0x128c159826901b2 0x2ecc10f80070026 0x2352021c00b09b6 0xc402189c708f2) (w 0x2dc016816d08a6 0x8400582f1003a 0x1b0c00e8743000e 0x554036401d803a)) (q (w 0x4a00ec01d006e 0x77436b800b0166 0x1c00980030e16 0x109450d4021803a) (w 0x740108744805b 0x7413687448043 0x33aa003c0070042 0x92003c007003a)))) (q (q (q (w 0x4c02681230d32 0x63c15c40218016 0x235c3d484ef008e 0x160108005052a) (w 0x15c003801d183d 0xb9c4a44007804e 0xedc1028377078e 0x2c2128265000e)) (q (w 0x5940168084803b 0x4c4728265003a 0x13200ec00b084a 0xd54302802916d2) (w 0x743a1800b084a 0x1c0058182803b 0x645b480988043 0x2c003876706aa))) (q (q (w 0x1dea00cc01d0d86 0x24b200cc019003a 0x25840668483059a 0xedc3e8802900f6) (w 0x1d140058425000e 0x1094472802f09ba 0x62411c401d8016 0x33ac003800b0042)) (q (w 0x8643d3401d803a 0x12c56f40219066 0x1e1403580cb019a 0x2c212802900f6) (w 0xb615f87ae804b 0x743a18025183d 0xd200ec01d0ef6 0x1743bd800b0066)))))))) (q (q (q (q (q (w 0x3aa012c01d0032 0xbe00580130106 0x74017802519d5 0xb4030402f8032) (w 0x2b409188fb0502 0x2014020802900f6 0xbc00e80130e86 0x12014c00b084a)) (q (w 0xa400789e3002e 0x2c009842500ce 0xbc3bd801d0032 0x1605180250ce6) (w 0x3e003800b00a9 0x812006c00d0471 0x128a00bc00b0a4e 0x6605680b911ee))) (q (q (w 0x1caa007c00f0c9d 0x2242007c00f002e 0x5e213800b00f2 0xafc03487af0e61) (w 0x1e4439388950502 0x4c00383b706aa 0x1b0c005842704ca 0x3c00580170032)) (q (w 0x2c072400f800a 0x5cc395400f801e 0x1164066869506da 0x1fe41778239104e) (w 0x2c00384db11aa 0x7740288730802f 0x4c00380f90006 0x5c38580170e8a)))) (q (q (q (w 0x5c411a83fe8007 0x114c07784db015e 0x1c2c00bc0070016 0x8200cc00f0006) (w 0xff41c88a23015a 0x246407681d90996 0xedc07c81c10ede 0x1d1400580070026)) (q (w 0xc01d80170032 0x35a001c00f000a 0x16400483b70216 0x1c005881b1122) (w 0xc2138ceb002f 0x297200cc005001e 0x22442348059076e 0x16c00381711036))) (q (q (w 0x1214010401d8016 0x6400e8cea8043 0x3c0028003084e 0x113415d85328007) (w 0x8e40788827043e 0x1c3fc80150916 0x4c36881dd0016 0x209a00ac6bd0dae)) (q (w 0x1c00584db001a 0x3600a84530dae 0x35a00ac0170dad 0x206c02c8009009e) (w 0x5436b80050016 0x3c001800d084e 0x3e44044003800a 0x2c0038013020e))))) (q (q (q (q (w 0x11400186730006 0x195c1f280030016 0x2640a80038006 0x77440280750041) (w 0x243a18c4f0b76 0x360098003000e 0x29f400d835911c1 0x2c3fa8023007e)) (q (w 0xc642f48743000e 0x1b4425383091662 0x3435e86c70daa 0xb5a006c0130006) (w 0x2c1aa8817013e 0x6fc1d584be801f 0xc0078742802b 0x54003400f801a))) (q (q (w 0x1ccc23740158016 0x76c326860100de 0x13e4402805103b2 0x1c0058013002a) (w 0x1d0c004800d0006 0x1bc04440098006 0x2c00384350c6a 0xc004800f0e86)) (q (w 0x1dec0018c1f001a 0x28c00188130006 0x2c1e184128007 0x3440034009800e) (w 0x3e00588d4801b 0x56001800d0c71 0x148451187970041 0x2c00983b1037e)))) (q (q (q (w 0x54001800707ea 0x18d400180090e86 0x5a006c003001a 0x3e015800f07c2) (w 0x1400684270ef6 0x109c007400d8006 0x1400688130012 0xe400f40058006)) (q (w 0x1c2a004c0030016 0xf043a2400d800a 0x1c002800b028e 0x84160400f8006) (w 0x24340088797002b 0x4c07c8a230002 0x3c00180070016 0x143a28009001a))) (q (q (w 0x40028c1e8003 0x52004ccff0003 0x244a1804903b6 0x4c0008003001e) (w 0xf2000c0050ce6 0x1c0008b39022e 0xd8c59c40058006 0x180c00180070002)) (q (w 0x45c0588005023e 0x400180071672 0x45c59c80b10ce6 0x15c00180070002) (w 0x4e 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h6 h13 h20 h22 h26 h30 h59 h62 h91 h95 h97 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u13 (R u6 (R u1 Z199 1) 6) 13)
  have u70 := (R u6 Z247 6)
  have u77 := (R u13 Z618 13)
  have u14 := (R u30 (R u13 (R u6 Z679 6) 13) 30)
  have u18 := Z883
  have u82 := Z884
  have u94 := (R u30 Z1500 30)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568399 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z1231,Z2378,Z3916⟩,⟨(R Z401 u70 70),Z1746,(R (R Z2747 u119 119) u125 125),Z3988⟩,⟨(R (R Z719 u70 70) u77 77),(R Z2006 u111 111),(R u63 (R u59 Z3035 59) 63),Z4073⟩,⟨Z962,(R u59 Z2180 59),Z3635,Z4160⟩⟩,⟨⟨(R u65 Z118 65),Z1400,Z2499,Z3933⟩,⟨Z492,(R u34 Z1801 34),Z2794,Z4019⟩,⟨Z786,Z2042,(R (R (R Z3225 u94 94) u125 125) u128 128),Z4104⟩,⟨Z1038,Z2241,Z3738,Z1038⟩⟩,⟨⟨(R u65 Z239 65),(R u30 (R u13 Z1455 13) 30),Z2624,(R Z3952 u14 14)⟩,⟨Z545,Z1866,(R (R Z2907 u119 119) u128 128),(R Z4038 u91 91)⟩,⟨Z818,Z2061,Z3341,Z4121⟩,⟨(R (R Z1153 u31 31) u55 55),Z2267,Z3813,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z342,(R u95 Z1640 95),Z2692,Z3970⟩,⟨Z603,(R u34 Z1911 34),Z2997,Z4055⟩,⟨(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26),(R Z2115 u97 97),Z3536,Z4139⟩,⟨Z1202,Z2358,(R Z3896 u14 14),Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1271,(R (R Z2456 u47 47) u64 64),Z3920⟩,⟨(R Z405 u70 70),Z1778,(R (R Z2752 u119 119) u125 125),Z3998⟩,⟨(R (R Z723 u70 70) u94 94),Z2011,(R u59 Z3079 59),Z4077⟩,⟨(R u82 Z997 82),Z2205,Z3651,(R Z4164 u62 62)⟩⟩,⟨⟨(R u65 Z128 65),Z1432,(R Z2538 u97 97),Z3937⟩,⟨(R Z509 u66 66),(R u98 Z1826 98),Z2804,Z4024⟩,⟨Z796,Z2046,(R (R Z3229 u94 94) u128 128),Z4109⟩,⟨Z1064,Z2252,Z3761,Z1064⟩⟩,⟨⟨Z308,(R (R u30 (R (R (R Z1526 u14 14) u22 22) u26 26) 30) u62 62),(R (R Z2645 u119 119) u123 123),(R Z3957 u14 14)⟩,⟨(R Z559 u91 91),Z1886,Z2912,(R Z4042 u91 91)⟩,⟨Z822,Z2088,Z3446,Z4126⟩,⟨(R u95 Z1157 95),Z2273,Z3826,(R u95 Z1157 95)⟩⟩,⟨⟨Z347,(R u34 (R u1 Z1668 1) 34),Z2697,Z3975⟩,⟨Z611,(R u98 Z1937 98),Z3004,Z4059⟩,⟨(R u82 Z906 82),(R u34 Z2128 34),Z3543,Z4147⟩,⟨Z1215,Z2363,(R Z3901 u91 91),Z1215⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1322 82),Z2472,Z3924⟩,⟨(R u65 Z440 65),Z1789,(R (R Z2779 u22 22) u62 62),Z4009⟩,⟨(R u95 Z758 95),Z2019,Z3112,Z4083⟩,⟨(R u82 Z1007 82),(R (R Z2219 u111 111) u123 123),Z3686,(R u82 Z1007 82)⟩⟩,⟨⟨Z172,Z1438,(R u34 (R u18 Z2560 18) 34),(R Z3942 u14 14)⟩,⟨Z517,(R u98 Z1836 98),(R (R Z2881 u55 55) u64 64),Z4029⟩,⟨Z807,Z2053,Z3320,(R Z4113 u62 62)⟩,⟨Z1071,Z2256,Z3767,Z1071⟩⟩,⟨⟨Z320,(R u127 (R u95 Z1594 95) 127),(R Z2671 u20 20),Z3961⟩,⟨Z588,Z1893,Z2958,(R Z4046 u91 91)⟩,⟨Z828,Z2096,Z3464,Z4130⟩,⟨Z1167,Z2307,Z3832,Z1167⟩⟩,⟨⟨Z352,(R u34 (R Z1729 u2 2) 34),(R (R Z2721 u55 55) u61 61),Z3979⟩,⟨Z616,Z1958,Z3017,Z4063⟩,⟨(R u82 Z912 82),(R u98 Z2152 98),Z3614,(R Z4151 u62 62)⟩,⟨Z1223,Z2368,Z3906,Z1223⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u59 Z1350 59),(R (R Z2484 u111 111) u128 128),Z3929⟩,⟨(R Z455 u77 77),(R Z1794 u97 97),Z2787,Z4014⟩,⟨Z782,Z2031,(R Z3121 u123 123),Z4095⟩,⟨(R u82 Z1011 82),Z2223,Z3706,(R u82 Z1011 82)⟩⟩,⟨⟨(R Z190 u66 66),(R Z1443 u91 91),(R u98 (R u82 Z2587 82) 98),(R Z3946 u14 14)⟩,⟨Z531,(R u98 Z1840 98),Z2898,(R Z4033 u62 62)⟩,⟨Z814,Z2057,Z3328,Z4117⟩,⟨(R u82 Z1115 82),Z2261,Z3803,(R u82 Z1115 82)⟩⟩,⟨⟨Z333,Z1606,Z2681,Z3965⟩,⟨Z594,(R Z1900 u97 97),(R (R Z2964 u123 123) u125 125),Z4050⟩,⟨(R u82 (R u65 Z859 65) 82),Z2106,Z3491,Z4135⟩,⟨Z1182,(R (R (R Z2328 u77 77) u111 111) u125 125),Z3868,Z1182⟩⟩,⟨⟨Z384,(R u98 Z1739 98),Z2732,(R Z3983 u91 91)⟩,⟨(R u13 Z634 13),(R (R Z1984 u47 47) u55 55),(R u63 (R u59 Z3025 59) 63),Z4068⟩,⟨Z934,(R u98 Z2161 98),Z3619,Z4155⟩,⟨Z1227,Z2374,Z3912,Z1227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1232,Z2379,(R Z3917 u62 62)⟩,⟨(R Z402 u70 70),Z1763,(R (R Z2748 u119 119) u125 125),Z3989⟩,⟨(R (R Z720 u77 77) u94 94),(R (R Z2008 u111 111) u119 119),(R u63 (R u59 Z3036 59) 63),Z4074⟩,⟨(R Z964 u91 91),(R u59 Z2190 59),Z3639,(R Z4161 u62 62)⟩⟩,⟨⟨(R u65 Z125 65),Z1401,Z2512,Z3934⟩,⟨Z497,(R u34 Z1811 34),Z2795,Z4020⟩,⟨Z787,Z2043,(R (R (R Z3226 u94 94) u125 125) u128 128),Z4105⟩,⟨Z1053,Z2242,Z3741,Z1053⟩⟩,⟨⟨(R (R Z244 u70 70) u77 77),(R u95 Z1484 95),(R (R Z2641 u119 119) u123 123),(R Z3954 u14 14)⟩,⟨Z547,Z1880,(R (R Z2909 u119 119) u128 128),(R Z4039 u91 91)⟩,⟨Z819,Z2062,Z3397,Z4122⟩,⟨(R (R Z1154 u31 31) u55 55),Z2268,Z3816,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z344,(R (R Z1658 u94 94) u128 128),Z2693,Z3971⟩,⟨Z605,(R u34 Z1922 34),Z2998,Z4056⟩,⟨(R u82 Z901 82),(R Z2116 u97 97),Z3538,(R Z4140 u62 62)⟩,⟨Z1210,Z2359,Z3897,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1280,(R (R Z2458 u47 47) u64 64),Z3921⟩,⟨(R u13 (R u1 Z411 1) 13),Z1779,Z2753,Z4000⟩,⟨Z724,Z2013,(R u59 Z3080 59),(R Z4078 u62 62)⟩,⟨(R u82 Z998 82),Z2211,Z3680,Z4165⟩⟩,⟨⟨(R u65 Z129 65),Z1433,(R Z2539 u97 97),Z3938⟩,⟨(R Z510 u66 66),(R u98 Z1827 98),Z2805,Z4025⟩,⟨Z797,Z2047,Z3317,Z4110⟩,⟨Z1065,Z2253,Z3762,Z1065⟩⟩,⟨⟨Z309,(R u127 (R u95 Z1583 95) 127),(R (R Z2646 u119 119) u123 123),(R Z3958 u14 14)⟩,⟨(R Z562 u91 91),Z1887,Z2946,(R Z4043 u91 91)⟩,⟨Z823,Z2091,Z3460,Z4127⟩,⟨Z1158,Z2275,Z3829,Z1158⟩⟩,⟨⟨Z349,(R u34 (R u1 Z1669 1) 34),Z2699,Z3976⟩,⟨Z612,(R u98 Z1942 98),Z3007,Z4060⟩,⟨(R u82 Z907 82),(R u98 Z2145 98),Z3601,Z4148⟩,⟨Z1217,Z2364,Z3902,Z1217⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z1323 82),Z2476,Z3925⟩,⟨(R u65 Z446 65),Z1790,Z2781,Z4011⟩,⟨(R u95 Z767 95),Z2020,(R (R Z3118 u123 123) u128 128),Z4085⟩,⟨(R u82 Z1008 82),(R Z2220 u123 123),Z3688,(R u82 Z1008 82)⟩⟩,⟨⟨Z184,Z1439,(R u98 (R u82 Z2577 82) 98),(R Z3943 u14 14)⟩,⟨Z518,(R u98 Z1837 98),(R (R Z2883 u55 55) u64 64),Z4030⟩,⟨Z808,Z2054,Z3322,Z4114⟩,⟨Z1072,Z2257,Z3799,Z1072⟩⟩,⟨⟨Z328,(R u127 (R u95 Z1595 95) 127),Z2678,Z3962⟩,⟨Z590,Z1894,(R (R Z2959 u123 123) u125 125),(R Z4047 u91 91)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2100,Z3465,Z4131⟩,⟨(R u95 Z1169 95),(R (R Z2323 u111 111) u125 125),Z3854,(R u95 Z1169 95)⟩⟩,⟨⟨Z353,(R u98 Z1735 98),(R (R Z2722 u55 55) u61 61),(R Z3980 u62 62)⟩,⟨Z617,(R (R Z1979 u47 47) u55 55),(R u63 (R u59 Z3019 59) 63),(R Z4064 u62 62)⟩,⟨(R u82 Z914 82),(R u98 Z2154 98),Z3616,(R Z4152 u62 62)⟩,⟨Z1224,Z2369,Z3907,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u59 Z1351 59),(R (R Z2485 u111 111) u128 128),Z3930⟩,⟨Z459,(R Z1795 u97 97),Z2788,(R Z4015 u62 62)⟩,⟨Z783,Z2039,(R (R Z3122 u123 123) u128 128),Z4097⟩,⟨(R u82 Z1012 82),Z2229,Z3726,(R u82 Z1012 82)⟩⟩,⟨⟨(R Z191 u66 66),(R Z1444 u91 91),Z2594,(R Z3949 u14 14)⟩,⟨Z539,(R u98 Z1841 98),Z2901,(R Z4034 u91 91)⟩,⟨Z815,Z2058,Z3335,Z4118⟩,⟨(R (R Z1126 u70 70) u94 94),Z2262,Z3806,(R (R Z1126 u70 70) u94 94)⟩⟩,⟨⟨Z335,(R (R Z1631 u31 31) u64 64),Z2682,Z3966⟩,⟨Z595,(R Z1903 u97 97),Z2992,Z4051⟩,⟨(R u82 (R u65 Z862 65) 82),Z2109,Z3493,Z4136⟩,⟨Z1190,Z2329,Z3875,Z1190⟩⟩,⟨⟨Z388,(R u98 Z1740 98),Z2733,(R Z3984 u91 91)⟩,⟨(R u13 Z637 13),Z1985,(R u63 (R u59 Z3029 59) 63),Z4069⟩,⟨Z935,Z2166,Z3620,Z4156⟩,⟨Z1228,Z2375,Z3913,Z1228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1233,Z2380,(R Z3918 u14 14)⟩,⟨(R Z403 u70 70),Z1770,(R Z2749 u119 119),Z3994⟩,⟨(R (R (R Z721 u70 70) u77 77) u94 94),(R (R Z2009 u111 111) u119 119),(R u63 (R u59 Z3037 59) 63),Z4075⟩,⟨(R Z965 u91 91),Z2198,Z3642,Z4162⟩⟩,⟨⟨(R u65 Z126 65),Z1404,Z2525,Z3935⟩,⟨Z498,(R u34 Z1813 34),Z2799,Z4022⟩,⟨Z794,Z2044,(R (R (R Z3227 u94 94) u125 125) u128 128),Z4107⟩,⟨Z1057,Z2247,Z3756,Z1057⟩⟩,⟨⟨Z300,(R (R (R Z1498 u77 77) u94 94) u125 125),(R (R Z2642 u119 119) u123 123),(R Z3955 u14 14)⟩,⟨Z551,Z1881,(R (R Z2910 u119 119) u128 128),(R Z4040 u91 91)⟩,⟨Z820,Z2063,Z3434,(R Z4123 u62 62)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2269,Z3817,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z345,(R u34 (R u1 Z1663 1) 34),Z2695,Z3972⟩,⟨Z607,(R u98 Z1932 98),Z3001,Z4057⟩,⟨(R u82 Z902 82),(R u34 Z2119 34),Z3540,Z4142⟩,⟨Z1212,Z2361,Z3899,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1282 u91 91),(R (R Z2459 u47 47) u64 64),Z3922⟩,⟨(R u13 (R u1 Z417 1) 13),Z1780,Z2756,Z4004⟩,⟨(R (R Z749 u31 31) u47 47),Z2016,(R u59 Z3081 59),Z4079⟩,⟨(R u82 Z999 82),(R (R Z2217 u111 111) u123 123),Z3682,(R Z4166 u62 62)⟩⟩,⟨⟨(R u65 Z130 65),Z1436,(R u34 (R u18 Z2551 18) 34),(R Z3939 u62 62)⟩,⟨Z512,(R u98 Z1828 98),Z2859,Z4027⟩,⟨Z804,Z2051,Z3318,Z4111⟩,⟨Z1069,Z2254,Z3763,Z1069⟩⟩,⟨⟨Z310,(R u127 (R u95 Z1588 95) 127),Z2647,(R Z3959 u14 14)⟩,⟨(R Z564 u91 91),Z1888,Z2947,(R Z4044 u91 91)⟩,⟨Z824,Z2093,Z3462,Z4128⟩,⟨(R u95 Z1160 95),Z2276,Z3830,(R u95 Z1160 95)⟩⟩,⟨⟨Z350,(R u34 Z1715 34),Z2700,Z3977⟩,⟨Z613,(R u98 Z1943 98),Z3015,Z4061⟩,⟨(R u82 Z909 82),(R u98 Z2148 98),Z3602,Z4149⟩,⟨Z1218,Z2365,Z3903,Z1218⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1328 82),Z2479,Z3926⟩,⟨(R u65 Z447 65),Z1791,Z2782,Z4012⟩,⟨(R (R Z772 u77 77) u111 111),Z2021,(R (R Z3119 u123 123) u128 128),Z4091⟩,⟨(R u82 Z1009 82),(R (R Z2221 u111 111) u123 123),Z3697,(R u82 Z1009 82)⟩⟩,⟨⟨Z185,Z1440,(R u98 (R u82 Z2583 82) 98),(R (R Z3944 u14 14) u91 91)⟩,⟨Z519,(R u98 Z1838 98),(R (R Z2884 u55 55) u64 64),Z4031⟩,⟨Z810,Z2055,Z3323,Z4115⟩,⟨(R u82 Z1103 82),Z2258,Z3800,(R u82 Z1103 82)⟩⟩,⟨⟨Z330,(R u127 (R u95 Z1599 95) 127),Z2679,Z3963⟩,⟨Z592,Z1898,(R (R Z2960 u123 123) u125 125),(R Z4048 u91 91)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2102,Z3467,(R Z4132 u62 62)⟩,⟨(R u95 Z1172 95),(R (R (R Z2325 u77 77) u111 111) u125 125),Z3861,(R u95 Z1172 95)⟩⟩,⟨⟨Z372,(R u98 Z1736 98),(R (R Z2724 u55 55) u61 61),Z3981⟩,⟨(R u13 Z630 13),(R (R Z1982 u47 47) u55 55),(R u63 (R u59 Z3023 59) 63),Z4065⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z2157 98),Z3617,Z4153⟩,⟨Z1225,Z2370,Z3908,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u59 Z1361 59),(R (R Z2486 u111 111) u128 128),Z3931⟩,⟨Z486,(R Z1796 u97 97),Z2789,(R Z4016 u62 62)⟩,⟨Z784,Z2040,Z3220,Z4099⟩,⟨Z1021,Z2230,Z3733,Z1021⟩⟩,⟨⟨(R u65 Z232 65),(R Z1445 u91 91),(R u59 Z2603 59),(R Z3950 u14 14)⟩,⟨Z542,Z1850,Z2904,(R Z4035 u91 91)⟩,⟨Z816,Z2059,Z3337,Z4119⟩,⟨Z1129,Z2265,Z3808,Z1129⟩⟩,⟨⟨Z336,(R u95 Z1637 95),Z2690,Z3967⟩,⟨Z597,Z1905,Z2994,Z4053⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2112 u97 97),Z3495,Z4137⟩,⟨Z1191,Z2356,Z3881,Z1191⟩⟩,⟨⟨Z398,(R u98 Z1742 98),Z2736,Z3985⟩,⟨(R (R u13 (R Z639 u5 5) 13) u14 14),Z1988,(R u63 (R u59 Z3030 59) 63),Z4070⟩,⟨Z950,Z2170,Z3632,(R Z4157 u62 62)⟩,⟨Z1229,Z2376,Z3914,Z1229⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1268,Z2435,Z3919⟩,⟨Z404,Z1777,(R (R Z2750 u119 119) u125 125),Z3995⟩,⟨(R (R (R Z722 u70 70) u77 77) u94 94),(R (R Z2010 u111 111) u119 119),Z3071,Z4076⟩,⟨(R Z969 u91 91),Z2200,Z3644,Z4163⟩⟩,⟨⟨(R u65 Z127 65),Z1413,(R Z2537 u97 97),Z3936⟩,⟨Z504,(R u34 Z1815 34),Z2802,Z4023⟩,⟨Z795,Z2045,(R (R Z3228 u94 94) u125 125),Z4108⟩,⟨Z1058,Z2250,Z3758,Z1058⟩⟩,⟨⟨Z307,(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62),(R Z2644 u123 123),(R Z3956 u14 14)⟩,⟨Z556,Z1882,(R Z2911 u128 128),(R Z4041 u91 91)⟩,⟨Z821,Z2064,Z3439,Z4124⟩,⟨Z1156,Z2271,Z3823,Z1156⟩⟩,⟨⟨Z346,(R u34 (R u1 Z1666 1) 34),Z2696,Z3974⟩,⟨Z608,(R u98 Z1936 98),Z3003,Z4058⟩,⟨(R u82 Z903 82),(R u34 Z2126 34),Z3542,Z4145⟩,⟨Z1213,Z2362,Z3900,Z1213⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1316 82),(R (R Z2460 u47 47) u64 64),(R Z3923 u91 91)⟩,⟨(R u13 (R u1 Z424 1) 13),Z1781,(R (R Z2778 u22 22) u62 62),Z4006⟩,⟨(R u95 Z756 95),Z2018,Z3111,Z4081⟩,⟨(R u82 Z1000 82),(R Z2218 u111 111),Z3684,(R Z4167 u62 62)⟩⟩,⟨⟨Z139,Z1437,(R u34 (R u18 Z2557 18) 34),(R Z3940 u14 14)⟩,⟨Z513,(R u98 Z1829 98),(R (R Z2880 u55 55) u64 64),Z4028⟩,⟨Z805,Z2052,Z3319,Z4112⟩,⟨Z1070,Z2255,Z3764,Z1070⟩⟩,⟨⟨Z318,(R u127 (R u95 Z1589 95) 127),Z2652,(R (R Z3960 u14 14) u62 62)⟩,⟨Z565,Z1892,Z2948,(R Z4045 u91 91)⟩,⟨Z827,Z2094,Z3463,Z4129⟩,⟨(R u95 Z1166 95),(R (R Z2297 u47 47) u61 61),Z3831,(R u95 Z1166 95)⟩⟩,⟨⟨Z351,(R u34 Z1720 34),Z2710,Z3978⟩,⟨Z614,(R u98 Z1948 98),Z3016,Z4062⟩,⟨(R u82 Z910 82),(R u98 Z2151 98),Z3613,Z4150⟩,⟨Z1222,Z2367,Z3904,Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1329 82),(R (R Z2482 u111 111) u128 128),Z3928⟩,⟨(R u65 Z452 65),Z1792,Z2783,Z4013⟩,⟨Z777,Z2025,(R (R Z3120 u123 123) u128 128),Z4093⟩,⟨(R u82 Z1010 82),(R (R Z2222 u111 111) u123 123),Z3703,(R u82 Z1010 82)⟩⟩,⟨⟨(R Z188 u66 66),(R Z1441 u91 91),(R u98 (R u82 Z2586 82) 98),(R Z3945 u14 14)⟩,⟨Z522,(R u98 Z1839 98),Z2897,Z4032⟩,⟨Z812,Z2056,Z3327,Z4116⟩,⟨(R u82 Z1109 82),Z2259,Z3801,(R u82 Z1109 82)⟩⟩,⟨⟨Z331,(R u95 (R Z1600 u91 91) 95),Z2680,(R Z3964 u91 91)⟩,⟨Z593,(R Z1899 u97 97),(R (R Z2961 u123 123) u125 125),(R (R Z4049 u62 62) u91 91)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2103,Z3488,Z4134⟩,⟨(R Z1178 u119 119),(R (R (R Z2326 u77 77) u111 111) u125 125),Z3866,(R Z1178 u119 119)⟩⟩,⟨⟨Z378,(R u98 Z1737 98),(R (R Z2726 u55 55) u61 61),Z3982⟩,⟨(R u13 Z631 13),(R (R Z1983 u47 47) u55 55),(R u63 (R u59 Z3024 59) 63),Z4067⟩,⟨Z917,(R u98 Z2160 98),Z3618,Z4154⟩,⟨Z1226,Z2371,Z3909,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1394,Z2488,Z3932⟩,⟨Z491,Z1799,Z2793,(R Z4017 u91 91)⟩,⟨Z785,Z2041,(R (R Z3224 u125 125) u128 128),(R Z4101 u62 62)⟩,⟨Z1023,Z2236,Z3735,Z1023⟩⟩,⟨⟨(R u65 Z233 65),Z1447,Z2623,(R Z3951 u14 14)⟩,⟨Z543,Z1852,(R (R Z2906 u119 119) u128 128),(R Z4036 u91 91)⟩,⟨Z817,Z2060,Z3339,Z4120⟩,⟨(R (R Z1151 u31 31) u55 55),Z2266,Z3809,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z341,(R u95 Z1638 95),Z2691,Z3969⟩,⟨Z599,(R u34 Z1910 34),Z2995,Z4054⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2114 u97 97),Z3496,Z4138⟩,⟨Z1192,Z2357,Z3895,Z1192⟩⟩,⟨⟨(R Z400 u70 70),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2745,Z3986⟩,⟨(R (R (R Z718 u70 70) u77 77) u94 94),(R (R Z2005 u111 111) u119 119),(R u63 (R u59 Z3031 59) 63),Z4072⟩,⟨Z953,(R u59 Z2178 59),Z3633,Z4158⟩,⟨Z1230,Z2377,Z3915,Z1230⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
