import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s878851 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 35738222026781) (lf 8855504637150434525356) (lf 16107880560)) (node (lf 120409073885339) (lf 5973286983) (lf 139104597278908) (lf 120409073885339)) (node (lf 58826892337163) (lf 1744981) (lf 3457383) (lf 58826892337163)) (node (lf 63225878470707) (lf 63229100089443) (lf 1835043) (lf 63225878470707))) (node (node (lf 11208351879) (lf 139100905971869) (lf 1666395641519816786) (lf 16107962480)) (node (lf 123705863905425) (lf 113813212455051) (lf 3195173) (lf 123705863905425)) (node (lf 90673421238059478307651596) (lf 118761685926086) (lf 3391859) (lf 90673421238059478307651596)) (node (lf 12148170901) (lf 1892455) (lf 13087719478) (lf 12148170901))) (node (node (lf 113811198713999) (lf 106115489988768) (lf 139104933028021) (lf 113811198713999)) (node (lf 1482921) (lf 15906513101) (lf 3473719) (lf 1482921)) (node (lf 96218744414351) (lf 121510733439179) (lf 3441021) (lf 96218744414351)) (node (lf 66524816023607) (lf 132506789404873) (lf 15033958464) (lf 66524816023607))) (node (node (lf 945853788618653843) (lf 1745101) (lf 1693419988130267224) (lf 945853788618653843)) (node (lf 6715398561535624495238) (lf 132505178595473) (lf 3195205) (lf 6715398561535624495238)) (node (lf 62126769446929) (lf 139103053766813) (lf 14362542104) (lf 62126769446929)) (node (lf 1531963) (lf 129758144512170) (lf 1753294) (lf 1531963)))) (node (node (node (lf 1597575) (lf 68723839311917) (lf 1657386792527921232) (lf 1835226)) (node (lf 981870491076804746) (lf 14027399367) (lf 3219847) (lf 981870491076804746)) (node (lf 90067113590792198824411146) (lf 14564368595) (lf 3391851) (lf 90067113590792198824411146)) (node (lf 133603213615283) (lf 133606435250403) (lf 16107462768) (lf 133603213615283))) (node (node (lf 9740205152083657170950) (lf 1581121) (lf 16443662547) (lf 15436914790)) (node (lf 1008894837687255184) (lf 129206509461643) (lf 3162407) (lf 1008894837687255184)) (node (lf 12685025453) (lf 123709622509781) (lf 3252619) (lf 12685025453)) (node (lf 16443187381) (lf 1612345848116068390) (lf 15033876534) (lf 16443187381))) (node (node (lf 1187857) (lf 680003) (lf 2040051) (lf 1187857)) (node (lf 1876149) (lf 113813078204559) (lf 3440955) (lf 1876149)) (node (lf 96218677297294) (lf 120960977617098) (lf 85771570872336) (lf 96218677297294)) (node (lf 66524816023593) (lf 132506789159081) (lf 1753155) (lf 66524816023593))) (node (node (lf 450585) (lf 1630279) (lf 16712114361) (lf 450585)) (node (lf 1384489) (lf 123709085524113) (lf 3342667) (lf 1384489)) (node (lf 132503030849705) (lf 123709890863261) (lf 133051108442136) (lf 132503030849705)) (node (lf 172627352576042) (lf 68727060930667) (lf 15436726374) (lf 172627352576042)))) (node (node (node (lf 1335443) (lf 106115557187757) (lf 132507057856689) (lf 16107913328)) (node (lf 8117414155484147122316) (lf 15638077641) (lf 3416479) (lf 8117414155484147122316)) (node (lf 129204361715851) (lf 16443449557) (lf 3285391) (lf 129204361715851)) (node (lf 133603213598867) (lf 827491) (lf 105564793733166) (lf 133603213598867))) (node (node (lf 11476787339) (lf 175926223011888) (lf 2007157) (lf 16644874360)) (node (lf 417827) (lf 6241755211) (lf 3408175) (lf 417827)) (node (lf 1433647) (lf 123709622509721) (lf 3449251) (lf 1433647)) (node (lf 3825655859) (lf 1908841) (lf 13825949754) (lf 3825655859))) (node (node (lf 679955) (lf 1728707) (lf 1990887) (lf 679955)) (node (lf 56628540153895) (lf 113813011087502) (lf 3350935) (lf 56628540153895)) (node (lf 26941189333009) (lf 1810525) (lf 13825605648) (lf 26941189333009)) (node (lf 106115288703129) (lf 1925227) (lf 1835203) (lf 106115288703129))) (node (node (lf 101715631349909) (lf 113812943986823) (lf 1711436585663037532) (lf 101715631349909)) (node (lf 15637749927) (lf 1522262859110170642) (lf 3211609) (lf 15637749927)) (node (lf 132504104607913) (lf 123709890961569) (lf 11678277678) (lf 132504104607913)) (node (lf 103916399583387) (lf 139104396091627) (lf 16644685944) (lf 103916399583387)))) (node (node (node (lf 2617319431) (lf 139100906021021) (lf 132506990543024) (lf 1835109)) (node (lf 123705863938201) (lf 1663051) (lf 3383707) (lf 123705863938201)) (node (lf 8633913991695749628042) (lf 119311441748167) (lf 3457393) (lf 8633913991695749628042)) (node (lf 1482805) (lf 1876195) (lf 14631157806) (lf 1482805))) (node (node (lf 13624500363) (lf 106115557105825) (lf 139104933028083) (lf 136355683172466)) (node (lf 1466531) (lf 14027432139) (lf 3309875) (lf 1466531)) (node (lf 166029477404710) (lf 136904298930377) (lf 3219847) (lf 166029477404710)) (node (lf 101167352135846) (lf 66527500755017) (lf 13087801408) (lf 101167352135846))) (node (node (lf 14161191059) (lf 1679555) (lf 1892535) (lf 14161191059)) (node (lf 100617059377319) (lf 123709085573321) (lf 3473729) (lf 100617059377319)) (node (lf 35737416605713) (lf 139103322218715) (lf 131951059927056) (lf 35737416605713)) (node (lf 9150449853405433594024) (lf 1630362445917274154) (lf 16107724912) (lf 9150449853405433594024))) (node (node (lf 102814874558611) (lf 8486430125394151096454) (lf 139104664527037) (lf 102814874558611)) (node (lf 8560118009301034123400) (lf 120410953375891) (lf 3162467) (lf 8560118009301034123400)) (node (lf 32439284441139) (lf 123709823844512) (lf 1687715) (lf 32439284441139)) (node (lf 102816283967642) (lf 139104127639725) (lf 1753189) (lf 102816283967642))))) (node (node (node (node (lf 1138823) (lf 68723839311931) (lf 9298226494919463764140) (lf 16242098290)) (node (lf 120409073868947) (lf 5973352521) (lf 139104060407996) (lf 120409073868947)) (node (lf 32438747488267) (lf 5973385299) (lf 3539303) (lf 32438747488267)) (node (lf 63225610002451) (lf 106993846205060452603936802) (lf 1835171) (lf 63225610002451))) (node (node (lf 13355835527) (lf 7084401006900703232156) (lf 1666395641519816754) (lf 16242180210)) (node (lf 123708011454617) (lf 129207314784459) (lf 3227941) (lf 123708011454617)) (node (lf 11879686315) (lf 1777753) (lf 3424627) (lf 11879686315)) (node (lf 16443154611) (lf 57731273482279) (lf 13825916982) (lf 16443154611))) (node (node (lf 113811198697611) (lf 106115221553312) (lf 139104664330421) (lf 113811198697611)) (node (lf 1876137) (lf 15906611405) (lf 3522871) (lf 1876137)) (node (lf 96768768688294) (lf 121510733439131) (lf 3473789) (lf 96768768688294)) (node (lf 66524279136297) (lf 132506789404841) (lf 15369502784) (lf 66524279136297))) (node (node (lf 99516071190675) (lf 1876173) (lf 1693419988130267192) (lf 99516071190675)) (node (lf 8486322024707362447522) (lf 132506252353741) (lf 3260741) (lf 8486322024707362447522)) (node (lf 106114751783085) (lf 139103322218709) (lf 14630977560) (lf 106114751783085)) (node (lf 33539064487979) (lf 129758144315562) (lf 1786062) (lf 33539064487979)))) (node (node (node (lf 1204363) (lf 68723839311901) (lf 1657386792527921200) (lf 1876186)) (node (lf 103914654638235) (lf 14564270279) (lf 3293443) (lf 103914654638235)) (node (lf 102816082665643) (lf 14832804051) (lf 3441003) (lf 102816082665643)) (node (lf 133602810945683) (lf 8634112179769926238370) (lf 16241680498) (lf 133602810945683))) (node (node (lf 900812294115631238) (lf 35738222010417) (lf 134706483716307) (lf 15705350250)) (node (lf 1008911880453062800) (lf 129207314768011) (lf 3162411) (lf 1008911880453062800)) (node (lf 15906250925) (lf 119311441764505) (lf 3375481) (lf 15906250925)) (node (lf 16443220149) (lf 1612345298024710182) (lf 15369420854) (lf 16443220149))) (node (node (lf 1225023082331250700) (lf 811075) (lf 2040039) (lf 1225023082331250700)) (node (lf 1026919682631073954) (lf 114363102478534) (lf 3473723) (lf 1026919682631073954)) (node (lf 1450033) (lf 120960977617050) (lf 95667175669776) (lf 1450033)) (node (lf 66524816023577) (lf 8855486620552901755048) (lf 1753283) (lf 66524816023577))) (node (node (lf 450579) (lf 1468213065706651654) (lf 16712016057) (lf 450579)) (node (lf 3825606697) (lf 132506252353681) (lf 3162451) (lf 3825606697)) (node (lf 132504104607919) (lf 139103322218653) (lf 136349643374616) (lf 132504104607919)) (node (lf 172627285393450) (lf 62129722712109) (lf 15705161834) (lf 172627285393450)))) (node (node (node (lf 1597587) (lf 139101174472891) (lf 132507057660081) (lf 16242131058)) (node (lf 8117414157133615890572) (lf 14027399305) (lf 3449251) (lf 8117414157133615890572)) (node (lf 6862972516324592599178) (lf 14564368533) (lf 3375473) (lf 6862972516324592599178)) (node (lf 8929061901273753084066) (lf 860261) (lf 13087653934) (lf 8929061901273753084066))) (node (node (lf 13624270987) (lf 175926222979120) (lf 68727597867123) (lf 16913309820)) (node (lf 811043) (lf 6241787981) (lf 3440943) (lf 811043)) (node (lf 26941189349415) (lf 119311441666201) (lf 3473785) (lf 26941189349415)) (node (lf 1396146674501828646) (lf 66528037642343) (lf 14362820666) (lf 1396146674501828646))) (node (node (lf 5570453523) (lf 1859779) (lf 1990871) (lf 5570453523)) (node (lf 56628540203047) (lf 1712209) (lf 3375425) (lf 56628540203047)) (node (lf 35737416622097) (lf 68725718491165) (lf 14362476560) (lf 35737416622097)) (node (lf 136902151184565) (lf 59930565173291) (lf 1876163) (lf 136902151184565))) (node (node (lf 119309428072601) (lf 127008023109831) (lf 1711436585663037500) (lf 119309428072601)) (node (lf 12416589993) (lf 120410953392339) (lf 3277145) (lf 12416589993)) (node (lf 7084346957107568115856) (lf 123709890896033) (lf 12215148598) (lf 7084346957107568115856)) (node (lf 103366643826858) (lf 132507057873101) (lf 16913121404) (lf 103366643826858)))) (node (node (node (lf 581639) (lf 139101174472885) (lf 132506722107568) (lf 1876192)) (node (lf 123705863938193) (lf 1486229663507824650) (lf 3293449) (lf 123705863938193)) (node (lf 4094009387) (lf 14564384979) (lf 3482023) (lf 4094009387)) (node (lf 3825639475) (lf 1908965) (lf 15033810990) (lf 3825639475))) (node (node (lf 24740152582155) (lf 106115288670369) (lf 139104664576213) (lf 24740152582155)) (node (lf 1859747) (lf 14832738507) (lf 3359031) (lf 1859747)) (node (lf 166029410254886) (lf 123709622395033) (lf 3375485) (lf 166029410254886)) (node (lf 1515577) (lf 66527500754985) (lf 13825998912) (lf 1515577))) (node (node (lf 12013756563) (lf 1679561) (lf 1761463) (lf 12013756563)) (node (lf 96218610196615) (lf 132505178595529) (lf 3522881) (lf 96218610196615)) (node (lf 62126769446957) (lf 123709890977949) (lf 105563317338136) (lf 62126769446957)) (node (lf 9150449853405433594008) (lf 1630361895557480490) (lf 16241942642) (lf 9150449853405433594008))) (node (node (lf 120407060603027) (lf 8486466154191170060422) (lf 139104127525053) (lf 120407060603027)) (node (lf 1400875) (lf 133605361344659) (lf 3342691) (lf 1400875)) (node (lf 63225610018867) (lf 123709823778976) (lf 1753123) (lf 63225610018867)) (node (lf 1548349) (lf 139104396091597) (lf 1876182) (lf 1548349))))) (node (node (node (node (lf 1204359) (lf 68723570860061) (lf 9298240007367613317292) (lf 16644751480)) (node (lf 120409073868939) (lf 7047159881) (lf 3162371) (lf 120409073868939)) (node (lf 58827831894059) (lf 6241820755) (lf 3342697) (lf 58827831894059)) (node (lf 92484965266054652776169490) (lf 106994141352965631956762658) (lf 15436374118) (lf 92484965266054652776169490))) (node (node (lf 13356032135) (lf 9298010295745849426076) (lf 1666395641519685682) (lf 16644833400)) (node (lf 123708011454609) (lf 129207314800843) (lf 3309861) (lf 123708011454609)) (node (lf 12684992683) (lf 66526426865689) (lf 3473779) (lf 12684992683)) (node (lf 12685090997) (lf 1612345848116297798) (lf 14362787894) (lf 12685090997))) (node (node (lf 113811198697607) (lf 581699) (lf 9298276040563618513076) (lf 113811198697607)) (node (lf 1482925) (lf 114912858300615) (lf 3359035) (lf 1482925)) (node (lf 96768768688270) (lf 121510733373595) (lf 3539325) (lf 96768768688270)) (node (lf 66524279136281) (lf 136905372803273) (lf 136352327729216) (lf 66524279136281))) (node (node (lf 810733705035423890) (lf 1876181) (lf 1693419988130136120) (lf 810733705035423890)) (node (lf 8486285992611741450374) (lf 123709085556881) (lf 3293509) (lf 8486285992611741450374)) (node (lf 132503030849709) (lf 123709890928797) (lf 15033630744) (lf 132503030849709)) (node (lf 1414163272303001642) (lf 129207784521898) (lf 1835214) (lf 1414163272303001642)))) (node (node (node (lf 1335435) (lf 95507501207548606221221916) (lf 1657386792527724592) (lf 15436824678)) (node (lf 121506840682651) (lf 15638012103) (lf 3326211) (lf 121506840682651)) (node (lf 129205167038635) (lf 16443416787) (lf 3457387) (lf 129205167038635)) (node (lf 102816619585683) (lf 8929260084949279064226) (lf 16644333688) (lf 102816619585683))) (node (node (lf 5033517067) (lf 1441187618913452080) (lf 16309313747) (lf 16108003440)) (node (lf 319523) (lf 8634004080183119200394) (lf 3391789) (lf 319523)) (node (lf 15906349229) (lf 123709622509769) (lf 3408249) (lf 15906349229)) (node (lf 1499191) (lf 128108608413863) (lf 133053121708086) (lf 1499191))) (node (node (lf 1225023082331250696) (lf 1630403) (lf 2040023) (lf 1225023082331250696)) (node (lf 1368103) (lf 114363102478478) (lf 3522875) (lf 1368103)) (node (lf 35737416622125) (lf 120960977551514) (lf 102264245534736) (lf 35737416622125)) (node (lf 106115288719541) (lf 9150634525732254580904) (lf 1786051) (lf 106115288719541))) (node (node (lf 450567) (lf 118211393167559) (lf 1121530463204868280) (lf 450567)) (node (lf 11879653543) (lf 8855378520966094717072) (lf 3293523) (lf 11879653543)) (node (lf 132503030849681) (lf 9298154428528259072156) (lf 14362574876) (lf 132503030849681)) (node (lf 103916399648939) (lf 68726792478797) (lf 16107815024) (lf 103916399648939)))) (node (node (node (lf 873787397950750854) (lf 139100906021045) (lf 132506990739664) (lf 16644784248)) (node (lf 88521223381137) (lf 15638143177) (lf 3482023) (lf 88521223381137)) (node (lf 8633859947400709554314) (lf 16443482325) (lf 3408241) (lf 8633859947400709554314)) (node (lf 8929043885775664726162) (lf 893029) (lf 13825851438) (lf 8929043885775664726162))) (node (node (lf 11476885643) (lf 106115557171377) (lf 66528306159701) (lf 133056342933606)) (node (lf 1368227) (lf 7315529805) (lf 3457327) (lf 1368227)) (node (lf 1360113478899417126) (lf 136904298930389) (lf 3539321) (lf 1360113478899417126)) (node (lf 12416639155) (lf 62129454243913) (lf 14631256122) (lf 12416639155))) (node (node (lf 10403094675) (lf 11953940565911115726914) (lf 1990839) (lf 10403094675)) (node (lf 56628540137479) (lf 123709085573325) (lf 3408193) (lf 56628540137479)) (node (lf 62126769446959) (lf 123709890978005) (lf 14630912016) (lf 62126769446959)) (node (lf 106115288604825) (lf 1630362445917470794) (lf 15436636262) (lf 106115288604825))) (node (node (lf 972878685320454292) (lf 118211393151111) (lf 1711436585662906428) (lf 972878685320454292)) (node (lf 15637815465) (lf 133605361361107) (lf 3342681) (lf 15637815465)) (node (lf 8855301943827363070096) (lf 123709622460577) (lf 12483584058) (lf 8855301943827363070096)) (node (lf 103366643826842) (lf 132507057873069) (lf 1786070) (lf 103366643826842)))) (node (node (node (lf 4765048839) (lf 139101174472877) (lf 1990771) (lf 15436873830)) (node (lf 123708011454621) (lf 120410416455883) (lf 3522833) (lf 123708011454621)) (node (lf 3020251149) (lf 14564384967) (lf 3539313) (lf 3020251149)) (node (lf 4094107701) (lf 1941733) (lf 15369355310) (lf 4094107701))) (node (node (lf 918828891648401546) (lf 106115490054320) (lf 139104664576181) (lf 918828891648401546)) (node (lf 10773348927599370633250) (lf 15906480331) (lf 3408183) (lf 10773348927599370633250)) (node (lf 97318524510351) (lf 136904298930329) (lf 3391869) (lf 97318524510351)) (node (lf 66524279136309) (lf 108807456308923179341512744) (lf 14362869824) (lf 66524279136309))) (node (node (lf 14161240211) (lf 1745097) (lf 1117025763931635894) (lf 14161240211)) (node (lf 100617059360903) (lf 132506252353743) (lf 3547567) (lf 100617059360903)) (node (lf 62125695672337) (lf 139103053766869) (lf 13087473688) (lf 62125695672337)) (node (lf 9150418326558640242840) (lf 130307900137643) (lf 16644595832) (lf 9150418326558640242840))) (node (node (lf 102814874558603) (lf 1646665) (lf 139104597410012) (lf 102814874558603)) (node (lf 32438747504683) (lf 8929188018558074372242) (lf 3359079) (lf 32438747504683)) (node (lf 63225878454323) (lf 123709555343520) (lf 1753251) (lf 63225878454323)) (node (lf 35738222026805) (lf 139104396091565) (lf 15436791910) (lf 35738222026805))))) (node (node (node (node (lf 1335431) (lf 68723839311925) (lf 1974385) (lf 16913186940)) (node (lf 837755303000948874) (lf 5973286921) (lf 3187075) (lf 837755303000948874)) (node (lf 58827026554891) (lf 7852466261) (lf 3359083) (lf 58827026554891)) (node (lf 102816619602099) (lf 106994141370980030466244642) (lf 15704809578) (lf 102816619602099))) (node (node (lf 891803995215036551) (lf 9298023808193998979228) (lf 1666395090623021106) (lf 16913268860)) (node (lf 864779649611399312) (lf 120410416439435) (lf 3326245) (lf 864779649611399312)) (node (lf 15906218155) (lf 1549287205720621080) (lf 3539315) (lf 15906218155)) (node (lf 12416622741) (lf 1612345848116297766) (lf 14631223350) (lf 12416622741))) (node (node (lf 783705509597364358) (lf 614467) (lf 9150688575524852891828) (lf 783705509597364358)) (node (lf 1876141) (lf 114912858300559) (lf 3391803) (lf 1876141)) (node (lf 96768768655502) (lf 120410684874907) (lf 3383707) (lf 96768768655502)) (node (lf 66524816023605) (lf 136905372803241) (lf 1687747) (lf 66524816023605))) (node (node (lf 954862087519248530) (lf 1026937276964864194) (lf 1693419987324829752) (lf 954862087519248530)) (node (lf 8486322021408760414342) (lf 132506252353737) (lf 3211591) (lf 8486322021408760414342)) (node (lf 106114751783081) (lf 139103322218701) (lf 15369175064) (lf 106114751783081)) (node (lf 172627352576050) (lf 1941613) (lf 1876174) (lf 172627352576050)))) (node (node (node (lf 1597579) (lf 106115557187765) (lf 1657386792259289136) (lf 15705260138)) (node (lf 121508719763613) (lf 14564335817) (lf 3350935) (lf 121508719763613)) (node (lf 129205167055019) (lf 14832836821) (lf 3539307) (lf 129205167055019)) (node (lf 133603213631667) (lf 8929278099347788546210) (lf 16912769148) (lf 133603213631667))) (node (node (lf 10403045515) (lf 175926223011896) (lf 1099011914909499570) (lf 16242221170)) (node (lf 352291) (lf 8634058123378647646346) (lf 3359023) (lf 352291)) (node (lf 15906218125) (lf 136904298930391) (lf 3424633) (lf 15906218125)) (node (lf 31339772796967) (lf 1044962122311188646) (lf 13087752250) (lf 31339772796967))) (node (node (lf 97317584773263) (lf 1663171) (lf 2039991) (lf 97317584773263)) (node (lf 30239724216359) (lf 114363102445710) (lf 3244349) (lf 30239724216359)) (node (lf 35737416622121) (lf 120410617757850) (lf 105562780467216) (lf 35737416622121)) (node (lf 106115288719529) (lf 9150666052578913616040) (lf 1835075) (lf 106115288719529))) (node (node (lf 1253401) (lf 127007486189767) (lf 2072701) (lf 1253401)) (node (lf 12416524455) (lf 1728595) (lf 3178841) (lf 12416524455)) (node (lf 132504104607917) (lf 123709890961617) (lf 15033663516) (lf 132504104607917)) (node (lf 103916399648923) (lf 68726792478765) (lf 16242032754) (lf 103916399648923)))) (node (node (node (lf 1105927) (lf 139100906021037) (lf 132506990739632) (lf 16913219708)) (node (lf 106113677893785) (lf 15638012041) (lf 3547567) (lf 106113677893785)) (node (lf 8633913990596238000266) (lf 9003002018649834406036) (lf 3441009) (lf 8633913990596238000266)) (node (lf 8929061901273685835922) (lf 958565) (lf 14362722350) (lf 8929061901273685835922))) (node (node (lf 13624369291) (lf 106115557171361) (lf 66528306159669) (lf 136354877866086)) (node (lf 1400995) (lf 7315628109) (lf 3522863) (lf 1400995)) (node (lf 166029477404714) (lf 123709622493337) (lf 3187075) (lf 166029477404714)) (node (lf 12416639143) (lf 62129454243881) (lf 15033909306) (lf 12416639143))) (node (node (lf 12013707411) (lf 1646787) (lf 1892567) (lf 12013707411)) (node (lf 88858040197222780681601030) (lf 132505178595533) (lf 3440961) (lf 88858040197222780681601030)) (node (lf 62125695688721) (lf 123709890977997) (lf 15033565200) (lf 62125695688721)) (node (lf 136902151184553) (lf 1630362445917470762) (lf 15705071722) (lf 136902151184553))) (node (node (lf 972878684850651272) (lf 127007486173319) (lf 1711436585126035516) (lf 972878684850651272)) (node (lf 15637881001) (lf 120410819158163) (lf 3318163) (lf 15637881001)) (node (lf 1466419) (lf 123709823844560) (lf 1597603) (lf 1466419)) (node (lf 103366643761306) (lf 139104127639757) (lf 1835222) (lf 103366643761306)))) (node (node (node (lf 9597689991) (lf 139101174472861) (lf 64329148555315) (lf 15705309290)) (node (lf 106113677861009) (lf 129206509478091) (lf 3178789) (lf 106113677861009)) (node (lf 4094042157) (lf 14430134471) (lf 3359091) (lf 4094042157)) (node (lf 12416622771) (lf 2007269) (lf 131953073193006) (lf 12416622771))) (node (node (lf 113809185431687) (lf 106115490054304) (lf 139104933028053) (lf 113809185431687)) (node (lf 1417385) (lf 14832771277) (lf 3424567) (lf 1417385)) (node (lf 97318524477583) (lf 9150562459341049888920) (lf 3416479) (lf 97318524477583)) (node (lf 35737953558553) (lf 136905372803303) (lf 14631305280) (lf 35737953558553))) (node (node (lf 14161436819) (lf 1876169) (lf 2039929) (lf 14161436819)) (node (lf 127005338427527) (lf 123709085573265) (lf 3178821) (lf 127005338427527)) (node (lf 62126769446953) (lf 139103053766861) (lf 13825671192) (lf 62126769446953)) (node (lf 9150449853405433495704) (lf 129758144512202) (lf 16913031292) (lf 9150449853405433495704))) (node (node (lf 120407060603019) (lf 5436416071) (lf 139104597409980) (lf 120407060603019)) (node (lf 58827026571307) (lf 8929206032956583854226) (lf 3408231) (lf 58827026571307)) (node (lf 32439284424723) (lf 1859683) (lf 1786019) (lf 32439284424723)) (node (lf 35738222026797) (lf 139104127393965) (lf 15705227370) (lf 35738222026797))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18ee2ab81570b35 0x16460ab81610b21 0x16442a581550a9d 0x91412583a48a97) (w 0x2b405983a68a9f 0x18f614782668b23 0x18fe16882890599 0x13f2320c54b081d)) (q (w 0x14c425946438a8e 0x18741d986248c8b 0x19262a384d28c8f 0x136a325c031008d) (w 0x193611984db892e 0x135c327c5310a5d 0x14bc29885168ca3 0x19560b082328ca7))) (q (q (w 0x12ba199c33304cd 0xecc23046578a8e 0xe94321852a8cb3 0x131232dc3b30cb2) (w 0x13dc252465d8a8e 0x197e12a80bd09ca 0x12ba280c4950a01 0x4ec11986498c92)) (q (w 0x198e15283488cc3 0xb3c332c2b90c79 0x19a62a385128ccf 0x9e1638293004d) (w 0x144a335c0fb03ed 0x63c0f9466d8cae 0x19be0aa8232831f 0x1902333c66705a1)))) (q (q (q (w 0x41409b46418766 0x2e40c880148ce3 0x19ce0e081b28323 0xeb614683ad0799) (w 0x102a33ac2030459 0xecc33bc4670ca6 0xb5c133467987d2 0x11fa16bc28904f2)) (q (w 0x134a33dc125024e 0x8bc0f2867d8cba 0x25c04c85c08cff 0x1a061f88414812f) (w 0xdf2341c1d10195 0x15f400a468585ba 0x126429d46878b96 0x14f429f84d48d13))) (q (q (w 0x1ec03f80148d17 0x1e403e801480ff 0x1f629f84c680f3 0x15fe2e6857f0029) (w 0x163e2c785df0029 0x17362c185d10029 0x15d62d785750029 0xd8c2d7c2d904cd)) (q (w 0x1a361bc837d06ce 0x16ba347c2730595 0xb541bd45af86ae 0xcec19b826706ce) (w 0xd8c13346918d1a 0x754341469386ce 0xd7c14e834c8d07 0xcae19583328d2b))))) (q (q (q (q (w 0x12d2199c6910bc1 0x136409c84b5892a 0x1a6616a82668d2f 0xd2234dc5c30b76) (w 0x12ea34ec24f04a2 0x1a7e26984bb8a8e 0x954278853909c1 0xe7c23e44e1864e)) (q (w 0x15cc00a46a1873a 0x125c25b45738b42 0x18122d0c139096f 0x1a8e2de85a50382) (w 0x14f2352c35f04cd 0x70431246a78a7e 0x99a354c5a90b82 0x15f406546ab86aa))) (q (q (w 0xe7c23f457d8bf6 0x123c25346ad873a 0x48c0f9448f817a 0x1abe108823d094f) (w 0x12f2358c16b0479 0x191425f46b380fa 0xb2c01980468c8b 0x93413d46b5859e)) (q (w 0x93c15d82668d6f 0xd2235cc37b0596 0x164c00a46bb854e 0x15e400a45718ae2) (w 0xe0430f45798b8e 0x68403345938c46 0xb5e16b841a80cf 0xf32072c0b501c9)))) (q (q (q (w 0x171e20c84170522 0x1af6107818703e5 0x1afe14782950835 0x1012360c4950a31) (w 0x141a361c39d0582 0x1b1e29586c58a8e 0x1b26204865308cd 0x7a2365c277059d)) (q (w 0x76a366c205020a 0x7720edc1df0182 0x8ca0efc0bf018a 0xc8234bc1530d2e) (w 0x108413486cf85de 0x126427e851f0756 0x15bc105822f09a6 0x34c34b8557012a))) (q (q (w 0xe0422d85a90c4e 0x114c31184570c3a 0x188416284148da3 0xfa41d883210692) (w 0x118c177835107ce 0x14bc210847508e6 0x1244249851f0a7a 0x134c26a84d70932)) (q (w 0x15bc10585e5045e 0x18741c080950c12 0x114c311843308ae 0xfbc1048120812b) (w 0x2f401d810102b2 0x122424284a10002 0xc9c27784f1090e 0x12b429784650606)))))) (q (q (q (q (q (w 0x135426b84910926 0x51c01180788077 0x82c0a581f50ade 0xec117823303f6) (w 0x33406880d50772 0x16dc13483ab074a 0x5dc0c0817b0642 0x108421182ef00a6)) (q (w 0x173c2c084fd0a3e 0x16a42c185d10c32 0x115c30e838108b6 0x17dc22986230866) (w 0x20408581f68077 0x105c30482c10806 0x16dc2b786210836 0x82c0a581610762))) (q (q (w 0x8cc23181fb0406 0x1264269852b045e 0x166c04a85570076 0x76c03780730da2) (w 0x187c30d81bb0b82 0x114c311843308b6 0xee31286270bee 0x7cc0fb805b0329)) (q (w 0x1e6336840a80e7 0xfa40ab86470276 0x171c2cd862101a6 0x1cc07d81270216) (w 0x18742d4861b0b06 0x4062988522812b 0x6040f384230992 0x254090c5b7040a)))) (q (q (q (w 0x7540e886830ade 0x16a430d8583012e 0x188c219861d0702 0x8dc11d82290c4a) (w 0xb040938402812b 0x106c20b8143012f 0x33406986210b36 0x118c0d983b10c8e)) (q (w 0x1264248852b097a 0x186c211851f0a42 0x10cc30f861d0702 0x2a20acc6250c4e) (w 0x12404a86090102 0x1a42b240498c3e 0x1242ab809f012b 0x5dc0c085b703ea))) (q (q (w 0xec11d823702b2 0x116c2d484570376 0x189c2fb84530c46 0x18840b5859a8077) (w 0x118c0d9864701a6 0x1264248852b097a 0x108c0ac851f0a42 0x10cc30f861d0702)) (q (w 0x141a024c6250c4e 0x746205809f8cd2 0xfa4323820987ae 0xd408a816b0c42) (w 0x8d40fa81f301f6 0x122630f85830296 0xf9c1f484170c41 0x105c15f8402895b))))) (q (q (q (q (w 0x182431083490836 0x118c14c82ef0c8e 0x147c29683d50842 0x14f424c84910a0e) (w 0x3dc25684730a76 0x9040fd81a503ba 0xe0430d81df0912 0x189c219861f0c3a)) (q (w 0x16dc0bb803b0c4a 0x6ec22b80490302 0x116c2d484530c46 0x129c12044898bee) (w 0x16dc24486830422 0x6ec02481770302 0x16a422b861b0b06 0x17dc229862308b6))) (q (q (w 0x1b1c231403b8076 0x18941f4864707ae 0xc0c14284e08093 0x1084232846307da) (w 0x141c28f852f07ae 0x134c26b84990926 0x173c0f980fb0466 0x115c30e83810c32)) (q (w 0x114c31184330c3e 0xc0e0a586250bee 0x134c1f6c5470a3d 0x16dc0c086750846) (w 0x7640cf81a50606 0x16a40dd814b01e6 0x187c22b861d0702 0x189422986230866)))) (q (q (q (w 0x116c0ed806f0b82 0x3dc2e3419f8bee 0xf5c31083e7095a 0x76e30d81bb0092) (w 0x2fc11380810c11 0x7cc0fc81a503b2 0x106c04b8416834b 0x126429584630762)) (q (w 0x1240ed86210a0e 0x6042db81a501f6 0xec0cf815902ee 0x187431183810866) (w 0x116c22b84530b52 0x189430d86270c3e 0x8ba01dc1bb0bee 0x34c34b40978d16))) (q (q (w 0x6961958320833f 0xbe41a7829d0592 0x76e362853a83b3 0xfb4289422787aa) (w 0x148429f84bc8607 0x12260c084230366 0x11d4253c6890a3d 0x13be0c082050846)) (q (w 0x100a278c30f0641 0x114c31a44fd873a 0x1144301450788ae 0x1b22283c5070bfa) (w 0x14b2297c3e90766 0x134c11745318d4e 0x151e33e81e68a7b 0x19140d94635845e))))))) (q (q (q (q (q (q (w 0x19a60c081050276 0x7e4341c1250229 0x11342fb468983ea 0x1a0a01dc03b0d93) (w 0x1a0e0fa81f90062 0x424f85370909 0x3fc08386d1817a 0x3e41d8846281ff)) (q (w 0x188424c81710a56 0x3fc09d8049095e 0x7cc10780cb01d2 0x67c2e086af022a) (w 0xfc00f80210aae 0x20c2f285cd002e 0x10cc341802f0c12 0x16dc2fb844d0c4a))) (q (q (w 0xe04334818302f6 0x160c30d86270c46 0xe8401d85cf0c32 0x187c0bb80b10262) (w 0x12622985f6803f 0x1b240ac401f803e 0x12431141078742 0x12cc09c814b020e)) (q (w 0x7c0d984bf0926 0x1260ec8094803f 0x41e2f285d10106 0x173408384890b6d) (w 0x10cc2f280450086 0x189c2cd86250c46 0x186c22684530b26 0x7e00f85f70c12)))) (q (q (q (w 0x17342e8861b0091 0x166c2f28043008a 0x7c06985f70c12 0x20c090856e8093) (w 0x1734024810780fe 0x10cc2f280450086 0x189c2cd86250c46 0x113422985930ba2)) (q (w 0x34c2fb86090b06 0x115c30e401f803e 0x17da00fc01f0bee 0x7e00f85a908b6) (w 0x4ea024c1c50ac9 0x1b424880ff0962 0x6c4211852100d6 0x48630c85cf0b02))) (q (q (w 0x160c2e881070b99 0x166c0698120820f 0xe040178107008a 0x7ec23941078bca) (w 0x52c1d8823d095a 0x12c427f8139074e 0x148424c84910a76 0x1a0c2db41218a3e)) (q (w 0x48421181770302 0xe042c1859b01a6 0x10c2e641218c3e 0x41c0ec8121008a) (w 0x7142b286090bca 0x188c21981c3037a 0x16a431286a90c3a 0x116c226845708a6))))) (q (q (q (q (w 0x186c313861f0bee 0x7e00f803b0ba2 0x41e31b84570c09 0x486225844d0bf9) (w 0x11343014107820e 0x114c30241318892 0x180a0acc1310c72 0x16b20d8c5a508aa)) (q (w 0x6c60d8845b08a6 0x76624384850001 0x8f2242c2890d6d 0x46408a82110246) (w 0x121e35385148233 0xb32244c4330849 0x45a242c2d1090a 0x14fc25844ad8246))) (q (q (w 0x51a259c4c7095f 0x522256c149095a 0x12b625680b5016e 0x12fe0df81c10ad5) (w 0x13fe117867d03d1 0x8f2071c0b501c5 0x2fc0608171044a 0x11d40ed83da844b)) (q (w 0x7d40fc81fb01f6 0xf6c0fd866a83b7 0x124c29d850b08ea 0x108c28f85230932) (w 0xd4414c81db02ee 0x18820edc34b069e 0x142c16d83d507d2 0xa6414e849304ce)))) (q (q (q (w 0x108416882cf0a46 0x1744177831f05e6 0x188c22686250866 0x124232453f88a6) (w 0x1262e883230656 0x1744190832b0129 0x179413a845b0b52 0x173413a82d1053a)) (q (w 0x10cc0ed8083010a 0x114c311844d0c4a 0xc8204ac5e50a7e 0x8142b7807f04ea) (w 0x16dc0c085d103ce 0x116c2d484530c46 0x1884358859a80ff 0x80c1f481050b82))) (q (q (w 0x11d423883db03f6 0xd2c1a783510532 0x12414e82d083b7 0x142c0ed807f063a) (w 0x124c295853b0992 0x108c28f85230932 0x14fc04a85b70302 0x189431184330bca)) (q (w 0xec313861f0b52 0x1824226845b003e 0x114c2c985830c36 0x7e2fb84570c3a) (w 0xb2c20282db04cd 0xd3418f82f30586 0x6040f5403b869e 0x1fe069813a8093)))))) (q (q (q (q (q (w 0x12404ac4970999 0xe641c641db8a8a 0xdc1f244938176 0xa941684497806a) (w 0x18942198622899b 0x11c228fc44d08a6 0x20c1a885b703b6 0x9d418f85cd0692)) (q (w 0x116c2d486270a3e 0xf9407d84970c46 0x179415283df07ce 0x174422984930c12) (w 0x76e00f85f708ae 0x99c17984f10691 0xb2c16086c305b6 0xf941ef812703b6))) (q (q (w 0x114c24985e5054a 0x174400f85f708ae 0xea0edc6090c36 0xa941f283df024e) (w 0x179422b84530926 0x174430d860903b6 0x119a00fc5f7003e 0xfc41f0403b8766)) (q (w 0x125e24a84d883b7 0x13c630482a50bc9 0x51a28fc43108f9 0x125c28c4025804a) (w 0x120228cc233092f 0xfc423e452383f6 0x17dc22686a88a7f 0x11241c6456b835a)))) (q (q (q (w 0x11641c6456f8896 0x94c1c645ad88aa 0xd7435245d18176 0x18ec03c81368c4f) (w 0xd7413340798b36 0xc7c13683f70692 0x174416883df049a 0x186c2f2845708a6)) (q (w 0x1824278801f0bee 0x188432380788c6f 0x11342f2803f008a 0xf9c31b83e501f6) (w 0x186c2e883df07e2 0x13c42fb845708a6 0xa3c1904079803e 0x99c13682cb0c43))) (q (q (w 0xbe41a4835d0c73 0xfdc03c85cd0026 0x17441f283df0062 0x186c2f2845708a6) (w 0x13c430486370bee 0x111c33d4079803e 0xc4422344f1818a 0x69600981a48ba3)) (q (w 0x159431bc0690b51 0x186c14e82c9034a 0x17dc17c845b0bca 0x18e20d2c6090b9a) (w 0x6941a4835d06be 0x7c2e6801305f2 0x179430d86090bee 0xd741af863c834b))))) (q (q (q (q (w 0x18da1afc3490596 0x120231bc5f708b6 0x1ce0f980730346 0x120c03981270229) (w 0xcac31b85648c73 0x2413a835f053a 0x6942f2801f0c36 0xcae30485f70636)) (q (w 0x1fc1afc4af0a41 0x166c0c08105084e 0x187c2d486230b6e 0x6f407f45658b26) (w 0x4e40d9815100d6 0x124425884bd00fe 0x54606984270a42 0x3a410a82170195))) (q (q (w 0x3a607d80ff03e6 0xf5c21083e70a3d 0x12c424885090a42 0x1a0c1a180e900fe) (w 0x5440bb817b0306 0x1894311859b0aae 0x173c30c861f0b52 0x186c304801f0b02)) (q (w 0x5c2c9844d0b06 0xc841778565007e 0x69402282750656 0x114c22b861d0bca) (w 0x3a603c85f708b6 0x6520a8c4f10229 0x1a0c0fb81a5842a 0xcc1a782ef0aca)))) (q (q (q (w 0x2c01780310086 0x182403c801f01d2 0x114c22d85e50b06 0x3a62fb84570c3a) (w 0x1a240a881a500e5 0xb4415383470682 0x116c18f82f905e6 0xb3a039c453089a)) (q (w 0xd74133826d0c42 0x1a541a7834b049e 0x11f416d8400834b 0x17020dec44704ce) (w 0x18742b58557033e 0x100417085f708ae 0x1824168829d08fa 0x17940748275059e))) (q (q (w 0x16a400f80790c36 0xc82195c5f708b6 0x6f419583438622 0xb44167829d068a) (w 0x20c2e6800904ea 0x84c10a8217034a 0x1cc2cd8453089a 0x186c2c185e501d2)) (q (w 0x7c03c85f70c12 0xcae041834a834b 0x9d413385cd06ba 0xb34167829d04da) (w 0x186c30485f7003e 0x173228fc0e90bca 0xd3c168808304ea 0x3a42f286090bee)))))))) (q (q (q (q (q (q (q (w 0x7dc1ae81508a43 0xd1431c41518696 0x116c0d2852102a2 0x3a40398453089a) (w 0x182430d85830bca 0x54600f80790bee 0x54404282a7069d 0x17dc03c801f00e6)) (q (w 0x17942c1861b0c12 0x189c35d407381d2 0xa9c168831f04da 0x9b43134151801e) (w 0x6961688349049a 0x1432290c6b303c9 0x155e265851b8a36 0x16dc082804907b6))) (q (q (w 0x7c0d282990c46 0x164c2f2861b0c12 0x3a422984570c3a 0x187c2fb845b0b52) (w 0x1ce039859b00f2 0x38c05f80c10379 0xa741a08267004e 0xbcc16882cf0b9a)) (q (w 0x1cc128831f05f2 0x115c226845b00f2 0x1794074815108a6 0x7c2fb86090c36) (w 0x120c0d5847c804f 0x99c16d81bd0802 0x514095847c80e7 0x1cc06284f1088e)))) (q (q (q (w 0xbcc1a08073859e 0x93c229844d063e 0x9b403940e3853a 0x1ce229844d04ce) (w 0x6f6093812b0289 0x13c609281290289 0x11f22b2c1bd0906 0x15ae00f85f70686)) (q (w 0x45c0f883430901 0x15ac2008413028a 0xd2c0a88583058a 0x182414e807301c6) (w 0x17dc30d85e5049e 0x3a4013856500f2 0x3b40a24073803e 0x9d4256811701ce))) (q (q (w 0x159403982cf0a3e 0x54422b845b0b06 0x3a401380e3049e 0x17dc304861b0bca) (w 0xc82039c01f00f2 0x99c13682cf0cca 0xa74071807306ba 0x17940748079049e)) (q (w 0x7c2fb86090c36 0xc7c0d24027804e 0x1794074802705a2 0x7c2fb86090c36) (w 0x9e0c081e6803f 0x1ce1ec855703d1 0x1e61f3843108fd 0x8f2071c30d05f9))))) (q (q (q (q (w 0xb6c16740e9839e 0x696209840082a3 0x9d6083838102b1 0x14221a1c66d026d) (w 0xf6c09b84af895e 0x147e18a84828a13 0x155e1278251069d 0xbc426f853709d5)) (q (w 0xd542d744df84aa 0x15ae1bc837d09d7 0x15622c0c2dd06ed 0x152e2a5859f02a6) (w 0x17122acc3e908ed 0xfa42064583838a 0x16e416c869a8b27 0xbc166459b8b76))) (q (q (w 0x16a61ab82668b3f 0x99a2d7c3570691 0x9b416545b7861e 0x173617985be8b8b) (w 0xb1413686ab06ed 0x166a2e7c29d063a 0x173c19082cf0652 0x7c2e185b90b76)) (q (w 0x17342cd45cf8b7e 0xc7c00f85bb059e 0x3d41e6431f8b9e 0x16f22e6c4150832) (w 0xcb4133431f863e 0x191409a45cf8652 0x182616e84188bcb 0x99a19cc33904cd)))) (q (q (q (w 0x173c19046198516 0x16e41a085bd0c37 0xa7418f82c90b86 0x173c2de42c98b7e) (w 0x16fc14e82c906ee 0xc7c16385c30b72 0xd0430d42c98b82 0xb242dd431f8576)) (q (w 0xc6c2cd83768593 0x16f4164834905e6 0x186a30ec5bf0b82 0x170c2dc859b0616) (w 0xb2c30e801f057e 0xb262de82c90b76 0x102c09a83a307ad 0x125428984b10a1a))) (q (q (w 0x131c26584990922 0x8141f481e9098a 0xd542d44491820a 0x12662d08534892b) (w 0x16f413684950b7d 0xb242e185b90b76 0xddc18e85bc892b 0x16fa24ac2c9092a)) (q (w 0x187415f826706aa 0x170c2dc84950512 0x144a164c5c10592 0x89c23b44958976) (w 0x12c616c8698844f 0xea262c2dd0595 0x1b4224cc0d30932 0x99a263c17902fe)))))) (q (q (q (q (q (w 0xa3c1bc450d85ce 0xc4423e459b86f6 0xe2e1cc838a8623 0x12022dcc2a50595) (w 0x1a7c11945bb86b2 0x16c0f780868b7f 0x114c22b838c83df 0xd2401b82ac871b)) (q (w 0x82c11742ad8696 0xde404d82ec8b83 0x186e130825d06ee 0xf52201c2c30805) (w 0xcdc133461d87d2 0xec420d43378676 0x72c11984670296 0xcd619a83388677))) (q (q (w 0x100a171c2e30a19 0xce620d84150256 0x100e0d181ab03e5 0x143616780210d69) (w 0x3922cfc0370b3d 0x4bc049461f81da 0x4be34584768127 0x1022310c0a30d21)) (q (w 0x130a311c6590ca6 0xb4c20444c389ba 0xb3401182ca8c4b 0x9ea31bc2dd0047) (w 0xdda13dc2cb0046 0xb041bb4639865e 0xecc1d2463b8586 0x102424384708c8b)))) (q (q (q (w 0x12c414f827a8c8f 0xa8c2d7466584ce 0x139627282548b5f 0x11f2334c085069d) (w 0xc3c1be466d86c6 0x94c249467b86f6 0x19e02b80668927 0x3821c5c0bb0715)) (q (w 0xe7c22340e1816a 0xe3e05d838e888f 0xbfa0cac0b90329 0x2dc08942ff84a2) (w 0x45e05b81168227 0xbf208ac0b70229 0x2d407342fd84a2 0x65e05c819681cf))) (q (q (w 0x9e21d6c39b0759 0xe7c2224279849a 0x64e05c8192888b 0x1002157c24f055d) (w 0xe6c1e54401873a 0xf3e1cd83ce8797 0xf32202c39d0809 0x8a42a543cd8736)) (q (w 0x38e12880e28453 0x15ba128c39f0ba1 0x2ec2d6454b8176 0xe3605d838c8adf) (w 0xa6a1dec3930779 0x2c40c2429b848e 0x2b605680d6830b 0x42206bc24905e1))))) (q (q (q (q (w 0x9141354109815e 0x9ae0598384848b 0xe1a178c0b30705 0xe740d240b38166) (w 0x46605b8118834b 0x3fa1c1c3650c35 0x93c18f40ff815e 0xb5e12682d6863f)) (q (w 0x21c2c48b0001 0x127c05e4001891a 0x122e25080bc870f 0x2f2246c4a30179) (w 0x138c12a40bd894a 0x127626e849c84ab 0x12a224fc53709f1 0x14dc25544a18a6e))) (q (q (w 0x122e29c848a8947 0x952246c5290919 0x13dc24d42558a22 0x129627b84ec8937) (w 0x13921c2c4f70709 0x134400044a989ee 0x2d605a80148003 0x5205dc0bb0029)) (q (w 0x2e400a40b7816e 0x12ae2c280148173 0x52268c58b0029 0x163400a44dd8b12) (w 0x562c3801489c7 0x32a003c0070195 0x44065400d801a 0x32e2bb80ca8023)))) (q (q (q (w 0xbc2135c24b04d5 0x92c05942f18496 0x9ae1c8826a8167 0x2ca178c39105e1) (w 0x94c1c540b38722 0xe3e1cc838e89cb 0x152a1d6c0f10759 0x94c2b744ed84a6)) (q (w 0xe36129838c89ef 0x32a05dc2530175 0xb040d240cb8ba6 0x12ae2ea84aa834b) (w 0x1372268c5db09a1 0x177427144dd8bb2 0x562eb801489c7 0x106a27cc2690595))) (q (q (w 0x13f409580bf079a 0x2e2294c5cd0a23 0x197a05cc00d000e 0xeec32f45378506) (w 0x129425c43b98772 0x12e601a8114894b 0x7e40fa81250229 0x103229cc00b00ba)) (q (w 0xa7413d454b892e 0x15de1fd85cc8adf 0xb2c019c033055d 0x4ac27e42af859e) (w 0x10022c2c4150836 0x19b42c3c481025a 0x162e04d837a8b13 0x119a2c6c36905ca))))))) (q (q (q (q (q (q (w 0x15c22d6c2330ca2 0x15c60068011000e 0xd222e8c2130905 0xc3424042b98572) (w 0x175609384048ba7 0x120a2ecc3df07ca 0x8405a461b87ce 0x1964363861c8cbf)) (q (w 0x108a336c4330702 0x161c23e467d82ee 0xd22341c43f0b0f 0x1a5617786898532) (w 0x103a2ecc2a50bb1 0x120a34cc233092e 0x6ac223469b8356 0x15c234fc47d0906))) (q (q (w 0xc3c18845718b3a 0x11c22cec69f0623 0x115c2e646a587d2 0xa3414484148d53) (w 0x108402980d68d57 0xac41ea40d78846 0x10cc35242b1856e 0x214155834c856f)) (q (w 0x7e410b81148d4b 0x1abe10981f6842f 0xa3e14782950d01 0x1a061a6805d05f9) (w 0x9841ab82a30b5e 0x1ace171837a8547 0x19d2361c2950b09 0x14e2363c15f0392)))) (q (q (q (w 0xf042c2453980be 0x7ec2dd46c984b6 0xb0c2ea46d18862 0xf7a2eac3df07ca) (w 0xafc31e46d387e6 0x1a041a4463d861e 0x1b5603d834a8d03 0x42236bc2030461)) (q (w 0x11d2084c3870946 0xaf41a44097812e 0xafc13344a38586 0x81e103822e857f) (w 0x8f236cc3fd08fd 0xa6427c46db8422 0x1754130868089f3 0xc2434046dd8bb2))) (q (q (w 0xa2c13d46df8cc6 0xc2433146e18596 0x1b9614e86808dc7 0x198a373c1270225) (w 0x99a374c315061a 0xa9436e46838d06 0x99c1fb869e8dbb 0xf9401882cc8dd7)) (q (w 0xc3c37146ed8552 0x1b4e14f86d28dc7 0x123a377c43308e9 0xe9a0afc15b02be) (w 0x118a068c3bb01a2 0xaec2db43bb835e 0xbec041834e8b6f 0x1bce15e84148de3))))) (q (q (q (q (w 0x99c16d83c50b09 0x171616d85c48deb 0xfc4147831104cd 0x1a3c01982ce851f) (w 0x9b4157403384e6 0xc4615e851084e7 0x1732288c6f30b09 0x9dc16843118622)) (q (w 0x1b5617d86d48de7 0x1bde13083fb0d3d 0x1002070c0ed01c1 0xbfc19040ed84c2) (w 0x1baa17fc6b5000a 0xa2c15746eb8d26 0x1bee02f82fc8df3 0x8f237ec2d50669))) (q (q (w 0x80411846ff8296 0xe261c483e48e03 0x11da104c3e90411 0x6240034703840a) (w 0x1c1e24b85928e0b 0x99a103c1c7040d 0xda61bb836906ca 0x5360a6814f0179)) (q (w 0x16ac008800d0ae5 0x15ce3268544829f 0x386010813f01c1 0x1b7a09fc007029d) (w 0xc3c2d4414f854a 0xd3402e83488b53 0xc3c184834a8e13 0xe2c217845c8e17)))) (q (q (q (w 0x4fe2d5813e8717 0x1862386c2df06f5 0x186616682cf0576 0x16b60aa83b30b59) (w 0x1c3e094812b0905 0x7ca073c0f101cd 0x111a388c1f700b6 0xd2a214c429061a)) (q (w 0x1b0c18847138c4e 0xc0e18184088e2b 0x171a38bc2db0595 0xf5a38cc0bf02ca) (w 0x146c20583a70266 0xd0a099c6c10a02 0x150a1a1c593020a 0xc2c15f45018266))) (q (q (w 0x118a15fc34f069a 0x1c1c36b471b8c9e 0x12cc0f4470782c2 0x53408183848e3b) (w 0x4dc25981e4829b 0xf9437383de870b 0x12be25783d88967 0xafa373c2690755)) (q (w 0x1c7e16882cd0512 0x6ca390c3810841 0x192409a47238302 0x1b6e0b786da8c93) (w 0x1c9626984bb0365 0xb22393c53108c5 0x4b42024729845e 0x1cae0a986d6880b)))))) (q (q (q (q (q (w 0xd3210bc21703e9 0x19a633482fd0616 0x1582396c53108e5 0x9c40a8472f8396) (w 0x161414682ce82a3 0x174c389427185b6 0xd762ab825d06ba 0x7c1bc86fd06f5)) (q (w 0x1cc614686b68ba7 0x108a35bc28b0d6d 0xf1420a47338702 0xf8415e83e48e6b) (w 0xdf4046836c8e6f 0x10140fb473986ee 0x1342202c73707c2 0x1346317800d000e))) (q (q (w 0x1c05b80b50285 0x197a05ac0cb001a 0x197e0a28143005e 0x111a05ac0110169) (w 0xc56241847f062a 0x7ca396c72d08c5 0xecc38d4737836a 0xb0427e471b8a82)) (q (w 0x50a39dc4170836 0x111a39ec0f301de 0xff438c451f8a3e 0x42c27881f68e33) (w 0x111628f844489e3 0xfd606383f50b8d 0x105a28fc2e30835 0x75c003473f87e2)))) (q (q (q (w 0xb0c200474183a6 0x1d161d7845c8e87 0xdb612d825d06d9 0x12023a3c1d70485) (w 0x8b23a1c47f0e86 0xba413347258e4a 0xacc29b42e585ca 0x102408f80eb033a)) (q (w 0x3ae205847308e2 0x6614380190051 0x47400c849b0179 0x45a00cc04b009a) (w 0x1cf4014c1470062 0x12e07980ef017e 0x554026c3b30815 0x3ce052837c81df))) (q (q (w 0x1b2208ec2130479 0x47e12e825705c6 0x6761f8869b0a7d 0xd2a143c2e306ed) (w 0x4141eb42b38102 0x126e15282cc85d3 0x14de16f80410599 0x171a1e7c291079d)) (q (w 0xbb229fc0c7025a 0x11ca34dc25d04c2 0x87411e46c9894e 0xc40a1473d82c6) (w 0x96c1384031828e 0x5060a081f884e3 0xe3a3a4c44304cd 0xe64276425384a6))))) (q (q (q (q (w 0x13b61cc84f6871f 0x6921c6c3990719 0x93c2db41a58256 0x2e600880b889ef) (w 0x1c6216dc2db0e69 0x1a7415645b7818e 0x1aa622686a88e33 0xafa187c30f0c31)) (q (w 0x9941ae42bf8aae 0x2fe05f83f486bb 0xee21fac25b0add 0x32c05c43b98726) (w 0xc3e31e830e8173 0x21a2abc1270801 0x14da2b7c003000a 0x77c11e4619854a))) (q (q (w 0x7600e80ac83bf 0x50c0188127022d 0x2b60e6823c8063 0x96c27e463d816a) (w 0x2ce27d80b289fb 0x13ee1cd839d082d 0x44a27ec4fd0799 0xe61f083df0072)) (q (w 0x138a089c23508fd 0x18c4003800d0022 0xc1548484846b 0x180c21986068553) (w 0x1d2e18e82ca8e6b 0x2a617082dd0151 0xeb60a383ad059d 0x1d36108820f0169)))) (q (q (q (w 0x31435e84b903e9 0x3940dc420f841e 0xfc42e840e5800a 0x3a60b880e88973) (w 0x11161fe84450db1 0x10640da812703e5 0x10cc31946bd85ba 0x134236cc6310c5e)) (q (w 0x44271858f0866 0x138e36c8007001a 0x1c00680110175 0x61c05c458f8732) (w 0x42608d81088e9f 0x96022802505a1 0x46e217845109c9 0x1c440fb80370111))) (q (q (w 0x1d461c783e48e23 0x1b86370824d0595 0x114379475386ea 0x156424385928de7) (w 0xc540768446890f 0xd1438840ed8e86 0x3b409583148e87 0x13f627e873a8eab)) (q (w 0x9ea32fc0830cbd 0x1cee15285b9049a 0x10cc1d9850108e5 0x28c121450187d2) (w 0x1b2421141d583aa 0x1b2610a81f48487 0x1584136831f0595 0x15742b3835504ce))))))))) (q (q (q (q (q (q (q (q (w 0xc7e2b1801f06ae 0x159c18f84eb0ac5 0x1bba18fc01f0aba 0x157a2aec2310d16) (w 0x2540f5431f863e 0xd2417784250a4e 0x3400380148eaf 0x2da00ac62b0022)) (q (w 0x8f23acc011000e 0x1134343475b82e2 0x1d76009800f0012 0x12be08284af0ce1) (w 0x10442368335003d 0x1d7423f839d07f6 0xd7c09a4411847a 0x6041c080d30846))) (q (q (w 0x113c225813f0956 0x540f98575020a 0x15c426880b703b6 0x32c008800d000e) (w 0x10e4220858f0172 0x1ac42088431073e 0x8f40b7814b0eb6 0x874226857c802b)) (q (w 0x1ca05bc0150436 0xdd42364073820a 0x7c20b841b08f2 0x2dc0b883c70e8e) (w 0xff42be4015802a 0x113400a81d703a6 0x2dc0898416816f 0x5600a846b08d2)))) (q (q (q (w 0x158205bc21303e5 0x74e2d2811380d2 0x3400880070955 0x86c11f41d78c52) (w 0xb86170841a86bf 0xe7e0aa851901dd 0x8ba1e3c6490459 0xa141de43fd837e)) (q (w 0x19d2142c46508c6 0xfa4174412f825e 0x104606f83ae877b 0x17d206dc0db028d) (w 0x13b40e9441786b6 0x5ac051864b07ca 0x151426d86d70b7a 0x105c2b6820508ee))) (q (q (w 0xf9c31b846f0b0a 0xa1c1a8814b0d56 0x106c145837d009e 0xb342628267051a) (w 0xb362fd85cb05c6 0x105e23386510459 0x119e2fa86dd0bc1 0x8ba155c2ab07c9)) (q (w 0x1974013446b8d46 0x1346177842088ff 0xcaa26fc30509bd 0xfc365451985f6) (w 0x191400e83a68ae3 0xe1c32184a10766 0x128602085e0803b 0x15d602280430d0d))))) (q (q (q (q (w 0x199227fc6a309fd 0x17842fa863f05ea 0x16f410184fe8b1f 0x172c2fd858e89ff) (w 0x18fe23585bc8b1f 0x13fe22480fb09fd 0xa942c083550599 0x17842fa84670546)) (q (w 0x11bc249845d067a 0x169410183fd0ac2 0x1924225863e8c93 0x134c00f85bd0406) (w 0x180c0c081e50cba 0x80c2d285ff09fe 0x16ca31fc0fb0b7a 0x80c23544ff89fe))) (q (q (w 0xd4043446b8b7a 0x174c1a687090132 0x7c2f085f50532 0xfa42ac83d906a2) (w 0x132c28d85cb0bf6 0x80c0f2865d0a76 0x9ea043c5b301f6 0xa641f382dd05b6)) (q (w 0xf6c1eb801f0bc2 0x21c300844b04ea 0xff42b0846b08be 0x132c32e851b09a6) (w 0x13fc301818103ca 0x16942e580fb0c7e 0x21e2d985bd0406 0x172c13d825d0599)))) (q (q (q (w 0x114343427585ba 0xbec2ba858e84f7 0xb6e2f085f5054a 0xfce1f9829f07c5) (w 0x9d41fec2a50be9 0xfce2f085f707e6 0xf9c2a98161025d 0x198c1f1853706a2)) (q (w 0x17842fa82db054a 0x1a8c2fb83f30c02 0x16f410184510892 0x80c31a42db8bfe) (w 0x11ae30183f38302 0x178223fc47f0a79 0xb7c1be43fd87fa 0x180c1f985bc89ff))) (q (q (w 0xff41f2451b8b4a 0x146a29ec5ff0926 0x14f42bac44b0d46 0x10c421742db85b6) (w 0x16041a88341012e 0x14a413a8585052a 0x172c2fd82dd07ea 0x14f6272820308de)) (q (w 0x1b8433382a704f5 0x17ec1fa82670516 0x5842a9427b8b96 0xd0409785370b1f) (w 0x12c413d837706a2 0x10c408d82fb05ea 0x18041f483b30e5a 0x172c2fd86050a7a)))))) (q (q (q (q (q (w 0x11242fe83d10406 0xb9208dc5e10bea 0xcdc1be837906ca 0x46c2fb427b8b1a) (w 0xbee22486a28237 0x154a08dc5bd0236 0xd9616982df0e0e 0x46e16d84510235)) (q (w 0x16041fa83550de9 0x14de2e585fb05ba 0x15640b0868b0e01 0x2641a885530ada) (w 0xd941be83770142 0x17d419e85370c02 0x6fc2b0801f0bc2 0x80c237846b0d46))) (q (q (w 0x15d42d283d10b7a 0x16cc04382db0236 0x46e16a83f4810f 0xb6e05183370ad5) (w 0x114408d836583a6 0x17ec00f85e108d7 0x11be04385f50b96 0x98613083570dc9)) (q (w 0x17ec00f85e106ca 0x11bc29ec5f50b96 0x1b40ec4087810e 0x11be04c801e83b3) (w 0x134c17dc2fb045d 0x21c0bb81e70cba 0x15d62d985bd0406 0x11b414b80a10055)))) (q (q (q (w 0x7c19e807700ea 0x1402b80c10346 0x64c0e981bb0d46 0x21c2ba851b032e) (w 0x11ac2fa40058b66 0x142e585fb0bc2 0x16002853d0bee 0x17da015c2fb0b79)) (q (w 0x15e2e585fb0666 0x11bc03ac0050c0e 0x10f42dd85f4810f 0x17820c9c0ab0afa) (w 0x11f41fd83370b02 0x10f42e585fb032f 0xbee1ac85f48347 0x2ae0b680ab0346))) (q (q (w 0x2ac0ba80a1003d 0x2ae09482230182 0x5b40b281690325 0x5b622885fc8253) (w 0xf9c302840b0766 0x52c24084830872 0x64e17d801e82eb 0x8c426c86c102ea)) (q (w 0x181c05581290c02 0x15b42de8201000a 0x15c0a585b3010e 0x106202bc0050c0e) (w 0x65c21d847905c6 0x17ec2e580050c0e 0x11ec1b984188157 0x14303801f0156))))) (q (q (q (q (w 0xad414184e08157 0x105c205840f060e 0x5641d986a308c6 0x1b0422885fd0892) (w 0x8c426b84d90c9e 0x7c050855302c2 0x17e42e480ab0c02 0x80402b806f083a)) (q (w 0x16cc2de80870ada 0xc401080e68157 0x106c20c83ad07e2 0x178422882dd0892) (w 0x102a073c0050c0e 0xecc351846300f2 0x11442fe844902b2 0x135c26c864f0d82))) (q (q (w 0x39c30081610056 0x2ac00f80a10aa6 0x8040028607083a 0x16cc043856d0b7a) (w 0xae0e9807500ae 0x7c2f080990d21 0x6ca02bc5cb0bf6 0x163c3004075819a)) (q (w 0xcf434885810142 0x8bc118801f0d46 0x134c2e585fb0bc2 0x180c0c081e70cba) (w 0x1e62de82010b4a 0x1430380870ada 0xae0e985b30056 0xaa043c3c50a3d)))) (q (q (q (w 0xae00286070326 0x98434083fd0801 0x16ec241843d0886 0x7c0b585e10bea) (w 0x58c0b3857d0436 0xac00286070326 0x39e0ea81d28157 0x181c10d821d0afa)) (q (w 0xac00f80ab000a 0x774331804a8253 0x17d42dd81a90852 0x90411e80a30bc2) (w 0xac00286070252 0x181a025c01f0156 0x12c055c0050326 0x86c22084808097))) (q (q (w 0x4a60b381630afa 0x8742be80e7003d 0x181c02581290436 0x16ea073c02b000a) (w 0x39c11e85f508d2 0x181c0258129003e 0x16055802b000a 0x1b409c814d00fd)) (q (w 0x34c0d9817902fe 0x134c2fe86570976 0x1a8c28d822f08a2 0x16942bd85f90b92) (w 0x41a015c5bd0406 0x134c32b813901a6 0x14da025c45f0dae 0xefc39d83f5066a))))))) (q (q (q (q (q (q (w 0x154c17582e1078a 0x52c0aa81530c02 0xac2f085f50096 0x16cc2e585fb003e) (w 0x181c00285970b4a 0xb0c133402b8b7a 0x6ca025c4190d7e 0x33c0d9406d8a42)) (q (w 0x4142ff40ab8386 0x169403f816c81cf 0x1426584b50b2e 0xfa43048600820f) (w 0x41c0f4412987ce 0xd0c2ff41078b66 0x18042a986e302ae 0xb4c16e82df0962))) (q (q (w 0x5361ad837b06f2 0x15b404e85e10bea 0x172c2fd8107040a 0x181c00285970b66) (w 0x762083c01f0056 0x3cc2a9406b80d6 0x13416981570dc2 0xe9c32185130812)) (q (w 0x34c13a86010766 0x17f408d837f07ce 0xff41c483e507c6 0x4142ff85e10bea) (w 0x172c302810701f6 0x7c30385970b4a 0x11242d980050056 0x198c09485fe81e7)))) (q (q (q (w 0x1bbc23982ef06a2 0x1974080853b084a 0xe140f2814b0992 0x2740a641078302) (w 0x17ec08382050ada 0x1cd42f085f50b96 0x482083c6030c0e 0x132c25a813b01a6)) (q (w 0x16940c081eb0b4a 0x169430181070c0a 0xd6c36f8378820f 0x90c102856d013a) (w 0xf8c1f283e706fe 0x1cd42f085f507fa 0x48630181810c0e 0x48430283fd0ea1))) (q (q (w 0x41c07d81050bfe 0x16942d9801f01e6 0xae01580050b2e 0x131c00080b301a1) (w 0x1cfc30040b382fe 0x3bc24a867281e7 0x1794339410781a6 0xec41d980f28243)) (q (w 0x6c09c83a90296 0xfc420c401b8166 0x18042a982eb0167 0x3ce0a5815502a6) (w 0x3f432b86430035 0x8b41e384d30206 0x17e42e485ff01e6 0x1fa00dc0d30af6))))) (q (q (q (q (w 0x6e00d81050e3a 0x1c9403680f301cd 0x1b40c0801a80db 0x26c359401b81a6) (w 0x5540a986010aa6 0x1984036c5cb0bf6 0x78c30184810876 0xdac0fd80d30302)) (q (w 0x39e00d82010ada 0xf9c1f881070c01 0x4140f540fd8906 0x12f403e80fd0bfe) (w 0x15b41b580e70ce6 0x34c00d81fb0402 0x6c0c085068037 0x7c30285bd0d46))) (q (q (w 0x169400285970056 0x151c116407d8b66 0x19fa073c5ff01e6 0x1a8c03e80e7020a) (w 0x165c015801f0b7a 0x149a073c5b3000a 0x114430184230c9a 0x33c1c3849f05e2)) (q (w 0x17f42bd85f90242 0x1ac1c340fd8862 0x3f408185bf0156 0x17242ff80f30902) (w 0xdac00d857b0bf2 0x154c175858a80d7 0x4840aa81530c02 0xba4326850e81e7)))) (q (q (q (w 0x1074135848307ce 0x142c327828481fb 0xf9c3ab829907b2 0x17d42dd84830862) (w 0xdac241410386d6 0x48604c81d2820f 0xcfc18980930801 0x166c1bc82c1066e)) (q (w 0x101c083812106f6 0x17ec07e86030206 0x33c1e8801b0b96 0x18141b5810501e6) (w 0x10ec2dd40938b4a 0x55408185f50c06 0x127c282809300da 0x3cc0678387091e))) (q (q (w 0xdac03e806b020a 0x7fc10081fd0ada 0x1a8c00d80e703f6 0x16cc2bd85f90b7a) (w 0xac00285970b4a 0x1c32002c605003e 0xc8c1bb401b814a 0x1784310811280d7)) (q (w 0x1b62d285cb0bf6 0x1600f802b000a 0x8042b6805703a5 0x1e202bc5a508fe) (w 0x1a4404c856d0326 0x15842e585fb0bc2 0x11243018057037e 0x7c01585a50b66)))))) (q (q (q (q (q (w 0xac03685bd000a 0x19c42ff4005803e 0x15e1fe83de8057 0xa8c1fe82750bc1) (w 0x11542d9801f0bea 0x11542498467000a 0x1182036c0050c0e 0xee426f83a50502)) (q (w 0x14c0be82b107de 0x1ccc3778473060a 0xfb4353864f0e42 0x135426b86430d8a) (w 0x89a03cc38109a6 0x9d42c0829906a2 0x17ec08d8129066e 0x15842fa85e10b96))) (q (q (w 0x1b5c117814b0396 0x180c39a838100f2 0x15ec2fc85c908aa 0x16cc3038203003e) (w 0x17f400286050b7a 0x7203ec06d0bfe 0x1b5c363853b02b6 0xe0403c8473040e)) (q (w 0xfa422a86030e6a 0x1b42ff807d0c02 0x15ec2fc85c90bfa 0x16cc3038203035a) (w 0x7600286050b7a 0x7600e84590009 0x2fa036c4550009 0xe601c83e10246)))) (q (q (q (w 0xb741aa86e306ed 0xa8c1fe85e1059a 0x1f62d9801f0bea 0xff41bf84d10691) (w 0xd441f685f508ce 0x55436b855d09a6 0x181c101807d0c02 0x180c00e85bd0b66)) (q (w 0x1f6302806d0e6a 0xdec33d804b06f9 0x72c17585610142 0x8bc300814b0aa6) (w 0x1e428086d70e56 0x17ec2fc85c90702 0x12e10185cb0af6 0x12c03cc4590bf9))) (q (q (w 0x180c39a807d0bfe 0x181c302801d00da 0x142d985bd003e 0xbb200ec005089e) (w 0x166c13d83f107ee 0x264241869106f6 0x72c2b6856106d6 0x8c411981fb0402)) (q (w 0x15b2025c5cb0bf6 0x13b402b406d8402 0xc341564057800a 0x11f437b869f0b02) (w 0x15c2fa83590b3a 0x1422a801f0b96 0x1284163869a80af 0xd2404582230aca))))) (q (q (q (q (w 0xde40d5830d0696 0x120c23e869f06ee 0x15c2fa83590b3a 0x7400f800508aa) (w 0x160401c82ac80af 0x167437b84ed0852 0x142e5845508b2 0xd64241847d0356)) (q (w 0xf7c215869e8073 0x11f41fe86e90cc6 0x134c32b802b0bc2 0xe430081550462) (w 0x17d41ac848303f6 0x16f42d980570b2e 0xcea015c01d003e 0x143c28584db0c9e))) (q (q (w 0xa642b0803987aa 0x160419186e1066e 0x17842e585fb05ba 0xfc41fd85ff0702) (w 0xac1f386050b7a 0x1154301801f06b2 0x742fa84590bfa 0x125c0254057800a)) (q (w 0x18642a98161009a 0x1c2416383768097 0x1142dd868704a2 0x3140de812d0086) (w 0x1814130804b0802 0x1784300835907ce 0x115422c85fd00ae 0x7c2de80050b66)))) (q (q (q (w 0x10e00e85f50056 0x8c4348809900d9 0x14740e584db0ac2 0x172c2fd80ef073e) (w 0x142d9807902aa 0x7c01583e70c0a 0x16f402b8601003a 0x113c2f080430b2e)) (q (w 0x1b44231401d800a 0x41438e86708057 0x12e02281488087 0x15e25f85830ab5) (w 0x1b6065800d0eb1 0x106420a80f502e5 0x1f6100854880f3 0x12aa049c66b07b1))) (q (q (w 0x8d204cc00f0026 0x137205fc13f0382 0x3600680070022 0x2e2065c3e90c8d) (w 0x84c35680ed02e2 0x39e10e8444819f 0x32076c177016d 0x1b405b400d8c5a)) (q (w 0x1062077c6ad0e9e 0xa9425940f38152 0x39e06280e681eb 0xacc0fa835d0df5) (w 0x83a07ec08106c2 0x116c2be4103830e 0x1c6200ac01501ce 0x120c22383ff061a)))))))) (q (q (q (q (q (q (q (w 0xf9c1f140e78902 0x1dc03381b8820f 0xa3414a82970a1a 0x16141cd852904ba) (w 0x116c15484b280cf 0xf7a03bc459054a 0x67404483f1068a 0x1b407280350206)) (q (w 0x1b6c3a780b703ea 0x47a01ac2130d5a 0x9641fa408984be 0x46e12c811a8227) (w 0x162208fc4fb0b8d 0x314222412186c6 0x42605781088253 0x21a072c05b01c9))) (q (q (w 0x13ec16b408784ba 0x3f610c80fc8277 0x140209fc74303ed 0x2bc00c41498702) (w 0x48621d81208033 0x21a097c203025d 0x33c0f9408784ae 0x40c18a812b022a)) (q (w 0x49c036412b8426 0x120437b8748829b 0x19c20a9c0c90c4e 0x5662ff860102ae) (w 0x4720adc1cd06bd 0x53409380cf039e 0xc5435686af03ea 0x6d405b40cf8426)))) (q (q (q (w 0x47438c80a90aae 0x38c095863b06ee 0x20c2dd808504a2 0xc54051809d06b2) (w 0x2a608180cf0426 0x2de1be867b067d 0x1a4c34684b10df1 0x3ba067c36306b2)) (q (w 0x84c0c782410246 0x194c32c411d82b6 0x3ac2314123809a 0x47e27e811e81d7) (w 0x2b405a810b0e6d 0x5ac27d80e90d62 0x50c0f681b88257 0x4ac11b874d01b2))) (q (q (w 0x47a095c16b09f6 0x5ac35882250a7e 0x118c1d981d6829b 0xd2006c00d09c6) (w 0x40c0e684b9011a 0x3bc3a7815b0d92 0x3a435684930252 0x16dc31e40358426)) (q (w 0x50a046c0e902d6 0xa60b380d90052 0x472077c3e70245 0x90411f8755039e) (w 0x120a08ec15b0426 0x87c1bd8241034a 0x444155412386d6 0x4a61b0834a8223))))) (q (q (q (q (w 0x99a0adc2a50909 0xaf42e6416d8aee 0xabc165825b04c6 0x5a406c814282e7) (w 0x99412e831081b3 0x246110809082eb 0x6e4078861f0835 0x121202dc05b01ca)) (q (w 0x12c2017c037005e 0xfa40e8403785ea 0xa9438f40e5877a 0x120c21880ee81e3) (w 0x186c02640ef8902 0x7ec30385130326 0x56402184910cae 0x10e30085ff02ae))) (q (q (w 0x2742c0856f0e15 0xc440b680b70326 0x7c31b82dd02a2 0x2de2f085fb0012) (w 0x29400d830f09fd 0x181c04e812282b3 0x10c072c0e50ada 0xecc0ac855302ae)) (q (w 0x17f42d986010702 0x6b416d80b70362 0x113c30285fb0012 0x1dc2ff859708b2) (w 0x7c22a826109da 0x39203bc01d0bc2 0x180402183b302ae 0x52021c5ff003e)))) (q (q (q (w 0x7ec30380e9015a 0x11542b680730d9a 0xe041ed850f012a 0x6b40d884590bfa) (w 0xf9c2cb85b3020a 0x178400f82dd0832 0xd6c04e837a802b 0xa64284814b002a)) (q (w 0x414021863705ba 0x17f42d985530702 0x6b400f85ff0362 0x165c22c844f0c0a) (w 0x7403b85e1007e 0x13b42f0800301ea 0x15ac04585ba802b 0x15bc36e86e30dd2))) (q (q (w 0x126c07886370962 0x37402284ad054a 0x7c2768455002a 0x17842fd80090006) (w 0x7c054811c8007 0xcdc39785ac802b 0x7ec07740738646 0x4dc09c82310032)) (q (w 0x71c26d84b7093a 0x154c28e81cb0392 0xb4c16f86410d32 0xb240aa807306ee) (w 0x17ec0048193002a 0x178408d84550006 0xecc2fc8597003e 0x113c30284590bfa)))))) (q (q (q (q (q (w 0x12940c240198c02 0x66c182805301ae 0x118c2108733056e 0x4cc29985250a86) (w 0x64303873507d2 0x17f430083810766 0x113c30281ad0362 0x11542ff800303c2)) (q (w 0xe200cc59708b2 0xcdc2ce856107ce 0xd42c082c90646 0x18142fd80090326) (w 0x18dc14c82dd089e 0x1af201ac01f0bc2 0x1c36d821102de 0x6ec04b40398206))) (q (q (w 0xb24053820b00ce 0xd441ad856d0072 0xa5401f856b050e 0x1cd40ba81510792) (w 0xd430385290a22 0xb740d885fd0702 0x240d680190c6e 0xc22786050bf6)) (q (w 0x116408d84550bfe 0x1c4a00cc01f0bc2 0x7c410a842904ba 0x64c241847d0d3e) (w 0xecc10440358bf6 0x6c42fe86010702 0x6b42ab80350c0e 0x17fc22786050012)))) (q (q (q (w 0x7c22c811b08aa 0x51c0a5804b01f6 0x64022800301ba 0x8540a940398bc2) (w 0x5440b48529000e 0x51c085803905ba 0x6406e80450096 0x7c22a84590236)) (q (w 0x17842fd844f0012 0x7c42dd40198006 0xe615283e50bb2 0x12c415f86e909da) (w 0x18dc01182d905aa 0x17840018019054a 0xe004801f0bf6 0x8a00cc08b0add))) (q (q (w 0xfe004801f0962 0x116c2fa845b0005 0x195403e854c8007 0x19b4301404b845e) (w 0x154c1c0804280a7 0x5400d86030b66 0x17fc2fa801f0bc2 0x64c2cb844f0c0a)) (q (w 0x20c0c68216802b 0x1a1c2fa8015003a 0x8f400e40158006 0xd440dc832b0c3e) (w 0xadc0dd82ef02ee 0x150c23187210e66 0x4cc0fd85330a4a 0x180c39a83810292))))) (q (q (q (q (w 0x165c00a860707d2 0xecc2ff85f508aa 0xc343844f0c0a 0xc200ac5fd0c02) (w 0x1cf40b1801b836e 0xa400840318802 0x120c34f8443043a 0xc6227803108fa)) (q (w 0x6340fc85570069 0x178413085cb0106 0xd622785f5003e 0x64c01a80310039) (w 0x11542f082610bf6 0xc34385f5003e 0x14ec0754015802a 0x142c362864f0a26))) (q (q (w 0xecc336861d064a 0x1912018c38107d2 0xb2c29d82690c86 0x1c241a884eb056e) (w 0xb2201ac381003e 0x118c02684730456 0x193c289853b05b6 0xc428586c50ac2)) (q (w 0xe0401a82990c3a 0x17242fc86030e6a 0x5430383e90af6 0x17fc22786050766) (w 0x178413085fb0b96 0x17f42fa801f08aa 0x5600186870c02 0xa9436e81930e11)))) (q (q (q (w 0x124c0018687002a 0x562f085f508aa 0x64c35d80e30b0d 0x17d400f85e104c2) (w 0x21433440318016 0xd5417e40358016 0x10e00f834f069a 0x17d400582a7005e)) (q (w 0x1784001801508aa 0x18343368612802b 0x4b4073402f8c22 0xbcc34f8401018a) (w 0x13600f8359055a 0x1b1430e83810bdd 0x19e1f484090a26 0xd241f682ef0e41))) (q (q (w 0x19c20482990a26 0x17ac1f483b30866 0x129c39040678bde 0x55c2aa407388e2) (w 0x5622d801480ef 0x14cc37086c10c49 0xc8c33686590532 0x196a03ec3b307d2)) (q (w 0xe04336808589f2 0x2a6317862b0db2 0x2b6126824f0595 0x18cc36c83e90c45) (w 0x137205bc3b30c56 0x15fa06bc00f0026 0x102206ec00f0026 0x1c8204fc3d5013e))))))) (q (q (q (q (w 0x1842072c3e90606 0x9442dd407780ee 0xd642ce80c5025a 0x3140a78400818b) (w 0x7c13083590b3a 0x167c22a804281cf 0xb740018687054e 0x10e2fa8015003e)) (q (w 0xf3438580f700b5 0x13c17086bf02da 0x2d202dc2cf0d6a 0x5ac109821b0052) (w 0x2440084029811a 0x45c09480d900b2 0xa405380fd00f6 0xb3c02d84a1007a))) (q (q (w 0xa3c22a80c50d6e 0x16041bd8335066e 0x17ec2e5800306b2 0x5400f82dd0226) (w 0xa6021800b0bea 0xcd43a983fd0e29 0xb7408985fb0b96 0x1b0a01ec5f5003e)) (q (w 0xdec37085a907fa 0x44c2fd85cb0d0a 0x1662fa801f05ba 0x4b4093813f0039) (w 0x28402780f3023e 0xf240238717014a 0xd6c2c282710e62 0xf42c0835504ce)))) (q (q (q (w 0xb7408985cb00b2 0x16e2fd85f5003e 0x11c398804f0a3d 0x113c02d815b0b72) (w 0x17ec2e582dd0006 0x16041aa80430016 0x540148059007a 0x3ca005c01f0bea)) (q (w 0x4ac0b5814d0036 0x44c2fd85cb05b6 0xf42c0835b05ba 0x113c2fa802900b2) (w 0x6e005801f002a 0x184085806300d9 0x29c00e818d03f2 0x1c5c1a083450036))) (q (w 0x9c439883c90942 0xd6c02180030b0a 0xf42c0835504ce 0x44c2e5802900b2) (w 0x17d400585fb05ba 0xdc015003e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(1,1499271),(2,14362820790),(3,1026919682631073927),(5,1035945575932420270),(6,511826555561595491127575758585906794012728),(8,1026919682631073939),(10,16108011703),(12,851282594960203911),(13,1053968771004883127),(14,14362869946),(15,224),(17,114363102478471),(18,932356185352691847),(19,1414193508939948087),(20,1139537163924922551),(21,931007382402717780034567249976),(23,4908937404823839196400982357114954),(24,9335142504363957338251),(25,70730683825120790760251596),(26,8929210537655118815371),(27,601707776166434084964129169602),(28,40546322231644941599426053730656018587),(29,13872496541113814548536),(30,76171219002312391680188577),(31,1026937277166207111),(36,1414193508872806442),(37,96720928460606468220526648),(38,42041866003515193292211601027133702338),(41,4908873000203914869341479735328842),(43,1116998270905163831),(44,9298244507118010491040),(51,40213893501100773221032163983005376592),(53,123709823778905),(54,1026919682631098536),(57,309520072913351477514585473106),(58,1396207697464320050),(59,1080983767000424495),(60,72846488431838485972091024),(62,313095837217597252370475270266042570334311),(63,1360143716006092842),(66,4219253741310097792545858974842955),(67,9187564041576979701936),(68,9298244509318174744777),(73,109414723493153455064571978),(74,3547451),(75,4612208486566060326968),(76,126456924520550),(79,34156139382775536759210058),(84,2810231495336737610169625589022822712197570648),(85,11437526291494759424041),(86,13960339651),(89,1139543212648169648),(91,41875712504040265234460353618252595280),(92,1026919683100868776),(93,124804368777350),(94,14905419600110310195234),(95,74960116241692341310070841),(98,76473708765680674818171053),(101,37783212016547851070570576),(103,5132029054579331923503670416130208),(104,13208413748962376736809),(107,131954482659440),(109,792729753027199111),(110,14631329926),(112,100067437764751),(113,1103514963975757970),(114,2535588437306359771240771785211984),(115,626472622208523642104868159695),(118,1139516821147566131),(126,9335142492817742848157),(127,2170465435547780508135207559380998),(128,3449203),(131,129206173646957),(132,247606446115881703097323814922),(136,1058470171944280203),(138,1053937981860438154),(140,8633945522390900760714),(141,8486515704233438339277),(144,76473524289237686672859340),(151,37782916774043986778587184),(152,2039922),(157,72846340956976084891861126),(160,6899884020519520125071),(167,73148683047312037668110543),(169,5132063721132262569601880192155829),(173,71032878391039350438740102),(175,123616834470152191827386402),(182,5132063720829625326867595944067266),(185,614091105900292572028834799814),(200,8965991420966902775942),(202,1089971177462849682),(207,3800322043949963665425),(210,130307833077937),(233,14362787992),(237,1139543212648317098),(239,74960522106096258035064984),(247,851278746333962378),(275,37782916841616125345742908),(276,1080959577744744497),(290,179225227747334),(297,16242262243),(298,14794739153262386675778),(304,8929237562002467578061),(312,9298244509316563935374),(313,70730204196260227071967433),(316,1035941177416278150),(333,181424519471114),(342,70730278001252019864174786),(343,8634058125577939419334),(344,1630361895557636173),(345,990912328639144093),(347,114852565094406983399596124),(348,990912328639324365),(356,1572928),(365,564568668072092989815933903001),(369,8892357587952331268290),(370,8412728724089973784721),(382,1089988771796639890),(383,40213568972642385775937498936908300432),(392,5111781311226121239412233716981960),(399,14832304152),(405,990912328639144083),(410,9187505493132019597506),(411,8412728726838417309849),(412,76171219020335037466517712),(434,4624946528846844040505458974793910),(436,68917073725758914401157277),(438,1135028616763613340),(449,8855450584058294812829),(453,5030641767175432444328564204421298),(454,1859799),(455,2040035),(463,36574175493948579860906031),(477,113643491678315715204898855),(485,1080992019110232232),(487,1117024664621293736),(502,3383667),(505,4612203968122623295543),(510,15772336331),(512,1080994218401956012),(513,134702725243050),(514,76171182131347188388020378),(520,8560329705973257461895),(579,37783101309053563100954672),(580,13651153631026661179442),(581,14499591230488700059682),(582,14647165183078376472610),(585,16242229475),(588,299615645461891766541166706735),(589,1058466322915647630),(593,130306826453197),(596,14942313105852063088706),(599,3984978645767281836079),(600,8412728724089973891266),(602,3481903),(603,3547439),(605,3383607),(609,3547447),(610,1085491219147604166),(614,1058466322848465038),(621,3547457),(626,15705358563),(629,68917073748282960456048834),(630,1859767),(631,309520072913306433269021466653),(632,842269349196808334),(635,1026942225639629000),(643,933990),(648,9298244509318241714379),(652,1094495670428459155),(655,72846340947976033335263408),(657,139104597278781),(660,5111781311226121239412233716990152),(663,309521583996834513706558292024),(664,3121529),(668,1053958323832209555),(677,1445717610041311280),(679,196819561537603),(684,14020088508102268911676),(693,68917073739274111799541920),(695,102265051635847),(696,1040445877024596103),(697,209461327626288),(700,113259496685702),(703,119856566452358),(704,1085491220020134095),(706,9298244509318241714380),(707,9335151511563212128460),(712,196819561537571),(713,13577366650333239574576),(718,9335169527061367455961),(719,114363102093451),(720,238047489024038),(726,36574175471422335386845231),(727,1058469622188753101),(732,1058466322915647686),(736,1441220604597829661),(738,1085485721589465289),(742,74962293209726508034818248),(743,8412728726839155589314),(744,1139540462862344379),(745,9187505490382569357472),(746,9298240006267967611082),(748,76171182131347190535807180),(782,13356005721448725102666),(784,76472970819346635488239769),(796,1121520017039089872),(797,130307229155533),(801,3383655),(802,13208413754460270772294),(803,37783212016548400826384464),(807,3449209),(810,1441214007528062993),(815,66195846802871445708161179),(817,1058466873409683663),(819,68916778559838786648817806),(822,309521584070648513799190675530),(823,1441214007528063023),(827,36574175493949131160223792),(828,309521583996834513706558095408),(830,1666430276203339874),(832,8929215044004330766538),(833,5132066196407620016681475903127746),(834,1085491219751624864),(835,117657543196806),(836,120960977616971),(838,76472970819351584162988192),(839,1040449725382910154),(841,9335079445721964413122),(842,120960976576587),(843,292764765259087889),(844,4169432579004432842800),(845,1080981022584717456),(846,14765744323),(847,9335169527061367455956),(848,16980418780),(850,1058466873409495179),(851,3416445),(852,8892393618398818992328),(853,132506990485703),(858,7674777888649368436870),(860,564568667813843078033297686688),(861,990912328639307915),(863,132505715417264),(864,3481969),(866,3383659),(869,1040445877024571527),(871,118761685827667),(873,1085496717980852429),(874,1094495670428213395),(876,1135043461781430389),(878,623994928667413969166757707983),(880,8486479672687237652682),(883,1612398074918617126),(884,1103511116020621519),(885,5132063721132041249219137427275970),(886,1058470171206344843),(888,1094495119531794579),(889,1040445326933483655),(890,5111783787106199801156788100366530),(891,9335169527061703000269),(894,75264044999737504878420162),(895,106115490054193),(897,14020088505352482938909),(898,73450656099157882072006791),(900,120960977551507),(901,120411087610010),(903,139102986313901),(904,8043694750228364476572),(909,14056963983500848717880),(912,13651113095330943262802),(913,11437499272096421175334),(915,1715937986267119672),(916,175934745837624),(920,1049465171377447046),(921,13651113095330943262770),(922,1135040161366614133),(924,623989789920938291659305222299),(928,9187505475537685807239),(930,614091408057942482793086238886),(933,977399330599723210)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s878851,get4 s878851 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s878851 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xf94398813d0a3d 0x6c1fe815b0b72 0x16041aa800b09da 0xc0148059007a) (w 0x17d400a801f05ba 0x5b2001c5fb0b96 0xd22005c329065a 0x5600f84c50632)) (q (w 0x6e188839b0a21 0xa62c2839b0a51 0x2e16e832f0015 0x9b42e682c30051) (w 0x116c001402982e6 0x6c14a85108007 0x1052021c6e1054a 0x178202dc39b073a))) (q (q (w 0x72001c45b0006 0x1164001401d813a 0xa9c2cf834c8007 0x3c009857880c3) (w 0x173c160859c801f 0x55c2a94013865e 0xc2d140638c02 0x3e004800e80f7)) (q (w 0xd22046c0a50591 0xfb439082ef0036 0x17cc21984650a56 0x173c19683230dee) (w 0x157c0e285e7001e 0x18e42f883770662 0x17ac03d85e1003e 0x165200dc5e90bde)))) (q (q (q (w 0xae41564091821e 0x1a7c31d804c8143 0x28c164404d803e 0x7140e0855f016b) (w 0x19b206cc07b003e 0xc8c18d85ed0d12 0x17bc00f83770036 0x115c2f4844d0be2)) (q (w 0x17b200dc5eb0bc2 0x28403382f305c6 0x179c00f801b05a6 0x17a422685f1001e) (w 0x128a00dc5e108ae 0x7c2e7859d0636 0xb8c0264067889a 0x19c1bb80a105e6))) (q (q (w 0x179c00f801b0be6 0x6e2f0844d001e 0x1362e7831b0b5d 0x19e2f082790641) (w 0x15bc04e83f30591 0x1ea050c01f03c2 0x3e400340e980d2 0x28c074855e81d7)) (q (w 0x16540cf82c9003e 0x1ec20983dd0cbe 0x7c175855101b2 0x1a42af40e9801e) (w 0x16540cf82c90146 0x16c407483e1021e 0xbac2a880670142 0xddc2f4807b05ce))))) (q (q (q (q (w 0xd241a5837901b2 0x1fc2ca40a1803e 0x3ec02485b1021e 0x1024074c3e707c2) (w 0x14cc25b80950d82 0x17b41d984630a6a 0xb4c2f4807b0142 0x7c1bc80d906ee)) (q (w 0x2441f040a18866 0x6041f381570b62 0x1b042448409081e 0x118c295853307da) (w 0xb942f685510766 0x28417782f305c6 0x1ec2f385e10866 0xddc16985e9001e))) (q (q (w 0x24600f837901b2 0x19c24181f10031 0x7c17383f103b6 0x193c01580268033) (w 0x7c28e8517012a 0x49405282228057 0x120c34d83830886 0xf9c34f83e108fa)) (q (w 0xde40f0802b0812 0xae00f837705a6 0x12040fd82130e51 0x136c32784630862) (w 0x120a033c51d0a2e 0x10241f383e103e2 0xecc01585b100ce 0x1ec1a580190bda)))) (q (q (q (w 0x3641bb82d30bd2 0x13404885f306f2 0x17c400f85e7001e 0xe342f78457089a) (w 0x15e200cc01b0bc2 0x86c11b823901d6 0x10c42ca84810222 0x118c16480cd01a6)) (q (w 0x193c2d886550e46 0x145c03384db0986 0xfe41d984090a3a 0x1544148829307ce) (w 0xb94375869f0bda 0x6417c82f305c6 0xb4c06c80910be6 0x6c026837706f2))) (q (q (w 0x113422b85f10bd2 0x17bc03d800f071a 0x6600f85e10bce 0x6e127829d0b9d) (w 0xae31480b70c59 0x7c00a805b0035 0x18cc0548630802b 0xc8c00d86290c5a)) (q (w 0xb2a026c457003e 0x134048c3490632 0x6400a801f0c72 0x1a8400d8090802b) (w 0x5600c801f002a 0x542dc83190cc5 0x5600f83770032 0x6e00f801d0add)))))) (q (q (q (q (q (w 0x3fa00ec0030b49 0x1224055819900a2 0xe440f98177032a 0xf540fd80fb0496) (w 0x10cc001847307b2 0x7cc1e9867c80a3 0x8ec11c81370232 0x1441f384190296)) (q (w 0x130c36283ed0d4e 0x14d4295852d096e 0x165c283843308c2 0x15c41d88045014e) (w 0xf42c283a10d96 0x17fc3038323003a 0x15a201ec687002e 0x1b141f686a700a2))) (q (q (w 0x144c28a81c50986 0xec420586770a3a 0x842cb83af00c6 0x1b2c2b88277008a) (w 0xfa400b8253003a 0x17f2028c5ff0c02 0xf4300805100a6 0xc8c343801b0566)) (q (w 0x1a7419a8605066e 0x17fc30385fb04c2 0x1aec00f837b002a 0xd2414c834b0032) (w 0xf600180048037 0x5401e832b0035 0xb3c0a085388037 0xa5402e805f075e)))) (q (q (q (w 0x14c30040518516 0xa6402885fd0086 0xc2417e8681067e 0xcdc191803d0036) (w 0x98434e83350c0a 0x181c2fd801f0032 0x6e00a85ff04a6 0x15ba028c14f0031)) (q (w 0x1c0a98221042a 0x841d783c10786 0xc22e86cb04ee 0x6c07380c504a6) (w 0x98434e833500a2 0x6400a85fb003e 0xcac00240078696 0x18400180070d0e))) (q (q (w 0x1d12003c019002a 0xa2c35f82cf01c2 0x1c184833f052a 0x144129801b01ce) (w 0x1a740018337066a 0x6400a82610bf6 0x1e00f8377003e 0x18c42ec84570055)) (q (w 0xc8c19785cf0732 0xe0404f4015803e 0xb14190401b87d2 0x54028c3490057) (w 0xb7434e82d305aa 0x5600c801f000e 0x18ac31483b301c9 0x18cc31786310db2))))) (q (q (q (q (w 0xbbc17984b10c5a 0xb4c34e8457002a 0x6400f800705ba 0xbcc1cc84b0802b) (w 0xb5416e86630bb2 0x14c226801480a7 0x7c00c869d000e 0x6940ef8400802b)) (q (w 0x14e05382130ba2 0x4c25882f300a1 0x1c34e80150d42 0x15a00ac01f0032) (w 0x11940fd81bb047e 0x145c353864f08e6 0x10442cb40518a2a 0x164c20480630762))) (q (q (w 0x14402bc60107d2 0x18041f48605003a 0x1f430140518646 0xcac34380510bfa) (w 0x1aec1a482c5007a 0xb4c19b83750612 0xb7430082d505be 0x7c00385fb0962)) (q (w 0x1cd4303869d0032 0x542ff82530c0a 0x100c0d0831680a3 0x3ec0fd81f3032a) (w 0x1b1435383d908e6 0x1a1c02b85130a2a 0xd241958299058a 0xb7c16980030d76)))) (q (q (q (w 0x94c34e85fb0962 0x5430085ff07d2 0x6400f800705ba 0xb1401a868680bb) (w 0xa9c01a405f84ee 0x7cc0608194806b 0x4dc1d780fb079e 0xb442cb802100c6)) (q (w 0xb7416f80030de6 0xd1c0494021803e 0x11cc0fd80210532 0x145425b86c50d4e) (w 0x1a1c02b851d0a26 0xb4c02e82f700be 0x1a742fd84b105be 0x18042ff83e904a6))) (q (q (w 0xd400f800705ba 0x392010c019002a 0xecc301801b0d2a 0x1c16e860105a6) (w 0x1cd43038019003e 0x15e00a85ff0c0a 0x17f402880210009 0x1cd4303800300ae)) (q (w 0x41a010c0150c0a 0x1b0409b840d01f6 0x1462938525096e 0x18c02884210a0d) (w 0x2ec26680450b2e 0xb4c01e86a500be 0x1c16e860105be 0x541fe8709003e))))))) (q (q (q (q (q (q (w 0xdfc00c866305de 0x8436e84930742 0x1c16e86050e6a 0x8600a8019003e) (w 0xd4c10640518896 0x2f424684a9099e 0x2c40bd816102ba 0x164c23984710492)) (q (w 0x144c29d87210e66 0xed428586c50202 0x6c30e8393076e 0x19202bc3e90702) (w 0x11b418b81a700e2 0x6c02b83b10862 0x784040832b0262 0xd2c1a48299007a))) (q (q (w 0xb74300801d05a6 0xb7c2a984b10602 0x174c00386fd0c0e 0x842fd80190d3a) (w 0x1442fe85ff003e 0x942cb401b802a 0xa6a012c14b00c6 0x7ec27484870562)) (q (w 0x5dc0c181f30002 0x91c05780fb005a 0xfb430e83d7084e 0xfa42c985130d8a) (w 0x1d041e5846c8003 0xb1c1a384f101b6 0x58401285970592 0x5c000814b00c6)))) (q (q (q (w 0xe0401e80350d0e 0xbbc17b80e30262 0x17fc02885fd0036 0x180400e82d905a6) (w 0xb7c2a984b105ba 0x1a7400386fd0c0e 0x8400a85fb0032 0x112c2494001803e)) (q (w 0xb7401080010dba 0x6400f8007002a 0x5e00a803c8003 0x33406f86970b2d) (w 0x58434c83b1075e 0x1a1c31082c90382 0x5c07e832b00a6 0xb4c0018349058a))) (q (q (w 0x154c300801d05aa 0x39c346860505be 0xc412985fb0d3a 0x1c16e8001002a) (w 0xc3422e8019003e 0x12c416a80030b0e 0x1a74000800705ba 0x6400f80150bf6)) (q (w 0x7042a58654802f 0x84c34382c9004a 0x12041f3803d0d4a 0xff4374870908fa) (w 0x741698605002e 0x17ec25882dd0c02 0xb7c00a85530d3a 0x7c0008019000e))))) (q (q (q (q (w 0xf41c78038802f 0x1a0c21f83fd069a 0x17ec2588001002e 0xb7416c82d5002a) (w 0x7c00c869d000e 0x1e00185a68003 0xb41c980d30211 0xe941d5847307aa)) (q (w 0x3441eb818102f6 0xe04399826907ce 0x115c30681730b9a 0x190c36283ed0d4e) (w 0x714232852b0a5a 0xc8c198832d0ac6 0x178c2fa801f0b02 0x185421980070c16))) (q (q (w 0x56000860f0c26 0x10cc2f18085005d 0x184c30683810c22 0x7c00a845700d6) (w 0x430786150bea 0xe9c1dd8732802b 0x145c32183ed0c9e 0xecc1c084090a26)) (q (w 0x184422b83e90c1a 0x183c00a82d305ba 0x1c2f185f5003e 0x430986150866) (w 0x93c14f85ce802b 0x17d400f874b002f 0x7c1bb85e30c16 0x660008617002a)))) (q (q (q (w 0x5c2e7803f01b9 0x178c2fa801f0652 0x115c2fa40178c16 0x2d42b1401b8002) (w 0x1c00f81c50382 0x33439185b48043 0xb1c1f0810f028e 0x52c03b859907be)) (q (w 0x1b04204840f07ce 0x118c29a85330986 0x5c00383790042 0x6c30683b30926) (w 0x5416982df05aa 0x185430986170866 0x7c00c82dd0c22 0x17d422680010bc6))) (q (q (w 0x9340b940158002 0x122a005c01f0016 0x59c27380110332 0x9fc164824502c6) (w 0x50c0a5840f0466 0x15fc1ca83eb01f6 0xa8402283d507b6 0xabc16582cf0532)) (q (w 0x34c06a82690b32 0xe9c32280d1019a 0x190c36286c10b22 0x14d4295853309b6) (w 0x2c308803b0766 0x8422b860d0702 0x17d41bb837b0646 0x1c2f186130c16)))))) (q (q (q (q (q (w 0x1854307801f002a 0x2406e400b8002 0x7c31c800a8023 0xc82005c0010bea) (w 0x14ac321864504d2 0x161c218830d08c6 0x173c34680210962 0x182c008801505aa)) (q (w 0xecc309860f0702 0x18542fa84570c1a 0x7c00582dd0c22 0x17d422680010bc6) (w 0xcb4375400b8002 0x7c31c83770652 0x10c429181e4802f 0x193c2da84630302))) (q (q (w 0x147428b8067012a 0xf941f380fb0812 0xb4c003861307be 0x124c009868d0042) (w 0x185400d860d0766 0x2c00b82dd0c22 0x17d430580150022 0x6600085e3003e)) (q (w 0x19c04a80270b69 0xf9c0fd84090a3a 0x1c309847d0902 0x8400d860d0766) (w 0xb74308868d0c2a 0x5c169801f0026 0x54005860b0022 0x6e00085f50bc6)))) (q (q (q (w 0xb1400d830d0641 0x5c00984b10032 0x4400a85f50016 0x42f1801f0c16) (w 0x600085f5089a 0x28c2b0400b88a6 0x7c0e281c10592 0xe7c0464013803a)) (q (w 0x1804009801f00c6 0x1c240118686802b 0x1200bc5e100c2 0x6602286870a32) (w 0x1b141ec80fb028a 0x52c00a852b0b2e 0x18041f486790076 0x17f402180130532))) (q (q (w 0x11441bd8061002e 0x17840008003003e 0x2c30386050bfe 0x7142b040158646) (w 0xcdc22885fd0a5e 0xb4c16e82d50c02 0x1a7400f8323002a 0x742fd85e10002)) (q (w 0x2c30386050bfe 0x1540d08064802b 0x27405183170716 0x195423182c90862) (w 0x147428b84db0c9e 0x11442fe83b30812 0x4c2a982f50696 0xde416982df0962))))) (q (q (q (q (w 0x434e800306ee 0x18041f486050bf6 0x7c2f080150b02 0x5600585ff0c0e) (w 0x7ca00dc0630931 0x16cc0b882390e0a 0x4540cf84af0592 0x742f085970d6a)) (q (w 0x962a9814b0bfe 0x11405386d50d0d 0x13c1f3802502d6 0x1afc20a86670e1e) (w 0x4c0b682950516 0x17f4030860506f6 0x46c19b80170532 0x1a8400585e108a2))) (q (q (w 0x541bb80010d3a 0x22c0f74025803e 0x10ec38584810716 0x72013c45105ea) (w 0x165a00dc6010036 0x4001801b0032 0x165a00cc0130bc2 0x29402082c90b5a)) (q (w 0xa2c30086670032 0x46c0138267004a 0x4c22880610bfa 0xc1bb837b0646) (w 0x5400086a10d3a 0x2c30285e1003e 0xb5409084b08033 0x2c2f0801905ba)))) (q (q (q (w 0x1a7400f80150d42 0x5600084490002 0xff43318037002d 0x5400585e10bf6) (w 0x2e000801f0d3a 0x400584530be9 0x2e22685f08003 0x7c00ac37d01b2)) (q (w 0x5ac11982c8802f 0xf9c2ca84190296 0x1a9c1d3847101a6 0x14ac29684db0c86) (w 0xce41d884630a6a 0x1ec2f3800106a2 0x1c6c15b40198be6 0x17a41c080190bda))) (q (q (w 0x17cc1a8843308ae 0x7c00085eb06b2 0x173c00b85ef0016 0x7c1ab800f0bce) (w 0x173c00a40178002 0x7c0008357001e 0x15cc16440158bce 0x16842a2401988e2)) (q (w 0x10540a583e708e2 0x6e00083510836 0x6c012c28d0641 0x62013c07b01a6) (w 0x10540a5816b07ce 0x165401280198836 0x10cc0008351004e 0x6c00c8594804b)))))))) (q (q (q (q (q (q (q (w 0x108423183a30762 0x14ec2a083ed0c9e 0xd041ef83e708e2 0x99c1a8802505de) (w 0x3c2f385cf06aa 0xd642f9843306ae 0x11c200dc001003e 0x12dc04a86a701d2)) (q (w 0xecc23185350a5a 0x115c2f4801b0bda 0x17bc1a88433071a 0x5c1ac85f300f6) (w 0x2c00f8001002a 0x173c12686b88017 0xd541ab8371065a 0x7142d5401580b6))) (q (q (w 0xcb418e831f0d72 0xc00f83710662 0x6e1a08320802f 0x96133826d0596) (w 0x7c1ab802786aa 0x170c0518566805b 0x31c2d580bf038a 0x2b401680c90186)) (q (w 0xc22f801706fa 0x2c00f800106aa 0x18c42ee8266802f 0x92016c32f065a) (w 0xb422680ad0c62 0x41aa8357002e 0xb2a00bc00b003e 0x124c2ec831d009a)))) (q (q (q (w 0xd64197801508ae 0x4005801f06ae 0x54136801a802b 0xd5c02d82670b8a) (w 0x2b400f800106aa 0x14c415b40258016 0x18bc318862b001a 0x30c063862d0c66)) (q (w 0xe342ec80270192 0x941a88359002e 0x2c2268457015a 0x400f8357002a) (w 0x6c2ea400b88a6 0xecc32383e90bd6 0x115c2f885e90866 0x17b4144838d089a))) (q (q (w 0x3c2f982e304ce 0xd641a885e70bde 0xdbc169835506ae 0x36000801f0016) (w 0x18ac007c3b30195 0x18cc31886d90c52 0x10cc00740158c5a 0x176c2ee80990bae)) (q (w 0x13ac00485df01ae 0x113422b85d9002a 0xd4400682dd071a 0x400f835706b2) (w 0x26229800b05a6 0x400f835b0ad9 0x4c1be400b8012 0x172c00085fb09d6))))) (q (q (q (q (w 0x3600f80090bc2 0xcdc23281c5063d 0x1d2007c01f0646 0xec40fc83af02ee) (w 0x3c0068463007a 0x1b1432783d901f6 0x151429d85410986 0xd1430083e908e2)) (q (w 0x94c2ff80890532 0x1cd413785b90596 0xd44001860508ba 0x13ac1ac8607003a) (w 0xd5c2fd82670bc2 0x172c00f800106aa 0x4f4023400f8012 0x1bb41f2804f0027))) (q (q (w 0x21c152849b007e 0x99c27583590dea 0xcd42b5838f06aa 0x172c0008357001e) (w 0x7c00485fb0bc2 0x6bc37382ca802b 0xfb430e84230532 0x11c429d86430d8a)) (q (w 0x102a00bc3e90702 0x82c28982c90dfe 0x187411386c503f6 0xec414682cb0532) (w 0x6ec00b843108da 0x1a1a00dc3e90702 0xa64011834f0106 0xbbc01a86c50c3a)))) (q (q (q (w 0x11c403985b30a76 0x13ac00e835109de 0xe0400585cb0bf6 0xfa422585fd0262) (w 0xe3c2f086dd0bfe 0x181c00a8601001e 0x400f83590012 0x8ec0a185968047)) (q (w 0xb2406680d301f6 0x1b142e083ab07ae 0x151429d84db0c86 0x6c1f483810ad6) (w 0x18041c786dd0bfe 0x4c422585fd002a 0xd6430384eb0016 0x9a41a885e1003a))) (q (q (w 0xd54133828d08da 0x41ab85cb066a 0x10c400485fb003e 0x74a00dc00f0046) (w 0x8e10582c90146 0x15ac001801b0ab2 0x18041c786dd0bfe 0x2c0078335002a)) (q (w 0x181c2e585fb06ae 0x242f0801f06b2 0x89a00dc00106a2 0x6c16582990046) (w 0x1b742ff838107d2 0x15ac2fe80150c02 0x4c419a838f0896 0x181c1a88003001e)))))) (q (q (q (q (q (w 0x17ec2f084eb06b2 0x172c00f800106ae 0xc7a007c00b0012 0xd5c0e2800d066e) (w 0x17ec2e58001003e 0x462006c009003a 0x62416d804503ba 0x10bc0fb82c90322)) (q (w 0x10c42d981fb0416 0xc238870308ee 0x1394005860706a2 0xf24138800f08a2) (w 0x131415383450682 0x13ac1ac8339051a 0xd541ab85fb04ce 0x178400f85cb0002))) (q (q (w 0xd9416440158012 0x151426d85c10037 0x172c2f083570006 0x7c1ac86070bf6) (w 0x1814006800b0002 0x5bc03640238012 0xb240fa81f70312 0x7ec102820b0b66)) (q (w 0xd6400486070bf6 0x3c0058001003e 0x17ec0018364804b 0x178400f85cb06ae) (w 0x2e2013c0010012 0x1140b286870316 0x9c164819f0b2e 0x9423a8431085e)))) (q (q (q (w 0xf9c20c804f0aa6 0xd141538023002a 0xa341e484c50682 0xd4402c833904e2) (w 0x13ac1ac8607003a 0xd5c2fd82670bc2 0x172c00f800106aa 0x242fe8605001a)) (q (w 0x56007845109ca 0x8c2ac820b0035 0xc2ff80150c02 0xd64303835706a2) (w 0x17842e580010bf6 0x2e004800b003e 0x4e376801307c9 0x5ac2d9812f0591))) (q (q (w 0x167c34380470de2 0x13c009842d069e 0x1aac09d83e70296 0x341ac860706a2) (w 0xa3401f849b0c0a 0xd541ab82670b72 0x2c15286e10ad6 0x4275800f08a2)) (q (w 0x242fd85e10b96 0x1bc4002400d803e 0x10b41a7859f0d0e 0xa9401f800d0bb2) (w 0xd541ab80030016 0x42fd84eb06b2 0x7c00485e10b96 0xe0078449001e))))) (q (q (q (q (w 0xa434782bb0065 0x17d4000801f05ba 0x16001860b0bc6 0x140b9826d0d25) (w 0x178c000801f05ba 0x17d422b80110c16 0x5c39340058006 0x41a88433056e)) (q (w 0xecc00180070bc6 0x1a4c1b382728013 0x400f80090c2e 0x4430585e30bea) (w 0x32a004c0030c1e 0xdcc06786170866 0xecc00482d305aa 0x7c30780050c22))) (q (q (w 0x182c2f1800106a2 0x183430986150022 0x1600185f508ae 0x8e42da871107c9) (w 0x4d4164872301f6 0x52c2cc823301a6 0x118c1d8841b0032 0x136c25b84c30c9e)) (q (w 0x10cc23885450a82 0x1aa41b4861707ce 0x1c00083510d26 0x8416e84570c1a) (w 0xe3436985cf0d0a 0x178c2fa80110c16 0x1e2004c003003e 0x7dc1ee810d021e)))) (q (q (q (w 0xb2404b82030b6a 0x10cc047809d0136 0xd4430b873906da 0x1a1401082dd0002) (w 0x7c008860b0b9e 0x178c2fa85c504ba 0x13c17f400b8006 0x2c05981db027a)) (q (w 0x2412e826d059e 0xb7436985cf0d0a 0x4430585e3003e 0xc2fa838d0c26) (w 0x43c03f85988013 0xf8407d80490b6a 0x254353847107ce 0x118c29a852d096e))) (q (q (w 0x10cc27b837d0042 0x7c34986170baa 0x1c305800106a2 0xc30883b30022) (w 0x101408782288017 0x80c26d85b50466 0x118c1648535012e 0x1ce4219809d0136)) (q (w 0x41a8861706da 0xdf4010825d04b6 0xc00f85f5065a 0xb2407685b4801b) (w 0x19bc39181b301f6 0xc00380d300fe 0x3e26184b709b6 0x17d40c086cf0849))))))) (q (q (q (q (w 0x1c42009c003000e 0x5608783e108f6 0x3c2cc80130b6a 0x118c29a852b07da) (w 0xdac1d980030c26 0x1da009c001003e 0x134c09c866f011a 0x5e26084bb096a)) (q (w 0x1c00f80d30e46 0xc7a00cc0030c22 0x182c00dc62100d2 0xecc00680010022) (w 0x2c30885e3000e 0x184c1c680050012 0x115c3068615003e 0x103a00ec0030bea))) (q (q (w 0x9540af840b056a 0x1bc19384f309ea 0xec00e82c9014e 0x147429a85910a9e) (w 0x41b5827d0a06 0x4c21b8435072e 0x184416583b3001a 0x8400c85990082)) (q (w 0xb3c00f832d06fa 0x14004800b04da 0x184c1c684570c1a 0xc2f185f50c2a) (w 0x12c00d82c8803b 0x1664020801d09b6 0x1c30585b50032 0xcb41be80210022)))) (q (q (q (w 0xdac2f1826d059e 0x18441d9800b001a 0x1400484570c1a 0x185430985f5071a) (w 0x66000801f0006 0xe9c20f80170365 0x7c069800f0a06 0x1e0018611000e)) (q (w 0x6400380150b31 0x84006836b0026 0xcb4136837d0596 0x178c000801f0016) (w 0x18441d9838d0c26 0x115c30680050012 0x1e00186150bea 0x1a34185802b0ba9))) (q (w 0x1c1b9836f0962 0x7c1c680050012 0x182c2f185f50002 0x114c00186150022) (w 0x17d422680030bea 0x6 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h7 h13 h15 h16 h31 h95 h123 h125 h143
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := negOk (f:=f) (i:=143) (fun eq => h143 ((endpointIff z 14 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u11 := (R (R (R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16) u31 31) u143 143)
  have u47 := (R (R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u31 31) u143 143)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u111 := (R u47 Z2382 47)
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u47 Z3235 47) 63)
  have u61 := (R u63 (R u47 Z3239 47) 63)
  have u55 := (R u63 (R u47 Z3244 47) 63)
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u75 := (R u11 Z512 11)
  have u48 := (R u63 (R u47 (R u15 Z2392 15) 47) 63)
  have u45 := (R u63 (R u47 (R u15 Z2398 15) 47) 63)
  have u43 := (R u63 (R u47 (R u15 Z2401 15) 47) 63)
  have u39 := (R u63 (R u47 (R u15 Z2402 15) 47) 63)
  have good : Claims4 f s878851 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1503,Z2802,(R Z4120 u43 43)⟩,⟨Z654,(R u34 Z1801 34),(R (R Z3226 u125 125) u128 128),Z654⟩,⟨Z1033,Z2117,Z3789,Z1033⟩,⟨Z1248,Z2499,(R Z3999 u48 48),Z1248⟩⟩,⟨⟨(R u65 Z126 65),Z1545,(R (R Z2933 u59 59) u61 61),(R Z4137 u48 48)⟩,⟨Z821,Z1882,Z3489,Z821⟩,⟨Z1100,(R (R Z2218 u75 75) u111 111),Z3835,Z1100⟩,⟨(R u82 Z1322 82),Z2594,Z4037,(R u82 Z1322 82)⟩⟩,⟨⟨Z336,(R (R Z1656 u95 95) u128 128),Z3004,Z336⟩,⟨(R u82 Z907 82),(R u98 Z1943 98),Z3577,(R u82 Z907 82)⟩,⟨Z1167,Z2307,Z3876,Z1167⟩,⟨Z1401,Z2679,(R Z4070 u48 48),Z1401⟩⟩,⟨⟨(R Z455 u75 75),(R u98 Z1739 98),(R (R Z3092 u59 59) u64 64),(R Z455 u75 75)⟩,⟨Z964,Z2047,Z3633,Z964⟩,⟨Z1202,Z2365,(R Z3929 u43 43),Z1202⟩,⟨Z1447,(R (R Z2748 u119 119) u125 125),(R (R Z4103 u39 39) u43 43),Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1515,(R (R Z2880 u55 55) u64 64),(R (R Z4124 u45 45) u48 48)⟩,⟨(R Z666 u79 79),(R u98 Z1826 98),Z3320,(R Z666 u79 79)⟩,⟨Z1044,(R u98 Z2145 98),Z3803,Z1044⟩,⟨Z1268,Z2525,Z4010,Z1268⟩⟩,⟨⟨(R Z165 u2 2),Z1606,(R u123 Z2941 123),Z4142⟩,⟨(R Z825 u79 79),Z1894,Z3498,(R Z825 u79 79)⟩,⟨(R u82 Z1113 82),Z2250,Z3854,(R u82 Z1113 82)⟩,⟨(R u82 Z1329 82),(R (R Z2619 u55 55) u59 59),(R Z4041 u48 48),(R u82 Z1329 82)⟩⟩,⟨⟨Z353,(R u34 (R u1 Z1668 1) 34),(R u127 (R u123 Z3045 123) 127),Z353⟩,⟨(R u82 Z914 82),Z1997,Z3593,(R u82 Z914 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2323 u111 111) u125 125),Z3896,(R (R Z1181 u95 95) u119 119)⟩,⟨Z1412,Z2692,(R Z4081 u43 43),Z1412⟩⟩,⟨⟨(R u15 (R u11 Z518 11) 15),Z1746,(R u123 Z3101 123),(R u15 (R u11 Z518 11) 15)⟩,⟨Z970,Z2055,Z3670,Z970⟩,⟨Z1215,Z2370,Z3937,Z1215⟩,⟨(R (R (R Z1471 u13 13) u31 31) u61 61),Z2755,(R Z4108 u39 39),(R (R (R Z1471 u13 13) u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1528,Z2898,(R Z4129 u45 45)⟩,⟨Z722,(R u98 Z1837 98),Z3331,Z722⟩,⟨Z1065,(R u98 Z2157 98),Z3823,Z1065⟩,⟨Z1280,(R u34 (R u18 Z2551 18) 34),Z4019,Z1280⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2965,Z4150⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1910 34),Z3538,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1129,Z2256,Z3861,Z1129⟩,⟨(R u11 Z1344 11),Z2647,(R Z4053 u39 39),(R u11 Z1344 11)⟩⟩,⟨⟨(R u11 (R u1 Z421 1) 11),(R u98 (R u65 Z1694 65) 98),(R u127 (R u123 Z3055 123) 127),(R u11 (R u1 Z421 1) 11)⟩,⟨Z926,(R (R Z2010 u111 111) u119 119),Z3613,Z926⟩,⟨Z1188,Z2329,(R Z3906 u39 39),Z1188⟩,⟨Z1432,Z2700,(R Z4086 u48 48),Z1432⟩⟩,⟨⟨Z603,Z1779,(R (R Z3198 u61 61) u64 64),Z603⟩,⟨(R u82 Z1000 82),(R (R Z2086 u43 43) u45 45),Z3726,(R u82 Z1000 82)⟩,⟨Z1226,Z2474,Z3982,Z1226⟩,⟨Z1481,Z2781,(R Z4112 u39 39),Z1481⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1536,(R (R Z2909 u119 119) u128 128),(R Z4133 u48 48)⟩,⟨Z816,Z1852,Z3341,Z816⟩,⟨Z1075,Z2198,Z3829,Z1075⟩,⟨Z1288,(R u98 (R u82 Z2577 82) 98),(R Z4024 u45 45),Z1288⟩⟩,⟨⟨(R u65 Z239 65),Z1646,Z2992,Z4165⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1932 98),Z3560,(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R (R Z1154 u7 7) u31 31) u55 55),Z2266,Z3868,(R (R (R Z1154 u7 7) u31 31) u55 55)⟩,⟨(R (R Z1388 u75 75) u95 95),Z2655,Z4066,(R (R Z1388 u75 75) u95 95)⟩⟩,⟨⟨(R u65 Z441 65),(R u98 Z1731 98),(R u127 (R u123 Z3062 123) 127),(R u65 Z441 65)⟩,⟨Z948,Z2042,Z3617,Z948⟩,⟨Z1196,Z2358,Z3914,Z1196⟩,⟨Z1442,(R (R Z2724 u55 55) u61 61),Z4096,Z1442⟩⟩,⟨⟨Z650,Z1795,Z3221,Z650⟩,⟨Z1021,Z2103,Z3765,Z1021⟩,⟨Z1236,(R (R Z2484 u111 111) u128 128),(R Z3994 u39 39),Z1236⟩,⟨(R (R Z1499 u95 95) u125 125),Z2788,(R Z4116 u43 43),(R (R Z1499 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1504,Z2804,(R Z4121 u43 43)⟩,⟨Z663,(R u34 Z1810 34),(R (R Z3227 u125 125) u128 128),Z663⟩,⟨Z1037,(R u34 Z2119 34),Z3792,Z1037⟩,⟨Z1251,Z2511,(R Z4000 u48 48),Z1251⟩⟩,⟨⟨(R u65 Z127 65),Z1547,(R (R Z2934 u59 59) u61 61),(R Z4138 u48 48)⟩,⟨Z822,Z1886,Z3491,Z822⟩,⟨(R u82 Z1103 82),Z2223,Z3837,(R u82 Z1103 82)⟩,⟨(R u82 Z1323 82),Z2598,(R Z4038 u39 39),(R u82 Z1323 82)⟩⟩,⟨⟨Z342,(R (R Z1657 u95 95) u128 128),Z3010,Z342⟩,⟨(R u82 Z909 82),(R u98 Z1948 98),Z3579,(R u82 Z909 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2309,Z3877,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1403,Z2680,Z4072,Z1403⟩⟩,⟨⟨Z488,(R u98 Z1740 98),(R (R Z3093 u59 59) u64 64),Z488⟩,⟨Z965,Z2051,Z3637,Z965⟩,⟨Z1210,Z2367,(R Z3930 u45 45),Z1210⟩,⟨Z1452,(R (R Z2750 u119 119) u125 125),(R (R Z4104 u39 39) u45 45),Z1452⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1516,(R (R Z2881 u55 55) u64 64),(R Z4126 u45 45)⟩,⟨Z700,(R u98 Z1827 98),Z3325,Z700⟩,⟨Z1051,(R u98 Z2148 98),Z3805,Z1051⟩,⟨Z1271,Z2537,Z4012,Z1271⟩⟩,⟨⟨(R Z190 u66 66),Z1617,Z2946,Z4144⟩,⟨(R Z827 u79 79),Z1898,Z3517,(R Z827 u79 79)⟩,⟨(R u82 Z1115 82),Z2253,Z3858,(R u82 Z1115 82)⟩,⟨(R u82 Z1332 82),(R (R Z2620 u55 55) u59 59),Z4043,(R u82 Z1332 82)⟩⟩,⟨⟨(R (R Z377 u7 7) u16 16),(R u34 (R u1 Z1669 1) 34),(R u127 (R u123 Z3049 123) 127),(R (R Z377 u7 7) u16 16)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2005 u111 111) u119 119),Z3594,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1182,(R (R Z2325 u111 111) u125 125),Z3900,Z1182⟩,⟨Z1413,Z2696,(R Z4082 u43 43),Z1413⟩⟩,⟨⟨(R u15 (R u11 Z524 11) 15),(R (R Z1768 u39 39) u43 43),(R u123 Z3106 123),(R u15 (R u11 Z524 11) 15)⟩,⟨(R u18 Z981 18),Z2057,Z3697,(R u18 Z981 18)⟩,⟨Z1217,Z2371,Z3938,Z1217⟩,⟨(R (R (R Z1473 u13 13) u31 31) u61 61),Z2757,(R Z4109 u39 39),(R (R (R Z1473 u13 13) u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1530,Z2901,(R Z4130 u45 45)⟩,⟨Z723,(R u98 Z1838 98),Z3333,Z723⟩,⟨Z1070,(R u98 Z2158 98),Z3826,Z1070⟩,⟨Z1283,(R u34 (R u18 Z2557 18) 34),Z4021,Z1283⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2966,Z4152⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1916 34),Z3539,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1130,Z2258,Z3862,Z1130⟩,⟨(R (R Z1363 u31 31) u59 59),Z2652,(R Z4054 u43 43),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 (R u65 Z1695 65) 98),(R u127 (R u123 Z3056 123) 127),(R u1 Z426 1)⟩,⟨Z935,Z2011,Z3614,Z935⟩,⟨Z1190,Z2349,(R Z3907 u43 43),Z1190⟩,⟨Z1433,Z2707,Z4090,Z1433⟩⟩,⟨⟨Z610,Z1789,(R (R Z3199 u61 61) u64 64),Z610⟩,⟨(R u82 Z1007 82),Z2091,Z3729,(R u82 Z1007 82)⟩,⟨Z1229,Z2476,Z3984,Z1229⟩,⟨(R (R Z1495 u95 95) u125 125),Z2782,(R Z4113 u39 39),(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z1539,(R (R Z2910 u119 119) u128 128),(R Z4134 u48 48)⟩,⟨Z818,(R (R Z1874 u39 39) u45 45),Z3357,Z818⟩,⟨(R u18 Z1081 18),(R u123 Z2199 123),Z3830,(R u18 Z1081 18)⟩,⟨(R u18 Z1290 18),(R u98 (R u82 Z2583 82) 98),(R Z4025 u48 48),(R u18 Z1290 18)⟩⟩,⟨⟨Z250,Z1649,Z2997,Z250⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1936 98),Z3572,(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),Z2267,Z3873,(R (R (R Z1155 u7 7) u31 31) u55 55)⟩,⟨Z1394,Z2656,(R Z4067 u39 39),Z1394⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1735 98),(R u127 (R u123 Z3063 123) 127),(R u65 Z449 65)⟩,⟨Z949,Z2043,Z3619,Z949⟩,⟨Z1197,Z2359,Z3925,Z1197⟩,⟨Z1443,(R (R Z2726 u55 55) u61 61),Z4098,Z1443⟩⟩,⟨⟨Z651,Z1796,Z3223,Z651⟩,⟨Z1023,Z2109,Z3774,Z1023⟩,⟨Z1239,(R (R Z2485 u111 111) u128 128),(R Z3995 u43 43),Z1239⟩,⟨Z1500,Z2793,(R Z4117 u43 43),Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1510,Z2805,(R Z4122 u43 43)⟩,⟨Z664,(R u34 Z1813 34),Z3317,Z664⟩,⟨Z1038,(R u34 Z2122 34),Z3800,Z1038⟩,⟨Z1256,Z2512,Z4006,Z1256⟩⟩,⟨⟨(R u65 Z130 65),Z1551,(R (R Z2935 u59 59) u61 61),(R Z4139 u48 48)⟩,⟨Z823,Z1892,Z3495,Z823⟩,⟨(R u82 Z1107 82),Z2239,Z3839,(R u82 Z1107 82)⟩,⟨(R u82 Z1325 82),(R (R Z2615 u55 55) u59 59),(R Z4039 u43 43),(R u82 Z1325 82)⟩⟩,⟨⟨Z345,(R u34 (R u1 Z1663 1) 34),Z3013,Z345⟩,⟨(R u82 Z910 82),Z1985,Z3589,(R u82 Z910 82)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2311,Z3879,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1404,Z2690,Z4077,Z1404⟩⟩,⟨⟨(R Z506 u66 66),(R u98 Z1742 98),(R (R Z3094 u59 59) u64 64),(R Z506 u66 66)⟩,⟨Z966,Z2052,Z3639,Z966⟩,⟨Z1212,Z2368,(R Z3931 u48 48),Z1212⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R Z2752 u119 119) u125 125),(R (R Z4105 u39 39) u48 48),(R (R Z1469 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1521,(R (R Z2883 u55 55) u64 64),(R Z4127 u45 45)⟩,⟨Z701,(R u98 Z1828 98),Z3327,Z701⟩,⟨Z1058,(R u98 Z2151 98),Z3806,Z1058⟩,⟨Z1273,Z2538,Z4014,Z1273⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1628 u31 31) u64 64),(R u123 Z2952 123),Z4146⟩,⟨(R u18 (R u1 Z833 1) 18),Z1901,Z3528,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1120 82),Z2254,Z3859,(R u82 Z1120 82)⟩,⟨Z1341,Z2630,Z4047,Z1341⟩⟩,⟨⟨(R (R Z378 u7 7) u16 16),(R u98 (R u65 Z1689 65) 98),(R u127 (R u123 Z3050 123) 127),(R (R Z378 u7 7) u16 16)⟩,⟨Z917,(R (R Z2008 u111 111) u119 119),Z3596,Z917⟩,⟨Z1184,(R (R Z2326 u111 111) u125 125),Z3902,Z1184⟩,⟨Z1421,Z2697,(R Z4084 u45 45),Z1421⟩⟩,⟨⟨(R u15 (R u11 Z529 11) 15),Z1777,(R Z3123 u128 128),(R u15 (R u11 Z529 11) 15)⟩,⟨(R u82 Z997 82),Z2060,Z3704,(R u82 Z997 82)⟩,⟨Z1218,Z2380,(R Z3950 u43 43),Z1218⟩,⟨Z1478,Z2761,(R Z4110 u39 39),Z1478⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1533,(R (R Z2906 u119 119) u128 128),(R Z4131 u45 45)⟩,⟨Z814,(R u98 Z1839 98),Z3335,Z814⟩,⟨Z1072,(R u98 Z2160 98),Z3827,Z1072⟩,⟨Z1285,(R u34 (R u18 Z2560 18) 34),(R Z4022 u39 39),Z1285⟩⟩,⟨⟨(R u65 Z237 65),Z1643,Z2968,Z4155⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1917 34),Z3540,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2261,Z3864,(R (R Z1151 u31 31) u55 55)⟩,⟨(R u123 Z1371 123),Z2653,(R Z4055 u45 45),(R u123 Z1371 123)⟩⟩,⟨⟨(R u65 Z437 65),(R u34 (R Z1729 u2 2) 34),(R u127 (R u123 Z3057 123) 127),(R u65 Z437 65)⟩,⟨Z937,Z2039,Z3615,Z937⟩,⟨Z1191,Z2356,(R Z3908 u45 45),Z1191⟩,⟨Z1437,(R (R Z2721 u55 55) u61 61),Z4092,Z1437⟩⟩,⟨⟨(R Z614 u75 75),Z1790,(R (R Z3200 u61 61) u64 64),(R Z614 u75 75)⟩,⟨(R u82 Z1009 82),Z2096,Z3732,(R u82 Z1009 82)⟩,⟨Z1234,Z2479,Z3986,Z1234⟩,⟨(R (R Z1496 u95 95) u125 125),Z2783,(R (R Z4114 u43 43) u45 45),(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1541,Z2912,(R Z4135 u48 48)⟩,⟨Z819,Z1880,Z3399,Z819⟩,⟨(R u18 Z1082 18),(R u123 Z2204 123),Z3832,(R u18 Z1082 18)⟩,⟨(R u18 Z1299 18),(R u98 (R u82 Z2586 82) 98),Z4027,(R u18 Z1299 18)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1654 u95 95) u128 128),Z2998,(R Z296 u66 66)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1937 98),Z3574,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1158,Z2268,Z3874,Z1158⟩,⟨Z1398,Z2670,(R Z4068 u43 43),Z1398⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1736 98),(R u123 Z3068 123),(R u65 Z450 65)⟩,⟨Z960,Z2045,Z3620,Z960⟩,⟨Z1198,Z2361,Z3927,Z1198⟩,⟨Z1444,Z2736,Z4100,Z1444⟩⟩,⟨⟨Z652,Z1799,(R (R Z3224 u125 125) u128 128),Z652⟩,⟨Z1025,Z2114,Z3784,Z1025⟩,⟨Z1242,(R (R Z2486 u111 111) u128 128),(R Z3996 u43 43),Z1242⟩,⟨Z1501,Z2794,(R Z4118 u43 43),Z1501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1513,Z2859,(R Z4123 u43 43)⟩,⟨(R Z665 u79 79),(R u34 Z1814 34),Z3318,(R Z665 u79 79)⟩,⟨Z1039,(R u34 Z2131 34),Z3801,Z1039⟩,⟨Z1262,Z2513,Z4008,Z1262⟩⟩,⟨⟨(R Z139 u75 75),Z1552,(R (R Z2938 u59 59) u61 61),(R Z4140 u48 48)⟩,⟨(R Z824 u79 79),Z1893,Z3496,(R Z824 u79 79)⟩,⟨(R u82 Z1109 82),(R (R Z2245 u43 43) u48 48),Z3841,(R u82 Z1109 82)⟩,⟨(R u82 Z1328 82),(R (R Z2616 u55 55) u59 59),(R Z4040 u45 45),(R u82 Z1328 82)⟩⟩,⟨⟨(R Z347 u79 79),(R u34 (R u1 Z1666 1) 34),Z3015,(R Z347 u79 79)⟩,⟨(R u82 Z912 82),Z1988,Z3591,(R u82 Z912 82)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2320,Z3881,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1407,Z2691,(R Z4080 u39 39),Z1407⟩⟩,⟨⟨(R Z510 u66 66),(R u98 (R Z1745 u66 66) 98),(R (R Z3096 u59 59) u64 64),(R Z510 u66 66)⟩,⟨Z967,Z2054,Z3644,Z967⟩,⟨Z1213,Z2369,Z3933,Z1213⟩,⟨(R (R (R Z1470 u13 13) u31 31) u61 61),Z2753,(R Z4107 u39 39),(R (R (R Z1470 u13 13) u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1527,(R (R Z2884 u55 55) u64 64),(R Z4128 u45 45)⟩,⟨Z713,(R u98 Z1836 98),Z3328,Z713⟩,⟨Z1064,(R u98 Z2154 98),Z3809,Z1064⟩,⟨Z1274,Z2539,Z4016,Z1274⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z1629 u16 16) u31 31) u64 64),(R Z2963 u125 125),Z4148⟩,⟨(R u18 (R u1 Z836 1) 18),Z1903,Z3536,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1121 82),Z2255,Z3860,(R u82 Z1121 82)⟩,⟨Z1343,(R Z2643 u119 119),Z4052,Z1343⟩⟩,⟨⟨Z387,(R u98 (R u65 Z1692 65) 98),(R u127 (R u123 Z3051 123) 127),Z387⟩,⟨Z922,(R (R Z2009 u111 111) u119 119),Z3601,Z922⟩,⟨Z1187,(R (R Z2328 u111 111) u125 125),Z3903,Z1187⟩,⟨Z1425,Z2699,(R Z4085 u48 48),Z1425⟩⟩,⟨⟨Z565,Z1778,Z3177,Z565⟩,⟨(R u82 Z998 82),Z2064,Z3725,(R u82 Z998 82)⟩,⟨Z1223,Z2472,(R Z3952 u48 48),Z1223⟩,⟨Z1479,Z2762,(R Z4111 u39 39),Z1479⟩⟩⟩,⟨⟨⟨Z88,Z1535,(R (R Z2907 u119 119) u128 128),(R Z4132 u45 45)⟩,⟨Z815,(R u98 Z1841 98),Z3339,Z815⟩,⟨Z1074,Z2166,Z3828,Z1074⟩,⟨Z1287,(R u34 (R u18 Z2561 18) 34),(R Z4023 u43 43),Z1287⟩⟩,⟨⟨(R u65 Z238 65),Z1644,Z2969,Z4156⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1922 34),Z3543,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R (R Z1153 u7 7) u31 31) u55 55),Z2262,Z3866,(R (R (R Z1153 u7 7) u31 31) u55 55)⟩,⟨(R u123 Z1376 123),Z2654,(R Z4056 u48 48),(R u123 Z1376 123)⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1730 98),(R u127 (R u123 Z3061 123) 127),(R u65 Z440 65)⟩,⟨Z938,Z2040,Z3616,Z938⟩,⟨Z1192,Z2357,(R Z3909 u48 48),Z1192⟩,⟨Z1438,(R (R Z2722 u55 55) u61 61),Z4094,Z1438⟩⟩,⟨⟨(R Z615 u75 75),Z1791,(R (R Z3201 u61 61) u64 64),(R Z615 u75 75)⟩,⟨(R u82 Z1011 82),Z2097,Z3756,(R u82 Z1011 82)⟩,⟨Z1235,(R (R Z2482 u111 111) u128 128),Z3992,Z1235⟩,⟨(R (R Z1497 u95 95) u125 125),Z2787,(R (R Z4115 u43 43) u48 48),(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1542,Z2921,(R Z4136 u48 48)⟩,⟨Z820,Z1881,Z3488,Z820⟩,⟨(R u18 Z1087 18),(R u123 Z2210 123),Z3833,(R u18 Z1087 18)⟩,⟨(R u82 Z1316 82),(R u98 (R u82 Z2587 82) 98),Z4030,(R u82 Z1316 82)⟩⟩,⟨⟨Z333,(R (R Z1655 u95 95) u128 128),Z3003,Z333⟩,⟨(R u82 Z906 82),(R u98 Z1942 98),Z3575,(R u82 Z906 82)⟩,⟨Z1161,Z2273,Z3875,Z1161⟩,⟨Z1400,Z2678,(R Z4069 u45 45),Z1400⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1737 98),Z3071,(R u65 Z452 65)⟩,⟨Z962,Z2046,Z3632,Z962⟩,⟨Z1200,Z2363,(R Z3928 u39 39),Z1200⟩,⟨Z1445,(R (R Z2747 u119 119) u125 125),Z4102,Z1445⟩⟩,⟨⟨Z653,(R u34 Z1800 34),(R (R Z3225 u125 125) u128 128),Z653⟩,⟨Z1027,Z2115,Z3786,Z1027⟩,⟨Z1247,Z2488,(R Z3998 u45 45),Z1247⟩,⟨Z1502,Z2799,(R Z4119 u43 43),Z1502⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
