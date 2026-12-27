import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s2577041 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 136902151184565) (lf 1941613) (lf 1179664)) (node (lf 50031738740763) (lf 12953559225) (lf 136905641238745) (lf 131953878499386)) (node (lf 56628540153895) (lf 1761367) (lf 3309861) (lf 56628540153895)) (node (lf 62125695688745) (lf 138553499295962) (lf 3490139) (lf 62125695688745))) (node (node (lf 10470162573) (lf 102816351084699) (lf 70926084153393) (lf 123155503644696)) (node (lf 17044242358287) (lf 7047094345) (lf 139104664527037) (lf 1884262)) (node (lf 11879653543) (lf 53332287348809) (lf 3277107) (lf 11879653543)) (node (lf 132504104607889) (lf 123709890961569) (lf 3342691) (lf 132504104607889))) (node (node (lf 3422773267) (lf 95509714830349899516968988) (lf 1666395641519816786) (lf 100066161770526)) (node (lf 35736342749201) (lf 5033746447) (lf 8657969249) (lf 131956428636256)) (node (lf 10994736874783114616842) (lf 50033349713947) (lf 3408193) (lf 10994736874783114616842)) (node (lf 4094107701) (lf 1900775) (lf 3375473) (lf 4094107701))) (node (node (lf 118208171548823) (lf 1532087) (lf 13724918087124272185396) (lf 1490998)) (node (lf 106113677893785) (lf 63227757764691) (lf 3383707) (lf 106113677893785)) (node (lf 8707709976289488486540) (lf 68725718605909) (lf 3440975) (lf 8707709976289488486540)) (node (lf 12282388631) (lf 136904835915945) (lf 3375485) (lf 12282388631)))) (node (node (node (lf 2617434119) (lf 136901614182553) (lf 68727060930605) (lf 128652524994576)) (node (lf 85232590957988797898440714) (lf 630857) (lf 136905574121656) (lf 117660629778496)) (node (lf 10847144907794660253702) (lf 47834326425623) (lf 3309863) (lf 10847144907794660253702)) (node (lf 62126769446957) (lf 6376087639) (lf 3342685) (lf 62126769446957))) (node (node (lf 2080514063) (lf 35738222026781) (lf 13577380161132188794928) (lf 138548666662936)) (node (lf 10551960965571011592206) (lf 7181393995) (lf 139104597409980) (lf 2031736)) (node (lf 15637815465) (lf 53332287332377) (lf 3506487) (lf 15637815465)) (node (lf 63225475784723) (lf 123709823844512) (lf 3539303) (lf 63225475784723))) (node (node (lf 1237015) (lf 139100906021037) (lf 1999091) (lf 117658348077086)) (node (lf 53328528777241) (lf 1504253957554880526) (lf 3187075) (lf 131956831289446)) (node (lf 128655344124075) (lf 12765570287405265141786) (lf 3522881) (lf 128655344124075)) (node (lf 16443187381) (lf 1892518) (lf 3391859) (lf 16443187381))) (node (node (lf 119307280507029) (lf 1499295) (lf 136905641320629) (lf 126456051843126)) (node (lf 123708011454621) (lf 50033618214931) (lf 3277083) (lf 123708011454621)) (node (lf 1360113478899417126) (lf 68725987057749) (lf 3342673) (lf 1360113478899417126)) (node (lf 35737953558581) (lf 1925227) (lf 3383707) (lf 35737953558581)))) (node (node (node (lf 1812062219) (lf 33539064422427) (lf 139104396091565) (lf 85772107743256)) (node (lf 1286173) (lf 6912925767) (lf 2072701) (lf 128655746220096)) (node (lf 100067236446375) (lf 12617996332616565440534) (lf 3359023) (lf 100067236446375)) (node (lf 132503030849709) (lf 6376054815) (lf 3473761) (lf 132503030849709))) (node (node (lf 25840603750407) (lf 33539064438813) (lf 132506990739664) (lf 105563585773596)) (node (lf 1318945) (lf 5436448843) (lf 25636634718) (lf 131955757547606)) (node (lf 32438747504683) (lf 103972048106303450790821912) (lf 3391803) (lf 32438747504683)) (node (lf 11289920813158069854226) (lf 194620672491619) (lf 3391851) (lf 11289920813158069854226))) (node (node (lf 30238650327059) (lf 106115557073053) (lf 2007157) (lf 128653464518686)) (node (lf 53328528744465) (lf 6510223433) (lf 3285391) (lf 131957099724906)) (node (lf 4094042157) (lf 14765744282) (lf 3227973) (lf 4094042157)) (node (lf 31339772796967) (lf 62129454243881) (lf 3309941) (lf 31339772796967))) (node (node (lf 1269787) (lf 35738222010417) (lf 138554908754100) (lf 138550679928886)) (node (lf 123708011454609) (lf 12470512451469814947858) (lf 3440927) (lf 123708011454609)) (node (lf 11745452199) (lf 68725987057693) (lf 3424599) (lf 11745452199)) (node (lf 66524279136281) (lf 1630362445917470762) (lf 3506559) (lf 66524279136281)))) (node (node (node (lf 5033385995) (lf 1414163272302936090) (lf 1974385) (lf 105563317338136)) (node (lf 1302559) (lf 5436416071) (lf 14020102025498824900668) (lf 138551351017536)) (node (lf 7046766631) (lf 1761430) (lf 3506479) (lf 7046766631)) (node (lf 106114751766673) (lf 106390194929471084095537184) (lf 3162467) (lf 106114751766673))) (node (node (lf 114909770817673) (lf 68723839311925) (lf 1085497268139327664) (lf 126454307012636)) (node (lf 53328528793629) (lf 7315529805) (lf 8658067521) (lf 136354072559706)) (node (lf 58827831894059) (lf 136904298930329) (lf 3178813) (lf 58827831894059)) (node (lf 102266796671155) (lf 1612345848116297798) (lf 3178861) (lf 102266796671155))) (node (node (lf 47830836371463) (lf 1581243) (lf 68727329415253) (lf 1425454)) (node (lf 123705863954585) (lf 101553901350691461164236816) (lf 3449251) (lf 138554572243056)) (node (lf 12684992683) (lf 53332555817045) (lf 3293515) (lf 12684992683)) (node (lf 1396146674501828630) (lf 13282196222757367775272) (lf 3424633) (lf 1396146674501828630))) (node (node (lf 32437673615379) (lf 11806492703664571351088) (lf 13872528070710125199448) (lf 119859250413626)) (node (lf 1482925) (lf 7852433491) (lf 3178789) (lf 1482925)) (node (lf 26941189365777) (lf 139103322218715) (lf 3359067) (lf 26941189365777)) (node (lf 94300641436780481642561560) (lf 15839617194) (lf 86871082516496) (lf 94300641436780481642561560))))) (node (node (node (node (lf 1543626759) (lf 106115288604825) (lf 68727060930667) (lf 119856431841296)) (node (lf 50031738707987) (lf 12953559217) (lf 136905641238713) (lf 136351925076026)) (node (lf 30239724199943) (lf 48934106587207) (lf 3326245) (lf 30239724199943)) (node (lf 35737416622097) (lf 6510338139) (lf 3539291) (lf 35737416622097))) (node (node (lf 1171471) (lf 1548349) (lf 62129454063665) (lf 128653061865496)) (node (lf 10551960966121102983190) (lf 7047159881) (lf 139104664395965) (lf 1917034)) (node (lf 12416524455) (lf 66526963769431) (lf 3408183) (lf 12416524455)) (node (lf 1466419) (lf 123709890896033) (lf 3408231) (lf 1466419))) (node (node (lf 5570256915) (lf 106115557187741) (lf 1666395641519816754) (lf 102265185058846)) (node (lf 53328528793617) (lf 1504253957957566534) (lf 8657969217) (lf 136354475212896)) (node (lf 10994736881380184383498) (lf 12765570287955625001034) (lf 3440961) (lf 10994736881380184383498)) (node (lf 7852204085) (lf 15571148966) (lf 3408241) (lf 7852204085))) (node (node (lf 100066162573463) (lf 1532079) (lf 13724936101522781667380) (lf 117659958689846)) (node (lf 123705863938201) (lf 63228026200147) (lf 3391755) (lf 123705863938201)) (node (lf 1433647) (lf 68725718605901) (lf 3457359) (lf 1433647)) (node (lf 12282290327) (lf 136905372803241) (lf 3391869) (lf 12282290327)))) (node (node (node (lf 4764917767) (lf 1531963) (lf 13429734148749316948012) (lf 131951059927056)) (node (lf 120407194837147) (lf 178126521466952) (lf 136905573990584) (lf 119859653066816)) (node (lf 10847144912192706764806) (lf 12617996333166656897094) (lf 3162411) (lf 10847144912192706764806)) (node (lf 62126769446953) (lf 778331) (lf 3318163) (lf 62126769446953))) (node (node (lf 3154255887) (lf 68723839311931) (lf 13577380161131920359472) (lf 86871887822876)) (node (lf 88521357615255) (lf 6107521035) (lf 139104597278908) (lf 2064508)) (node (lf 15637881001) (lf 66526963769417) (lf 3522871) (lf 15637881001)) (node (lf 32439284424723) (lf 123709823778976) (lf 3211625) (lf 32439284424723))) (node (node (lf 30238650343447) (lf 139100906021021) (lf 16376553650) (lf 119857371365406)) (node (lf 35736342732817) (lf 1712209) (lf 3195139) (lf 133056342933606)) (node (lf 3288703019) (lf 1802459) (lf 3547567) (lf 3288703019)) (node (lf 16443220149) (lf 1908841) (lf 3424627) (lf 16443220149))) (node (node (lf 119309428007063) (lf 1433759) (lf 139104664576181) (lf 128655075131446)) (node (lf 106113677861009) (lf 63227757748243) (lf 3293467) (lf 106113677861009)) (node (lf 1360113478899417102) (lf 53332555767837) (lf 3277139) (lf 1360113478899417102)) (node (lf 35737953558569) (lf 59930564976683) (lf 3408255) (lf 35737953558569)))) (node (node (node (lf 2885804043) (lf 32439015923739) (lf 131957302050988) (lf 86871619387416)) (node (lf 121508719730843) (lf 5839052807) (lf 68727329366109) (lf 131954281152576)) (node (lf 126456052433063) (lf 1769687) (lf 3408175) (lf 126456052433063)) (node (lf 132503030849705) (lf 778271) (lf 3490145) (lf 132503030849705))) (node (node (lf 2080497671) (lf 68723570860077) (lf 132506990739632) (lf 1277980)) (node (lf 18144022470681) (lf 6241755211) (lf 8658067577) (lf 123159932829786)) (node (lf 58827026571307) (lf 136904298930391) (lf 3473723) (lf 58827026571307)) (node (lf 11289920815357093109778) (lf 194621209362531) (lf 3441003) (lf 11289920815357093109778))) (node (node (lf 47830836371475) (lf 139101174472877) (lf 68727597867123) (lf 131951999451166)) (node (lf 53330676293657) (lf 7583965257) (lf 3293443) (lf 136355146301546)) (node (lf 7315267629) (lf 14765744282) (lf 3260741) (lf 7315267629)) (node (lf 31339772796951) (lf 66528037642313) (lf 3342709) (lf 31339772796951))) (node (node (lf 32437673631771) (lf 35738222010401) (lf 138555110105268) (lf 105565599039546)) (node (lf 368681) (lf 12470512453668838203410) (lf 3473695) (lf 368681)) (node (lf 792729753094504590) (lf 105180088500219139439820828) (lf 3473751) (lf 792729753094504590)) (node (lf 66524816023605) (lf 1630362445917274154) (lf 3539327) (lf 66524816023605)))) (node (node (node (lf 5033517067) (lf 1414162721943142426) (lf 70926084186217) (lf 1245208)) (node (lf 18144022454295) (lf 5973286983) (lf 14020102025498824769596) (lf 1753174)) (node (lf 3825606697) (lf 1777753) (lf 3522863) (lf 3825606697)) (node (lf 132504104607917) (lf 106390194929471084095471648) (lf 3228003) (lf 132504104607917))) (node (node (lf 1812127763) (lf 68723839311917) (lf 1990771) (lf 131951865233436)) (node (lf 18144022437905) (lf 7315628109) (lf 8658034801) (lf 138553095848026)) (node (lf 58827026554891) (lf 1794139) (lf 3277117) (lf 58827026554891)) (node (lf 133053390700723) (lf 1612345848116297766) (lf 3244397) (lf 133053390700723))) (node (node (lf 47832447049751) (lf 1581239) (lf 68727329415221) (lf 136351119769646)) (node (lf 123705863954577) (lf 132506252353681) (lf 3482023) (lf 138554706460786)) (node (lf 15906218155) (lf 53332555817037) (lf 3342667) (lf 15906218155)) (node (lf 1396146674501730326) (lf 13282196226605859799080) (lf 3449251) (lf 1396146674501730326))) (node (node (lf 50029859659795) (lf 11806492703664571351072) (lf 13872528070710125199416) (lf 123157785346106)) (node (lf 12081004712) (lf 6241853525) (lf 3195173) (lf 12081004712)) (node (lf 62125695688749) (lf 123709890977949) (lf 3391835) (lf 62125695688749)) (node (lf 136901614297257) (lf 15839617194) (lf 100065222246416) (lf 136901614297257))))) (node (node (node (node (lf 2617368583) (lf 136902151184553) (lf 68726792478765) (lf 123154966773776)) (node (lf 50031738707979) (lf 12953526449) (lf 136904835801273) (lf 138550948364346)) (node (lf 56628540203047) (lf 48934106587159) (lf 3162407) (lf 56628540203047)) (node (lf 62126769446959) (lf 794719) (lf 3178845) (lf 62126769446959))) (node (node (lf 17043571204103) (lf 35738222026805) (lf 13577380161132188991568) (lf 131951596797976)) (node (lf 10551960966121102983182) (lf 6107537483) (lf 139104127525053) (lf 1966192)) (node (lf 15637749927) (lf 66526426882121) (lf 3424567) (lf 15637749927)) (node (lf 32439284441139) (lf 123709823844560) (lf 3424615) (lf 32439284441139))) (node (node (lf 5570453523) (lf 139101174472891) (lf 1666395641519685682) (lf 105563719991326)) (node (lf 53330676293663) (lf 1504253957957566478) (lf 8657838145) (lf 138553498501216)) (node (lf 129205167055019) (lf 12765570287955625000986) (lf 3473729) (lf 129205167055019)) (node (lf 7852236853) (lf 15571148966) (lf 3457393) (lf 7852236853))) (node (node (lf 117659959279767) (lf 1532063) (lf 13724936103172250435636) (lf 119858981978166)) (node (lf 106113677893777) (lf 63227623530515) (lf 3162391) (lf 106113677893777)) (node (lf 26941189349415) (lf 51133398229021) (lf 3490127) (lf 26941189349415)) (node (lf 828762948696850582) (lf 131957033582760) (lf 3416479) (lf 828762948696850582)))) (node (node (node (lf 92919001391241) (lf 33539064487979) (lf 13429788193594314162220) (lf 136349106503696)) (node (lf 120409073885339) (lf 5839069255) (lf 1121530463204868280) (lf 123158187999296)) (node (lf 127005875314855) (lf 12617996333166656897046) (lf 3244331) (lf 127005875314855)) (node (lf 91882494582086001678942224) (lf 6376087583) (lf 3375457) (lf 91882494582086001678942224))) (node (node (lf 25840603750411) (lf 33539064504349) (lf 132507057856721) (lf 100066027552796)) (node (lf 10805829787) (lf 7181262859) (lf 139104060407996) (lf 119861129461846)) (node (lf 8560118009301034123400) (lf 53332287234073) (lf 3211577) (lf 8560118009301034123400)) (node (lf 63225878470707) (lf 123709555343520) (lf 3309929) (lf 63225878470707))) (node (node (lf 47830836387863) (lf 106115557138589) (lf 16376553650) (lf 123155906297886)) (node (lf 53330676293661) (lf 6510223437) (lf 3227907) (lf 136354877866086)) (node (lf 4094009387) (lf 14765744282) (lf 3178821) (lf 4094009387)) (node (lf 9002857885867424759956) (lf 66528037642343) (lf 3178869) (lf 9002857885867424759956))) (node (node (lf 119307817394313) (lf 864793395251757214) (lf 139104933028021) (lf 131953610063926)) (node (lf 123705863905425) (lf 63228026183699) (lf 3359007) (lf 123705863905425)) (node (lf 1360113478899384334) (lf 68725987057741) (lf 3293523) (lf 1360113478899384334)) (node (lf 35737953558553) (lf 58830516477995) (lf 3441023) (lf 35737953558553)))) (node (node (node (lf 5033287691) (lf 1414163272303001642) (lf 138554371817644) (lf 100065759117336)) (node (lf 121506840682637) (lf 6912794631) (lf 68727329366077) (lf 133053792796736)) (node (lf 3288670247) (lf 14497276054) (lf 3440943) (lf 3288670247)) (node (lf 106114751783057) (lf 53332555800657) (lf 3514795) (lf 106114751783057))) (node (node (lf 3154370575) (lf 68723570860061) (lf 132506990543024) (lf 119857237147676)) (node (lf 18144022470673) (lf 7315497035) (lf 8658067569) (lf 126458467762266)) (node (lf 58827831877675) (lf 123709622509721) (lf 3506491) (lf 58827831877675)) (node (lf 133602945179827) (lf 194621209395299) (lf 3457387) (lf 133602945179827))) (node (node (lf 47832446984211) (lf 139101174472861) (lf 66528306159701) (lf 136350046027806)) (node (lf 53330676293649) (lf 7584096337) (lf 3326211) (lf 138554169589866)) (node (lf 7315365933) (lf 1794202) (lf 3293509) (lf 7315365933)) (node (lf 30239992635415) (lf 66528037642281) (lf 3252619) (lf 30239992635415))) (node (node (lf 50029859676187) (lf 35738221944865) (lf 2039929) (lf 1523770)) (node (lf 160532187676712) (lf 5973385299) (lf 3490079) (lf 160532187676712)) (node (lf 1450033) (lf 105181121517887267174711324) (lf 3490135) (lf 1450033)) (node (lf 66524816023593) (lf 1630361895557480490) (lf 83572547584016) (lf 66524816023593)))) (node (node (node (lf 80396297311661228071944203) (lf 103916399648939) (lf 62129722695729) (lf 117657945423896)) (node (lf 18144022454287) (lf 7047028807) (lf 14020102025498287898684) (lf 1785946)) (node (lf 7046832169) (lf 53332287348821) (lf 3178801) (lf 7046832169)) (node (lf 106114751733905) (lf 106390194929471083827036192) (lf 3260771) (lf 106114751733905))) (node (node (lf 3422740499) (lf 68723839311901) (lf 64329148555315) (lf 136349911810076)) (node (lf 35736342749209) (lf 5436432399) (lf 8658034785) (lf 126458870415456)) (node (lf 58827831861259) (lf 51133398278219) (lf 3350935) (lf 58827831861259)) (node (lf 4094074931) (lf 1612345848116068390) (lf 3342701) (lf 4094074931))) (node (node (lf 47832446984199) (lf 1581231) (lf 68727597867093) (lf 102266795671606)) (node (lf 123708011454623) (lf 16107839632) (lf 3514795) (lf 138555109113976)) (node (lf 12685025453) (lf 68725987057755) (lf 3359055) (lf 12685025453)) (node (lf 1396146124410372118) (lf 136905372803303) (lf 3187075) (lf 1396146124410372118))) (node (node (lf 32437673615371) (lf 11806492703664571285536) (lf 13872528070710125068344) (lf 126456320278586)) (node (lf 1368103) (lf 7852466261) (lf 3227941) (lf 1368103)) (node (lf 35737416622121) (lf 139103053766813) (lf 3440987) (lf 35737416622121)) (node (lf 136901614297241) (lf 15839617194) (lf 102264245534736) (lf 136901614297241))))) (node (node (node (node (lf 4764852231) (lf 136902151184537) (lf 68727060930637) (lf 126453501706256)) (node (lf 85232590831888008332066826) (lf 869298094524989600) (lf 136905574121688) (lf 1572928)) (node (lf 56628540137479) (lf 48934106488855) (lf 3211559) (lf 56628540137479)) (node (lf 62125695688721) (lf 6510338079) (lf 3244381) (lf 62125695688721))) (node (node (lf 25840603766799) (lf 35738222026797) (lf 13577380161132188991536) (lf 136349643374616)) (node (lf 10551960966121102950414) (lf 7181279307) (lf 139104597410012) (lf 1982578)) (node (lf 12416589993) (lf 66526963769429) (lf 3473719) (lf 12416589993)) (node (lf 63225610018867) (lf 1013430876934635680) (lf 3457383) (lf 63225610018867))) (node (node (lf 99516339658901) (lf 139100906021045) (lf 1666395090623021106) (lf 1294366)) (node (lf 35736342732825) (lf 1504253957957533710) (lf 3162371) (lf 128658296356966)) (node (lf 102266259734699) (lf 12765570287955624935450) (lf 3506497) (lf 102266259734699)) (node (lf 16443154611) (lf 15571148966) (lf 3482023) (lf 16443154611))) (node (node (lf 1253401) (lf 1499311) (lf 139104933028083) (lf 123157516910646)) (node (lf 123705863938193) (lf 63228026216531) (lf 3244315) (lf 123705863938193)) (node (lf 25841409253391) (lf 68725718605853) (lf 3211601) (lf 25841409253391)) (node (lf 1515577) (lf 136355549880488) (lf 3359103) (lf 1515577)))) (node (node (node (lf 10201727113) (lf 33539064487963) (lf 139104396091627) (lf 138548129792016)) (node (lf 102265185861787) (lf 56630687899719) (lf 136904768684216) (lf 126456722931776)) (node (lf 127005875364007) (lf 12617996333166656798742) (lf 3309867) (lf 127005875364007)) (node (lf 91882494649641645356941328) (lf 778327) (lf 3408225) (lf 91882494649641645356941328))) (node (node (lf 2080497675) (lf 68723570860085) (lf 132507057856689) (lf 102265050841116)) (node (lf 720663361889681550) (lf 12175328519691929477130) (lf 1139544861982818492) (lf 128657222615126)) (node (lf 1400875) (lf 66526963769369) (lf 3359035) (lf 1400875)) (node (lf 63225610002451) (lf 63229100089443) (lf 3342697) (lf 63225610002451))) (node (node (lf 47832447000599) (lf 139101174472885) (lf 1990834) (lf 126454441230366)) (node (lf 35736342700049) (lf 7583965261) (lf 3260675) (lf 138553901154406)) (node (lf 7315234859) (lf 14765744282) (lf 3195205) (lf 7315234859)) (node (lf 1499191) (lf 62129454243913) (lf 3277173) (lf 1499191))) (node (node (lf 7969822190145161576584) (lf 1581121) (lf 136355885498548) (lf 136351656640566)) (node (lf 123708011454617) (lf 12470404365078758055954) (lf 3408159) (lf 123708011454617)) (node (lf 1360112928808026126) (lf 53332555702301) (lf 3342675) (lf 1360112928808026126)) (node (lf 66524816023607) (lf 1630362445917470794) (lf 3473791) (lf 66524816023607)))) (node (node (node (lf 2885902347) (lf 1414163272303001626) (lf 138554573168812) (lf 102264782405656)) (node (lf 8117414157133615939732) (lf 56630687883271) (lf 14020102025498824900700) (lf 136352327729216)) (node (lf 3825541159) (lf 14497276054) (lf 3457327) (lf 3825541159)) (node (lf 132503030849681) (lf 106390194929471084095537232) (lf 3539297) (lf 132503030849681))) (node (node (lf 114909770817677) (lf 35738221977629) (lf 132506722107568) (lf 123155772080156)) (node (lf 35736342749213) (lf 6241787981) (lf 8658067553) (lf 131956025983066)) (node (lf 32438747488267) (lf 136903762043033) (lf 3522875) (lf 32438747488267)) (node (lf 133603213631667) (lf 1892455) (lf 3539307) (lf 133603213631667))) (node (node (lf 30238650327047) (lf 139100905906333) (lf 66528306159669) (lf 138549069316126)) (node (lf 123705863954589) (lf 62128917192777) (lf 3350935) (lf 136355548954736)) (node (lf 11879686315) (lf 1810525) (lf 3342661) (lf 11879686315)) (node (lf 1396146674501828646) (lf 13282160193960348811304) (lf 3375481) (lf 1396146674501828646))) (node (node (lf 50031738724379) (lf 35737953509409) (lf 66528305946681) (lf 117660227125306)) (node (lf 1482921) (lf 6241820755) (lf 3522847) (lf 1482921)) (node (lf 35737416622125) (lf 105181121531399715324264476) (lf 3211609) (lf 35737416622125)) (node (lf 66524816023577) (lf 1933547) (lf 85771570872336) (lf 66524816023577)))) (node (node (node (lf 15944059559947) (lf 12550824091) (lf 62129722499121) (lf 119856968712216)) (node (lf 18144022421519) (lf 5973352521) (lf 139104664527069) (lf 1835104)) (node (lf 7046897705) (lf 66526426882133) (lf 3211569) (lf 7046897705)) (node (lf 132504104607913) (lf 123709890961617) (lf 3309923) (lf 132504104607913))) (node (node (lf 5570224147) (lf 95509714816837451367415836) (lf 64329148424243) (lf 138548935098396)) (node (lf 53328528793625) (lf 5436399631) (lf 8658034753) (lf 128657893703776)) (node (lf 10994520702001000833034) (lf 51133398212635) (lf 3375425) (lf 10994520702001000833034)) (node (lf 7852171315) (lf 1612345298024710182) (lf 3285391) (lf 7852171315))) (node (node (lf 84023517438318590189256710) (lf 1581215) (lf 68727597867061) (lf 105565330604086)) (node (lf 88521223381137) (lf 50033618231379) (lf 3547567) (lf 88521223381137)) (node (lf 15906349229) (lf 53332555816989) (lf 3408207) (lf 15906349229)) (node (lf 12282388647) (lf 132506789404841) (lf 3219847) (lf 12282388647))) (node (node (lf 50029859659787) (lf 11806492703664302850080) (lf 13872528070709319761976) (lf 128655343566906)) (node (lf 30239724216359) (lf 7852499029) (lf 3260709) (lf 30239724216359)) (node (lf 26941189333009) (lf 139103322218653) (lf 3473755) (lf 26941189333009)) (node (lf 106115288703129) (lf 1925290) (lf 105562780467216) (lf 106115288703129))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1452276c5e909d9 0x1b862d286df8bb6 0x28a371c5e90a7d 0x137c2a446e58102) (w 0x17662ed85d88a93 0x20433d45438a86 0x14462f485108dcf 0x1ba606283870739)) (q (w 0x19f2375c3cd08f1 0x1632376c6b50102 0x179c25846ef89da 0x17a42f344e189c2) (w 0x1bce258858d0de3 0x17a429746f5873a 0x169e26d85a68a5f 0x1bc42eb46f7877e))) (q (q (w 0xf9a37cc4b10de3 0x137c27b46fb824a 0x1bfe08281688dfb 0x12c2380c18504fd) (w 0x137c2f947038be2 0x13ca27bc4f70962 0x18ea382c5170b8e 0x204052463b8452)) (q (w 0x5aa384c0c50e0f 0x304302470b8272 0x7bc0eb470d818a 0x1c4611582788e1f) (w 0x292389c1c908e5 0x103c21847158e0a 0x161c2ea85508e2f 0x123a2c3c3730516)))) (q (q (q (w 0xce42474719866e 0x1136233844c8e37 0x164a38ec40f07ed 0x171c2b145938b2a) (w 0x193426286448ac7 0x186426286208e3f 0x15962ca85648e43 0xe6a26cc4d90a49)) (q (w 0x17942a046ef8dde 0x17a42bc45418bc6 0x1c8e26e85348af3 0x13bc298c5e50a61) (w 0x1c8e39185808e4b 0x1c9e35984c50d15 0x155a2bcc5790bc1 0x1ca6281828b09ae))) (q (q (w 0x145a2f6c5ed0961 0x150c23e472b89b6 0x1cbe0d182168e5b 0x13d40ed84dd0a51) (w 0x15c62ed85708a53 0x17ba398c4d909e1 0x145e25885170b8e 0x137c28d473382da)) (q (w 0x1cd62b885608a37 0x13d239bc5e50bc5 0x7bc36144dd89ba 0x13ea27ac6670d1a) (w 0x14b607a852d0bbe 0x13fc0d984d10a41 0x13462a6828a8367 0x135e07a84d70a05))))) (q (q (q (q (w 0x15ea281c5e90ab9 0x12cc32b455d8bca 0x1ce62b184f28bd3 0x1cee25b84b30d85) (w 0x1ad2292c6df0a49 0x18fa365c6cb05ce 0x179a36fc22b0452 0x179e258827d0dc6)) (q (w 0x1b8e33e82290c71 0x19421dec3cd0779 0xebc35f473d875e 0x5b438280a68e7f) (w 0x193c03986388e83 0x16542f847438cfa 0x1d1627b80a68be3 0x8623a3c4db0b89))) (q (q (w 0x9fa3a4c2350272 0x176c2e541838306 0x1d3620084328e97 0x1d3e33281050d69) (w 0x131a292c52502dd 0x427c87518bba 0x4cc09d875381ea 0x1d5622986548277)) (q (w 0x5ba3abc5e50b91 0x17942d147598272 0x1d5432b475b8b92 0x132426380008eab) (w 0x132629885a2898f 0x11122e1c7370b85 0x1794289475d88a6 0x7b40f786268ebf)))) (q (q (q (w 0x1a0c09c865a8ec3 0x137e26f85368cb7 0x178229bc105077d 0x7bc13f452f8a5e) (w 0xfe620783f88ec7 0x136e2e284db0a89 0x151622882230955 0x19123b2c40f094d)) (q (w 0x7bc354476783de 0xe1434f47698d0e 0x17263af85c88ed7 0x14cc3b6c5c70b69) (w 0x1dbe0d682168a67 0x8623b8c13907e5 0x16c2299c3f30a66 0x1dd629187738bca))) (q (q (w 0x16ce2e585db0b65 0x8522e5c44107de 0x1d7c2d8477789be 0x1d7e201849c8b63) (w 0x10a23bcc1f10d2d 0x176c2d2477b8806 0x176e06b83aa8b4b 0x121c24781c908e1)) (q (w 0x1a3c1d786908efb 0x1e0622884868eff 0x121c245812b07c9 0xfce3b683f28f07) (w 0x15323c2c38b0d39 0x153614580010ea2 0x1d460d281ab0ea5 0x128e25181cb08e5)))))) (q (q (q (q (q (w 0x3d23c3c3cb0911 0xe3c34d47298e52 0x1e2e1bd834e8f13 0x1e36243812b0915) (w 0x28a0d9c1b301e9 0x113a3c7c391009a 0x179427741b7836e 0x12c4378847c8f23)) (q (w 0xe623c9c4530de3 0x15742f547958de6 0x1e6625883430f2f 0x1e6e15282ab0a99) (w 0x29a3cec7250431 0x9ea398c1d90e62 0xfba396c4bf0e5a 0x1e442bd479f8806))) (q (q (w 0xba416f854c8af7 0x17be2f784b08f23 0xf2c21b47a18b8e 0xaa403a83468f47) (w 0x16d42e3857e8f4b 0x171e03980a28b6b 0x10923d3c35d068d 0xe6a3d4c3cf05ae)) (q (w 0xf7c1e147ab85aa 0xb441ce410d821a 0x12c42f8857487bf 0x1b923d6c30f0be3) (w 0x17ac25847af89ee 0x1ece1b887948f63 0x17aa3dac35d0f29 0x178e25885e30bca)))) (q (q (q (w 0x155c14545eb892e 0x1ede2f084988aaf 0x1eb22bac5950ae9 0x137c2f947ad80b6) (w 0x1eee258821b0f73 0x17cc295c54b0a55 0x7722a5c4b103b2 0x7ec24747bd8a56)) (q (w 0x1efe19983a483f7 0x10942e2c7a10b89 0x1f06148830a8f43 0xee23e1c05b0145) (w 0x48c24747c5879a 0xa2a1e1c3e10786 0x1bcc1cb43e18aa2 0x170c24b455185aa))) (q (q (w 0x1bec1e445c3884a 0x20410d46fb8782 0x1f26228849a8f8f 0xa2a3e5c081068d) (w 0x71c23945558aaa 0x11fa3e6c449089e 0x136c13e46f98df2 0xefc08c83da89b7)) (q (w 0x16542c047cf8772 0x16563dc84b08b03 0x85a3dcc05b03b1 0x1e5c1a245958b2a) (w 0xa4416147978962 0x1f4e01480a48fa3 0x1baa3eac1ed04fd 0x131437446eb8976))))) (q (q (q (q (w 0x1b961c686e48dd3 0x1c223d3c3830f4d 0xe0c3da4709870e 0x134e26980008f6b) (w 0x226ac4d50001 0x133400044cb8996 0x62678000899b 0x3d200ec4e30039)) (q (w 0x13ec07a44cf89f2 0x13e627e80f489c7 0x3d227dc4ff01e9 0x153c14540f58a02) (w 0xa2e2a9828a89fb 0x72258c5f30961 0x17742cc401d8bca 0x13962ee84e489ff))) (q (q (w 0x142a280c5dd0a09 0x177c26545058bba 0x138e2ef84e28997 0x166a27ec5df09f9) (w 0x1754266450b8baa 0x13e62ea84f8899b 0x16721f0c5d507c1 0x16fc000454f8b7e)) (q (w 0x13ee2df84fa8003 0x13aa145c5bf0515 0x162c2ac44eb8b16 0x15662c5856c8aa7) (w 0x1552269c58b09a5 0x14f426a45558b16 0x14f625c871089ab 0x1ed22b6c3910f85)))) (q (q (q (w 0xe443d6458b896e 0xc9418f85548b33 0xc4405082c88b37 0x15742b885630692) (w 0x16763d885ed0bde 0xd222dfc2a90fa1 0x8a413d45d58552 0x177e15487988bbb)) (q (w 0x10a22f2c4e10a7d 0x8ac10b45c58b8a 0xb2439c80a48be7 0x12ac0af84128e23) (w 0x1ce611d84d68827 0x1e66149828d0a99 0xeaa26dc22b09b5 0x179413f47ad81ce))) (q (q (w 0x13de27b80a28f6b 0x1e3a3e1c1350e51 0x100c2e247d180ea 0x1f5e038834e8b8b) (w 0x1f66220874b0ac1 0x126a176c2ed0f35 0x179413d47db8bc6 0x1f7e21f849a8fbb)) (q (w 0x105e1ff815b082d 0x1e6a3f0c049062d 0x16b23f1c293051a 0x16ac1eb47e58aaa) (w 0x1db42b947e789c6 0xa441d7830b07de 0x1ca23f4c2e70552 0x1092204c409080e))))))) (q (q (q (q (q (q (w 0x104c25347298806 0x1d41b383448827 0x1fb60e5846e8fd7 0x12b23f7c3cb0861) (w 0x10323f6c4a70fda 0xc523f8c3ef029e 0x135c2de47f380c2 0x1fde1d884428feb)) (q (w 0x11e423f81c308c5 0x6d4235844a88c7 0xadc15982c288d7 0x110402282ee88f3) (w 0xacc1f747f98886 0x135c2d747fb8576 0x1ffe20083f68ffb 0xee2400c4510895))) (q (q (w 0x12418c47ef8fde 0x1bbe37780a29007 0x179a402c53f04fd 0x1643cd48078456) (w 0x202e23b849a9013 0x9e2406c4ff0765 0x117420481f50316 0x7d624e849b08be)) (q (w 0x101e16784070849 0x1026378854504f5 0x50220bc41707ed 0xe6a212c4f90a1a) (w 0xc6c245445d8de6 0xbac029831088bf 0x1436115827a89f3 0xf022a2c22b04f9)))) (q (q (q (w 0x141c08446f387ba 0x17b43a58440901f 0x204e0e584709023 0x123a40ac2570959) (w 0x103c1f18433024e 0x136e26d842a902f 0x3de1f280f708e1 0x1f02176c2e305d9)) (q (w 0x11c62f883e585ce 0x12a22f8c2d50e51 0x56c0a347298822 0x634271851e8f83) (w 0x11440f3848c831b 0x147e229849a891b 0x20660c4818b09ad 0x118240dc05b014d))) (q (q (w 0xbf42e8c5550ba2 0x207602d86e485fb 0x9fa407c115101d 0x14fc1ce847f0846) (w 0x17b427085930bb2 0xb9c186481f8e06 0x208e173830a9043 0x1cc2391c7230431)) (q (w 0x127c24347318096 0x209e26f8218904b 0xd12094c12907cd 0x14140a143e780ee) (w 0xcd418b4829899e 0x20b60fb866e9057 0x1352417c2a9068d 0x9ea418c07900fa))))) (q (q (q (q (w 0x126a0f9c1f30472 0x20ce11c827b0386 0x20d60bb817d099d 0x20de03d807f09a5) (w 0x1c0a41cc2a907e9 0xe34052483b898a 0x169c3f7483d80ea 0x20fe0d684428fdf)) (q (w 0x3de3be80f70f05 0x1b12220c75b0881 0x71c0dc475b8f3e 0x1d4a0dcc44f0892) (w 0x49408841c7829a 0xfda3bec3c10792 0x11123c1c3ff0f82 0x1d5c22247c1835a))) (q (q (w 0x210628d8168888b 0x1f52421c1ad03ad 0x59410a47d5830a 0x168e3b985a2908b) (w 0xd42423c31b062d 0x2126045835186fa 0x1e8a425c1050d79 0x8bc10a47a38596)) (q (w 0x119c224422f834a 0xac01a85f8909b 0x214601a8744909f 0xc32425c84b0ccd) (w 0x30c2ff485380b6 0xb122ffc68d0c8a 0x1ddc258485585aa 0x143a42bc22b0eef)))) (q (q (q (w 0xa44327485989a6 0x1c4e389844a90b7 0x1a2242ec4150865 0xb0a42fc68f0522) (w 0xebc33448618552 0xaac152879090c7 0x219e19c83a890cb 0xa1a434c3cd084d)) (q (w 0x10ca090c1230242 0x91c254412387ba 0xc0c3e7424788da 0x21ae23684a68f9f) (w 0x1e82220c4410771 0xfc23d0c4b50806 0xd74325486d8272 0x43c130814690df))) (q (q (w 0x1b1425e86dc821f 0x1bdc2f741478e76 0xb6c42746f7875e 0x17e406a864c8e77) (w 0xb5433640d58e1a 0x21c601a80a68e1b 0x17fa439c25b0cc1 0x12e42a240d581aa)) (q (w 0x17fe1c687ca8a8b 0x147a3bdc4b50ef5 0x12d43af451f8966 0x1f2e1c888528ebf) (w 0x1e92410c3891041 0xe2c2df47a58716 0x1fae1c687ea8b7f 0x1c1a3e9c3930fa5)))))) (q (q (q (q (q (w 0xe2c1f2438d871a 0x13e61c884f887cb 0x7ca383c0b30fa1 0xe4440d41f38966) (w 0x1f461c3883a8723 0x17c23d5c4c10f55 0xe2c23845f18982 0x1e4e259879288e3)) (q (w 0x15422e1c4b50b85 0x12d426d45518982 0x206e25c883289b7 0x1672087c10f03c9) (w 0x13043d441e58726 0x101e25a84068b3b 0x21523d4c3891045 0xe143d54823870a))) (q (q (w 0x1f5626187d48f57 0x177a2a8c3850aa1 0x12e440345df8716 0x20ce25c8856900f) (w 0x112a3f4c38f0fd1 0xebc1dd447388e6 0x214e2d083b49077 0xf6242ac2910d9d)) (q (w 0x20341f847fd8ffa 0x11bc394480d899e 0x14ee27d853a90af 0x12a23e4c7c90915) (w 0x178c28f487588de 0x200424d45e38966 0x21de0d681d89003 0x21e638185650591)))) (q (q (q (w 0x21ee24484a10865 0x4b40368039001d 0x123c21b877d0226 0x67c1f1828704b6) (w 0x104407d400f84ba 0x1224219846d0073 0x25401b802080db 0x52421a84ad02c2)) (q (w 0x11b407d87830822 0xeec2d1886c8043 0x198435383af020a 0x1a8c35084490cea) (w 0x12a4200840f0cb2 0x1b41e583dd0042 0x974143825904b6 0x10bc2444021801e))) (q (q (w 0x1cc31a40378952 0x256052838d00db 0x110a01bc0370041 0x6b41d7886d0b66) (w 0x110c2e481688227 0xdc23680fa825b 0x3e010819b001e 0x3ea010c25d0cb1)) (q (w 0x586127803784a6 0x4e4299424f801e 0x1b6040806c88db 0x93c0cf83e310f5) (w 0x80401b400f801e 0x12a201bc00f040a 0xa14219424f8906 0xe40078037049e))))) (q (q (q (q (w 0x3e00782050402 0x414436877503ad 0x19d201bc1ad075e 0xbe43f2420584b2) (w 0xa7408e83db056a 0xefc1fa84470886 0x4e401b81690776 0x1db42d3872b075e)) (q (w 0x75c29187570a4e 0x187201bc105035a 0x1bd2127c05b0096 0x2043154285897a) (w 0xe2c430448380ee 0x149e1c585d48a47 0x198a299c0750c5d 0x93e1278615009a))) (q (q (w 0x168e05d80bf0c09 0x1c422d9c8410961 0x12d42f745c98726 0x187602d81da8bab) (w 0x5b40b48013038d 0x1c4601a864c8cc7 0x7723bac18504f9 0x70c07a47e58356)) (q (w 0xb9c3e04841822e 0x117e228845e8f83 0xb1414882a90d8d 0x4143634861858e) (w 0x21ee0b6870b0cd6 0x1ed243ec40310d9 0xa4416347b583de 0x1c8e391834690ff)))) (q (q (q (w 0x11ca39cc2390e71 0xda42ab41cb8396 0xcac1ef436986da 0x22062cf83b287bf) (w 0xfc2441c0090211 0x1f426348858eda 0x222619c848a910f 0x10d2445c2d50de9)) (q (w 0x209c258488d85b6 0xe1c06287dc904f 0x1d361e5874c911f 0x2a2400c7371001) (w 0x131a392c2190e4a 0x4bc0b9489180ae 0x15ec3d2417381fa 0xf9a44ac7d31127))) (q (q (w 0xbe4232489786be 0x140628084ce88cb 0x6ea433c0e310cd 0x11443b241bb8372) (w 0x226603987d28ecb 0xf6a44dc185100d 0xefe1dd83bf053a 0xf6e03c81ab0f75)) (q (w 0x22760b780a103b9 0x40c44fc0ff0ea5 0x1f4119889d1143 0x8bc1ed87bb042a) (w 0x12c426f852b0a36 0xf6e03c88868467 0x21043fb4887899e 0x22423fbc4d30b42)))))))) (q (q (q (q (q (q (q (w 0xcac1cb489180a2 0x1dde09c87769147 0x11962218465088d 0x135c27f85d30762) (w 0x115c22148a5899e 0x229e2cf80f50762 0xb6018802d09a5 0xf62454c13102d1)) (q (w 0x55421484270542 0x103c21a43d982a2 0x36c16d83aa9157 0x1eb616d87ac81b7) (w 0x219a324c24f0c91 0x81c444486786fe 0x22be382816a915b 0x223a400c35d1001))) (q (q (w 0x1cbc400488f898a 0x15dc198472f8102 0x4e410a433189fa 0x20061d784468aef) (w 0x10323fac7f50819 0x6142f348b1856a 0xad42de840c9167 0xd5c3d548b589ae)) (q (w 0x135c2d783be916f 0x22ee01a838c9173 0x18b23b8c2a90ee1 0xd7435c48bd83de) (w 0x139c04448bf8dba 0x1c140b74089899a 0x14ec11f44cd814e 0x139e1ae849a847f)))) (q (q (q (w 0x133a29dc2910a6d 0xcc044470583d2 0x5740914089805e 0xd743ed412382be) (w 0x1d8441686148fb7 0x1d843bc86188c2b 0x93c02786128ec3 0xc141a2404f8602)) (q (w 0x41439947798b02 0x182c20786088e67 0x1c0c3bc84f6905b 0x21bc32b47798f2a) (w 0x20f6449883c90df 0xdae1b7836b0aad 0x19921b7c0810ef1 0xd1a356c6ad00b6))) (q (q (w 0x1ec422e855d0562 0x1ce41b4477986b6 0x224e040865c8e73 0x174232dc65b0da5) (w 0x6143da45d18542 0x14940ee48c1897e 0x22ce26188b28a4b 0x228a461c1ad0b29)) (q (w 0xbb41a248a385a2 0xc8c23f42ed868e 0x18f2462c4c503de 0xdf425648bd917a) (w 0x6b41738446918f 0x10cc0af885c9193 0x20c04284d290bb 0x21629681f88107))))) (q (q (q (q (w 0x18c20fcc2e10a99 0x4e43e3452d8172 0x1e961af87a48f8f 0xb9c410809b0689) (w 0x125e2bc84969197 0x20ea0abc15701f5 0x94c42b4579820a 0x1b4400786d2919b)) (q (w 0x1cc3a448cf8daa 0x1a0c36e863d0caa 0x1a0409c86d08c7b 0x234601a86428e93) (w 0x234e06280bf0c31 0x235606280d30c25 0x184605f80b90c21 0x184430980c90c55))) (q (q (w 0x30c06886128193 0x17e405f85f481a3 0x66414340d181a2 0x3e446640e581ca) (w 0x39612880e48333 0x94634280810d75 0x1be22fac63d0da5 0xb543294611879a)) (q (w 0x233603a86788c7b 0xa1a38ac71502d5 0x1a92070c24301c2 0x90e35086a90c22) (w 0x13a46bc0610c35 0xe3c43f404f839e 0x21fe1c18896871f 0x1c020ccc00f0331)))) (q (q (q (w 0xe141ef47018986 0x21a625d886887bf 0x215a44bc4bd1145 0xe1c377485781f2) (w 0x1bbe1c48860870f 0x1f6a079c0f307b1 0xe4c42843d9896e 0x21461c588788fb7)) (q (w 0x7d21c4c3891195 0x12f41ef41f58986 0xe161c2889687bf 0x20ba273c4b709cd) (w 0x12fc3da482f8716 0x171625a85c48f6b 0xbb21c1c38307b1 0x12dc39742ed8716))) (q (q (w 0x56e0ad80fa8717 0x171a1ecc4030d7d 0x1dc35a404d809a 0xc8c33d45c78c72) (w 0x2cc31b46778cee 0x1ac419186c08e5f 0x19dc34146b18dae 0x21861bc834a8cef)) (q (w 0x186a43cc2d5071d 0x19120fbc68703ee 0x1a6a44bc8d311aa 0x14b43224315862a) (w 0x334062862a8a5b 0x314327452d8a5a 0x31432348a38d1e 0xcc3cd48cb8d0e)))))) (q (q (q (q (q (w 0x17962f2818291ab 0x1962400c2e71001 0x14fc20448d984ce 0xbac0fc440989c2) (w 0x1b7e36f857683f3 0x9a41c9c3930c8d 0x2376199831291b7 0x1aa2027c04f0c91)) (q (w 0x2ac1a646498666 0x1dac1d583930632 0x236c33040ab8f0a 0x8f4063872c869b) (w 0x1a9c355863308a6 0x1dac1bd83790636 0x236e1bc87cc8e5b 0x236c396825f0d0d))) (q (q (w 0xcd430d81f10726 0xd343c2876b0c92 0x69c38740ab8156 0xe4e05883ac869b) (w 0x2ae3c480ab0625 0xc4a396c7bf0f11 0x1cb43c4876b0742 0x1e221d0c76b0156)) (q (w 0x2ac1d083ad0666 0x3f442140ab8ed6 0x36606c83a88743 0x1dac189839f0695) (w 0x2ae3c487850156 0x197a396c3350fe5 0x20bc35d47618ec2 0x12d436b476b8daa)))) (q (q (q (w 0x2dc2fb47858966 0x2041a245f78182 0x168c32643458156 0x1a42068c0d10c42) (w 0x1a2a2d1c6bf018a 0x19423c4c64b018a 0x2ac3ca45a38b46 0x1fce05e86868f7f)) (q (w 0x20ba403c0ab100d 0x1cdc405457b8af6 0x2ac3d88795111e 0x41428b816e8f2b) (w 0x1e2435945178156 0x1f260f387c88f13 0x20ba0fdc3e303f5 0xe2a24bc403092e))) (q (q (w 0x19921c5c4ef0a62 0xf64360480b84b6 0x236e16a86b687b3 0x1932270c0ab09c1) (w 0x14b43468637016e 0x237e0c282788a5b 0x238634f84bd0d51 0x1a4a471c0b50c01)) (q (w 0x78418c463b8c76 0x1f3446e838083c3 0x6e40f0844e8703 0x2ac2f341e18416) (w 0x17f403a88948417 0x179e33f862f0c86 0x1dd22fec0ab0fb9 0x15ec05245418a82))))) (q (q (q (q (w 0xf64362457b8156 0x15062a0875e87b3 0x1f4a070c20301c1 0x2ac2f647dd8182) (w 0x2ac29488708bdb 0x1ed605587b48a53 0x17e2294c04b0a51 0x16ea2fcc62b0196)) (q (w 0x31432a450b8a16 0x2ac3cb48958d86 0x239602488468f2f 0x12fc055854b0de2) (w 0x6dc33086870ed2 0x1124228844f0346 0x112423382590d52 0x7860f086750702))) (q (q (w 0xeb416d85f70bf1 0x14bc28f43818162 0x2ac0514467842e 0x29e05580a68147) (w 0xe72185c0ab0615 0x2ac1cc439d8156 0x29605580a48733 0xd1a054c0ab0151)) (q (w 0x2ac1a143478156 0xe6e055839a8687 0xc3a1cbc0ab072d 0x2ac188430f8156) (w 0xc36055830c8623 0xb121a4c0ab0691 0x2ac16342c58156 0xb0e05582c2858f)))) (q (q (q (w 0x1d12164c0ab0591 0x2ac3a0452f8156 0x17e605587928bef 0x1bc22a5c0ab0a95) (w 0x2ac25846f18156 0x1d0605587b08963 0x17ba381c0ab0e05 0x2ac3dd45ef8156)) (q (w 0x13de05584f68e8b 0x1bd223cc0ab08f1 0x2ac41946f58156 0xf9e05583e68f27) (w 0x1bda3d0c0ab0f41 0x2ac40846f78156 0x1176055845c8f63 0x2522f5c0ab0bd5))) (q (q (w 0x2ac2f140958156 0x165605585948bc7 0xa12391c0ab0e45 0x2ac2ea42858156) (w 0x1dde05587768bab 0x226a2e2c0ab0b89 0x2ac11947bb8156 0x1c9605587248467)) (q (w 0xdba2d9c0ab0b65 0x2ac399436f8156 0x1de605587788e67 0x2302408c0ab104d) (w 0x2ac39848278156 0x20ce05588b28e63 0x1c5244dc0ab1185 0x2ac30847158156))))))) (q (q (q (q (q (q (w 0x133605584cc8c23 0x132121c0ab0485 0x2ac37c404d8156 0x21c605588708df3) (w 0x17923d9c0ab0f65 0x2ac44545e58156 0x207e055881e9117 0x10223d7c0ab0f5d)) (q (w 0xd446c40ab8156 0x22ce2ba830e8813 0x13e127804f0c81 0x93e35584b90d0d) (w 0x6e2292c1050a49 0x230e12c88c184b6 0x1962473c84d049e 0x239c35348e984d6))) (q (q (w 0x23ae047835491cf 0x964476c34b06f6 0x10b41fb48ef84be 0xaa437786ae91e3) (w 0x1dbc12d86408d5f 0x8d41f3858309be 0x190c173848306ce 0x3c325862b0cae)) (q (w 0x14c43b7880a86cf 0x187c026823509de 0x1b400786350d76 0x3a407788e706ce) (w 0x13647780b101ba 0xf9e05186e50a65 0x215414887eb0c71 0x15742b8831105ce)))) (q (q (q (w 0x1bcc1f384ef09e2 0x23bc1b3800f05ce 0x2c406e80e911ce 0x23bc026867886cf) (w 0xd9c12d804e809b 0x3bc06e8301009a 0xd9e189869a809b 0xccc34d43e7809a)) (q (w 0x13612c804d07ce 0x19621f3c029014d 0xcb42ab44f184c6 0xac47443298652) (w 0x14ce3ba88d8865b 0xe6a31cc035058d 0x29a372c2cd06b6 0xe72377c027115e))) (q (q (w 0x16341ce47eb85aa 0x10c2a6480b89da 0x45c0e348af85ee 0x5ac01d80170012) (w 0x146c05380a502da 0x13520e3c1c10dfa 0x5ac01d8009002e 0x144443880a502da)) (q (w 0x1ff2288c03509da 0x71c13e48f3823e 0x9e20e3c54904fe 0x134c07a81e9044a) (w 0x3fc0818131026e 0x152428d816d02d6 0xe5c270858c826f 0x2a21cbc4bd0646))))) (q (q (q (q (w 0x137438148f5806a 0x7d247cc0a911ef 0x12c427085490bc2 0x1d020fac4b90456) (w 0x16241b948fb8e6e 0x23f609c874486e7 0xd22055c4bf0155 0x114c34c48ff8aba)) (q (w 0xe3c39a83e49203 0x240e17387968e6b 0xd22482c5750f51 0x16d41f7490785ce) (w 0x1a1c262869e8b6b 0x1afc26286909213 0x199c262865e9217 0x1aa425f8686921b))) (q (q (w 0x1a942618686921f 0x10043f785729223 0xebc14887e907ca 0x4140d6812c87cb) (w 0x120425f86a8825b 0xe7c12784a70d0e 0x3ea219c4331212 0x6440c9890f10d6)) (q (w 0x24241cf824f0866 0x64e1e086a08323 0x1a6c1a5869d0fd2 0xe7c18d88e70666) (w 0x103c351842d0802 0x243c4848191049e 0x1cd41a5869c8323 0x180401586f30d42)))) (q (q (q (w 0xb6c165831b0d36 0x243c32481910cb2 0x24241cf8687097e 0x239c487402b8d4e) (w 0xac219c43b0323 0x5540a782188057 0x15ce30a8760897f 0x1bcc34e83e50d41)) (q (w 0xac18d86a30d36 0x242448783330d4e 0x1c74484824f10c2 0xae4888433049e) (w 0x1f621f2c1ad03b9 0x10ce17385bf075e 0x35e1bf80d70751 0xb9c30ac02b06cd))) (q (q (w 0x2b41a741918322 0x218434e40ad86f2 0x4b20c8c191049e 0x6444844735875e) (w 0xebc3c085ca8323 0x16d41a145cb8552 0x1a7435082a9075e 0xe941ab83790d46)) (q (w 0x10b62078401085a 0x16d62e382650cf9 0x15fc2b1832d0589 0x181c16585b50692) (w 0x1bcc06b80db074a 0x100415485cb104a 0x242447386f3085a 0x93c01589110322)))))) (q (q (q (q (q (w 0x244420786a30d3a 0x24241278861049e 0xcb61fb86a281af 0xd9c056869d0866) (w 0xb2c24384510d42 0x2b647383a50752 0x1a8434e843306cd 0x10c438e82cb0d46)) (q (w 0x2b4228837911ce 0xac488890901ae 0xf040158487049e 0x11041d7832c815b) (w 0x114435083670522 0x19d2218c3dd0796 0x198413286a3006e 0x9ac13483f70cb2))) (q (q (w 0x79c35084750832 0x2b421883dd0916 0x24440c888e701ae 0x186a056c90f0056) (w 0x180431980ed0e0e 0xaa41a185830dfa 0xd5c48788e705ce 0xa434e824f06fe)) (q (w 0xc4206bc0ad0c8e 0x15742b883490142 0xa442df855f0ac2 0x1bcc30341918552) (w 0xa430182e70322 0xe9416582db0c8e 0x239c056802b01ae 0xfda06bc911121e)))) (q (q (q (w 0xa40c8c609105a 0x10641d282db0c8e 0x64620c819087bb 0x6440cb88ab0d45) (w 0xe8c01a80290cb2 0x93c06b83dd0c8e 0x35e48880ad0056 0xb6c32380290c01)) (q (w 0x244401580d7075a 0xac1b38909015a 0x35c430890881af 0xde448440d7849e) (w 0x104440a4191849e 0x225c05e868c832f 0x1ba1d1c71f0e42 0x824006871900ca))) (q (q (w 0xd2a006c3e303f6 0x38c31640658322 0x13c48680750752 0x29c1c880a50d5a) (w 0xac0fd806501ae 0x243c48880ad0c8e 0x1c9c154890a80df 0xb2416583a50e2e)) (q (w 0x1bc2798563071e 0x35c015824f0522 0x243c48883e300ca 0x243c1e186150d42) (w 0x1be01583130056 0x158c16286af0d39 0x13c16580a709e6 0x127c09382090872))))) (q (q (q (q (w 0x35c40b878d091e 0x2b432381fb07c6 0x19403783130786 0x93c0158911121e) (w 0x24241bf838080df 0x2444015824f0d0e 0x341d140e3815a 0x2b4488802b01aa)) (q (w 0x3603780b1121e 0x3406ac0e30751 0x36015806f0162 0x2c401580d51211) (w 0x191c41e863280df 0x2042f340d586fe 0xb6c32382490af6 0x3541d284ad032e))) (q (q (w 0x1bc06b80ad0056 0x244412784111212 0x10cc35040d587d2 0xb2c091845106ce) (w 0xd5c1d284ad094e 0x2424473802b01aa 0x24441278411121e 0x24441278411065a)) (q (w 0xcb420786a281ab 0xb9c21685ca81c7 0x100437983670d42 0x243c48488e701c6) (w 0x48e127802b1222 0x91c2e480810ce9 0xd9c35080fb0522 0x38c15481230de6)))) (q (q (q (w 0xac12780d50c8e 0x1bc00680d7015a 0x19434e8911121e 0xae2708804801b) (w 0x21ec33e87330cb9 0x1be173831080cb 0x1a3433d85dd0c6d 0x1d2c2f640ad801a)) (q (w 0xd5c1cd40d58886 0x38e05e878e81af 0xb22091c5750621 0x49e2b280a90612) (w 0xc420c8c4450e81 0x65e1a480a90582 0x1c0a0fdc3f30bdd 0xd40524209801a))) (q (q (w 0x93e3b685ee848f 0x100c25a84e10f6d 0x130c0c2802a8703 0x6ce0de81b28747) (w 0xefa1e1c11d0fcd 0x159438141d183a2 0xf7612c800c877f 0x19520fdc2a903f5)) (q (w 0xb9c29343e38bd2 0x1f021f9c6650cd6 0x16c3e5887708ee 0x1d2c2b885830a56) (w 0x1272207c2e70afa 0x2264316442d91f6 0x3c407486410bf6 0x155a218c0b101ba))))))))) (q (q (q (q (q (q (q (q (w 0x16fa219c31d0642 0xb3c2ab4439877e 0xdc422e444185a6 0x22cc3814445896e) (w 0x1992247c291090f 0x8ac216455f9072 0x158622985ea885b 0x1e0a2bec25f0019)) (q (w 0x2dc2ee458384b2 0x16fe00687408b6b 0x19ca127c24f07e9 0x1a022e3c68303de) (w 0x1a322e4c6b70102 0x129420a45cb91a6 0x1ef4258415f82be 0x12960d68744882b))) (q (q (w 0xbca0b4c18502d1 0xbce187831105ea 0x10b424c82ff08c1 0x118627085e10456) (w 0x7ac11388870149 0x82c37e805703d2 0x34258852f0056 0x89426745e784de)) (q (w 0x17a60508891042e 0x152c2f5c3db0e09 0x137c3a885e909ee 0x17a6137800d0962) (w 0x7ac2fdc02f0066 0x9f413f85e7044e 0x9bc00684e10a7e 0x75c106827a8bcf)))) (q (q (q (w 0x9bc00681150236 0x185602587ae8c13 0xb22316c0270e29 0xcdc18b46af806a) (w 0x1c1e01a86588e0b 0x172a06ac3af01a9 0x225c310864d017a 0x1c5639f86bc8b97)) (q (w 0x194432985f10cad 0x1c5e0c2877a8be3 0xc32037c29100dd 0x1a62186c48f0d96) (w 0x1932365c6d9030a 0x23dc1c6471990de 0x1c8625b86568e3f 0x23ca1b7c35d06dd))) (q (q (w 0x7f438d47278542 0x1cfe37986a48e37 0x1d8635284bb0d51 0x139a316c0730c59) (w 0x1cdc10b8345087e 0x20427785310aba 0x1a2a21fc35d071a 0x1a3c34486951002)) (q (w 0x35434a46898d22 0x35600686910d1e 0x1d2234ac04b10e1 0x5b60b7816d030a) (w 0x1dee0ce8203050d 0x1dea026c04d0019 0x12e428640eb81d6 0x1dd626187748a1b))))) (q (q (q (q (w 0x322edc37f0bb5 0x13043f5477b91de 0x150625a85408f03 0x14ca3c6c4b70f65) (w 0x131440f44c38986 0x131626287948a67 0x1e3e137800d04f9 0x158225dc4bb0c21)) (q (w 0x12e421645618966 0x12e6260888a885b 0x190224bc4b5092d 0x1dc23646118ece) (w 0x183c259860c88db 0x1a0c25986848c1b 0x1d9e03688cc8c83 0x23ac1aa80930695))) (q (q (w 0x32439786208127 0x8ac1c587088193 0x1cbe0f7854a8717 0x1dae32b82510ed5) (w 0x252293c0810a4d 0x133204ac06d0f3a 0x1c8432647958096 0x1e7644a86968e43)) (q (w 0x19723d9c6110ca9 0x7bc36b45c78b8e 0x91a3dbc66d0d26 0x2062123c70309ba) (w 0x7bc28647bd83d2 0x1f6640580a48f83 0x13123f3c0350ca5 0xa4418544c58456)))) (q (q (q (w 0xfdc0ad83fe8617 0x8ac0d686da82b7 0x193a10cc2190436 0xb721fbc66900b6) (w 0xb5434042dd81e2 0x56c23484488db7 0x206c0a984ce82b7 0x9f413d811b093a)) (q (w 0x5c0a5842484fb 0x161a224c217042a 0x7f4444449d8576 0x191c471863283fb) (w 0x19ac3b186d28fd3 0xaa416247638d22 0x1d4241862e8fd7 0x1fbe1bf86328907))) (q (q (w 0x1b603684830cf1 0x1a1a093c4dd024d 0x2042241c633016e 0x224c33248058272) (w 0x68c02d872e9017 0x1aa40db844f0cc2 0x3434d86870c8e 0x82409388fe8e5f)) (q (w 0x49e01a82a90b7e 0xdaa40ac1850851 0x205e1cd86e90642 0x207e03b82291021) (w 0x133a412c14507fd 0x7a40f588351152 0x1f9602a87e4905b 0x20f615882b907dd)))))) (q (q (q (q (q (w 0x47e08f81170775 0x19f21ddc2630ef9 0x19aa435c67f075e 0xc8c37a486390c6) (w 0x21ee09c86fe90df 0x1802164c5650591 0xd12444c6870182 0xe5a207c2e7081e)) (q (w 0x2041a4439786ba 0x1c543ad488b85ce 0x19423adc6c10d7e 0x192e327864b1002) (w 0x19ec36087bb0d89 0x12f425b88ce9127 0x107c2164895801a 0xe0a20fc80708ba))) (q (q (w 0xe0e2fe87bf08ee 0x1c2c37f802d1101 0x145c1d944778272 0x133c07a84ff005a) (w 0x21f423b817b0302 0x174c230402d8272 0x1e4c40c843d02f7 0x1db4201822f07e2)) (q (w 0xe0425884df0baa 0x20640bd41818456 0x165404d81d882f7 0x15240f481a50a1a) (w 0x118611584b10a56 0x60421e85d1084d 0x1d1c11783f10f26 0x12c426f85d50eda)))) (q (q (q (w 0xadc115838105fe 0x1f0a21ec403085a 0x7ac15b843d0542 0x1d1c29e85c5084e) (w 0xbfc25885490baa 0x100c216822b0702 0x15941f682c2856f 0xb1c001830e887b)) (q (w 0xcf402182ef09a6 0xa8c21e84470f3e 0x15d42b28557053a 0x1d5c2ea876d0e06) (w 0xbfc20c87850e82 0x100c216822b0702 0xc3e2b78683027a 0xa243fd83af0ff9))) (q (q (w 0x17543b68423061e 0x100c0bd8819085a 0x3d434184190f0a 0x1e82144c18b0312) (w 0x6b43b782890882 0xadc0c0881902f6 0x10643c284b109be 0x10b4115838105fe)) (q (w 0x5ee34186d30806 0x60632d826b0ca9 0x137c0bd822f08c2 0x1a0c20c87850962) (w 0x28c01283da82f7 0x7c42944025814e 0xd8416f85de8147 0x5bc07f87f4845f))))) (q (q (q (q (w 0xd9411682310ee2 0x15ec04a87730e56 0x22ec01a84ef09e6 0x12b204ac0770272) (w 0x155a116c2490822 0x1efc37a835905a2 0x1c0c2c986e50652 0x13dc01f83488463)) (q (w 0xfe381858100f6 0x13b42c680d70695 0x35e1aa8071014a 0x65a144c2d50889) (w 0x152a0cbc2e900a6 0x3427b85fd041e 0x15bc179430f84de 0xca61bd83a885e7))) (q (q (w 0x2a21b2c26b0c8d 0xb9422344238102 0x16ec26383e10352 0x107420687f50b72) (w 0x540038153023a 0x20ec0b785b3053a 0x17bc2d384b10a36 0x93c15a87410eae)) (q (w 0xefc2914153875e 0xad646b83188353 0x1432172c37f0751 0xf9a1dfc22b0f92) (w 0x10043b843e18fc2 0x15fc111876d0952 0x4e4154882f0e46 0xd641ad84d087cf)))) (q (q (q (w 0xd6e3c1862286b3 0x210a206c84d0d4d 0x8ca21ec1ad108a 0x6ac01642338272) (w 0x146c3b681ad034a 0xb625885ef0466 0x18920d2c44f0d4d 0x12f42608627001e)) (q (w 0x11063eb84a48357 0x188425b81ab0c51 0x73610081cc8357 0x22521cec4bd0739) (w 0x81400644458982 0x113e3518139040b 0x118635584b30d51 0x11de30784b50c15))) (q (q (w 0x96c33884b50cd9 0x12d435244bd801a 0x12d432944f38d56 0x12dc36744b58cae) (w 0x12cc31344ff8d7a 0x340a380ef0c52 0x183c25b86048a47 0x6ae0d5800c8a53)) (q (w 0x15e2222c4450d7d 0x19c22b7c6ff0dc2 0x3412d8667096e 0x15fe3c3856e8af7) (w 0x1a822ddc00f11c1 0x3f408285c58792 0x96c12c81ba81fb 0x12cc33741bb801a))))))) (q (q (q (q (q (q (w 0x1bbc02585d18ce2 0x13429183e30c1a 0x3412d80b101ba 0x1816025861a8bab) (w 0x5ac28a84d903b2 0x2d4316460f804e 0x189e460800c816b 0x1892316c8c30019)) (q (w 0x183c01381870e62 0x10c412c865c830f 0x1742218c00d04b6 0x183429180270e62) (w 0x374058825b07c6 0x11da307c00d01e2 0x13425e84b5030e 0x3bc06e80f10c1e))) (q (q (w 0xeb20c3c0b1001a 0x340268287090a 0x11dc01a83e288ef 0x12d223bc73b086e) (w 0x174223bc477006a 0x1c82242c00d04b6 0x12dc34244b5806a 0x227410d44bd8cf6)) (q (w 0x86e28d852b09be 0x16dc41d874d07e1 0x12f40d6821b0b52 0x3435383af04b2) (w 0x15f43908445089e 0x964313857b020a 0x12dc31b421b801a 0x12c2fb44b78c7e)))) (q (q (q (w 0x1a9a068c1ab01a2 0x73422884690e6a 0x2d425b80d1008e 0x3ec01383dd097a) (w 0x67c0d0819b0a52 0x34082821b02ea 0x51c22281bb089e 0x11e2be87210af6)) (q (w 0x20ea05ac2830019 0x189c42e86a70796 0x169405a800d04b2 0x11c25a816f0a2a) (w 0x15f437984ff020a 0x113c2bd8445028e 0x4140138794808f 0x374242860d07c6))) (q (q (w 0x34058804d0a46 0x1a9c0e5844a816b 0x144c2988215035a 0xf8c082802702de) (w 0x113c242860d0c82 0x20ea068c2230376 0x6b428a867f0b4a 0x113c082852502de)) (q (w 0xccc0278661109e 0x10ec40988ad0916 0x21741e580d111ce 0x3412d825f0502) (w 0x13e0068259008e 0x13c068c6f30d41 0x12c392404f88c2 0x18fc1f1802700e6))))) (q (q (q (q (w 0x34074852301ba 0x57c4464027890a 0xb6c00680f10756 0x1b52027c047009e) (w 0x17d40d684b3101a 0x376242844f0c82 0x7c06e88b50039 0x61c3a8820f037a)) (q (w 0x12cc0f880270c7e 0x13bc29887730bea 0x12c26680a70206 0x19041f1817902fe) (w 0x175430680b5090a 0x3a4078804d0a46 0x96420c844f0162 0x97c027804708ee))) (q (q (w 0x12c30b401d801a 0x7e42181db0c86 0x7c33588630abd 0x144c28a877309b2) (w 0x113c006825b02de 0x21cc006401f91ce 0x13608286a0804f 0x1dec379801f004e)) (q (w 0xa1c0f38461040e 0x96412f8477003a 0x76023800d009e 0x1224228812d0ce9) (w 0x3ec473800d0402 0xebc2b783cb07ba 0x9c35180d111ce 0x740ba819b033e)))) (q (q (q (w 0x76230844f001a 0x6b441d84c90429 0xb9c2c08344803f 0xfc2023c7c70a6a) (w 0x4141d7816f0b62 0x342dd801c809f 0x34612f8646816b 0x191a01cc0390039)) (q (w 0x19d434e8633012a 0x3a433086a30696 0x964143825f0162 0x3412d84ab0392) (w 0x7405a84910832 0x19d403b83e681bb 0x1a8c34e863304b2 0x127c074c01d001a))) (q (q (w 0x3741ab837906fe 0xe601c80b5003a 0x4441e2804f0d41 0x3412d86610d46) (w 0x213c353844f02c6 0x10bc316825f0802 0xe600680390342 0x13e00681a11119)) (q (w 0x1a8c34e87e90129 0xdfc33087ef0c8e 0x96c12f84ad06f2 0x742488419001a) (w 0x81405a8039009e 0xe6006801d02c2 0xd5c1bc84a301d1 0x7412a80b5001e)))))) (q (q (q (q (q (w 0xaa4236404f801a 0x1a8c34e86750c66 0x91411184a70802 0x13c006801d04aa) (w 0x96c0dc87ec812b 0x254250800d001e 0x13c006801d048a 0x186c34a8430812b)) (q (w 0x2c40b7851909ba 0x25206ec00d01de 0x28a027c04f0696 0x186c2e280bb020a) (w 0x10dc16d86a90c02 0x48414382030256 0x256006819f001e 0x13c04a80fd01b9))) (q (q (w 0x7405a80350072 0x15f43238027089e 0x1a94260869e803b 0x79c228857e8073) (w 0xfc420d8037025a 0xebc2b785130ee6 0xe201bc4750dfe 0xccc1b34039803a)) (q (w 0x6b434e80470d36 0xd5c1bc86750c8e 0x11e006825f04b2 0x12b420081130325) (w 0x11c255848108a2 0x3412c88c10d4e 0x3412c86750072 0xea416e83a4809f)))) (q (q (q (w 0x1a9c023804f001a 0x3412c80391182 0xe601386a3003a 0x41401b8421003d) (w 0x1a9435186750d42 0x914111801d089e 0x1df4013800d0072 0x7e0b1800d04b6)) (q (w 0x6ec00f844d0d4d 0x1a6a00fc01d0ec2 0x12402d80278632 0x7400f84f2806f) (w 0x58c2c1800c803b 0xd4211401d803a 0x4f415683f4803f 0x3400e80208073))) (q (q (w 0x1f7a00ec48f001b 0x13842ca87970bc2 0xce41d64047801a 0x2561808366809f) (w 0x1be2051c4830c8d 0xf4c169842b04ee 0x2d600684e10b82 0x237a05dc00d048d)) (q (w 0x114c3d840dd801a 0x17ca074c00d05ce 0xaac1a440ef8102 0x1ec0cb40f180fe) (w 0x44e3f182c481fb 0x1122090c0350c72 0x46e08d81ad03d2 0x12940d681670829))))) (q (q (q (q (w 0xd4323412b801a 0x51e0da86a6825b 0x9fa0afc43b08dd 0x3413c4161801a) (w 0x5fe006839882f3 0x11fa0c3c00d08f9 0x3423d4193801a 0x66e0068428832f)) (q (w 0x12620cfc00d084d 0x341cd41ab801a 0x6ee006849a836b 0x10aa0e4c00d04f5) (w 0x3429741cb801a 0x7c600687be839b 0x152a100c7cd0d4d 0x342cc4203801a))) (q (q (w 0x79600681e4840b 0x1bc2103c00d09c1 0x34258420f801a 0x91600685ec8437) (w 0x1c0a123c00d0e81 0x342f74279801a 0x9fe00685de84f7 0x1d12140c00d08c5)) (q (w 0x3427b4283801a 0xb4e0068470855b 0x1bd20dcc1b90d4d 0x10ec07b42dd801a) (w 0xe6600686f681ef 0x1a9a1cdc00d0f61 0x11cc35343a58e26 0xf4e006845c878b)))) (q (q (q (w 0x215a1c3c00d070d 0x10ec43a43dd8876 0xf9e006859487c7 0x1dda1fac00d10a1) (w 0x341054415801a 0x106e23586a68417 0x16ca079c00d01e5 0x340c14421801a)) (q (w 0x108e00687328307 0x1de2213c00d0fb5 0x344084429801a 0x10be006889a8857) (w 0x662121c00d0485 0x3437c41998876 0x10de00685e48863 0x1a9a222c00d0f5d))) (q (q (w 0x3428b41e183c2 0x112e00687968893 0x71a226c00d0dc9 0x3448141c7801a) (w 0xae006802a889f 0x19209bc00d026d 0x342da4065801a 0x118600684a488bb)) (q (w 0x1772231c00d0c29 0x341274469801a 0x7ee00681fa849f 0xc3221cc00d0871) (w 0x23e2186c00d0876 0x34243446b801a 0xdbe006836e88db 0x352237c43b0d11)))))))) (q (q (q (q (q (q (q (w 0x6dc35340d58876 0x6460068190836f 0x207a238c00d0fb1 0x342fe4473801a) (w 0x11ee00688fc88ef 0x1c7a10cc43b0431 0x1cbc353443b801a 0x11fe006881688fb)) (q (w 0x1a9a13ec00d04f9 0x343b1438b8716 0x56e0ad86a68903 0x107a242c00d1009) (w 0x3415b441f801a 0xe0e0068382856f 0x2052118c00d0461 0x341174487801a))) (q (q (w 0x35e00680d6845f 0x21ba01fc00d007d 0x340a94489801a 0x6a600681a882a7) (w 0x8ca1dfc00d077d 0x340164233801a 0x360068440805b 0x1a32220c63b0d01)) (q (w 0x1f1c348448b9126 0x123e34586450ce6 0x11da24cc3af1071 0xebc442449b83da) (w 0xc8c35c449f84f6 0xe6433e44a18d66 0x1c9c0cf44a38cfe 0x15e432e44a58336)))) (q (q (q (w 0x352253c67f0cfa 0x197a255c65f035a 0x173c23244b18af2 0x1a3c25886908967) (w 0x1a0425c867a8963 0x12de0d68202896b 0x2a225ec1ad08f5 0x12740d544c18066)) (q (w 0x91224ec4530a3e 0x133641084c98ae2 0x1fc0528015120d 0x7c414c8359098e) (w 0x13340298059050a 0xa6613c858109ba 0x13360bc82070a7d 0x852270c35d07a5))) (q (q (w 0x87c1aa44ef8302 0x87e0e781a50372 0x10bc279c07106a9 0x1ca411182490cea) (w 0x1f3c3fc44f7843e 0xa2c27e856b0b56 0x1db41cd883d05ea 0x7c414f85a50e96)) (q (w 0xf4c122827b075e 0x1a1c34f86a1019a 0x106439f832d0c66 0xd5c27b845108ea) (w 0xdf41bc84110676 0x10ba066c21f0332 0x88c33a835300e2 0x87c1168411095a))))) (q (q (q (q (w 0x10f40bc40cd819a 0x152432c865b03de 0x6b426f82150a56 0x21dc04d836482f3) (w 0xf74111842f08ee 0x87c10d852b019a 0x22f40398180845b 0x8540bc822d03de)) (q (w 0x73c10d842f09be 0xf7412b82490446 0x5e610f81ad019a 0x9ac3238073085d) (w 0x18c434884150cb2 0x88c0cc81ad02f2 0x87c06683dd04ae 0x3341ee82490cea))) (q (q (w 0xf740ac83fd043e 0x336208821f019a 0x56607c824907c5 0x120c0bcc3650cb1) (w 0xcb41118257082a 0xd5c13f41818822 0xb9c0d68181095e 0x1a74196867502be)) (q (w 0x66434d80cd01f2 0x1a7a0acc41102b2 0x9142ec81870646 0x6e20afc4510d36) (w 0x9940dc418184b2 0x57c3ce421f839e 0x60420884a9043e 0x18020afc1cf02b2)))) (q (q (q (w 0x1a1c3f780cb8196 0xc6c107421f85b6 0x57c354821f075a 0x12b425484510302) (w 0x5640588411039e 0x57c12481b882bf 0x12120acc1cf02b2 0xcb4319867500ee)) (q (w 0x14b413586590d3a 0x95c12482230822 0xb6c065407784a6 0x1dc21a86870c66) (w 0x104412b825302ba 0x6640dc4077819a 0x78425640cb84b2 0x56403b841107ba))) (q (q (w 0x32c3b44077819a 0x186a03bc077039e 0x32e3438633018e 0x33630e88430c85) (w 0x173c2d781d108c9 0x7a40f584fb09ae 0x5760be88b882b3 0x7220afc229085d)) (q (w 0x6060f781970a86 0x75a0ccc58d0369 0x1a7a0e8c1d91106 0x2e431941d99196) (w 0x87e32380b98d3e 0x3ac14381ff01f5 0x30c30041ff8342 0x2c40ff822d8d3e)))))) (q (q (q (q (q (w 0x3c03b821f04aa 0x186a007c25b0cc2 0x764007869f017e 0x4ac235400f8c8e) (w 0x20412e865900ef 0xdf42e586b30cf6 0x186a095c09906fe 0x26406487ef0166)) (q (w 0x2fc12c812a8167 0x172c12d86610096 0x32604c80b306fe 0x137c0d687c706b5) (w 0x86c12c86170c3e 0x97432c837d0cc2 0x2641bf85cb04b6 0x86a059c0c90166))) (q (q (w 0x2cc06840c98a56 0x7fe13a843c8257 0x186c34380d30d3d 0x97c065837f0256) (w 0xd9a059c0b30c8e 0x1d41ab839f089e 0x4ae3f783790d3a 0x1a6c12c840f0ce9)) (q (w 0xeb419c83350d52 0x96c330869d0256 0x1fbc32380b70d0e 0x2cc1ab80b106f2) (w 0x4ae08181dc8167 0xe6a059c0b3043d 0xee2124c2e105fe 0x1e6a129c2a1051e)))) (q (q (q (w 0x89c45242578642 0xa2e45f86c284ff 0x102a147c1ef0391 0x127a170c3b10a16) (w 0x1eec46c42f58806 0xcb61bd834a85ff 0x39c194408f811e 0x1a041d1867281cf)) (q (w 0x48e09182788653 0xe8a116c22d0c8d 0xd4e32986450f66 0x1512089c113058d) (w 0x46e115850d0236 0x20a2163c5a704f5 0x55c455435b829a 0x436086841b07f2))) (q (q (w 0x3e40a383a5021d 0x43e18d83be81f3 0x1df41e4817107fd 0x496092815a828f) (w 0x77c08680f90789 0x49437d88f103c6 0xffc0a383c10792 0xbc03f80a481f3)) (q (w 0x193402582ac821b 0x115c1e141258c42 0x6d20a3c193030e 0x1fcc30d4157859a) (w 0x1f04340415b8c8e 0x1b64349866d0dae 0x1dd43db8476830f 0x15320c9c2070a7e))))) (q (q (q (q (w 0xd0c1a4801108f2 0xc9418f879b07ea 0xc8c1ce41df85ce 0x434448835883c7) (w 0x7c426e82d10687 0x6a21cec27905ba 0x6a61ca83590536 0xe56349844108ed)) (q (w 0xf9a1cfc0bb0cb1 0x1a04156839503a6 0xafc16e43958882 0x41c26942bf88da) (w 0x16c3dc81dd1082 0xefe21388d8874b 0xb34148847907a5 0x135428484330212))) (q (q (w 0x1f401982bf09a6 0x159421382ad039a 0x88c10a43c184f2 0x4dc13b81fe878b) (w 0x2bc13580230cb2 0xcf418540af8162 0x9e42b2811283ff 0xd5c22741138596)) (q (w 0xaa43f8883887bb 0xe7e133839e87c7 0x1d9a1fac3df0685 0x26403643f98122) (w 0x846108816a80db 0x1f0436943fd8f1e 0x1b5433586910cfe 0x66627681988817)))) (q (q (q (w 0x732163c2c71075 0x13e404442bf857e 0x85a207c06f0522 0xab200bc215002e) (w 0x5620e9c3e703a6 0xebc11385a70e96 0x82c13d82450056 0x85e36887b5100e)) (q (w 0x10ec11380130849 0x7ac0d683e708c2 0x18242f4441183d2 0x10ec29f852b027a) (w 0x85c103821b08c2 0x190a10bc6d10d92 0x1a6220dc673018a 0x852212c657018a))) (q (q (w 0x136426f887704e6 0x10d60d682450436 0x5220b8c1710791 0x5c60b881498f06) (w 0xeec0b8444184c2 0xb5406b41718882 0xc4c19a806281af 0x110634d83bb8632)) (q (w 0x4b2236c153093d 0x198432c844904ca 0x5240b886a1025e 0x13f42b382d8890b) (w 0x5241308484895f 0xd740cc838c8293 0xc8418e879a8333 0xb4c17380fd03ca))))))) (q (q (q (q (q (q (w 0x16042ba84dd0522 0x99c33041e584f2 0x19d40408461090b 0x1db424c86a3028a) (w 0x1a840a4812f04f6 0x11020a2c69d02e2 0x110604c81cf00b6 0xae414f87910245)) (q (w 0x7ec21c8291003a 0x20941dd86a30d36 0x2840408675036e 0x5c43508149025e) (w 0x7ee01780330132 0xa0c0d1c1a30349 0x110433081b70cea 0x1a7409781fb055a))) (q (q (w 0x1a404b41fb828a 0xc4c18c8221043a 0x72034c1e1034a 0x1a434d805b0866) (w 0x1354118861b01be 0xaa43d2803f0c66 0x6dc41286610d46 0x9e42c9844d0b02)) (q (w 0x1a740b886a10292 0xe74423869a80d3 0x429081b1103a 0x10ac024803d037a) (w 0x19d404084450506 0x4bc13c84dd00d2 0x5140fd869f0d3a 0xa4019802f0c02)))) (q (q (q (w 0x522034c14906ca 0x11840dc409784d6 0x99c13186610cea 0x1a404b8647013a) (w 0x762034c149025e 0x23e12e8355011e 0x98c0a440df84c6 0x1c42b68484828b)) (q (w 0x1a432380df06aa 0x69613c84dd0292 0xd5c15688e503e1 0x1a6c1aa834b00e2) (w 0x1a432380df034a 0x23b434f40df8292 0x9ac034814501be 0xdf447540698292))) (q (q (w 0x23c05240df8696 0x9e426e835500e2 0x25c0a4864700d2 0x9e2047c14904c6) (w 0x191a04bc2910592 0x97413586870e12 0x51433a827909ba 0x524047869d00d2)) (q (w 0x10ac0408364834b 0xb6c12141b18456 0x1804139831b0672 0x30421583a90756) (w 0xe3404080b102b6 0x19d413c84dd0c8e 0x1aac1bf826b0d0e 0x1a1c23986330362))))) (q (q (q (q (w 0x1a7c0a2825d0cea 0x1a4047869d034a 0x1a609781710292 0x1e040e082a311e5) (w 0x14fc2c6878f02c2 0x13742c983f4811f 0xb8c195854c828b 0x5fc0da82b1002a)) (q (w 0x164c05285ff10fe 0x561af84dd0b02 0x2aa0a4c3c3032d 0xacc1e940ab86ae) (w 0x9e42b282cd058a 0x29401982ec82e3 0x66c0aa808e82ff 0x20433941978396))) (q (q (w 0xd0c0bf419b8d16 0x131c1ac417f855a 0xb0c16280070536 0x696086807b067e) (w 0x13420d8c35d0ac1 0x434448839d064e 0x5fa0dbc27909ba 0x9e42c084dd05a2)) (q (w 0x89c08a818c82ff 0xa3c3da870f044a 0x186c05f80d0837b 0x7860f083aa817f) (w 0x96c1dd80bf0d3d 0xcd418940bf84be 0x1a8a10ec0bf03f7 0x9640dc8783058e)))) (q (q (q (w 0x1a841e6810504b6 0x1a9432c8111078e 0xa1c0d081950252 0x1aa412d80fb049a) (w 0xd9c03580e5066e 0x119a035c3190602 0x6b434e835d0102 0x19d404981b90d56)) (q (w 0x3ac070822304aa 0xcdc354806b033a 0xc04323869f06ce 0x198405f821d04b6) (w 0x87410f80b104b6 0x1ae12f821d045a 0x19ea049c8a30d79 0x1ac0ec40bf8836))) (q (q (w 0x39621286c481c3 0x180430d833501cd 0x1a1c32380c1017a 0x1ac05180e100d6) (w 0x1843c580ca81c3 0x6e2030c06b0632 0x19d4319866102be 0x1c404582690d0e)) (q (w 0xad2030c06b00c2 0x1ac34f868701a6 0x18607080610117 0x180439680cf0c35) (w 0x32e045806b0d0e 0x782067c22b0bc5 0x176c35540d38162 0x15cc06385f90c66)))))) (q (q (q (q (q (w 0x34c13486870d52 0x1ac1c9831b0666 0x1a82063c72d0c36 0x1a940fb84bb0df6) (w 0xc4c18d83330c92 0x1ac39680c705b6 0x186065808b00c2 0x56a045c17b0db9)) (q (w 0x31e030806b03f6 0x12da065c8890c8d 0x762069c42f04e6 0x1860358061018e) (w 0x6c40d5822b0d19 0xcd40ec40c788a6 0x1ac0ad806b012a 0x6e2030c06104ca))) (q (q (w 0x12446b81ed096e 0x97c34386610632 0x1ae13282690cea 0xe0c40d82d105f9) (w 0x13842c584e7008e 0x1cdc214822b06ba 0x11e103853f048e 0x86a04ac8470971)) (q (w 0xab2070c185038e 0x6da075c31b0fc2 0x81c2c68445089a 0x446213802081f7) (w 0x10c2094c0331061 0xe620afc2dd0f46 0x7c2003c005000e 0x89c3c740ab8156)))) (q (q (q (w 0x6561be863682f7 0x219426a885304a5 0x1f4414c8904833b 0x6c639c849a8343) (w 0xbc0528019012d 0x11e4168830b03f2 0x16437e85710ac6 0x91413d81f105ba)) (q (w 0x786148801d0436 0x4240f8c4d30a11 0x7ee37386b283ef 0xffa10ec05b07c9) (w 0x14cc329406980d2 0x87e32286550f66 0x8860f084b90d91 0x14c4103853f0235))) (q (q (w 0x2074342411b848e 0x46a116c6bb0ce2 0xf741d342318f76 0x1ea4091831b0136) (w 0xb9c13c85750162 0x9362b683f28487 0x74212ac05b0cc1 0x22ec46c425f8a02)) (q (w 0xf4c15e834684c7 0xc9c019854c84d7 0x5d40db815f039a 0x171c341802b07be) (w 0x20403d880b089a 0x4342c981fb0336 0x6a2141c27909ba 0x1b4c14cc39d1122))))) (q (q (q (q (w 0x9e426e810d0cde 0xf7c0db86608537 0x164c226826b0536 0xab413c84dd014a) (w 0x199c0d681bc836f 0x6dc346867b0d86 0x106414187d30e3a 0x9e426e85bf0aba)) (q (w 0x58c10d852b0a92 0x8ec0a441b784ce 0x114c0f9802b07be 0x9442e38683051e) (w 0x7ec0cd80811016 0x86c2a482790b26 0x19c20a4c2070bae 0x9ac145835d028a))) (q (q (w 0x9e426e80a5055a 0x199c3e086c4828b 0x514346867b0d86 0x10641db81b70292) (w 0x86c2a485bf0aba 0xc6c1f0414584ce 0x12dc0de81470d5a 0xf7c0d6828f02a2)) (q (w 0x1ae433285e703de 0x51435986790d16 0x137420c83b704ce 0x14ac2a482790b26) (w 0x58c10385d70436 0x3a425f82e0828b 0xa9438e80e5018e 0x20429383490b46)))) (q (q (q (w 0x1e2405f879d05ce 0xedc0a280610d36 0x1cdc2ae85310832 0x19d2063c0990b7e) (w 0xd413c84dd071a 0x3920a2c0c70cb2 0xec4074839b0eca 0xd5c2d184d50b42)) (q (w 0xd1429380f100b2 0x1e7417380fd003e 0x514030869b017e 0x2642df855d076e) (w 0x196413c857509ba 0x60408540f1818e 0x141c1eb8455044a 0x132c2d78557106a))) (q (q (w 0x5f400484d5098e 0xabc00586ae8217 0x84c453855309a6 0x5dc085875902de) (w 0xff403e807902fa 0xf7c0b880bb10e2 0x1e2433c868b0d72 0x196401a80f10d66)) (q (w 0x164c2a4851b018e 0x86c3ab84dd0aca 0xedc04c85bf04f2 0x99c0dc400b8832) (w 0x19d2078c00b018f 0x137407886591176 0x26400740f184f2 0x1e9c15e8396801f)))))))))) (q (q (q (q (q (w 0x133440781da8217 0x1a3427a84cb0456 0x11ac260802f0216 0x14ac040866100b6) (w 0x16fc2ae80fd0436 0x1e7413c857509ba 0x99c030869b0132 0x2192085c3b702c6)) (q (w 0xd743d3844b070a 0x9e42c985bf0aba 0x3ba0a2c0610d36 0x1640a2868d0346) (w 0x3940858659003e 0x9e429884dd001e 0x2fc3ce80810b7e 0x26407880610d36))) (q (q (w 0x9a005c69d0016 0x99c040871d049a 0x157426e86590092 0x11142df82790176) (w 0x1dba007c6750102 0x1a5c33786dd0456 0x19843e086aa803f 0x7c34382070a7e)) (q (w 0x2ec298865904ce 0x19d4040800f0b7e 0xd5c18d8388801f 0xeac1d6855d0aea) (w 0x222416d85bf04f2 0x3c05880610d36 0x954178400f8016 0xfc17b80010ad6)))) (q (q (q (w 0x7e1548527105e 0x19d445d80c70cb1 0x9e007827909ba 0x8ac04081a307cd) (w 0xdfc34386750d56 0x222405182db0756 0x26400780270162 0x1a12005c69d0016)) (q (w 0x3e34185c70bf2 0x23140f182a1028d 0x1ae40f786b30942 0x31e040839e804f) (w 0x3be07d832b0739 0x2362078c0490629 0xe7c1df80a101c2 0x98a07dc00b0d02))) (q (q (w 0x42e261853f09da 0x1a9207dc0c701f5 0xe841e441458016 0x86c29586610ed2) (w 0x51e34e80fb0cea 0xec4074824906ed 0x131c26a85850b42 0x86c37e88f481d3)) (q (w 0x1c2c00d80e88293 0x27c02c805302d6 0x99c32c81850292 0x16041a482b30d52) (w 0x86c13c844f0a36 0x20417380b7018a 0x18434d81450cea 0x3a634e83b7028e))))) (q (q (q (w 0x16c33a808101a5 0x12da0a2c0610d36 0x51433c86b903de 0x1a6c074866100b6) (w 0x3a6343814700c2 0xe7c33680ef0889 0x1b5c35b86810d82 0xb92077c00b0b92)) (q (w 0x182c34d80ed066a 0x16c3028395030e 0x111433685490052 0x3bc1cf821b0876) (w 0x2c34085c90d6e 0xb5404781ca8017 0x23e07d869c8053 0x80c0e8805703e1))) (q (q (w 0x6240c5803f0366 0x1ed414788270552 0x1a0c32e85c70cfe 0x1bf4086852b0a92) (w 0x7c35140ef8436 0x20421d84450066 0x86c37e810d01de 0x23c34e82790b02)) (w 0x3a41db800b01f2 0x17 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(3,517972787932028935),(5,614088082995276570709568258079),(6,8117553743976475320362),(7,623996740285035259456425492538),(10,4783674560860028456538367714326193956242735110),(11,1414163272303001611),(14,56630755123222),(16,1581102),(18,117578587760862821385158673),(19,2305136713789156526455048811058514265880364059068893331488),(20,68462706006797076615730131380839219232),(21,35737886392352),(22,37783101309035419481268255),(27,3691241495),(28,1630361895557357579),(31,409868250168680467),(35,37782510941170765540884506),(38,126447528566823),(39,1121520016233332889),(48,1761313),(50,747786514375157185341655736334),(52,235),(53,1761439),(54,981886983817388059),(55,12618090917005437362198),(59,34758794277445106609111062),(65,1824007880823758854),(66,36270136028414079079350296),(68,27202970903268690162237455),(69,623996741834561727563032961079),(73,8486511185786645037089),(74,968356390840836128),(75,56630687907854),(81,105563720744993),(82,1288047087694594062),(83,1288047087694561294),(84,1288046537603203086),(85,76469022639588679740751904),(86,792349332072929274772731658272),(87,4828538781645542729975934756331812396978151442),(89,9335047883686570516513),(90,4464621020979015458849),(92,123155771564063),(93,25840670990362),(95,8265006138415519318049),(99,824208763547549727),(100,311),(101,105563720646689),(102,767579045237236939775961128998),(103,4612231017210392879163),(104,1581086),(105,34759015656392787813941270),(106,70730646814484620961644594),(107,8080182864371138158606),(108,1013430876934234265),(109,1085491220019667089),(110,11806425149670160793647),(111,139102919278750),(112,4169256920474808737806),(113,10551929459065653248025),(114,9298167925029865488417),(115,1013430327178403985),(116,74961924193759347010854943),(117,968322850299830298),(120,14496219159),(121,111234457600773039487164461),(122,222104838832168),(123,9298280541413661409395),(124,15772475506),(126,104584702257691367991140371),(133,453120209890453482267490910239),(134,1288079523354763275),(135,7708108006273021775885082789634080),(136,106105019818006),(137,7711148898211076390926),(141,309519770349661499355042267168),(143,1612345298024603689),(144,826971452515142071624120131602),(145,47834259308566),(146,67705675754146449611554842),(147,58032387354609372230836250),(148,1842004685268148239),(149,11437229051170372370439),(150,10603585551),(155,1072075721242671580855396352014),(157,32340684347767820887670790),(164,25840603840534),(169,2515303550009019421672902249234470),(171,1585320401323008032),(172,4126125166683064173642484422395012804478689324),(173,105563720712225),(174,487304290122605574295806762269036482232358),(175,72844274430684240670031904),(176,1441187618644951072),(180,11142342363015744405542),(182,747788327911460495553596801038),(184,53331481591822),(185,792729751214448679),(188,376862),(189,11806208973588706730016),(191,284755528844435361207958102042),(193,11806208971939372072977),(198,33851841631294956146851856),(200,63779392602162),(201,614090802119094909275252056096),(202,9335061429124296605724),(203,560846487607681651636061303835176284323872),(204,309514329630138465305336471566),(205,8043645209524696244251),(206,3991988576910657747944928656694332966159073286),(207,1657386792527921200),(208,2454456317570696588201617155948575),(210,55501069833355360575853292903901421595),(212,14315155339691296514137),(213,1711436585663037500),(216,2535541388934262096717694361665561),(218,1585320401323032608),(220,12483739762),(221,1711436585662906428),(227,130868618266211813188427790),(228,1441187618913452064),(229,1657386792259289136),(230,17594266599438),(233,18136064266755552825303066),(236,123158188507169),(239,57495885442121480643095490468843241478),(240,34760417780097321145729055),(242,34760417780098970413162502),(250,37783396483980339681173563),(251,30829305680793252013359110),(252,34759827421229969580310534),(253,8265123232001669980187),(254,1121530462734835865),(255,103366958025214777635823691),(256,16913465458),(257,30790016974870),(258,396364600662482975),(259,413),(260,3506368),(261,35738154827808),(263,66528238829624),(264,91276150149420264703877134),(267,179610698221409561374890615317449401709117292385878022),(268,777502511240898437642916806682),(269,432),(270,93695994163116321102151711),(271,5030631850959625915637973905571870),(272,594280736334798407630527397919),(278,5801393134317497750423480742182943),(279,563008783401017429),(280,309519770608100567270501572640),(281,37782879731931553494065183),(287,37478951172067865624117276),(289,557135886064202096774431907871),(290,420),(291,416),(295,58830449360938),(296,9298140900131283918875),(297,13208332681419567013961),(299,240187873967672310616557764614),(303,6287799533827022899667315317899304),(309,104575662479396918909943823),(316,428),(317,424),(318,960756330244797690802749276192),(319,4125806661722910743014262085153365794906062888),(320,931043344219167655751412547668),(322,544988887132012576),(324,563012082338103325),(327,11806461178467179749408),(332,2170458016069232960312803540000778),(342,17594266632214),(347,2535598340221989594370845293576240),(351,3579064714897765163030),(355,517972787999858726),(361,517970588104065111),(366,53332220182560),(370,1139534415279685789),(377,1010262439420710375717817466898),(378,4612203994514123972650),(383,6752071343057886732320),(389,1540287703315832914),(390,103371644061172647422779414),(391,19647221536770239666315286),(392,1540278906820018198),(394,14496743510),(404,72542633564303475236790304),(406,15101288605),(408,36271058496239748084465688),(419,1558296054712582170),(420,1558295504352788506),(422,93696215650149293718151206),(424,139102919041178),(425,614090802119094960401670209566),(429,32038784983802034270830602),(435,1769558),(436,1837537373954220104),(437,1837521980522823709),(439,37782510941182860168790047),(441,123313975794438577060413468),(448,563013732679901244),(451,29319845686869884500394006),(453,309519467786282299260091490318),(455,1504258906229702670),(456,10551929453568162258958),(460,517972787932479526),(461,63779392733266),(462,29319808829423178551123991),(463,100607461679130),(465,508942495779250208),(466,51509958133631061579194132508788801546),(477,123709488021662),(478,13208413754460270542886),(480,1967609150954179441790372647452690),(481,33853797224871843798065196),(482,1414234190802993194),(489,53332488618016),(492,9298240005718076661856),(493,1751932692720738310),(497,901329760961728956335557140556),(499,32989308665882),(507,8486322015906839584791),(508,981886975428763675),(510,6491118808599484406086204083363854),(515,1657393389933232205),(516,12281176079),(517,6490995069910369124448569723273248),(518,16980582514),(519,56826829551951517878063400108383453199),(520,156547502900436067299636418740552481366042),(521,1139544862251368668),(522,481918149437308975),(523,16913400043),(527,37783101264017565820608544),(528,26391433527334),(529,463901001410535438),(531,25840670990358),(533,32989308600346),(534,563009333223759931),(535,517946946456313882),(536,66527433523256),(537,1837521980254511180),(538,34759015656392788417978390),(539,292764765259038737),(541,409860003831472142),(542,6369444173129812637842476311650351),(543,2535585955985303143781221217329166),(546,409860003831472150),(548,463901001343385614),(549,50583642456090),(550,1585320401255899168),(551,517964540790104090),(558,11806208973589243486237),(559,136901546647641),(560,517946396431958042),(561,3357573164031870754841),(562,921139219441970303187357696050),(564,11806208973589243494429),(565,17044175241230),(566,307043890308155370335036063782),(567,7505070978810781986962331767668786),(568,29319698112917294823981070),(571,35738154893344),(572,183624683593798),(573,481917599077490714),(574,9150548936445861806194),(575,8276094657397199660131296922034205),(576,792356587177400500631468638240),(577,105563585519647),(579,13577312604387119996975),(580,544988887064903712),(581,623994323614014674710999457824),(582,1121523865060548665),(583,6369256037378551627566080588136495),(587,37783212016547850265255962),(590,63140865400600210088290008187105935388),(591,517973337956999210),(593,70730646787462470421659686),(594,7464223873909382567510261274902572),(595,7261682063565781206096727329161263),(597,579425458704555253046377447483),(599,33853465102418673146593296),(600,7261682063566002567025611843829807),(601,990463861641951598581708652594),(602,8855446063957603205152),(604,62128917250080),(605,544997684231733304),(606,4243233054552609906714),(608,1288046537603203079),(609,11806740428032691372064),(610,309521583406471128460774604831),(611,213856219643910),(612,343),(613,216055242899462),(615,213308745809960),(617,222652312666118),(618,224851335921670),(619,224853617901608),(620,3449143),(621,309519165813032273038830600224),(622,3514655),(623,3547451),(624,563003285842821152),(625,216057524879400),(626,3186967),(629,3318043),(630,3383583),(631,6369290704535133238451958136061982),(632,1531950),(633,1794075),(634,9150593972441799458873),(636,12618090908207934595091),(637,220455571390504),(641,3383631),(642,3186987),(646,11806479192865622130720),(648,15238852603523117613087),(653,3547439),(661,3547447),(662,1008911880251736097),(664,3416379),(667,13208332681418425950255),(669,13208332681419566800943),(670,11806479192865622130736),(672,309519165923766780676683456544),(676,3547457),(679,3285347),(680,62128917282904),(682,222656742391880),(684,3318099),(690,3514703),(694,10551929453568162258970),(698,3514711),(699,11585037196439035723823),(704,3514715),(707,29017651170518961222123548),(709,563003285842886688),(713,3514721),(717,1824024375511933004),(718,13577312604388663763017),(721,8634085138376321482785),(722,3449191),(735,3408064),(737,37783212016548400826384464),(740,8855419042361449373723),(741,1008911880251703329),(753,563016481593065532),(755,2398342472200047820831),(756,10801174264105760897189694540706037766),(757,1318502718391216521965959137943558),(760,911200040096166688525550100510),(765,160950038792278780001248337935),(770,83566574952471),(776,7084369466306188484638),(796,1504246260704862239),(798,1080950778497736734),(805,7505070978810781734718419558088734),(817,6125438744705404038538038238920710),(827,9150593984536695742522),(854,8043744286519219970071),(855,1504242962169978911),(856,9150666047630171045977),(869,9298239982621621100591),(877,1080966171660525626),(879,777502512753720606170252984367),(881,8486340029205837258813),(884,12986944725439260139551),(885,13872496542763753201752),(886,8486484160886587252763),(889,16712081639),(894,3547423),(895,11142297321521979711530),(896,11806425149669892284448),(898,136903627317398),(899,11677196303),(901,11142315338119512449038),(902,1080963972637270070),(903,11437526296992653131814),(904,1008893184392421391),(906,8634112177563386011744),(907,111225787599529898595065903),(908,9298167939323516395550),(909,1121523865665069209),(910,16980517099),(923,3416445),(926,8633787858466026315806),(927,16711999600),(929,8486340030308973068315),(931,3481969),(932,8855491099955487432747),(933,3449203),(935,8486484158686758821927),(937,1918659564040838266886),(938,9298275992726473170974),(939,3416435),(940,11142315338119445266446),(941,7342856270845887814182767992504394),(942,13651153631026661179442),(943,14020088508102268911676),(949,856730678146176985348222976092),(951,11585073225236054728730),(953,3416427),(954,11806425149670160719904),(958,15503638702),(959,8634112159971199967296),(961,15772106926),(964,8265123235304366096417),(965,123709756252314),(966,563003285641101341),(968,27506272503542194532073478),(969,562985691509047338),(972,3210111812980367835146),(974,9150593972440189042721),(975,13356005721448725102666),(976,563012083009781840),(981,1585329197751697440),(982,1085491220019650705),(985,9150449851754554531870),(986,544971292731113504),(987,9150666030035837517881),(988,11437373169657520209951),(989,4612194960923368480800),(990,15089945594790259646513),(994,13208413754460270772294),(997,12617969311018801094687),(1002,96718234826095207838384153),(1006,1288065229636452369),(1008,14497275927),(1010,11437373171306787553299),(1011,1080950779504091151),(1013,1504261105521393678),(1015,139103322218524),(1019,4549855657513092737182362124116101405744381958),(1021,1630361895557636173),(1023,1925229),(1024,111829881547431942942285874),(1025,1761303),(1027,562985691509030944),(1028,225331384385906642155947089938),(1029,8043618185727237677083),(1037,114859759342597481028821024),(1041,1504264404458881038),(1043,4464621008333423632416),(1045,123709487784086),(1046,960732746783178471124440047654),(1047,1558304301117038618),(1048,1842004685268148230),(1049,508942496047685664),(1050,1747432393037717551),(1051,1824007878944710662),(1055,13651113095330338922551),(1056,1819518574713471015),(1057,11437499272096421175334),(1060,139102919057565),(1061,8486511180284925698087),(1066,1135033558256771143),(1068,164378196393990),(1069,1035914781552861214),(1071,1035945574924869696),(1072,16980386011),(1075,1139547610023174297),(1076,13577348635934797389872),(1077,8634112156672665083962),(1078,13355929156955920621615),(1080,1288055334098952214),(1081,1581110),(1083,11437499272096421175318),(1084,12322934004627232448526),(1085,91277847448039477437923375),(1091,17833574498879822037737478),(1092,105562780213279),(1093,104576326557677776622018591),(1095,436884902009831455),(1096,1751930493697449994),(1102,6288294709540321106910483858055195),(1103,136189122091238943172161781766),(1104,16624648692778191305195530),(1106,61479310120983581885907971940762877992),(1111,28110587807869520008265734),(1112,13429788193594314154028),(1115,1585388572453380128),(1116,7261399777570449922909246547361830),(1117,10551947470166701637663),(1123,1139540462795194525),(1124,111829881506892948957519927),(1128,837756396002205711),(1130,27506161787046753481146383),(1132,1499182),(1133,1080983763846643793),(1134,16711950551),(1140,1302574),(1141,120409006784668),(1142,123709756489886),(1145,36271648864101102483046444),(1146,1288055334031802390),(1152,9298023770806375309376),(1155,12765664862997775466522)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577041,get4 s2577041 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577041 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x111200fc19b073d 0x7c32f808f806e 0x2e00586730d16 0x99c32c81270d45) (w 0x1a6c33a808101f2 0x1a7400580e900c2 0x2c07481b88017 0xb341b681b48017)) (q (w 0x3a604c80de803f 0x502012c8910049 0x170401440ef90b2 0x8940c5825e81f3) (w 0x7c21940fb844e 0xab4019858d1062 0x49e0e682bf040e 0x2c04c80df0401))) (q (q (w 0x6240c585fa81bf 0x3e20a2c5e7039a 0x38207cc53f02f6 0x23b40054147806a) (w 0x2640ec416f8132 0x2c04c88ea82f7 0x1a7c26286aa8303 0x6041be86750d52)) (q (w 0x1b120c0c3570016 0x14b4062837d019e 0xd5c0c080bf0f3a 0x2a067c00b0132) (w 0x382005c0cf0696 0x3ec14740cf8e22 0x2e005868681f7 0x11720c0c1350429)))) (q (q (q (w 0x14fc039822903a6 0x6140e34187840e 0x99c32c81a3806a 0x2c06f41b38b2e) (w 0x33e04c80ce8017 0x29a06fc3c30861 0x4a415640a780ae 0x14426a4129839a)) (q (w 0x772094c12900ae 0x234407041b78426 0x20d20dec0990d02 0x71e05283fd07b6) (w 0x1812005c16f0015 0x5be34d80491056 0x22e3db81ef0115 0x55a0e8c37d0019))) (q (q (w 0x3d426b855506d6 0xd4431b4157846e 0x2920e9c07100e6 0x209c07d41e3805e) (w 0x19a40d687b503de 0x1364103853f0d92 0x8c433240fb848a 0x10141f841f18d6e)) (q (w 0x16741b441f3826a 0xfc4458824e8403 0x16f42e98465041a 0x1d2c112822709ae) (w 0x4541634213848a 0x11dc0158213023a 0xcd434d411d875e 0x1cc1a88630846f))))) (q (q (q (q (w 0x92633980710336 0x69616a81a50f55 0x93633a80810d39 0x65212ac8b7069d) (w 0x13cc126419586f2 0x62c0c485e8849b 0xab2131c5e7005e 0x15b433042839006)) (q (w 0x9e426e82830d36 0xa0c126839e8507 0x3ac2c5424d849a 0x734020808881d7) (w 0x160413540418406 0x2261ae843b04f2 0x3f4037805903bd 0x159426e82d30522))) (q (q (w 0x73613c85810aea 0x2643ce800b0126 0x1e2412680610d36 0x1ae20efc24d0132) (w 0x1272141c6cd00de 0x1bb403786790456 0x9441418325063e 0x1b4186831b05ca)) (q (w 0x2dc34d80b10136 0x15d410385e1018a 0x44a036c06104f2 0xb4c12182fb013e) (w 0xa44227806f01fa 0x137434d86cd0d72 0x18413c85810aea 0x90e00586a08227)))) (q (q (q (w 0x1a6c12181cd0d39 0x77c036811300c2 0x25a036c00b049a 0xc943c841138552) (w 0x27c019802f003a 0x18434d8349012e 0x48c1928808839b 0xd840e6833d0616)) (q (w 0x13742ba80fd06c6 0x1a6c14882790b02 0x166c14041df80c2 0x112c1a382df054a) (w 0x9e42c082070bae 0xa062a785cf0b3e 0x11e40e6859b03fd 0x15d42b2859f0502))) (q (q (w 0x1a6c14882790b02 0x11e40e641ff80c2 0x1a6c148882f0552 0x141de41cd80c2) (w 0xc9418180a90f22 0x9dc4344281860a 0xa0e37584bb0926 0x2d20bdc17b0499)) (q (w 0x2d6030869b064a 0xa4404b83410621 0x90c34d809b013a 0x93403082790aea) (w 0x1640ce838e8517 0x73400e82ab013e 0x169413c85810aca 0x18434d82e9048a)))))) (q (q (q (q (q (w 0xc6c2258347033b 0xb6c3d683ad06ae 0x26405180b11112 0x72a14dc2790b02) (w 0xc6c16584bb04ee 0x2c41bf82e50756 0x7fc1da41cb879a 0x9e42c08565039a)) (q (w 0xf340e588550f8a 0x28c030869b0d4a 0x169410385c10132 0xa6c35241cb848a) (w 0x5ec12186a90516 0x6720e6c24d00da 0x1a6c20382ab0502 0x137410385c100c2))) (q (q (w 0x112c12285a5079a 0x72c13c8581068e 0x90c354828b0536 0x2c126806d02f6) (w 0xa6c0e581df039a 0x1aa4036817b0516 0x1b6005824d0486 0x7d42c382fb0505)) (q (w 0x175c2e080b5080e 0x1a7205ac3cd040e 0xac4257406d80da 0xe3c04b8325063e) (w 0x18434d80b5003a 0x74c07282790aca 0x2dc060809b013a 0x2643ce80930676)))) (q (q (q (w 0x6541a5409b818a 0x934062806d016e 0x5ee126809901ca 0xc44017832503f1) (w 0xa44054801d0982 0xfac1fd85a2803b 0x100400e809f012e 0x114c2f181ab0576)) (q (w 0x81c2f080610d36 0x24c13c857509ba 0xbca00ec12f0132 0xc44017804509aa) (w 0x15d426e80a90982 0xb641f68252808b 0x13542ad8569055e 0xe3c04b82b10036))) (q (q (w 0x11404f805900a6 0x1a6c14880b5003a 0x159405b80c100c2 0x24c12285a504f2) (w 0x10ac1f380c50132 0x1e7404d817b0456 0xcec06280990cf6 0x6e005824d00da)) (q (w 0x6c04c832d0145 0x6e343806d049a 0x7ec092401d8de6 0x5fa022c66105ba) (w 0x1b616a88db0b92 0x1c3416a85c9073d 0x98a04dc01d00da 0x51404fc43b0006))))) (q (q (q (q (w 0x26c34f40a98cce 0x1b6036870c8137 0x1b0205ac0cf0d81 0x2a633d86b30152) (w 0x2642e487e708e1 0xc6c37485970346 0xc4c13386590d3e 0xb7418386388183)) (q (w 0x9e426e88710aca 0x30446c80b50d36 0x16240b88374816b 0x4a417d80a10183) (w 0x20416e83d3028a 0x2861fc880b00fa 0xc4c18d83370089 0x7404d80b50132))) (q (q (w 0x6942b640458036 0x31633c86810cba 0x3f444588d50875 0x16042ba84dd0cca) (w 0x2842e440cf84f2 0x163406280cf0ada 0x9e42b284dd040e 0x2a416e8321063a)) (q (w 0x26c05a80450d36 0x10fa022c01d0922 0x1a0411582670e0e 0x26e46d82d50db2) (w 0x1b14360822b0215 0x58205ac67b0d66 0x6cc0da40c58316 0x19e4342868106ba)))) (q (q (q (w 0x1b642048198819f 0x13b407c40fd8d6e 0x99c32c81851176 0xda2085c3b708ea) (w 0x144431c84db053a 0x6d41338659030a 0x14fc2a385030b26 0x42c35d822b0986)) (q (w 0x2d404d80cf01fa 0x19b4115842e8137 0x33e2e486d90d02 0x19e407ec4e10d09) (w 0x94404f82ac8217 0x198204fc6bb0ce2 0x17aa092c081085e 0x11dc0c5818900ae))) (q (q (w 0x199421785e7028a 0x42c04f822b024a 0x26c054806d019e 0x11600e801b008a) (w 0x99c32c87e70715 0x1b6c16a80990db2 0x31c07e406d91b6 0x1aec17f86b68137)) (q (w 0x2d4036809b0cf2 0x6c00e8045081a 0xb5402386d880db 0x26e46d86db0102) (w 0x9f204fc1eb0189 0x131c2d680f501e6 0x2a603d881b106e 0xe1a019c033014d))))))) (q (q (q (q (q (q (w 0x27c01980a9006e 0x1bf43a38737021a 0x165c2c8858f0a92 0x1a0432e835d036a) (w 0x18a2053c3b70d0a 0x1114024804b0e0a 0x16c0a240a989c2 0x138436c80a90d36)) (q (w 0x26c23a80a70cc2 0x51435b409b881a 0x26c33280370cf2 0x1b400d801d008a) (w 0x1acc0478666808b 0x11603680450cf6 0x131c09f82950d5d 0xf8c0a785b90a0a))) (q (q (w 0x1dcc226810d07de 0x163426e8565049e 0x9e415485bf007e 0x19f4435867f040e) (w 0x15d40378366807f 0x1b62c5831b04f2 0xc4c34d805903c9 0x1a142c5831b00da)) (q (w 0x31c33a406d8cfa 0xf2c246408f8d3a 0x8ac3d083810a1a 0x1b603686788137) (w 0x8640eb817502e5 0x19640d684110bce 0x8c07580bb0ce2 0x91426c843b0102)))) (q (q (q (w 0x71a011c21b09be 0xcc286803503d2 0x14fc33286bb0236 0x146c13c84dd040e) (w 0x8c34d40358436 0xd40408047045a 0x13741f4871d00da 0x3c4156402384f2)) (q (w 0x12d40d2856d0636 0x163433c86810cba 0x9e42b284dd040e 0x8c04a86a4806b) (w 0x292023c4450092 0x1adc01982630142 0x13740f888db0cca 0x14c12b409584f2))) (q (q (w 0x1a6c4838221063a 0x10ec04080470006 0x8c01a8095088a 0x23c02282790b02) (w 0x23c0dc402387d2 0xc5c35640238046 0xb740a2831b0092 0x11e46d86650d6e)) (q (w 0x19e401f849100d9 0x6a41ce403f8832 0x134c113850f0282 0x11843b780511122) (w 0x198445d810d04d6 0x204222843b0006 0x137c13c858109ba 0xfe34e803f0436))))) (q (q (q (q (w 0x1dbc1138263042d 0x20410d84df0cc2 0x11c21d84450006 0x23c022803f006a) (w 0x43414c40358046 0x160436a86710ed6 0x9e422280eb09ba 0x19d40408099081a)) (q (w 0x1374206822c807f 0xfc34d836f04f2 0x8c01a869d0cea 0x8e34f808f0036) (w 0x13cc1cf403581d2 0x104156403f8046 0x7e4166847e8083 0x48c017840f09aa))) (q (q (w 0x15b4019832109f2 0x784148805b0722 0x81c2c6867d0cba 0x11613c857509ba) (w 0x1ee403c81170781 0x6b402d856d043a 0x91426c827909ba 0x14e08d86d4808f)) (q (w 0xc64189833700c5 0x1b63c986ce80c7 0x1352047c09900c5 0x13e402c883103c6) (w 0xa4400f81270866 0x11c334867103c2 0x15d426e82070b1a 0x23c34d804504f2)))) (q (q (q (w 0xfc00d801d006a 0x17040cb820a803b 0x20c40524045840e 0x9e426e803304c6) (w 0xc411385e880b3 0x12f4070883300fa 0xc6103853f013e 0x98c02c82fb0181)) (q (w 0x81c2c684b90f56 0x9e426e8033030e 0x110c2288412811f 0x6c01f8062812b) (w 0x1e43a940a18132 0x5c0f581e90296 0x8ac2868793085e 0x81c29f86d90bce))) (q (q (w 0x1374019821b09be 0x10ca019c1ad04f2 0x7c02280410f7a 0x1a1434086db0512) (w 0x11c02d82070b1a 0x1a6c330805b057e 0x6c23a83b70142 0x7401f80230676)) (q (w 0x6c41984041806a 0xc6c07b404585f6 0x26c1184047896a 0x23c04dc2070a7e) (w 0xcc16a84b90636 0xce330833b008e 0x6c00e80350082 0x7da020c03f0046)))))) (q (q (q (q (q (w 0xdc0884047822e 0x1e402381dc806f 0x21ca023c1ad10ee 0x1c2c351408f806e) (w 0x29e1be80b28143 0x5d40b283c5050d 0x1f2c15988ae8153 0x8142a8828d0526)) (q (w 0x2ce00c82790aea 0x1fda05ac4510321 0x85403c88310262 0x6b42178577002e) (w 0x86c26f82450e96 0x27410840c18206 0x2a40608077018b 0x86c26f851b0162))) (q (q (w 0x6b402d820303ce 0x1a6c12284d9043a 0x1de12d866100c2 0x137402d84f311e9) (w 0x96c3be40a984f2 0xc7405940c184ba 0x159403d88230242 0x2ce02d827908d6)) (q (w 0x198403b81050439 0x1de12d80610d36 0x111c22182f905dd 0x15ac2328241002a) (w 0x40e285390b9a 0x53409e84431122 0x10bc0d68461075e 0x13742b682450e96)))) (q (q (q (w 0xab402b805104f2 0x4c0a680ee802b 0xc217846100a2 0x1c412a880a80a3) (w 0x1964103858d0176 0x974333825b0cda 0x1da01bc25b006e 0x6dc22440778192)) (q (w 0x16c0a440c7820a 0x9740548658819f 0xdc33080610d36 0x27406340a984b6) (w 0x386030869b00b6 0x27437680c70041 0x2a4330869b00b6 0xdc030824509b2))) (q (q (w 0x1962054c0c104b6 0x1a6c054825d019e 0xdc12d866100c2 0x97403b8658806f) (w 0xecc0f94077811e 0x1b3c28e85a1031e 0x40c1a883db1062 0x1d643a186ed01fe)) (q (w 0x1c404e80e102d6 0x4e4330809904de 0x86c28d824509b2 0x30412d82470ee6) (w 0x196413c84dd11ea 0xdc20c86a304ba 0x1984030869b00b6 0x1dc04780c304b6))))) (q (q (q (q (w 0xdc12e8782806f 0x184067869a806f 0x38203bc25b0cc2 0x198412e86590192) (w 0x23c01b86bd04b6 0x1dc32c40378182 0xde047803704ba 0x19d203bc2f508d9)) (q (w 0xa5c09d4037806e 0xf440d781a700ee 0x41425381dd0946 0x136433f865d0cfa) (w 0x208a03bc2450b4a 0x6601780a50032 0x132433e806f0cf1 0x181402d8236805f))) (q (q (w 0x1a743c5863280df 0x206038808100e6 0x5ba037c06f0629 0x9e426e82ad0ada) (w 0x82047c6750102 0x18434d805b11ea 0x9e426e8081011e 0x96c01b86750cc2)) (q (w 0xde0a985368043 0x26631e871907a5 0x21e4190800703f1 0x1fec22383130d36) (w 0x1eac39e831b0072 0x193c32981ad0972 0x9e42c985650c86 0x91c3b982450e96)))) (q (q (q (w 0xde01b886c813b 0x8d43c6845f0375 0x2a610385e106e2 0x86c29587e110ed) (w 0x1cf43aa883e8183 0x9b2061c6430c9e 0x58c3be40c782c6 0x33e030869a8193)) (q (w 0x191a010c02101a1 0x1a1a068c0210036 0x1ac33b40e18042 0x2c417280a281d3) (w 0x34647480d081d7 0x198a028c0510149 0x4140ee87e500ba 0xd6a077c20d014b))) (q (q (w 0x19f421186ff0026 0x89c05288a481e3 0xe8c0e080f1035a 0x14fc0c28833013e) (w 0x86c295851b040e 0x2162052c2450e96 0xc0a68143007a 0x210c0eb81db0026)) (q (w 0x4e08284230dfe 0x210c11280ff1149 0x4c33e81ad044e 0x37201ec18501ba) (w 0x221a009c1850026 0xe4410e856d000a 0x18ac433861281bb 0x3ce19c815a81e3)))))))) (q (q (q (q (q (q (q (w 0xc26340f781d6 0x41421187e503ba 0x85409888a5099e 0x9cc0f581e9002e) (w 0x6b40678185007a 0x14ac3f081dc8007 0x104321403d8436 0x3f601086730cf6)) (q (w 0x15c26783db00a1 0xac1878151044a 0x14610d86fd111e 0x15e32987bb0cad) (w 0x1a6c01ec3370079 0x29431480ff820a 0x11d43dd87d50d9e 0x42e0d682070a7e))) (q (q (w 0x33c0248055015d 0x191a086c4df0a56 0x446115842f0102 0x1f9402e8017098d) (w 0x193208dc82d03ba 0x6e204cc0230132 0x43c2c54121839e 0x81c2f0853f06ba)) (q (w 0x7040f580ee821f 0x146c105802b0dfe 0x190a077c21b0a56 0x8433d8673003a) (w 0x66c0448698803b 0x8434686450d16 0x21c00084e88113 0xf9c00b805500ba)))) (q (q (q (w 0x610d84df0406 0x87a091c53b0cf9 0x49632a864d0646 0x97a093c21f0c99) (w 0x210c1138225022a 0x86c29584770056 0x89c00b4115835a 0x42428384cb09c6)) (q (w 0x1541ea8457019a 0x83c298852b00ba 0x16fc10d82030862 0x195a066c1ad0042) (w 0xc6c182875d01d6 0x16fc10180cd0eae 0x19140e78611019e 0x33632181ad0042))) (q (q (w 0x118413a8167026d 0x210c057807107ce 0x14ac26f804900aa 0x6b4067821b0406) (w 0x137c21e853c815f 0x3ae11585490a56 0x37a084c05d0255 0x11dc3588177044a)) (q (w 0x37e0f783a30f6a 0x1ac424482a10861 0x1a6c1d180df0d82 0x6140cf40df83de) (w 0x8405f80fc8257 0x4be47480be81fb 0x20cc04f81e904fd 0x6409441318746))))) (q (q (q (q (w 0x9e42b2821b0dfa 0x4a6010812e8033 0x49c34d831b0181 0x6c32187b3024a) (w 0x15b2060c1cf0042 0x1bf401086450492 0x27432841258436 0x5204ec0690c9a)) (q (w 0x1a3c34686910492 0x5624880690042 0x61c0ca87150129 0x8404e80150082) (w 0x3f40d682450e96 0x8043d5412780d2 0x191434884030032 0x1a3c34686990d26))) (q (q (w 0x6610385c10b1a 0x111c15382f706e5 0x1c543ad842d00b2 0x61c1ec86c50d82) (w 0x91c3b981cf0066 0x9143a581ad0676 0xf3c022403380d2 0x107c25c809f003e)) (q (w 0x193432986570be2 0x14fc18080330c9e 0x11d410385c10b1a 0x3f409380190182) (w 0x1b0200fc02100d2 0x84020805b028a 0x12e418d809a8067 0x1934329863d0cae)))) (q (q (q (w 0x14c00f869b0066 0x8407e81270032 0x5200cc0c100d2 0x3f4010809d0046) (w 0x7c04c8088803f 0x66010801901fa 0xe94042807d01a5 0x16c10e87b9022e)) (q (w 0x6b4067821b0a56 0xadc13b8000803f 0x7c32286530456 0x1dcc22981f308b6) (w 0xbac22188c9048e 0x9143a583af088e 0x252011c0cf035a 0x1e2401180e5014e))) (q (q (w 0x6b404880671192 0x4a429685cb075e 0x6406785a30126 0x1a4122874b0042) (w 0x23c323401991d2 0x10647480190067 0x81c29f828f09dd 0x6b4034821b09be)) (q (w 0x19cc0d6846e808b 0x128a02cc0690042 0xbc148880103aa 0x1a433e867f0cf2) (w 0x6c474864a805f 0x9143a580cf0042 0x3da044c1ad00d2 0xbc044808f91d2)))))) (q (q (q (q (q (w 0x9143a5802110c2 0x6602080cf0032 0xbac08c81070ea5 0x111c22d83990772) (w 0x12ac42f81f30072 0x1a3c34c86910efe 0x91c3b985a5039e 0xbe122874b035a)) (q (w 0x2dc05e80230d55 0x41c1e788ae8047 0xee4217875f054e 0xe4115879f0732) (w 0x111c011865710b6 0x169410385e1075e 0x6b406782470ee6 0x1a8435282450e96))) (q (q (w 0x184067802f0d46 0x10400c867511d2 0x12ca00cc02100d2 0x1c09d84fb035e) (w 0x7a40b68169029a 0x4141e683d10eea 0x19fc33986810652 0x8433e886b094e)) (q (w 0x146c103853f039e 0x9143a585a50436 0x21b2003c01900d2 0x1dfc258887b083a) (w 0x73c34786930d22 0x188c05280fe8047 0x8c0d686d10d8e 0x91c3b98019000e)))) (q (q (q (w 0x86c28d82450b4a 0x1b4c23a802100d2 0x14fc36888270faa 0x640038023040e) (w 0x9142d282470ee6 0x84034821b0a36 0x21ec13888428083 0x2260d68415020a)) (q (w 0x100404188c70e9d 0x5a425280f50206 0x1b8c0c283a3013e 0x89c04486c901f6) (w 0x12f420a8223044a 0x6b401180410272 0x14fc0e78021000e 0x14ac28d82070b82))) (q (q (w 0x1dcc12285a50436 0x124400c8069048e 0x840118672800f 0x9142d2821b0a36) (w 0x6403482470ee6 0x111c0df839a8047 0x1540b483090276 0x41429b83d100ba)) (q (w 0x129c33f868100ee 0x146c0e7867d10d6 0x9143a585a50436 0x106011801900d2) (w 0x1b1c00181ef0025 0x146c103853f0da2 0x1d2c10d84df0a56 0x8c00c8069048a))))) (q (q (q (q (w 0x1c06780410922 0x1c408683f68007 0x4e425e8089086a 0x1c06780410006) (w 0x86c295851b039e 0x5b2001c0230032 0x41429b879f0582 0x21ac33f86810d0a)) (q (w 0x169410d851b0cfa 0x1a41238773048a 0x1e00180230032 0x84368810b0815) (w 0x1a4103853f039e 0x1c00180230032 0x4e4044806c8027 0x46c0674041835a))) (q (q (w 0x4c075822b020a 0x6b402086d50d8e 0x640118003000e 0x86c28d852b09be) (w 0x14023400380d2 0x16c1c8856d00fa 0x23a43d94007843a 0x4540e780210016)) (q (w 0x73c0314013876e 0xc07086750026 0x1a6c00386468027 0x86c29586fd0026) (w 0x23a40018675076e 0x2c0668654800f 0x840ec40138d4a 0x3dc0094019800e)))) (q (q (q (w 0xc1db80210032 0x4a011c8e9000e 0x1c00183b70042 0x3cc1d440138032) (w 0x1aac115875f06ae 0x38400986a30d4a 0x8c01086750032 0x81c2f080070162)) (q (w 0x18c2003c8e900d2 0x1cc247869903a2 0x6b40168139097a 0x19cc34986910c8a) (w 0x1c10d84df0042 0x2c1a9401380d2 0x8401a400b8042 0x6407c864c8033))) (q (q (w 0x4c10383b7030a 0xc003800b08ea 0x194a011c0fd039e 0x4c0108023006a) (w 0x8ec16b88f28047 0x20cc38b812b03d2 0x1a0434284030e02 0x170429f83b70cfe)) (q (w 0x2c23a8013040e 0x122c0e780690006 0xb601080070046 0xd63dd80310da9) (w 0xd436c82330da1 0xb401ac1ad00ae 0x4c03480070046 0x229401880f08047))))))) (q (q (q (q (q (q (w 0x1f540f48229044e 0x14fc04f87011066 0x6b42488475040e 0x2282016c2450e96) (w 0x1f403c8225044e 0x194c25e8415113a 0x6b401686d10e92 0x2c29583b70cea)) (q (w 0x4c01181cf0006 0x1c034821b0a36 0x1c0de86428017 0x4c00580350026) (w 0x32005c069000e 0x614240400d86f2 0xa427a40138da2 0xedc0c28701104e))) (q (q (w 0x89c10385c10a7e 0x37a011c1cf0326 0xedc01186d700d6 0x14fc09886d08047) (w 0x9143a581ad040e 0x10c05a84a8805b 0x40c0088401098e 0x5a438584cf094a)) (q (w 0x14fc0c2809f0e02 0x86c28d82070b82 0x89411184bd0272 0x209c0d68415044e) (w 0x73c00980318d4a 0xb2009c2070a7e 0x38400984750062 0xc1db80210922)))) (q (q (q (w 0x4e33a8069000e 0xb636882310da9 0x122c01184750051 0x2c2e08003076e) (w 0x105411382070db2 0x6b409c87930d96 0x4c070802d0042 0xe00380690cea)) (q (w 0x18a41bd833901b1 0x20c35d80030116 0x1f540b480f50206 0x89c36c809f0e02) (w 0x105436f8793044a 0x3840168139097a 0x2c33a81ad0026 0x81c29f81cf0042))) (q (q (w 0x1c10d84df0a36 0x15444f400380d2 0x10d40b48225044e 0x4e425e84150022) (w 0x42428d86a30142 0x1a410d852b035a 0x194a005c185019e 0x1c413a80c5021a)) (q (w 0x1d2425e8415086a 0x19d40d6800b0da2 0x1c10d851b01c2 0xe090800300d2) (w 0x23a003c1cf018d 0xc8c02f400b8042 0x5d4267815f09ca 0x6c02287b5044e))))) (q (q (q (q (w 0x14ac38780090042 0xc0d682030436 0x8400380d08013 0x461bf87ac800f) (w 0x19f411f81050699 0x1a6c19180aa8027 0x4c421884b00d6 0x11dc0038491039e)) (q (w 0x5dc10d852b03de 0x38406887b502fa 0x3a40af40138122 0x212401340238cf6) (w 0x118404183190d36 0x124081816501ea 0x8c11288771086 0x1c20c8013076e))) (q (q (w 0x175c01082090b26 0x5d410d852b040e 0x3443da817d02ee 0x3840f7800308ee) (w 0x8e0ab862e8027 0x21dc25e803b0011 0xc9c1958023044a 0x2b40af86a3065e)) (q (w 0x7bc23b80690026 0x14fc01082090b26 0xc10d852b040e 0x1ed40be817702ea) (w 0x1aa409080e101a2 0x4e43581228013 0x8e03480cf015e 0x19d4013c0af0371)))) (q (q (q (w 0x1c07081cf03de 0x2635480d10012 0x18d4301837f01b5 0x3d400684610106) (w 0x14ac421810302ca 0x11a411281b90436 0x14fc0bb817d0cea 0x81c3da843708ee)) (q (w 0x73c004800701a2 0x1aa407081ef0006 0x73c01380d08013 0x7bc00380090cea) (w 0x1bfa003c6a901c2 0x21a004c13302ee 0x540bc400d8086 0x14435f40158cea))) (q (q (w 0x210c08a8101023a 0x91c3b9821b0a56 0x6600c8646804f 0x52014c18102b1) (w 0x84c01440158032 0x169410d84df075e 0x1d2c0d682470ee6 0x5200cc1eb048a)) (q (w 0x1bcc0e781b911d2 0xda00ac0070006 0x1a3c3bf8139020a 0x91c3b985a50d22) (w 0x1344214029848a 0x19d400a821b0a56 0x131c1388016805b 0x1a6c02e87e501de)))))) (q (q (q (q (q (w 0x774311882d007a 0x14ac28d81050112 0x7b40d6821b09be 0x20c1a886b48063) (w 0x3d43858421000a 0x1c411382710dc6 0x1b1c09c847b082a 0xb40f481eb0062)) (q (w 0x1a401081ad0052 0x19d410d851b0922 0x73c0dc8015000e 0x1c00184190e7e) (w 0x4940378646800b 0x21dc024800511d2 0x5633a821b0a56 0x5408a811d0d45))) (q (q (w 0x1244001841900d2 0x1c123877308ea 0x4437140158cea 0x60c08284770c0e) (w 0x8442180150052 0x14248800300d2 0x86c29582070a7e 0x55410a40118cea)) (q (w 0x173c27d8135093e 0x1dfc0e18465023e 0x137c34880d50d1e 0x9143a585a50436) (w 0x144748032802b 0x1401886a0800b 0x19d40d68011002a 0x11d424880690042)))) (q (q (q (w 0x1cfc003840d000e 0x1600380030832 0x19f4011800902b1 0x19cc09480bf10d6) (w 0x124400184190042 0x146c03486a308ea 0x9143a585a50436 0x23a2008c005000e)) (q (w 0x8424880690052 0x440d687b90c8e 0x14067821b0a56 0xb401188e8805b) (w 0x86c29587b90c8e 0x1406782450b4a 0x24a011c011035a 0x9cc20a88e90032))) (q (q (w 0x440d68023002a 0x124400184190042 0x1a4351800708ea 0x2bc4744011800a) (w 0x9143a580590cea 0x1c01080f700c2 0x56002801110c2 0x1c002800b0021)) (q (w 0x2c0b380648017 0x854038810d03ba 0x5413b8273085e 0x1d2c02c8675035a) (w 0x91428d852b09be 0x18403481cf0436 0x2184003802101ee 0x1c20680050022))))) (q (q (q (q (w 0xc20c80070e7e 0x1a5c48080d4800b 0x6c47480c2800f 0x14122874b0042) (w 0x3a4007400b80d2 0x3e00281cf0042 0x3c0d68041000d 0x6c20580c30016)) (q (w 0x81c29f81cf0042 0x1d2c10d852b0a36 0x2e0348005048a 0x3e474801d0005) (w 0x12c34d87050c31 0x6b443b87b90092 0xab403c82ee8023 0x3d402584630ab2))) (q (q (w 0x4408f808501ba 0x116422d81f3088e 0x1a3c3bf86990c8a 0x14ac37e869101aa) (w 0x91c3b985a50436 0x9143a581ad08ea 0x143401386568023 0x1b3a00ac2070a7e)) (q (w 0x3422340198032 0x193c39e810f0152 0x63427580250c9a 0x5c0a580f5099e) (w 0x8ac4038793085e 0x79c0f481eb0032 0x10640088053002a 0x11d410d84df0dfa)))) (q (q (q (w 0x23a4122874b035a 0x140018021001e 0x572006c00b00d2 0x14fc0e4802b0472) (w 0x3e12285a5040e 0x3c0f481eb1171 0x19f434281050012 0x8433f867310d6)) (q (w 0x86c28d80030832 0x1a400282450b4a 0x105424a886c8013 0x1a4406a877f0052) (w 0x3e0d682470ee6 0x46363803101d5 0x2400780410daa 0x14ac0058475001a))) (q (q (w 0x14010821b0a36 0x4c094400980d2 0x9142d28009019e 0x13ac043400b80d2) (w 0x41cc842f1082 0xe4148822b003e 0xbc229845b05d6 0x19c0f98443088e)) (q (w 0x172c1d788010122 0x23a407280930a5a 0x1a8c06780610042 0x1dcc122874b0012) (w 0x6b40348005048e 0x10400740018016 0x146c295800b0002 0x1a8c00280210436))))))))) (q (q (q (q (q (w 0xbc34d400180d2 0x19cc0d6800711ba 0x1a400280010042 0x408886aa800f) (w 0x23a433a8007000a 0x1b54008840a8003 0x8433a800f0082 0x146c103853f039e)) (q (w 0x1a4002821b0a56 0x169400940078002 0x33c0008069048a 0x1f942634009800e) (w 0x8ac082882d002e 0x10436a86c701d6 0x240d6800f0212 0x137c0008007019e))) (q (q (w 0x8410d851b0a56 0x60908069000a 0x406881cf0191 0xc00084190e7e) (w 0xe01f86468003 0x2364002c0010cc1 0x1a940a38646800f 0x9a400380210d0e)) (q (w 0xb2c2434005800a 0x1ffc35140078802 0xb2c1ab84970b86 0x11441e586ab0d3a) (w 0x3dc07383ad0752 0x20419c81fd0e36 0x28c0ad80cb0036 0x2c401081d90c8e)))) (q (q (q (w 0x19d400080050cc2 0x433082690d4a 0x19840ec8002800b 0x9a401086870002) (w 0x13a001c0010cc2 0x180430d82db01da 0x1a6c37e87dd01c6 0x6c04088dd0436)) (q (w 0x1433a80210d0e 0x9a432340038006 0x600086610006 0x234000400384b2) (w 0x261258000800b 0x2005c2610001 0x994000400d89e2 0x623e8000801f))) (q (q (w 0x1982008c3230341 0x9e426e869b0722 0x5616787988027 0x35a00bc23d0a81) (w 0xd54002869f0172 0x191c06780ba8033 0x11aa00dc35500e2 0x1c4323801b00b6)) (q (w 0x120c00b401b86aa 0x6c330825b0d0e 0x218435584170d46 0x191c352812d0032) (w 0x14319834b06ae 0xa1200bc00d06aa 0x18c18986a90636 0x73c05980cf0d36))))) (q (q (q (q (w 0x198200cc2d50c8e 0x1a7c00c801d8016 0x4b400b869d0d4a 0xeac00384ac8033) (w 0xc3f780090d0e 0x5435740078c66 0x1a8c15487eb045e 0x2c400386ab082e)) (q (w 0x1d1c03a807b00fe 0x9ec23580130aca 0xeec34d805b04f2 0x1a7432386a5039e) (w 0x5c0968019003a 0x109a003c00f001a 0x33c34d80099006 0x1405c80ba8027))) (q (q (w 0x2002c35500e2 0xc34381d90022 0x1a7c00386f30d52 0x1434e80130602) (w 0x44c35040018c8e 0x4c00280010d3a 0x191c03486a3025a 0x243234001801a)) (q (w 0x120a001c69b019e 0x1c433080bb04b6 0x191c1aa801b065a 0x322000c12d0002) (w 0xaa404b86a10016 0x4b400180010d3a 0x3c00680690d46 0x0)))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h39 h55 h59 h61 h95 h97
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u33 := (R u97 Z1659 97)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u105 := (R u98 (R u97 (R u65 Z1694 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have good : Claims4 f s2577041 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1433,Z2753,(R u97 Z3905 97)⟩,⟨Z634,(R u95 Z1633 95),Z3111,Z4061⟩,⟨Z926,Z2170,Z3495,Z926⟩,⟨Z1189,(R (R Z2376 u102 102) u106 106),Z3739,Z1189⟩⟩,⟨⟨(R (R (R Z295 u66 66) u69 69) u102 102),Z1490,Z2877,Z3931⟩,⟨Z735,(R u34 Z1811 34),Z3221,(R u97 Z4092 97)⟩,⟨(R u82 Z997 82),Z2228,Z3559,(R u82 Z997 82)⟩,⟨Z1228,Z2474,Z3774,Z1228⟩⟩,⟨⟨(R u1 Z423 1),Z1526,(R (R Z2933 u59 59) u61 61),Z3964⟩,⟨Z785,(R u39 Z1971 39),(R u63 Z3272 63),Z4137⟩,⟨(R Z1046 u17 17),Z2294,Z3615,(R Z1046 u17 17)⟩,⟨(R u18 Z1299 18),(R (R (R (R Z2641 u99 99) u113 113) u119 119) u123 123),Z3826,(R u18 Z1299 18)⟩⟩,⟨⟨Z545,(R u127 (R u95 Z1592 95) 127),(R Z2989 u50 50),(R u97 Z4037 97)⟩,⟨Z815,Z2067,Z3341,Z815⟩,⟨Z1126,Z2335,Z3683,Z1126⟩,⟨(R u95 Z1379 95),Z2682,Z3873,(R u95 Z1379 95)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1440,Z2768,Z3913⟩,⟨Z643,(R u34 Z1719 34),(R (R Z3119 u123 123) u128 128),Z4068⟩,⟨(R Z940 u17 17),Z2185,Z3505,(R Z940 u17 17)⟩,⟨Z1197,(R u63 Z2394 63),Z3749,Z1197⟩⟩,⟨⟨(R u39 Z309 39),Z1503,(R Z2883 u55 55),Z3939⟩,⟨(R Z750 u31 31),(R u39 Z1866 39),(R (R Z3225 u125 125) u128 128),(R u97 Z4100 97)⟩,⟨(R u82 Z1009 82),Z2236,Z3578,(R u82 Z1009 82)⟩,⟨Z1245,(R (R Z2484 u111 111) u128 128),Z3792,Z1245⟩⟩,⟨⟨Z512,Z1535,(R (R (R (R Z2959 u105 105) u113 113) u123 123) u125 125),Z3970⟩,⟨Z790,(R (R u39 Z1984 39) u55 55),Z3318,Z4154⟩,⟨(R (R Z1075 u69 69) u81 81),(R Z2302 u61 61),Z3619,(R (R Z1075 u69 69) u81 81)⟩,⟨(R u82 Z1329 82),(R (R (R (R Z2646 u99 99) u113 113) u119 119) u123 123),Z3835,(R u82 Z1329 82)⟩⟩,⟨⟨Z595,(R u127 (R u95 Z1598 95) 127),Z2995,Z4044⟩,⟨Z819,Z2077,Z3446,Z819⟩,⟨(R (R Z1151 u31 31) u55 55),Z2341,Z3696,(R (R Z1151 u31 31) u55 55)⟩,⟨Z1395,Z2700,Z3881,Z1395⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1455,Z2794,Z3918⟩,⟨Z671,(R u39 Z1763 39),Z3177,Z4074⟩,⟨(R (R Z964 u67 67) u81 81),(R Z2196 u59 59),Z3536,(R (R Z964 u67 67) u81 81)⟩,⟨Z1212,(R u63 Z2401 63),Z3761,Z1212⟩⟩,⟨⟨Z317,Z1508,(R (R Z2906 u119 119) u128 128),Z3946⟩,⟨Z777,(R u34 Z1906 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4120⟩,⟨Z1025,Z2247,Z3591,Z1025⟩,⟨(R Z1259 u17 17),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3803,(R Z1259 u17 17)⟩⟩,⟨⟨Z524,Z1540,Z2965,Z3976⟩,⟨Z795,(R u39 Z2016 39),Z3324,Z4158⟩,⟨(R u18 Z1087 18),(R (R (R Z2326 u101 101) u111 111) u125 125),Z3635,(R u18 Z1087 18)⟩,⟨Z1343,Z2654,Z3848,Z1343⟩⟩,⟨⟨Z618,Z1617,(R (R Z3016 u106 106) u114 114),Z4049⟩,⟨Z823,(R Z2088 u33 33),Z3463,Z823⟩,⟨(R u95 Z1166 95),Z2345,Z3719,(R u95 Z1166 95)⟩,⟨Z1404,(R (R Z2722 u55 55) u61 61),Z3885,Z1404⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z1471 u31 31) u61 61),Z2859,Z3925⟩,⟨Z724,(R u34 Z1800 34),(R Z3199 u61 61),Z4078⟩,⟨(R u18 Z974 18),(R (R (R (R Z2222 u99 99) u105 105) u111 111) u123 123),Z3542,(R u18 Z974 18)⟩,⟨Z1222,Z2458,Z3765,Z1222⟩⟩,⟨⟨Z397,Z1513,(R Z2911 u128 128),Z3955⟩,⟨Z781,(R u34 Z1917 34),(R u63 Z3268 63),Z4131⟩,⟨Z1038,Z2268,Z3598,Z1038⟩,⟨(R (R Z1282 u73 73) u81 81),(R (R Z2615 u55 55) u59 59),Z3810,(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨Z530,(R u127 (R u95 Z1583 95) 127),Z2971,(R u97 Z4021 97)⟩,⟨Z810,Z2037,Z3333,Z4164⟩,⟨(R u82 Z1107 82),Z2330,Z3668,(R u82 Z1107 82)⟩,⟨(R (R Z1364 u31 31) u59 59),(R Z2671 u50 50),Z3860,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z630,(R Z1628 u31 31),(R Z3092 u59 59),Z4055⟩,⟨(R u82 Z910 82),(R u34 Z2125 34),Z3488,(R u82 Z910 82)⟩,⟨Z1185,Z2358,Z3733,Z1185⟩,⟨Z1420,(R (R (R Z2748 u113 113) u119 119) u125 125),Z3897,Z1420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1437,Z2755,Z3908⟩,⟨Z637,(R u95 Z1634 95),Z3112,Z4063⟩,⟨Z934,Z2172,Z3496,Z934⟩,⟨Z1190,(R u63 Z2385 63),Z3741,Z1190⟩⟩,⟨⟨Z300,Z1500,Z2878,Z3935⟩,⟨(R Z747 u31 31),(R u34 Z1813 34),Z3222,(R u97 Z4094 97)⟩,⟨(R u82 Z998 82),Z2229,Z3574,(R u82 Z998 82)⟩,⟨Z1235,Z2476,Z3786,Z1235⟩⟩,⟨⟨(R u1 Z424 1),Z1529,(R (R Z2934 u59 59) u61 61),Z3965⟩,⟨Z786,(R (R u39 Z1979 39) u55 55),(R u63 Z3273 63),Z4139⟩,⟨(R Z1048 u17 17),(R Z2297 u61 61),Z3616,(R Z1048 u17 17)⟩,⟨(R u18 Z1303 18),(R (R (R Z2642 u113 113) u119 119) u123 123),Z3827,(R u18 Z1303 18)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R u127 (R u95 Z1594 95) 127),(R Z2990 u50 50),Z4039⟩,⟨Z816,Z2070,Z3363,Z816⟩,⟨Z1129,Z2337,Z3684,Z1129⟩,⟨(R u95 Z1384 95),Z2691,Z3874,(R u95 Z1384 95)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1447,(R Z2776 u50 50),Z3914⟩,⟨Z648,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z3120 u123 123) u128 128),Z4069⟩,⟨(R Z941 u17 17),(R Z2191 u59 59),Z3517,(R Z941 u17 17)⟩,⟨Z1200,(R u63 (R u39 Z2396 39) 63),Z3756,Z1200⟩⟩,⟨⟨(R u39 Z310 39),Z1504,(R Z2884 u55 55),Z3940⟩,⟨Z751,(R u39 Z1867 39),(R (R Z3226 u125 125) u128 128),(R u97 Z4102 97)⟩,⟨(R u82 Z1011 82),Z2240,Z3579,(R u82 Z1011 82)⟩,⟨Z1247,(R (R Z2485 u111 111) u128 128),Z3794,Z1247⟩⟩,⟨⟨Z518,Z1536,(R (R (R Z2960 u113 113) u123 123) u125 125),Z3971⟩,⟨Z791,Z2011,Z3319,Z4155⟩,⟨(R u18 Z1077 18),(R (R (R (R Z2323 u101 101) u105 105) u111 111) u125 125),Z3620,(R u18 Z1077 18)⟩,⟨(R u82 Z1332 82),Z2647,Z3837,(R u82 Z1332 82)⟩⟩,⟨⟨Z601,(R u127 (R u95 Z1599 95) 127),Z2998,Z4045⟩,⟨Z820,Z2080,Z3447,Z820⟩,⟨(R (R Z1153 u31 31) u55 55),Z2342,Z3703,(R (R Z1153 u31 31) u55 55)⟩,⟨Z1399,Z2710,Z3882,Z1399⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1464,(R (R Z2802 u102 102) u114 114),Z3919⟩,⟨Z707,(R u39 Z1764 39),Z3194,Z4075⟩,⟨(R (R Z969 u67 67) u81 81),(R (R (R (R Z2217 u99 99) u105 105) u111 111) u123 123),Z3538,(R (R Z969 u67 67) u81 81)⟩,⟨Z1215,(R u63 (R u39 Z2402 39) 63),Z3762,Z1215⟩⟩,⟨⟨(R u39 Z318 39),Z1509,(R (R Z2907 u119 119) u128 128),(R u97 Z3948 97)⟩,⟨Z778,(R u34 Z1910 34),(R u63 Z3265 63),Z4124⟩,⟨Z1027,Z2255,Z3594,Z1027⟩,⟨(R Z1260 u17 17),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3805,(R Z1260 u17 17)⟩⟩,⟨⟨Z525,Z1541,Z2966,Z3977⟩,⟨Z796,(R u39 Z2017 39),Z3325,Z4160⟩,⟨(R u18 Z1089 18),(R (R (R Z2327 u101 101) u105 105) u125 125),Z3637,(R u18 Z1089 18)⟩,⟨Z1344,Z2664,Z3849,Z1344⟩⟩,⟨⟨Z621,Z1618,(R (R Z3017 u106 106) u114 114),Z4050⟩,⟨(R u18 Z890 18),(R Z2089 u33 33),Z3464,(R u18 Z890 18)⟩,⟨(R Z1178 u119 119),Z2351,Z3721,(R Z1178 u119 119)⟩,⟨Z1407,(R (R Z2724 u55 55) u61 61),Z3886,Z1407⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z1473 u31 31) u61 61),Z2870,(R u97 Z3927 97)⟩,⟨Z725,(R u34 Z1801 34),(R Z3200 u61 61),(R u97 Z4082 97)⟩,⟨(R u18 Z981 18),Z2223,Z3543,(R u18 Z981 18)⟩,⟨Z1223,Z2459,Z3769,Z1223⟩⟩,⟨⟨(R u1 Z417 1),Z1515,Z2912,Z3957⟩,⟨Z782,(R u34 Z1922 34),(R u63 Z3269 63),Z4132⟩,⟨Z1039,Z2276,Z3602,Z1039⟩,⟨(R (R Z1287 u73 73) u81 81),(R (R Z2616 u55 55) u59 59),Z3813,(R (R Z1287 u73 73) u81 81)⟩⟩,⟨⟨Z531,(R u127 (R u95 Z1586 95) 127),Z2972,Z4032⟩,⟨Z812,Z2057,Z3335,Z4166⟩,⟨(R u82 Z1109 82),Z2331,Z3670,(R u82 Z1109 82)⟩,⟨(R (R Z1366 u31 31) u59 59),(R Z2673 u50 50),Z3861,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z631,(R Z1629 u31 31),(R Z3093 u59 59),Z4056⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z2128 34),Z3489,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1186,Z2359,Z3735,Z1186⟩,⟨Z1429,(R (R (R Z2749 u101 101) u113 113) u119 119),Z3901,Z1429⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z1438,Z2762,Z3909⟩,⟨Z638,(R u95 Z1637 95),Z3117,Z4064⟩,⟨Z935,Z2174,Z3498,Z935⟩,⟨Z1191,(R u63 (R u39 Z2390 39) 63),Z3742,Z1191⟩⟩,⟨⟨Z305,Z1501,(R Z2880 u55 55),Z3936⟩,⟨(R Z748 u31 31),(R u39 Z1854 39),Z3223,(R u97 Z4096 97)⟩,⟨(R u82 Z1000 82),Z2231,Z3575,(R u82 Z1000 82)⟩,⟨Z1236,(R (R Z2482 u111 111) u128 128),Z3787,Z1236⟩⟩,⟨⟨(R u1 Z426 1),Z1530,(R (R Z2935 u59 59) u61 61),Z3966⟩,⟨Z787,(R (R u39 Z1982 39) u55 55),(R u63 Z3274 63),Z4140⟩,⟨Z1064,(R Z2299 u61 61),Z3617,Z1064⟩,⟨(R u18 Z1306 18),(R (R (R Z2643 u99 99) u113 113) u119 119),Z3829,(R u18 Z1306 18)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R u127 (R u95 Z1595 95) 127),(R Z2991 u50 50),Z4040⟩,⟨Z817,Z2074,Z3422,Z817⟩,⟨Z1130,Z2338,Z3686,Z1130⟩,⟨(R Z1391 u123 123),(R (R Z2696 u100 100) u114 114),Z3875,(R Z1391 u123 123)⟩⟩⟩,⟨⟨⟨Z184,Z1452,(R Z2779 u50 50),Z3916⟩,⟨Z654,(R u39 Z1751 39),(R Z3121 u123 123),Z4070⟩,⟨Z952,(R Z2193 u59 59),Z3521,Z952⟩,⟨Z1205,(R u63 Z2398 63),Z3758,Z1205⟩⟩,⟨⟨Z314,Z1506,Z2897,Z3944⟩,⟨(R u95 Z753 95),(R u39 Z1868 39),(R (R Z3227 u125 125) u128 128),Z4114⟩,⟨Z1021,Z2241,Z3582,Z1021⟩,⟨Z1248,(R (R Z2486 u111 111) u128 128),Z3799,Z1248⟩⟩,⟨⟨Z519,Z1538,(R (R (R Z2961 u105 105) u123 123) u125 125),Z3972⟩,⟨Z793,(R u39 Z2013 39),Z3321,Z4156⟩,⟨(R u18 Z1081 18),(R (R (R Z2324 u101 101) u105 105) u111 111),Z3632,(R u18 Z1081 18)⟩,⟨Z1337,Z2652,Z3842,Z1337⟩⟩,⟨⟨Z609,(R u95 Z1600 95),Z3004,Z4046⟩,⟨Z821,Z2083,Z3460,Z821⟩,⟨(R (R Z1154 u31 31) u55 55),Z2343,Z3704,(R (R Z1154 u31 31) u55 55)⟩,⟨Z1400,Z2719,Z3883,Z1400⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z1469 u31 31) u61 61),(R (R Z2804 u102 102) u114 114),Z3923⟩,⟨Z712,(R u39 Z1765 39),Z3195,Z4076⟩,⟨(R u18 Z971 18),(R (R (R Z2219 u105 105) u111 111) u123 123),Z3539,(R u18 Z971 18)⟩,⟨Z1216,Z2446,Z3763,Z1216⟩⟩,⟨⟨(R u39 Z320 39),Z1510,(R (R Z2909 u119 119) u128 128),Z3951⟩,⟨Z779,(R u34 Z1911 34),(R u63 Z3266 63),Z4127⟩,⟨Z1032,Z2256,Z3595,Z1032⟩,⟨Z1265,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3806,Z1265⟩⟩,⟨⟨Z528,Z1542,Z2968,Z3979⟩,⟨Z797,(R u39 Z2019 39),Z3327,Z4161⟩,⟨(R u18 Z1094 18),(R (R (R (R Z2328 u101 101) u105 105) u111 111) u125 125),Z3639,(R u18 Z1094 18)⟩,⟨Z1355,Z2665,Z3854,Z1355⟩⟩,⟨⟨Z622,Z1620,Z3071,(R u97 Z4052 97)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z2119 34),Z3465,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1182,Z2354,Z3722,Z1182⟩,⟨Z1412,(R (R Z2726 u55 55) u61 61),Z3895,Z1412⟩⟩⟩,⟨⟨⟨Z218,Z1478,Z2872,Z3929⟩,⟨Z726,(R u34 Z1802 34),(R Z3201 u61 61),(R u97 Z4084 97)⟩,⟨(R u18 Z983 18),Z2224,Z3545,(R u18 Z983 18)⟩,⟨Z1225,Z2460,Z3771,Z1225⟩⟩,⟨⟨(R u1 Z420 1),Z1516,Z2921,Z3959⟩,⟨Z783,(R u39 Z1962 39),(R u63 Z3270 63),Z4135⟩,⟨Z1043,Z2281,Z3613,Z1043⟩,⟨(R u18 Z1293 18),(R (R Z2619 u55 55) u59 59),Z3817,(R u18 Z1293 18)⟩⟩,⟨⟨Z532,(R u127 (R u95 Z1588 95) 127),Z2977,Z4034⟩,⟨Z813,(R (R (R Z2060 u100 100) u102 102) u103 103),Z3337,Z4167⟩,⟨(R u82 Z1113 82),Z2332,Z3680,(R u82 Z1113 82)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2678,Z3866,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z632,(R Z1630 u31 31),(R Z3094 u59 59),Z4059⟩,⟨Z917,(R u34 Z2131 34),Z3491,Z917⟩,⟨Z1187,Z2365,Z3737,Z1187⟩,⟨Z1430,(R (R (R Z2750 u101 101) u119 119) u125 125),Z3902,Z1430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z1439,Z2767,Z3912⟩,⟨Z640,(R Z1658 u128 128),(R (R Z3118 u123 123) u128 128),(R u97 Z4066 97)⟩,⟨Z937,Z2179,Z3500,Z937⟩,⟨Z1192,(R u63 Z2392 63),Z3745,Z1192⟩⟩,⟨⟨Z308,Z1502,(R Z2881 u55 55),Z3938⟩,⟨(R Z749 u31 31),(R u39 Z1855 39),(R (R Z3224 u125 125) u128 128),(R u97 Z4098 97)⟩,⟨(R u82 Z1007 82),Z2235,Z3577,(R u82 Z1007 82)⟩,⟨Z1239,(R Z2483 u111 111),Z3789,Z1239⟩⟩,⟨⟨Z497,Z1533,(R (R Z2938 u59 59) u61 61),(R u97 Z3968 97)⟩,⟨Z789,(R (R u39 Z1983 39) u55 55),Z3317,Z4153⟩,⟨(R (R Z1070 u69 69) u81 81),(R Z2300 u61 61),Z3618,(R (R Z1070 u69 69) u81 81)⟩,⟨(R u82 Z1323 82),(R (R (R Z2644 u99 99) u113 113) u123 123),Z3830,(R u82 Z1323 82)⟩⟩,⟨⟨Z565,(R u127 (R u95 Z1597 95) 127),Z2992,Z4041⟩,⟨Z818,Z2076,Z3445,Z818⟩,⟨Z1141,Z2339,Z3690,Z1141⟩,⟨Z1394,(R (R Z2699 u100 100) u114 114),Z3880,Z1394⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z1453,Z2781,Z3917⟩,⟨(R (R Z665 u69 69) u73 73),Z1754,(R (R Z3122 u123 123) u128 128),Z4073⟩,⟨Z961,(R Z2195 u59 59),Z3524,Z961⟩,⟨Z1208,(R u63 (R u39 Z2399 39) 63),Z3759,Z1208⟩⟩,⟨⟨(R u39 Z315 39),Z1507,Z2898,Z3945⟩,⟨(R Z772 u111 111),(R Z1877 u33 33),(R Z3229 u128 128),Z4119⟩,⟨Z1023,Z2242,Z3589,Z1023⟩,⟨Z1251,Z2499,Z3800,Z1251⟩⟩,⟨⟨Z522,Z1539,(R (R (R (R Z2964 u105 105) u113 113) u123 123) u125 125),Z3975⟩,⟨Z794,(R u39 Z2014 39),Z3323,Z4157⟩,⟨(R u18 Z1083 18),(R (R (R Z2325 u105 105) u111 111) u125 125),Z3633,(R u18 Z1083 18)⟩,⟨Z1341,Z2653,Z3847,Z1341⟩⟩,⟨⟨Z616,Z1606,(R (R Z3015 u106 106) u114 114),Z4048⟩,⟨Z822,(R Z2086 u33 33),Z3462,Z822⟩,⟨(R (R Z1155 u31 31) u55 55),Z2344,Z3706,(R (R Z1155 u31 31) u55 55)⟩,⟨Z1401,(R (R Z2721 u55 55) u61 61),Z3884,Z1401⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z1470 u31 31) u61 61),(R (R Z2805 u102 102) u114 114),Z3924⟩,⟨Z720,Z1766,(R Z3198 u61 61),Z4077⟩,⟨(R u18 Z972 18),(R (R (R Z2221 u99 99) u111 111) u123 123),Z3540,(R u18 Z972 18)⟩,⟨Z1218,Z2456,Z3764,Z1218⟩⟩,⟨⟨Z394,Z1512,(R (R Z2910 u119 119) u128 128),Z3952⟩,⟨Z780,(R u34 Z1916 34),(R u63 Z3267 63),Z4129⟩,⟨Z1037,Z2259,Z3596,Z1037⟩,⟨Z1274,Z2594,Z3809,Z1274⟩⟩,⟨⟨Z529,Z1546,Z2969,Z3980⟩,⟨Z807,Z2028,Z3328,Z4163⟩,⟨(R u82 Z1103 82),Z2329,Z3641,(R u82 Z1103 82)⟩,⟨(R (R Z1363 u31 31) u59 59),(R Z2670 u50 50),Z3858,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z628,Z1623,Z3087,Z4054⟩,⟨(R u82 Z907 82),(R u34 Z2122 34),Z3467,(R u82 Z907 82)⟩,⟨Z1184,Z2355,Z3726,Z1184⟩,⟨Z1413,(R (R (R (R Z2747 u101 101) u113 113) u119 119) u125 125),Z3896,Z1413⟩⟩⟩,⟨⟨⟨Z249,(R u95 Z1485 95),Z2875,Z3930⟩,⟨Z729,(R u34 Z1810 34),Z3220,(R u97 Z4086 97)⟩,⟨(R u18 Z985 18),Z2226,Z3546,(R u18 Z985 18)⟩,⟨Z1226,Z2472,Z3773,Z1226⟩⟩,⟨⟨(R u1 Z421 1),Z1525,Z2922,Z3960⟩,⟨Z784,(R u39 Z1965 39),(R u63 Z3271 63),Z4136⟩,⟨(R Z1044 u17 17),Z2285,Z3614,(R Z1044 u17 17)⟩,⟨(R u18 Z1297 18),(R (R Z2620 u55 55) u59 59),Z3823,(R u18 Z1297 18)⟩⟩,⟨⟨Z534,(R u127 (R u95 Z1589 95) 127),Z2978,Z4035⟩,⟨Z814,Z2065,Z3339,Z814⟩,⟨(R u82 Z1120 82),Z2333,Z3682,(R u82 Z1120 82)⟩,⟨(R u95 Z1378 95),Z2680,Z3868,(R u95 Z1378 95)⟩⟩,⟨⟨Z633,(R Z1631 u31 31),(R Z3096 u59 59),Z4060⟩,⟨Z922,(R u34 Z2134 34),Z3493,Z922⟩,⟨Z1188,Z2371,Z3738,Z1188⟩,⟨Z1432,(R (R (R (R Z2752 u101 101) u113 113) u119 119) u125 125),Z3903,Z1432⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
