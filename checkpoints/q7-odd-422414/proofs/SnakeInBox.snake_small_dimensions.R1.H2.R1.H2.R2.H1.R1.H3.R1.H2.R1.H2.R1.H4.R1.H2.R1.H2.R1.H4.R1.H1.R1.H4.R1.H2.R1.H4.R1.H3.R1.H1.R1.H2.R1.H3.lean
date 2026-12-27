import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s2394460 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 1835104) (lf 141838208024582) (lf 141838208024582)) (lf 123708011454617) (lf 7315628109) (lf 132506990543024)) (node (lf 25840603750407) (lf 11879686285) (lf 679955) (lf 909375)) (node (lf 954862087519248530) (lf 7852236853) (lf 136904298930389) (lf 3375425)) (node (lf 121506572230797) (lf 106115489988768) (lf 15571148998) (lf 3424627))) (node (node (node (lf 13355835527) (lf 126458870415456) (lf 13355835527) (lf 13355835527)) (lf 127005338443943) (lf 100949364644900102929465358) (lf 16712114389)) (node (lf 113811198697611) (lf 792729753094504590) (lf 14295916693) (lf 3350935)) (node (lf 118208171532435) (lf 136902151184565) (lf 1558297154291318810) (lf 3408207)) (node (lf 88521357615247) (lf 12027736546106405347334) (lf 132506789404841) (lf 3408255))) (node (node (lf 5033287691) (lf 15637749927) (lf 53331750412305) (lf 66528306077753)) (node (lf 114910844690577) (lf 91882494582086001678942224) (lf 103367511432038939215151126) (lf 3375389)) (node (lf 119307817394325) (lf 4362575917) (lf 794719) (lf 3539291)) (node (lf 53328528793625) (lf 5973286983) (lf 7584194605) (lf 85772107743256))) (node (node (lf 95118293082253) (lf 11678351531) (lf 132506252353741) (lf 2007261)) (node (lf 14161191059) (lf 132504104607889) (lf 48934106505241) (lf 3309863)) (node (lf 2080595979) (lf 4362592287) (lf 106390194929471083827036192) (lf 3342697)) (node (lf 106113677910173) (lf 1663051) (lf 7449731119) (lf 95668115193886)))) (node (node (node (node (lf 9799024774) (lf 113262583201856) (lf 9799024774) (lf 9799024774)) (lf 8265006124671624773784) (lf 14832771277) (lf 7986765907)) (node (lf 81605370651179753903570950) (lf 8707709976289488486540) (lf 14228807826) (lf 8658034785)) (node (lf 47830433718291) (lf 16443187381) (lf 123709622395033) (lf 3506497)) (node (lf 8117288054694580748428) (lf 1679561) (lf 1908841) (lf 3277173))) (node (node (node (lf 13745036271623) (lf 136354877866086) (lf 13745036271623) (lf 13745036271623)) (lf 126455112851590) (lf 113813078204559) (lf 991351)) (node (lf 113811198828687) (lf 1450033) (lf 16443482325) (lf 3383707)) (node (lf 963857191810515078) (lf 136902151184537) (lf 6510321741) (lf 3539279)) (node (lf 720663361889681550) (lf 113812943986823) (lf 136905372803241) (lf 3539327))) (node (node (lf 10403029131) (lf 12416524425) (lf 62128917192777) (lf 113643749955258445950812216)) (node (lf 7674638256168252850312) (lf 106114751783081) (lf 119311441649815) (lf 3408159)) (node (lf 7969822190145161576596) (lf 35738221912093) (lf 778327) (lf 3490145)) (node (lf 18143888220177) (lf 7047159881) (lf 132507057627309) (lf 123155503644696))) (node (node (lf 918828891648401546) (lf 3288703019) (lf 123709085524113) (lf 16443613405)) (node (lf 14161240211) (lf 8855301943827497287824) (lf 53332287234073) (lf 3408175)) (node (lf 87421711769747) (lf 1581121) (lf 123709622460577) (lf 3457387)) (node (lf 123705863954585) (lf 5302214667) (lf 62129454063665) (lf 123155906297886)))) (node (node (node (node (lf 4764852231) (lf 131954281152576) (lf 4764852231) (lf 4764852231)) (lf 1482921) (lf 14832738445) (lf 1666396741098553394)) (node (lf 113809185431691) (lf 91277957943850287122137102) (lf 6241820755) (lf 8657838145)) (node (lf 47830836371463) (lf 1515577) (lf 8265118743802991411352) (lf 3195205)) (node (lf 8117414157133615890572) (lf 1630279) (lf 66527500754985) (lf 3375481))) (node (node (lf 110512261243017) (lf 3825541159) (lf 114363102445710) (lf 974935)) (node (lf 82209907429036952849072136) (lf 62126769446959) (lf 1761367) (lf 3375377)) (node (lf 31337759301641) (lf 1116994424494424216) (lf 15101305045) (lf 3473751)) (node (lf 87421510402190) (lf 118211393151111) (lf 1117020816129196200) (lf 95667175669776))) (node (node (lf 11476787339) (lf 1400875) (lf 132505178595533) (lf 136905641107641)) (node (lf 1812127763) (lf 132504104607919) (lf 118761685926038) (lf 3522847)) (node (lf 1269787) (lf 106115557073053) (lf 6376054815) (lf 3408231)) (node (lf 53328528777233) (lf 13490512009) (lf 7584211047) (lf 86871887822876))) (node (node (lf 25839664226315) (lf 7315267629) (lf 8265082710607389065360) (lf 1056887)) (node (lf 46732801122323) (lf 434227) (lf 136903762043093) (lf 3522863)) (node (lf 85772310036618) (lf 96718788228421268288176160) (lf 123709555343520) (lf 3309933)) (node (lf 88521223381137) (lf 113263389532298) (lf 111225898279995991998988336) (lf 1425454)))) (node (node (node (node (lf 9597689991) (lf 131955220676686) (lf 9597689991) (lf 9597689991)) (lf 56628003282983) (lf 44535523139655) (lf 8121131093)) (node (lf 113810124972175) (lf 97318524477583) (lf 7852499029) (lf 3227907)) (node (lf 118207768879251) (lf 66524816023593) (lf 6241804315) (lf 3162439)) (node (lf 86441664369572614550798358) (lf 47834057990151) (lf 13282196222757367775272) (lf 3219847))) (node (node (lf 1138699) (lf 7046897705) (lf 62127843434573) (lf 66528440295513)) (node (lf 114908697059465) (lf 35737416572945) (lf 65426915254295) (lf 3277077)) (node (lf 84628054252200188107210760) (lf 1414164371881672730) (lf 15101304989) (lf 3359067)) (node (lf 35736342749213) (lf 1035941177416278150) (lf 1630363545496010794) (lf 123154966773776))) (node (node (lf 13624500363) (lf 385067) (lf 114912858284177) (lf 136905573990584)) (node (lf 5570453523) (lf 132503030833297) (lf 53332287348821) (lf 3309861)) (node (lf 237595) (lf 12684992669) (lf 106390194929471084095537232) (lf 3539303)) (node (lf 53330676293657) (lf 15638143177) (lf 909391) (lf 123155772080156))) (node (node (lf 43432789811215) (lf 11879686315) (lf 5839167571) (lf 974959)) (node (lf 117108525703317) (lf 3825639475) (lf 123709622509721) (lf 3506491)) (node (lf 85837127663781805736280084) (lf 106115557171361) (lf 108203214782563847118798918) (lf 3482023)) (node (lf 123705863938193) (lf 6241755211) (lf 132507057660081) (lf 131953073193006))))) (node (node (node (node (node (lf 1138823) (lf 1884262) (lf 1138823) (lf 1138823)) (lf 123708011454609) (lf 14027432139) (lf 132506722107568)) (node (lf 43432789794823) (lf 15906250925) (lf 118211795902611) (lf 778303)) (node (lf 954862087519273109) (lf 93091568025198314593337364) (lf 123709622493337) (lf 3408193)) (node (lf 121508719730837) (lf 106115221553312) (lf 15571148966) (lf 3473779))) (node (node (node (lf 11208417415) (lf 131956428636256) (lf 11208417415) (lf 11208417415)) (lf 127005338427527) (lf 100949364644900102929432590) (lf 16712114357)) (node (lf 96217938911367) (lf 96768768688270) (lf 14832836821) (lf 3482023)) (node (lf 118208171532423) (lf 136901614280857) (lf 1558297153620230170) (lf 3440975)) (node (lf 88521357582479) (lf 12027736550504451858438) (lf 136904835915977) (lf 3441023))) (node (node (lf 2885902347) (lf 12416589993) (lf 62127843434513) (lf 66527500640313)) (node (lf 7674566190327676371080) (lf 106114751783085) (lf 103367511432038939215052822) (lf 3490077)) (node (lf 119309428007061) (lf 4362575901) (lf 6510338135) (lf 3318163)) (node (lf 35736342749201) (lf 7047028807) (lf 1639371844329504812) (lf 86871619387416))) (node (node (lf 112710479126669) (lf 11544125578) (lf 123709085556881) (lf 2007229)) (node (lf 10403111059) (lf 7084346957107568115856) (lf 66526426882073) (lf 3326247)) (node (lf 253979) (lf 516143) (lf 123709890961617) (lf 3359083)) (node (lf 123705863954589) (lf 5302231115) (lf 1974385) (lf 1294366)))) (node (node (node (node (lf 1105927) (lf 117660629778496) (lf 1105927) (lf 1105927)) (lf 8265006124671490523280) (lf 15906513101) (lf 7986765875)) (node (lf 81605370723237347941498886) (lf 1433647) (lf 14363025554) (lf 8658034753)) (node (lf 17044108140551) (lf 12685058197) (lf 136904298930329) (lf 3522881)) (node (lf 8117414157133615939732) (lf 1745097) (lf 66528037642343) (lf 3309941))) (node (node (node (lf 40133852274697) (lf 136355548954736) (lf 40133852274697) (lf 40133852274697)) (lf 126455515504774) (lf 114363102478534) (lf 8121147495)) (node (lf 6420178585566483398790) (lf 35737416622125) (lf 14832803989) (lf 3244303)) (node (lf 1253401) (lf 136901614182553) (lf 6510321693) (lf 3359063)) (node (lf 87971601793174) (lf 127008023060679) (lf 132506789159081) (lf 83572547584016))) (node (node (lf 11476770955) (lf 15637881001) (lf 53331750363153) (lf 113643749955258445145505848)) (node (lf 7674638256168252833928) (lf 97318524493969) (lf 118211661586583) (lf 3440927)) (node (lf 7969822186296669536392) (lf 11658630518499183001628) (lf 778319) (lf 3514795)) (node (lf 35736342732825) (lf 14027399367) (lf 15906480301) (lf 126454038577176))) (node (node (lf 918828892453707914) (lf 4094009387) (lf 132505178546321) (lf 16443482301)) (node (lf 7748434236364146507923) (lf 8855301943827363070096) (lf 66526963769369) (lf 3440943)) (node (lf 87421711769739) (lf 35738222010417) (lf 123709823844560) (lf 3506539)) (node (lf 106113677910161) (lf 5302214667) (lf 111225898279995991999184976) (lf 126454441230366)))) (node (node (node (node (lf 2617434119) (lf 136352327729216) (lf 2617434119) (lf 2617434119)) (lf 1482925) (lf 15906480269) (lf 1666396741098422322)) (node (lf 87420906365063) (lf 91277957943849737030778894) (lf 7852433491) (lf 3162371)) (node (lf 10256524826167014998022) (lf 35737953542169) (lf 9150562459341049888920) (lf 3260741)) (node (lf 1302559) (lf 47834058006599) (lf 66528037642313) (lf 3424633))) (node (node (lf 756688309946753158) (lf 7046766631) (lf 113813011087502) (lf 7986798679)) (node (lf 97316511015053) (lf 62125695688721) (lf 65426915254355) (lf 3457297)) (node (lf 48932092846103) (lf 4094058539) (lf 123709890928797) (lf 3490135)) (node (lf 1318945) (lf 127007486173319) (lf 1117024664621220008) (lf 1179664))) (node (node (lf 13624270987) (lf 3154485291) (lf 114912858316945) (lf 136904835801273)) (node (lf 3422740499) (lf 132503030849681) (lf 118761685827734) (lf 3178789)) (node (lf 17044376608779) (lf 12953559213) (lf 6375989279) (lf 3424615)) (node (lf 53330676293661) (lf 14564335817) (lf 7584211023) (lf 1277980))) (node (node (lf 17043571204103) (lf 7315365933) (lf 8855378520966094717072) (lf 1056879)) (node (lf 46731190542357) (lf 417811) (lf 119311441764505) (lf 3211569)) (node (lf 1286173) (lf 96718788228421268019740704) (lf 1013430876934635680) (lf 3342701)) (node (lf 106113677893785) (lf 13691871370) (lf 111225898279995991730552880) (lf 105564793733166)))) (node (node (node (node (lf 13355786375) (lf 123159664394326) (lf 13355786375) (lf 13355786375)) (lf 56628003266567) (lf 44535523139599) (lf 8121131061)) (node (lf 113811198713999) (lf 96218744414351) (lf 14564368595) (lf 3285391)) (node (lf 87421443301511) (lf 66524816023577) (lf 5570650139) (lf 3211591)) (node (lf 86441664369572614550798350) (lf 56630151012359) (lf 13282196226605859799080) (lf 3416479))) (node (node (lf 5033271307) (lf 7046766601) (lf 53331750412361) (lf 66528440295481)) (node (lf 97317584773263) (lf 62126769446953) (lf 47834326425623) (lf 3162391)) (node (lf 101715631349911) (lf 1414164371210584090) (lf 14832803997) (lf 3391835)) (node (lf 53328528793629) (lf 1035945575462789254) (lf 1630363544824922154) (lf 126453501706256))) (node (node (lf 15944059559947) (lf 3154468875) (lf 132506252353743) (lf 136904768684216)) (node (lf 82814444134824463330082835) (lf 106114751733905) (lf 53332287348809) (lf 3326245)) (node (lf 2080595987) (lf 864795044384964764) (lf 106389051217826615441096736) (lf 3178857)) (node (lf 53330676293649) (lf 14564270217) (lf 909359) (lf 126454307012636))) (node (node (lf 43433863553039) (lf 12684992683) (lf 696403) (lf 974943)) (node (lf 117110136348821) (lf 7852171315) (lf 136903762043081) (lf 3522875)) (node (lf 85837127663781805736280076) (lf 106115288670369) (lf 108203214782563847118798886) (lf 3506545)) (node (lf 123708011454621) (lf 7315497035) (lf 132506789224625) (lf 1572928))))) (node (node (node (node (node (lf 1204359) (lf 1966192) (lf 1204359) (lf 1204359)) (lf 7084274890716363292816) (lf 14832738507) (lf 1085497268139327664)) (node (lf 43433863667727) (lf 12684992653) (lf 14363033811) (lf 14093888997944969642046)) (node (lf 1237015) (lf 12685090997) (lf 136903762026649) (lf 3440961)) (node (lf 121508719730829) (lf 869298094524989600) (lf 127558852591782) (lf 3506547))) (node (node (node (lf 13355901063) (lf 136354475212896) (lf 13355901063) (lf 13355901063)) (lf 95668787273862) (lf 114912858300615) (lf 16443416757)) (node (lf 113810124955783) (lf 96768768655502) (lf 16443449557) (lf 3514795)) (node (lf 711652314142883974) (lf 106115288604825) (lf 1810525) (lf 3457359)) (node (lf 87421577519247) (lf 118211393167559) (lf 136904835915945) (lf 3473791))) (node (node (lf 5033517067) (lf 11879653513) (lf 62128917192781) (lf 113643749955258445950943320)) (node (lf 7674638247921714299016) (lf 97318524526737) (lf 103367511432038389123694614) (lf 3522845)) (node (lf 101715631349897) (lf 4094074909) (lf 6510338127) (lf 3375457)) (node (lf 53328528793617) (lf 5973352521) (lf 16175177933) (lf 1245208))) (node (node (lf 112711552966797) (lf 11678343306) (lf 132505178579089) (lf 1941725)) (node (lf 12013723795) (lf 8855234388183685070992) (lf 53332287332377) (lf 3391789)) (node (lf 221203) (lf 516127) (lf 123709890961569) (lf 3391851)) (node (lf 88521357598865) (lf 630859) (lf 70926084186217) (lf 105563719991326)))) (node (node (node (node (lf 1543626759) (lf 123158187999296) (lf 1543626759) (lf 1543626759)) (lf 160532187676712) (lf 14027432077) (lf 6644457523)) (node (lf 87420906365067) (lf 91277957943850287122169894) (lf 1744981) (lf 8657969249)) (node (lf 47830836387863) (lf 16443220149) (lf 136903761928345) (lf 3547567)) (node (lf 8117414157133615939724) (lf 1745101) (lf 62129454243881) (lf 3342709))) (node (node (lf 92919001391241) (lf 1384489) (lf 936862535504150670) (lf 8121147479)) (node (lf 7600770206283894702214) (lf 35737416622121) (lf 16443416725) (lf 3293455)) (node (lf 31337759301653) (lf 864792845361676440) (lf 6241820701) (lf 3408215)) (node (lf 87971601793166) (lf 118210990497927) (lf 1117024664621465768) (lf 85771570872336))) (node (node (lf 13624254603) (lf 15637749897) (lf 62128917192721) (lf 136905641238745)) (node (lf 1204243) (lf 132503030849705) (lf 118761685926086) (lf 3473695)) (node (lf 7969822190145161576584) (lf 106115557138589) (lf 778271) (lf 3539297)) (node (lf 53328528777241) (lf 14564270279) (lf 131957301805228) (lf 131951596797976))) (node (node (lf 1171471) (lf 7315234859) (lf 132506252353681) (lf 15906611389)) (node (lf 15944596496403) (lf 1466419) (lf 103972048106303450790821912) (lf 3457327)) (node (lf 86871888846994) (lf 96716463925156082222497824) (lf 123709823844512) (lf 3539307)) (node (lf 123705863954577) (lf 614411) (lf 111225898279995991999184944) (lf 131951999451166)))) (node (node (node (node (lf 4764917767) (lf 123159127523406) (lf 4764917767) (lf 4764917767)) (lf 12081004712) (lf 8707854109071898132620) (lf 1666396739890462770)) (node (lf 96216999387271) (lf 97318524510375) (lf 6241853525) (lf 3187075)) (node (lf 10256777027746147745798) (lf 66524816023605) (lf 9150593986187708924056) (lf 3293509)) (node (lf 18144022454295) (lf 56630151028807) (lf 66528037642281) (lf 3449251))) (node (node (lf 900812294115631238) (lf 3825606697) (lf 1712209) (lf 2039929)) (node (lf 114908697059469) (lf 35737416605713) (lf 48934106587159) (lf 3522833)) (node (lf 48932092846101) (lf 1414164371881738282) (lf 15101305037) (lf 3539287)) (node (lf 18144022470681) (lf 127008023044231) (lf 1630363545496207434) (lf 105562780467216))) (node (node (lf 11476885643) (lf 368683) (lf 123709085573321) (lf 136905574121688)) (node (lf 5570224147) (lf 106114751766673) (lf 118211594469526) (lf 3195173)) (node (lf 2080612379) (lf 12953559197) (lf 1843297) (lf 3457383)) (node (lf 35736342700049) (lf 15638077641) (lf 7584210991) (lf 105563585773596))) (node (node (lf 25839664226311) (lf 7315234829) (lf 8855446076609772716176) (lf 1056863)) (node (lf 10182981059645284720658) (lf 1466514) (lf 123709622509769) (lf 3391797)) (node (lf 51131384602653) (lf 96718788228420168508112928) (lf 843875) (lf 3375473)) (node (lf 123705863938201) (lf 1679437) (lf 132507057856721) (lf 113261375242286)))) (node (node (node (node (lf 10134610055) (lf 126458199326806) (lf 10134610055) (lf 10134610055)) (lf 1324083581899038726) (lf 43435743043599) (lf 66528305913909)) (node (lf 96217938911371) (lf 792729753094504590) (lf 14832804051) (lf 3293443)) (node (lf 118208171548823) (lf 66524279021593) (lf 1558297154291384394) (lf 3342663)) (node (lf 86441664369572614550765582) (lf 56630687883271) (lf 136905372803303) (lf 3359103))) (node (node (lf 1812062219) (lf 11879653543) (lf 62127843434569) (lf 66528440164409)) (node (lf 114909770817679) (lf 62125695639569) (lf 65426781003799) (lf 3211543)) (node (lf 119307817394327) (lf 1548349) (lf 14832738461) (lf 3473755)) (node (lf 18144022437905) (lf 1646665) (lf 1941613) (lf 131951059927056))) (node (node (lf 24740957921293) (lf 352267) (lf 123709085573265) (lf 1121530463204868280)) (node (lf 10134659219) (lf 132504104607913) (lf 66526963769431) (lf 3162407)) (node (lf 2080595987) (lf 532543) (lf 106390194929471084095537184) (lf 3211625)) (node (lf 88521357631641) (lf 15638012041) (lf 7449927759) (lf 131951865233436))) (node (node (lf 25840603750411) (lf 15906218155) (lf 712787) (lf 974911)) (node (lf 954848893111279762) (lf 4094107701) (lf 119311441666201) (lf 3309885)) (node (lf 121506840682651) (lf 106115490054320) (lf 108203214782563297027211302) (lf 3539313)) (node (lf 106113677861009) (lf 6241787981) (lf 132506990739664) (lf 1687630))))) (node (node (node (node (node (lf 1204363) (lf 2031736) (lf 1204363) (lf 1204363)) (lf 8264866511433774596240) (lf 15906480331) (lf 7852548179)) (node (lf 81604190059559036492267526) (lf 15906349229) (lf 117661972979858) (lf 8658034801)) (node (lf 17044108140563) (lf 12416622741) (lf 136904298930377) (lf 3473729)) (node (lf 6936696433977169445004) (lf 178126521466952) (lf 15503769766) (lf 3178869))) (node (node (node (lf 13356032135) (lf 131956831289446) (lf 13356032135) (lf 13356032135)) (lf 126455515512999) (lf 114912858267791) (lf 136355885252788)) (node (lf 113811198697607) (lf 96218677297294) (lf 14564368533) (lf 3547567)) (node (lf 963853893275631750) (lf 136902151184553) (lf 6510321749) (lf 3490127)) (node (lf 720663361889681550) (lf 127007486189767) (lf 136905372803273) (lf 3506559))) (node (node (lf 9597722763) (lf 15637815465) (lf 53331750395921) (lf 113643749955258445950943288)) (node (lf 7674638256168252850316) (lf 132503030849709) (lf 119311441748119) (lf 3359007)) (node (lf 7969714099905612644488) (lf 4094009373) (lf 6510338079) (lf 3473761)) (node (lf 53330676293663) (lf 7047094345) (lf 16175177901) (lf 105563317338136))) (node (node (lf 918820095555379338) (lf 1417261) (lf 132506252353737) (lf 1941693)) (node (lf 14161207443) (lf 8855301943827497320592) (lf 66526963769417) (lf 3359023)) (node (lf 221195) (lf 4228243487) (lf 123709890896033) (lf 3441003)) (node (lf 106113677910169) (lf 647243) (lf 62129722695729) (lf 113260301500446)))) (node (node (node (node (lf 2617368583) (lf 126456722931776) (lf 2617368583) (lf 2617368583)) (lf 1417385) (lf 15906611405) (lf 1666396741098553426)) (node (lf 96216999387275) (lf 91277957943850287122169870) (lf 5973385299) (lf 8657969217)) (node (lf 47830836371475) (lf 9002857885867424759956) (lf 9150593986187843240136) (lf 3178821)) (node (lf 8117414155484147122316) (lf 14228750536) (lf 66527500755017) (lf 3252619))) (node (node (lf 110511187435657) (lf 3288670247) (lf 114363102478478) (lf 974951)) (node (lf 82209907429036952849072140) (lf 35737416622097) (lf 9003002018649834406036) (lf 3326223)) (node (lf 31338296188951) (lf 1116998273120764072) (lf 6241755165) (lf 3424599)) (node (lf 87971601760398) (lf 127008023109831) (lf 1080992019110232232) (lf 86871082516496))) (node (node (lf 10403045515) (lf 8560118009301034123400) (lf 123709085573325) (lf 136905641238713)) (node (lf 5570207763) (lf 106114751783057) (lf 972895731106496662) (lf 3490079)) (node (lf 7969822190145161560200) (lf 12953559221) (lf 6376054863) (lf 3359079)) (node (lf 35736342732817) (lf 15638012103) (lf 925807) (lf 136349643374616))) (node (node (lf 17043571204107) (lf 3288702989) (lf 8855446076609906966728) (lf 134156258083004)) (node (lf 29138736029715) (lf 3557187603) (lf 123709622509781) (lf 3506479)) (node (lf 86871888846986) (lf 96718788228421268288241696) (lf 123709823778976) (lf 3178861)) (node (lf 123708011454623) (lf 113813212455051) (lf 111225344864161882050265136) (lf 136350046027806)))) (node (node (node (node (lf 4765048839) (lf 126457662455886) (lf 4765048839) (lf 4765048839)) (lf 1368103) (lf 1695823) (lf 2007157)) (node (lf 96217938927759) (lf 97318524510351) (lf 5973385237) (lf 3195139)) (node (lf 87421443301523) (lf 35737953443865) (lf 6241804363) (lf 3342661)) (node (lf 17044242358287) (lf 56630687948871) (lf 13282160193960348811304) (lf 3187075))) (node (node (lf 900812294652502150) (lf 7046832169) (lf 53331750412365) (lf 66528440393833)) (node (lf 88520417992841) (lf 62126769446957) (lf 48934106488855) (lf 3424531)) (node (lf 84628054252200188107210772) (lf 1414164371881738266) (lf 123709890863261) (lf 3211609)) (node (lf 18144022470673) (lf 963883583378350214) (lf 1630363545496207402) (lf 113259361976336))) (node (node (lf 13624369291) (lf 3154468875) (lf 132505178595529) (lf 136905574121656)) (node (lf 3422773267) (lf 132504104607917) (lf 1777753) (lf 3260709)) (node (lf 2080612379) (lf 12685058205) (lf 53332555800657) (lf 3506535)) (node (lf 53328528744465) (lf 14027399305) (lf 909415) (lf 113260167282716))) (node (node (lf 25840603766799) (lf 90673421238059478307651596) (lf 1728595) (lf 1056831)) (node (lf 86321931657363) (lf 1482805) (lf 136904298930391) (lf 3391803)) (node (lf 85835946946058649289785356) (lf 106115557171377) (lf 1892455) (lf 3457393)) (node (lf 106113677893777) (lf 5436448843) (lf 132507057856689) (lf 126455514972206)))) (node (node (node (node (lf 11208351879) (lf 131955757547606) (lf 11208351879) (lf 11208351879)) (lf 1324114368224616454) (lf 100949364644900102929465414) (lf 1675405039931916340)) (node (lf 113810124955787) (lf 96768768688294) (lf 16443416787) (lf 3326211)) (node (lf 118207768879239) (lf 106115288703129) (lf 1558297154291384346) (lf 3359055)) (node (lf 86441664369572064459407374) (lf 12027664488512367419398) (lf 132506789404873) (lf 3383707))) (node (node (lf 2885804043) (lf 12416524455) (lf 62128917192783) (lf 66528306077785)) (node (lf 114910844559501) (lf 62126769446929) (lf 103367511432038939215151174) (lf 3522841)) (node (lf 119309428007063) (lf 4362575925) (lf 1008927826794610844) (lf 3490139)) (node (lf 35736342749209) (lf 5436416071) (lf 7584194637) (lf 136349106503696))) (node (node (lf 86321394720907) (lf 96218878664843) (lf 132505178595473) (lf 2007277)) (node (lf 10403094675) (lf 132503030800529) (lf 53332287348761) (lf 3211559)) (node (lf 2080595979) (lf 4362592303) (lf 106390194929471084095471648) (lf 3309929)) (node (lf 88521357631633) (lf 8560262142083443769480) (lf 7449927727) (lf 136349911810076))) (node (node (lf 43432789794827) (lf 12685025453) (lf 5839151123) (lf 909407)) (node (lf 954862087250813074) (lf 3825639445) (lf 136903762043033) (lf 3350935)) (node (lf 121506572230805) (lf 106115490054304) (lf 128108608413863) (lf 3391859)) (node (lf 123705863905425) (lf 5436448781) (lf 132506990739632) (lf 1753174))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20b615982bf0fe5 0x20b43d882b10f69 0x17442e988168f63 0x20be1e9838e905b) (w 0x20c621983cb085d 0x1fda419c62b0af1 0x1fe241ac8270baa 0x20d641a85d10bbe)) (q (w 0x1b1a3a7c79f0e9d 0x20de38086c78f3e 0x1baa41cc58b1005 0x1f2a375c7530f2a) (w 0x1e7c380483b89d6 0x20fe0b18198907b 0x1fbc2a081c706c2 0x1c2e353870a9083))) (q (q (w 0x201c421c4eb0f89 0x20a441d8820908b 0x1e4e3ca87929077 0x1b9a423c4fd071d) (w 0xd7c3f846e78f3e 0x71c2a385609093 0x162c31586449097 0x213e00e8008909b)) (q (w 0x1a12428c6c70e89 0x1d12354c6a90f3a 0x1e7c3ce48538f3e 0x215e342874510ab) (w 0x1a8c3aa48598ac2 0x1eea42dc57d0eab 0x7c112485d80ee 0x215642a879090bf)))) (q (q (q (w 0x18ac42685d10d0a 0x218612085b2909b 0x22431c01d0861 0x100c417486580a6) (w 0x1dd2434c43110cf 0x21b63ce886b8f3e 0x114e2298459071d 0xdca22cc6a70da1)) (q (w 0x1e9c342486f8562 0x1a1435387a890e3 0x1de436646d18da2 0xd0c3ee48738dda) (w 0x11340eb856090eb 0x21e608f84d290ef 0x21ee2e785d7104d 0x71c43ec1630335))) (q (q (w 0x1ffc316880690ff 0x21a643484329103 0x220e403862b1005 0x1f84442c259051d) (w 0x71c0e187b8910f 0x190e32185f29113 0x1d143ba83730ac2 0x1174218488b8e02)) (q (w 0x223e0f681ae911b 0x6ba448c8730335 0x1b5c106489383de 0x219a35cc6b90d36) (w 0x13fc32d46d78936 0x1a6c389838690cf 0x1c4e18f82148d37 0x195244ac45b0ae1))))) (q (q (q (q (w 0x4740d748978b4e 0x226e08e87fe9133 0x2a40d6489d8356 0x228604e8008913f) (w 0x228e3f880a90ff9 0x51a450c8a10fe1 0xdc2452c11d09fa 0x1d2c3a448a786ba)) (q (w 0x1c92455c7091153 0x119c2b847258ef2 0x1fa434887e4915b 0x1f1c34887c8915f) (w 0x1c9e3a587269163 0xd3c10a48b38dde 0x22de428855e916b 0x1d1439cc79f0e71))) (q (q (w 0x1be635286f89173 0x1b2437bc79b0ded 0x1be637c873e9177 0x2245ec55f1001) (w 0x3d245fc16902d6 0x1a8438b40f58d72 0x230636d83870d73 0x14d42988455071d)) (q (w 0x23162b685711187 0x1a12463c3af0855 0x113c2b747a38f46 0x1424281838f0a6a) (w 0x14c41c748c9918a 0xc9438948cb8a6a 0x13ce2798846919b 0x5b2376c6a30dd9)))) (q (q (q (w 0xe3a0b6c16f000e 0x804464416f889e 0x233e2a487fe908f 0x15bc284850302dd) (w 0x150440048d18ada 0x1cbe3ca872e91a7 0x235e26188d58d96 0x1bc246cc79f0e55)) (q (w 0xb0c1c046f18d4e 0x220246ec35311b7 0x137440348df8a16 0x1d12470c8010ffe) (w 0x1a9436748e391b2 0x229c41e872a8d9f 0x1a943a4855e8e57 0x239604f81ac8d4b))) (q (q (w 0x852473c8c90ff9 0x2a415148e98586 0x23b6387838691d7 0x1b6a46fc4f911bd) (w 0x1c5c350c20d0d42 0x6b236dc38705fe 0xb2447448ef813a 0x1b5636a820c91d3)) (q (w 0x6c2455c8ab06e1 0x2a40d848f1813a 0x23d6168837c91e7 0x157a47bc0550011) (w 0x1e7c38f48f98a86 0x108c47ec74511f7 0x240623388ca91ff 0x1cb4481c79b0e75)))))) (q (q (q (q (q (w 0x11f4262851f0e5b 0x1f9434587ee920b 0xe3c230856a920f 0x242631085a71196) (w 0x2012485c6590cb6 0x1a3c409490d9202 0x1c94366490f8d0e 0x204a489c4231223)) (q (w 0x209248ac80d0d12 0x245648a86910d16 0x245e40386891001 0x206e3fd86911035) (w 0x246640086910ff5 0xe0248dc6911001 0x40248ec35305ae 0x60e18584ab0306))) (q (q (w 0x10c421580530155 0x60e06e81828157 0x247e1b183650fc1 0x1e72490c7950e45) (w 0x20f63428371107a 0x1f82491c3430fb5 0x1fca3f0c7e506be 0x1f863f0836106ce)) (q (w 0x1fce41086891051 0xd9c14888730339 0x14f41ac818e924b 0x1e9e3a587a6924f) (w 0x180a368c6d10339 0x1dda494c3d307b2 0x176c3fc492b8d46 0xe3423a492d8b9e)))) (q (q (q (w 0x1e7c3b1492f8716 0x83c10983308ec7 0x24c615783728f3f 0xfca499c7950f01) (w 0x16f42ff49358806 0x4740ee81aa926f 0x24ee12182e29273 0x192a113c23f044d)) (q (w 0x484004493d8f22 0x10c24a0c123127f 0x9e410a4943886a 0x251e380836e928b) (w 0x1b4c4a4c7970d25 0x19224a5c20d0002 0x1e6c3bf494d8c32 0x25461548600929f))) (q (q (w 0x1d42149c2590525 0x23bfc77f0f36 0xeea349c6950d26 0x1c09346958796) (w 0x9421849538006 0x10cc34a842e92ab 0x255e13c82628d2b 0xe3a4acc2a7054a)) (q (w 0x38c004495b88ae 0x1a9e35386fa92bb 0x192a37dc0a5035d 0x21ac38f495f8b16) (w 0x1ddc35187068e3f 0x1dde05180088d47 0x189a31fc63f0c1d 0x1de43b4486b894a))))) (q (q (q (q (w 0x9ec13f82a292c3 0x259611e82a292c7 0x10c23b2c79b0ec9 0x17e42e6496788ae) (w 0x46c08b800892d3 0x25b62ba85ba92d7 0x16d43c087950ecd 0x116c2b547818c1e)) (q (w 0x1fe415787bc92df 0x25c614582b10ff3 0x257a3fcc7b10ff1 0x134a4afc67b0cea) (w 0x1d4a4b9c4f5074a 0xebc21949758f2a 0x25e6251838e92ef 0x16c24bdc0a9085d))) (q (q (w 0x25f62fe8601048e 0xe3a4bfc4a5071d 0x13524c0c4ef09ea 0x78c2b749838762) (w 0x261e283838e930b 0xb9a4c4c49d071d 0xcb2173c2e9041e 0x162432d42e98486)) (q (w 0x16ba4c6c3111317 0x263e32a86590496 0x5ba4c8c9610b71 0x2a4219499388aa) (w 0xe0c1828380932b 0x26662a587fc932f 0x31c16d80370185 0x2524387499b811a)))) (q (q (q (w 0xa4387c3870002 0x4e407980ed0056 0x15b2015c1c9026e 0xcc2076c4d1093a) (w 0x3ce1c0837f0486 0x6b209bc467071d 0x10242b64139811a 0x38c44949498ae2)) (q (w 0x11a41c7499d835a 0x2306460820c933f 0x26862b783d30ad9 0x15724d1c3cd076d) (w 0x11342b048ab9156 0x269e3a5877a934b 0x2243cc4f310f1 0x19624d4c04f003e))) (q (q (w 0x1eca4d5c6550496 0x26be3f889ad80ee 0x15462a8810d0331 0x15ba4d8c79b0d91) (w 0x19224d9c20308c6 0x157242ac68510aa 0x240c3d0485790ae 0xf8c1f4870e936b)) (q (w 0x154445d833887d3 0xa1c10a49b782aa 0x15b40fc84729373 0x26ee1c6838b0ad6) (w 0x26f626584c9095d 0xda4dfc2dd0bfd 0x180a1e8c01b07a2 0x238c2b049c18b3a))))))) (q (q (q (q (q (q (w 0xd940cc49c38986 0x7cc1bf49c582c6 0x1cee4d8873a938f 0x26c62848503071d) (w 0x192c15485890c05 0x261a4e4c31b06e6 0x118409b49878a02 0x1da43bc873c826f)) (q (w 0x8523b4c5bb0a3a 0x88c110800904be 0x273642885609397 0x273e1b281550331) (w 0x27463d581b70f81 0xa9a4e9c3af09a9 0x13c217496592ca 0x22e42ae49d580ae))) (q (q (w 0x7940d749d78a3e 0x1d264d3874893b3 0x16042c382410449 0x2340f281a6934f) (w 0x158447e841e834f 0x130446a819c93b7 0x27364e6819893bb 0x6624efc43f0bd5)) (q (w 0x10ec2b048d791ae 0x278e1aa837e93c3 0x1e9e34287a70e65 0xe1a3d0c7a10d09) (w 0x17d432a47178e2e 0x1e74429855893cb 0x1cce3a587328f3b 0xcec429c6a70f51)))) (q (q (q (w 0x21440cc49e78d0a 0x133401284d090a3 0x10bc010842a93d3 0x27b600e843293d7) (w 0x13324f7c20106fd 0xeea4f8c9e90772 0x263a4f9c42b13d6 0x13dc2b549f589ee)) (q (w 0x27e645c855e93ef 0x27942b549fb8a3e 0x21b6436868493fb 0x196a4ffc58b1065) (w 0x28062d28583047e 0x16042c18027076d 0x28161d985869407 0x21862c088610b0d))) (q (q (w 0xcea503c59d0ca9 0x58c2904a0982c6 0x1c5638a83869417 0x8741c386b90dc5) (w 0x1b8e0f789488d73 0x15e42be82330b35 0x283627b89f08b37 0x8523cec79d0d09)) (q (w 0x23f42af4a0f8b52 0x11e41f44a118842 0x23fe47f856088f3 0x1a1239fc74b0e7d) (w 0x1d4a429c33710a6 0x26d428f47539242 0x128c2b849218d0a 0xe5c20f49b58ade))))) (q (q (q (q (w 0x28561d784cc9427 0x1f8250bc59d0bf9 0x1e40cd47e18406 0x286e1c884229433) (w 0x244e03c89130335 0x212a3fcc3690ff1 0x194493484b8d22 0x249e2a689c480cb)) (q (w 0x253243bc68d10ed 0x1a344d2494d8c52 0x21fe2a3887e934b 0x221a4ddc5331375) (w 0x150c4e14887923e 0x26de1b289b6923f 0x276a455c6911155 0x151c4e649c38a8a))) (q (q (w 0x27362a089d6938b 0x222a489c5531225 0x1a74000488b8d16 0x1a7e34f80008d3b) (w 0x234bc6970001 0x1adc06d40018d32 0x1a66369820c81b7 0x9da106c6d90419)) (q (w 0x1bd418142778dca 0xe1e38883868607 0x1a1235bc7a90d09 0x1e6c13b46858f4a) (w 0xc0e3cd830284ef 0x1aca06dc79501b5 0x1d2c36146b38ef2 0x1ad638686b48d87)))) (q (q (q (w 0x1b1235fc70d0d7d 0x1e5c38c46c58e1a 0x1aee3cb86ba8da7 0x1a5a36cc7970db9) (w 0x1e6436a46978f32 0xe1e3cc83868dab 0x1ab2000c78f0001 0x1d0c34e46ad8e86)) (q (w 0x1b763a187148d3b 0x1a7a357c6ff0d5d 0x102c4b4469f8dfe 0x1bd61b2887e8dcb) (w 0x15aa37fc1b5136d 0xe44215470d880a 0x175c1f38a128e23 0x1c6648187208e2b))) (q (q (w 0x1c023a1c34306dd 0xb7410a474b8d52 0x17144be477985ae 0x1e562e382148f1f) (w 0xfca3cbc9110335 0x10c4215879980a6 0x1e960f687e08f37 0x1a7a3d4c9610d09)) (q (w 0xe023f0c111021e 0xc2c07f487f86a2 0x6ac0c4818d01ba 0x25a60fc856e81ff) (w 0x1a824dbc53708c6 0x1c0445349d7846e 0x1e5c21049db8d8e 0x15423cbc0790886)))))) (q (q (q (q (q (w 0x1b3c0cc4a1382ae 0x12041f44a1d90e2 0x288638c851c943f 0x1d5a511c70b06dd) (w 0x15e428e8a258e7e 0x852513c3e7072e 0xdba514c321064e 0x1cec28f4a2b8e96)) (q (w 0x289e2eb8a26945b 0x14c00183bb0861 0x27cc518c3f3145f 0x28d608284d29467) (w 0x183a51bc39307d1 0x1a7c3b04a398c2e 0x28f64a7860e9477 0x1cc251fc6dd0ee1))) (q (q (w 0x15d425f85b512c2 0x290623e83e7072e 0x2c2521c093035d 0xc4409883830552) (w 0x29160de85508263 0x1b1c3c987011391 0xd3410a4a478d96 0xe4c08483e89493)) (q (w 0xe0c15485f29497 0xb92526c3110c82 0x293e1c1837f04fe 0x1dd43c88a4d0c95) (w 0x852526c7910c8a 0x1c741d04a51860a 0x1674501471d8d3e 0x295623b84d094a7)))) (q (q (q (w 0x295e1b986a30be5 0xaa52cc2a90701 0x8426a402b8d7e 0x296e2c485fc8d7f) (w 0xe8a52ec1d31155 0x10fc3ce4a5f8022 0x8e42cb479d8ba6 0x298e08e84d094c3)) (q (w 0x14ee29d853d071d 0x1dca532c62910e1 0x5a40044a678d42 0x29ae1aa838094d3) (w 0x134c26680e70911 0x29be170838094db 0x17f2538c3ab0b01 0x17fa539c3cf0796))) (q (q (w 0x107a53ac60107aa 0x180a52fc42114be 0xfe420f4a7785c2 0x3434f4a7987fa) (w 0x29ee211841f0082 0x19221f8c40707e1 0x22530c64514c2 0xb6c10a4a7d81ce)) (q (w 0xd5c10a4a7f869e 0x10041fc85b49503 0x1d86350876087f3 0x160a541c23d0449) (w 0x15e2542c587079e 0xd0c52e4a5b94b6 0x2a1e1da84d294bb 0xdca45bc8b70331))))) (q (q (q (q (w 0x4dc2b74a898e02 0x89601382249517 0x53a546c397097d 0x60e1bf814d0306) (w 0x2a3e54584ef0ad9 0x2a461c583cb14d9 0xeae1c583ab14d9 0x5340a780dd0201)) (q (w 0x28b651681989527 0x2a1a54ac2e10705 0x48c2694a978246 0x1a9635288709533) (w 0x160254dc06d0359 0x286a112c583044a 0x286e0d884d300da 0xe3a54eca010449))) (q (q (w 0x13c41c74a9f8b4e 0x168c5384aa189f6 0x16041e68a0294e3 0x1434282838e9547) (w 0x143619483828a0b 0x20be2518409105d 0x196a552c32b0429 0xbcc4a54aa78652)) (q (w 0x1e8c499860e9553 0x2ab62c485809557 0x852557c6230429 0x11ec50f4ab186b2) (w 0x2ace21a8602943f 0x2a36317847d1519 0x1e9e31885dd0f4e 0x872524c3511491)))) (q (q (q (w 0xf843884ab5801e 0x24b42ce87f68e23 0xebc2c04ab78bae 0x10ac1e689f29573) (w 0x9fc18682149577 0x15d42bc4abd848e 0xb0436a86f2957f 0xec443184d28583)) (q (w 0xe2c310898e8de7 0x2b0624f838e90c7 0x183c30a82fb0c3d 0x2b0e310838e85f7) (w 0xeec012801b0295 0x2b163a485f08037 0x130425f80150741 0xe2c1d28a6c8743))) (q (q (w 0x2b26028842e958f 0xe1c00b871b073d 0xe1c38d4acb8af6 0xdfc16a8a7e959b) (w 0x2b3e1a988b494ff 0x1a82568c38b0a7d 0x271a569c2b70576 0x10144bc4ad58652)) (q (w 0x2b5e2c4858492f3 0x2b66438873f0a41 0x17f256dc3cf0855 0x11442ce88c7080e) (w 0x256e228895a95bb 0x10c256fc2430c05 0x1e661d788c70f32 0x2b861c4838d0a1d)))))))) (q (q (q (q (q (q (q (w 0x10cc571c0570359 0x10c4432842a95cb 0x7841c048658de6 0x2626202898895cf) (w 0x1e2a574cac30cb1 0x1d242b04aeb8dba 0x892577c5eb15db 0x9742dd4af18b3a)) (q (w 0x8ce119821c95e7 0x285257ac49b0911 0x2bde1d784d301ce 0x2be62c083d910c1) (w 0xbea57dc3090429 0x102c1c74aeb95d6 0x26943a485f295fb 0x11f42604749889a))) (q (q (w 0x2c0623e84be95ff 0x2772581c58b0be5 0x2776318810d08fa 0x2c161c483cd0f35) (w 0x156a583c6230cb1 0x141c4654b099172 0x2c362b8856f1617 0x28861f38a210e29)) (q (w 0x17f2587c6a70671 0x28a2588c38f081e 0x113c4c34b138b8e 0x2c5e1798692962b) (w 0x1e2a58cc3270cb5 0x19342fe4b1b8d3a 0x113456289a4963b 0xb6c16a8214958b)))) (q (q (q (w 0x25764ea895c85b7 0x2c7e1ec82470b65 0x19dc2ca831d0c95 0x56428f431d8cfa) (w 0x29f60118a7c9643 0x1f8a591c1230ffd 0x6cc0dc8b25835a 0x2ca62ec87fc964f)) (q (w 0x3d2595c5e10ff9 0x4d424b82ff019e 0x5e428f823504de 0x1ce41b788a702f6) (w 0x1d343a2870b0d8a 0x125c36d40cf8686 0x5e411a826f07fe 0x13c53440f582f6))) (q (q (w 0x1aa4259851e826b 0xc6c403426f8e72 0xffe08e87c485ff 0xffa24bc1d10fa5) (w 0x155440388e109d6 0x134c24d886887ff 0xdd236dc9830762 0x14cc1c743758636)) (q (w 0x2cbe2b58b2d8a6e 0xdba52ec52b14b9 0x1aa2598c33f0626 0x11043d94b338c5e) (w 0x7c14c8a82966b 0x201443489291507 0xf641c585850b9e 0x200c2ec87fd079a))))) (q (q (q (q (w 0x101c3cd4b378bae 0x10ac2c38a830c02 0x20142ec87fd0862 0x2ce62eb88030b9e) (w 0x200259dc52b1399 0xa9259ec7c51362 0x15844004095812a 0x2d0616982a2967f)) (q (w 0xfca5a1c09b0fe1 0x17ec21982a300b2 0x1a0443e858100da 0x175c40185db0fe2) (w 0x15843a6845908a2 0x19fc22f87b3038a 0x201422d880109ae 0x19cc2ec87fd0b9e))) (q (q (w 0x225a2cb39086a 0xdd2053c0a1014e 0x63c403870b067a 0x82c55087fb0e9a) (w 0xaa416885610f8a 0xa8c0d9813d024e 0x16402681ad0362 0xfcc001800700ae)) (q (w 0x2d143f188a3132a 0x10d433f867309ae 0x117c2ed87f1105e 0xe3c253845b1002) (w 0x1ff42e7880508a2 0x4f659b8b390bb2 0x10ca1bac94109a9 0x126c24349418142)))) (q (q (q (w 0x2d162e788049673 0x1d145a3c8d91601 0xb443fd81db0ac2 0x2d2621a83910546) (w 0x15840d981c51649 0x15458088d90e8a 0x135c1d787ff1692 0xe4433f86790ce6)) (q (w 0x200421a80a1027a 0x2c9622f87b308b6 0x2d264b28229054d 0x2c945a5c5d71005) (w 0x2c96050842f168a 0x2c0459383430e55 0x17f4333818f0fa6 0xaa4168857f0ff6))) (q (q (w 0xebc3ff82a3054e 0x173c2eb88051006 0x1341c784a3094e 0x10941f7805700b2) (w 0x19cc26b80a1164a 0xe4459b867f0cf2 0x176c3f84425827a 0x852212c4250e57)) (q (w 0xafc3d94b258442 0x2d365418582964f 0x103c50b85350a1d 0x2cdc251882f071e) (w 0x200c1d785cf100a 0x1c02287c13d0bae 0xd0c1b84b47968e 0xe4430082a9168e)))))) (q (q (q (q (q (w 0x7d43fd87d30b8a 0x144c54581b30402 0x19cc26b838d15c2 0x2cdc33f86790d02) (w 0xebc3ff85cf100a 0x143c09e85d71006 0x2d46131829e969f 0x2d4e301857f0b8e)) (q (w 0x1a0433983710552 0x20142ed87f1084a 0x4f42eb88030b9e 0x135c5a3837112a2) (w 0x19fc33c86810ce6 0x1ffc2e788050722 0x4f42eb8803075e 0x2d1e13e826292a3))) (q (q (w 0x180c300857f053e 0x10945a94b5585a2 0x173c40285db0fe2 0x2d4e09e85d71006) (w 0x2d4c2fb8b4d085d 0x20142eb880307e6 0x19bc5a6c4250b9e 0x12942878951067a)) (q (w 0x2d543fd8b37071e 0x173c40285d71006 0x4f421285db0fe2 0x6fc0e38b3c8a1f) (w 0x1f8c5aa87fb0a1e 0x4f45a783f312f6 0x20142ed87f1084a 0x10962eb88030b9e)))) (q (q (q (w 0x1fec3e982d114d5 0x15840d981db03a2 0x1ecc58088d90e8a 0x10d422d845f1002) (w 0x19fc33c867309ae 0x20142ed87f10722 0x200c1d787ff0b9e 0x2d3209ec13d0bae)) (q (w 0x175c4018a170b8a 0x173c402813d084a 0x109616982a4827b 0x160a09ec13d1651) (w 0x78c0d6450f8442 0x25ee054843092a3 0x1cb6291872d097d 0xdfa59bc45d0add))) (q (q (w 0x21fa59ec34d063e 0xd341bf487f85aa 0x31c12283d0969b 0x90411440c78186) (w 0x2d3e0f58382848b 0x20025a9c221053d 0x18025aac7b30882 0x25c59a4b5784fe)) (q (w 0x1ff259ac7f11146 0x10fc3d98b598132 0x18c457f4b5b889a 0x201422187b295ff) (w 0xe44318890496bb 0xffc55387fa920b 0x15642c481d309ae 0x2d7e34685f311f2))))) (q (q (q (q (w 0x1ce44958745087e 0x1ff41f385210e7a 0xa8c15489050866 0x173c2958541020a) (w 0x1dd41548b5e920b 0x23e40e987fb0a1a 0x1fc41b1826f0e8a 0x15c02a87d3120a)) (q (w 0x1f1408d8009117e 0x38c0a883ff09be 0x9be2e7868d035a 0x15643a288d915fd) (w 0x9be346810504de 0x55c286c54d0335 0x24163aa8a5a91f3 0x134a3bfc77f0c1d))) (q (q (w 0x134a52dc4cd14fa 0x83c1314a7d95ea 0x1544ac8b490452 0x24d42184b5f9692) (w 0x25625b0c995126b 0x1b5c2694b6380aa 0x260c4ca86d78862 0x9ac4a549838762)) (q (w 0x2a4091898296cb 0x82e168820a9307 0x16411483af1329 0x2a415282a3047e) (w 0xebc02c8b4896cf 0x2b925b4c431085e 0x48c0d74ae5813e 0xd0c0e788a696d7)))) (q (q (q (w 0x2dbe09081aa96db 0x269a5b8c3af0b0d 0x8644a54b73875e 0x2b341cf4b758436) (w 0x253e4a78612873f 0x274a5bbc6f10519 0x1b5e1d789770dae 0x26ac18283790659)) (q (w 0x842c34b798cb2 0xea44b34b7b803e 0x2df62ce858292cf 0x264a5bfc2170519) (w 0x2e062b685710a66 0x232a5c1c5750b6d 0x10141f94b85874e 0x1742e08276970f))) (q (q (w 0xeea13bc34904a6 0xf341dd4349879e 0x16c02e894a9713 0x1762d385fc80b7) (w 0x2e2e03d80850f5d 0x2e2c3f380770f6d 0x2e3622185f29717 0x2bba424c8490ff5)) (q (w 0x1f8a577c68d087e 0x10fc4004b8f86ce 0x1fec44487e29723 0x1f9c0aa87d69113) (w 0x2bbe2e98aee9727 0x1fb45cac1550fb9 0x1fa40aa87d8972f 0x2e4e5c98b9715de))))))) (q (q (q (q (q (q (w 0x14824efc68d13bd 0x1a0c33b852b13f2 0x46c05181ae93f3 0x2e661b187f0972f) (w 0xe025cdc6011009 0x26a414f4b9d86a6 0x11f44e649a98546 0x79c5ce88cc973f)) (q (w 0x1fc25cec3650fc6 0x2e741b188cd0586 0x2e861b287e2973b 0x1fec5d1c3610fc5) (w 0x2e9e24e8488974b 0x27e25cecb9d0ff5 0x1dda5d4c3e70882 0x5645d44777813a))) (q (q (w 0x11041f38a109753 0x284634186810cee 0xa7a5d5ca85076d 0x2ebe1218bad847e) (w 0xa9a5d8c1e51485 0xd745ce4b6396c6 0x90c11f829c973b 0x110422688189767)) (q (w 0x1f7c27587c0976b 0x19dc22088fe976f 0x1fea47fc6830d02 0xdec1524bb986ba) (w 0x48c3bb8bb9035e 0xb0c14e825f0012 0xc841938777042a 0x1c4ac429d9772)))) (q (q (q (w 0x200450887b29777 0x14ac3e94a118ffa 0x2a45088801177b 0x7ac0f78bbb00da) (w 0x9ec1c081b303c2 0xa7c14e8bb90586 0xc8419382150586 0xe4447f429d9772)) (q (w 0x23fe26884d509ae 0x11dc0ac852b13f5 0x1f4c4008b3511fe 0x19dc0d981e103de) (w 0x1b40908bb90d06 0x23fc40049fb9146 0x1f4c26881c909ee 0x27ec0d5813501d2))) (q (q (w 0x1b404b88a30f66 0xa2c00281210546 0x23fc3bb82a291ff 0x8541618b9d0f8a) (w 0x23fe5dc8321064e 0x2401181710361 0x2eee5d487fc9423 0x1409082290dae)) (q (w 0x1f4c3d988011422 0x6cc0f081eb03de 0x97c14d827b0702 0xc9c10a82c311fe) (w 0x2e6414e8bb90642 0x132458f8580853b 0x15c41d5847291ff 0x1d3247fc8ff1292))))) (q (q (q (q (w 0x27e443b83e30056 0x110c47f880109d6 0x1a0c11489770ffa 0x7244028105100e) (w 0xb3c15387d30f66 0x15c5d982a305a2 0x22fc004803900aa 0x6b4090812302a2)) (q (w 0x1f145dc8311035e 0xd8c3f8829d173a 0xc74014805a8057 0x1ad43c980af0162) (w 0x135c21187290e46 0x110c1ba84d10722 0xe0415482d1100a 0x1a0c34082f7060a))) (q (q (w 0x1b414e88071772 0x3a406688a3013a 0x6ac09a87d30392 0x1f1405188a10242) (w 0xac04b87b3173a 0x2eb209ac3630fe2 0x4d419882c904c6 0x1e7c5dc802b013a)) (q (w 0xd8c3f8829d173a 0x4d605182a28057 0x4d415189fb1141 0x2ee40f587b306f6) (w 0x4d61b187f10056 0x98c0018b671775 0x7843e9837b0f3e 0x7ac3d981ef1002)))) (q (q (q (w 0x1fc401581b31772 0x4d45ce829d06c6 0x28c11f82288057 0x107a09ac2a3053e) (w 0xf9c210429d87ce 0xdd60b48b6e863b 0x14dc2b7840d0321 0x23fe11f82a490ef)) (q (w 0x2ae24fcc9ab0659 0x25124fdcaf70ca6 0x15d440149458486 0x2c7e0e487b29423) (w 0x6b25b7c07b0f65 0xc9c1c14b998eee 0x13444f48124975b 0x267e231899e9767))) (q (q (w 0x8525ddc27d0429 0x2f061668bbf858e 0x157a5e1c5d50be5 0x1441314bc5887e) (w 0x8fc1078baf054a 0x162c2f64baf8486 0x2f1e01781468bdb 0x15aa5e4c59d0bfd)) (q (w 0x27f43374bcb826e 0xc1432b49fd9196 0x14825e6c6230cde 0x11ac1c74bcf87ce) (w 0x18bc3bf857888d7 0x29b400283b88eff 0xf642d943b98912 0x2f4e329824b17a3)))))) (q (q (q (q (q (w 0x160a5eac2590b6d 0x8f41124bd78b4a 0x2f6e2d1838e97b3 0x2f7622e809b085d) (w 0x27cc1dd84050f35 0x14ec1ac866e8777 0x15d442d868497bf 0xd8c0ac8ad890b7)) (q (w 0x2f865ce814895b3 0x2f8e40384e30f89 0x854161866b0701 0x196c32a83270642) (w 0x2f962b8856d07aa 0x1674054809708e5 0xe0413d813512c6 0x196419082150586))) (q (q (w 0xe3c25489ab0caa 0x1b8c2b8856d17ca 0xdfc55e8382826b 0x1ffc01586590cb6) (w 0x135c09a880109be 0xb0c5574abd9742 0x198c32c4be58592 0x2f9e5d087ff0056)) (q (w 0x2fa6001802714b5 0x19645f28be706f9 0x200426f87ff0056 0x1fec26b8abd03de) (w 0x2e841b187f106ba 0x2f961ea85b2957b 0x22d6164827f1169 0x7bc5f3c37f0706)))) (q (q (q (w 0x13ac3ff88010056 0x2e8455e880717c6 0xd743fd87f10f8a 0xe342394abd86c6) (w 0xf3c4f84beb8716 0xd4c1be4bed899a 0x14414f4bef8586 0x14c42e6866e97e3)) (q (w 0x1b943374bf3871a 0x19641ff4bf58ad6 0x854185830d17c2 0xb241bf84d71002) (w 0x2e740f383830586 0x2af41b187f11772 0xb3c1eb80348617 0x15b41c181830592))) (q (q (w 0x2e745cb8bb90ae2 0x135c18587f103d2 0xd943f18abd06c6 0xc2e0508b688307) (w 0x22b255ecbf10549 0x2e2a5b4c3891362 0xa925f0c45b08da 0x27ba5f8c2470482)) (q (w 0xf3c32d4bf78652 0x10fc3fe4bf9899a 0x13bc4c94bfb900a 0x26042b84bfd8ade) (w 0x300604287fc97ff 0x1b92442c5db1109 0x3a45d346e58506 0x2cf60f98b3c974f))))) (q (q (q (q (w 0x277a505c54d1415 0x115c02e49df8ba6 0x2bfe2a48afe9807 0x2e825d8c11b1761) (w 0x152c38a47778eee 0x28662a98a188e2b 0x21f2548c3d31521 0x152c546487d8a9a)) (q (w 0x2c063188b00951b 0x2c12509c1b51425 0xd745984b0587a6 0x2bbe2a28aee9663) (w 0x2e325e2c68d1789 0x13ec5fc4b8d8ba6 0x1e9e2a587a697f3 0x2d9a52ec35d14b9))) (q (q (w 0xc1854b678006 0x2ea60e88ba88617 0x266a426c6871099 0x1a343ce499b8006) (w 0x154e2a987968f3b 0x2b12396c5490e59 0x15344ee47978d1a 0x216e2eb885a93bb)) (q (w 0x289a520c6311481 0x4bc0984a278a9e 0x4c64698b92825f 0x291a526c6871499) (w 0x1a2c4e44a478d16 0x33e0c180ce9393 0x2c021b2c36510f9 0x13ec563487d8a92)))) (q (q (q (w 0x2c062a28bc4958b 0x29725c9c5db17a9 0x7ac4cd4a5d8a82 0x1e762a2879c9337) (w 0x28822a9c5d30aa5 0x2a45b04a218a9e 0x216e317885a96c3 0x33a520c54f1481)) (q (w 0xd0c41e40cf82b2 0x2f5631886a8978b 0x108a602c27d0b99 0x150c1cb844100f6) (w 0x4355808a8a87 0x22e02b83f28003 0x15e2355c01d0d7d 0x7bc59f46bf8b16))) (q (q (w 0x60c34186770366 0x1c8c397887c967f 0x301e34186810846 0x1e7c1828baf0429) (w 0xb441c18381173a 0x18d41b187f11772 0xa6456b85f29813 0x302e34086770552)) (q (w 0xc84606c3530429 0x302c1c18381175a 0xe5c40183910eea 0x1d1459f806d180e) (w 0x1fc445181831772 0x1602607cba106c6 0x200c60788050b3a 0x60c6038391072e))))))))) (q (q (q (q (q (q (q (q (w 0x2e841b188a300da 0x1ffc27b8134981f 0x2cfc1b187f1181e 0x4d65dc8ba10e8a) (w 0x2c925f3c02b17cd 0x16145ce879f060a 0x302c2c483830702 0x200c6048805149a)) (q (w 0x1ffc6038391072e 0x19f409a880717ce 0x2cfc3ba81830d02 0x228c0368bb90e8a) (w 0x4d61b187f11742 0xe0c1bf82c91491 0x7443e287d3173a 0x1a0c33b856103ae))) (q (q (w 0x1ecc5dc8b3f0306 0x2e841b187f1012e 0x1e7c09a88008f3f 0x8c09341358e8a) (w 0xac1c182a5173a 0x38c1688b258706 0x2c925f3c893035a 0x2ee444981ad01c6)) (q (w 0xd3c1bf4b259742 0x88c0128584980f 0x162c401802b024e 0x301c5ce8321100e) (w 0xb242f982150b12 0x201459282a90586 0x224c0d680e317ce 0xd8c3f886810cee)))) (q (q (q (w 0x2e843a28b3f0eea 0x29aa09ac1351772 0x7343d987d3059e 0x292424b4a6b83ae) (w 0xdfc16782c90f66 0x29ac3e28b9d0706 0x2cfc09a88010ac2 0x60c34186770e8a)) (q (w 0x2e841b187f11772 0x125e5ce8c06826b 0x1fc416182c9042a 0x1fc2535cbb906c6) (w 0x22d65dc8363116a 0x19bc292826f035d 0xdfc01583090ffe 0x75c3cb85bd116a))) (q (q (w 0x201410a8a6b0f8a 0xb4416182c90f66 0x1a0c34082a9059e 0xd8c3f88bb90306) (w 0x8c0d7426f9742 0x22d64b182148f2f 0xe0c1c0830511fe 0xd8c3f88bb904de)) (q (w 0x92c11f858484df 0x1ffc1cb88030722 0x1a0c2118ba10056 0x303409a88fb0d02) (w 0x2ee41c18381060a 0x2e841b188a300da 0x252a47fc80104de 0xa411d803b04ea))))) (q (q (q (q (w 0xbdc0eb80b1015e 0x8543e285f10be6 0xb0c1648a6b100a 0x24ac47f82a905a2) (w 0x1ecc3a687470d6a 0x25c3cf8421019a 0x9bc03688a30eee 0x1a0c34086771002)) (q (w 0xd8c3f88ba11772 0xc72014c13511f6 0x4d447d86830d02 0x2e845dc899d00da) (w 0xc3432b403b8052 0x48c57f87fe8163 0x4140d68183117e 0x8ee5d08bb91126))) (q (q (w 0xac137c95302e1 0x2ee444981ad06fe 0x1fc43bb823b1742 0xa401d834f06c6) (w 0xb2410a813511b2 0x2ee41b187f10586 0x254c01189588077 0xd8c3f884b1024e)) (q (w 0x2e845dc8893133a 0x1541d78b488477 0x1ffc091800915ca 0x224c0d6899d0476) (w 0x2ee401d87fd1146 0x2e8401483630fe2 0xb0c1648215092e 0xee1b187f11772)))) (q (q (q (w 0x19f408284790981 0xe641c988d90306 0x108c2108777019a 0x23ec340868300da) (w 0xa459288a3026a 0xec1c1802b0ffe 0xd8c3f88ba11772 0x11e42968b208477)) (q (w 0x6ac0b487d307d2 0xe4c1cc80cd0476 0x1ddc3ff84230842 0x2c94015806d1146) (w 0x1a04014803b0706 0xd8c3f88bb90d06 0x4d439c88fb1742 0x7bc5d488008053))) (q (q (w 0x7ac3d981e10fa6 0xee5d08bb90052 0x20120b4c6630cad 0x196c16888070b16) (w 0x132410b8589054a 0x15d40d8857d0af2 0x25dc1c8880316be 0x56429083e10866)) (q (w 0x19f401589830a56 0x1d3c39c86830d02 0x1f4c0f78801026a 0x228c5dc802903c2) (w 0x1fc401d87fd1742 0x5645cf403b86c6 0x6cc0c186770a56 0x7843e981ef1002)))))) (q (q (q (q (q (w 0x1ffc5d08bb90052 0x15d42bd40298076 0xa9c02c89568077 0x4d621a842f054a) (w 0x60e16782d116b9 0x1ecc40081eb1649 0xa9211dc443087e 0x2ee409a87fd0306)) (q (w 0x4d601483630fe2 0xa40c1823b1741 0x8ee5dc83630fe2 0x265c0f581ef16a9) (w 0xa8c13e8bf1042a 0x8ec40286010c06 0xd8c3f88bb90306 0x8ee01484351742))) (q (q (w 0x11e6013857f0489 0x7bc3d9844d1001 0x8fc45a449783d6 0x125c1c18381132e) (w 0x11e45dc8603100a 0x10d41b187f10862 0x2e8411d87fd0052 0x25740d646b5826a)) (q (w 0xb444028497035e 0x1ff421880270d6a 0x2e845dc81350476 0xa421a83630fe2) (w 0x180c12589b8826b 0xe0c1c089970c02 0x200422181ef100a 0x25c59a81830f66)))) (q (q (q (w 0xa421a81351146 0xd8c5dc8ba10fe2 0x4d602c8b468053 0x60e14f8abd168d) (w 0x8ee03682170549 0x1cb21b1c0590d29 0x125e217839107c2 0x16ca35ac0551351)) (q (w 0x1eba3a7c583150a 0x8723bbc7e90406 0x7844f1479f8dbe 0x16663b08598916b) (w 0x259a3b0c1e11699 0x110c40a48ff814a 0x25c44749578f72 0x15a42b38bf4911f))) (q (q (w 0x161a4aec34f06fe 0xf9c2dd499d9756 0xf761ee80369353 0xa224dcc5371301) (w 0xb241be406780ce 0xf5456d4289864e 0x162c32349e38b5e 0x29ae085869e8c8f)) (q (w 0x1c5a542c3e70ff9 0x138c57f4adb95a6 0x18842518658964b 0xf541e9865a967f) (w 0x2d3615987ae968f 0xe0a513c47d144d 0x225aac3250402 0xb741be4af795ee))))) (q (q (q (q (w 0x2e7612c828c96bb 0x15d45ce86eb0af5 0x1bae40180290c5e 0x5ec038834716e9) (w 0xa437886c5110a 0x5ee10c821b00b6 0x11ec1f3844b073d 0x14842ad857908fa)) (q (w 0x1d043a687591642 0x18bc2ba821b02f6 0x1f4c3d9880302b2 0x176c37588d31002) (w 0xc3c0a080fc82f7 0x5ea0a0c2f5042a 0x504066821505ee 0x5063f884d70366))) (q (q (w 0x5ee3178575144d 0x162429282a90281 0xe3c1fa853b0b3a 0xb5c59f86570b4e) (w 0x19642b28b5d05c2 0x23d41be837f0cde 0x5042fb86568283 0xb5c5ae8aaf06fa)) (q (w 0x11ee567814186fa 0x11ec0a085a902d1 0x5a633385fe8283 0x290223dc3e71029) (w 0x2c4c0a046eb8bae 0x289e465856c8eb3 0xde42ff85a70ca6 0x27f2520c14106ee)))) (q (q (q (w 0x2c4e32785a70ca6 0x195433785630bf9 0x17fc1bd856c8ac7 0x2c4c2b186510cc2) (w 0x2f2a2b1c1411482 0x261c32a86210cd2 0x15ca520c5630b8a 0x17d44fe88cb06f2)) (q (w 0x261c520864f0b4e 0xde60a085630b8a 0x81a2b1ca290281 0xa9405e84710152) (w 0x2f6002822917be 0x15ce00482291579 0x56426f8b090a3d 0x1f4c3ff880108fa))) (q (q (w 0x12744f487c511a6 0x29d42b98bdf071e 0x18042048525086a 0x10241c081b3017a) (w 0x1674329866f0fe2 0x17fc53a86010c9e 0xde40a083270652 0x1d642b1835305ae)) (q (w 0x19e1328066817b 0x1ffc3fe847d1441 0x14fc24e89f11006 0x10d429281f708be) (w 0x28fc2e142658812 0x156c2db83e509d2 0x1cfc45487650a42 0x5642bc87570ea2))))))) (q (q (q (q (q (q (w 0x1f4c40087c50aea 0x96440188d30c5e 0x49c0d8455b8bb6 0x15ce21984cd0116) (w 0x27c2b983910ab5 0x81c0338003000e 0x1494145826708e2 0x127424681b3086a)) (q (w 0x2f7c13284090a7e 0xe042c4859d0ca6 0x19842ff8a750c02 0xde40a083290bc6) (w 0x1d642b1835305ae 0x193c2ff40bd817a 0xb5c1a980bd0cde 0x2f60a087590ac6))) (q (q (w 0x17fc33782d715f5 0x1a243524141937e 0x2e4c48b87a8840f 0x215a132c57511a6) (w 0x234c410883b0fe6 0x176c014826506f3 0x1fc411287131106 0x14fe13287da88e3)) (q (w 0x220c2ed80290a56 0x156e3f882251002 0x1f640e487130f91 0x7343d545638f72) (w 0x220c29f857383a2 0xc7c11280290bb6 0x156c2388563042a 0x124034453f8fe2)))) (q (q (q (w 0x8522b1c1910316 0x15bc29f8563060e 0xdec17082d10dca 0x216229fc5bd0486) (w 0x99441046538d12 0x194a132c8830bb6 0x176c44182651086 0x7cc0f08ba1044a)) (q (w 0x6cc23888070ab6 0x201a238c8d30fe2 0x220c13288450ca6 0x8fc01485830bb6) (w 0x6cc3f88471064a 0x21f43ff426591a6 0x160455c839108e3 0x17642eb87fd1006))) (q (q (w 0x1d1446c802910b2 0x234c0d986290ac2 0x156e42288070d12 0xc00f82630545) (w 0xc7c2ad88008e27 0x16f41328baf042a 0x5640b187d084cb 0x152c2a687e68ab7)) (q (w 0xa762ec829c8ea3 0x148a3abc7510ffa 0x240c2ad8751150a 0x12bc23b87570e42) (w 0xe44198838f060e 0x1d5e2c18581047e 0x8fc11387130451 0x1f1408687fe844f))))) (q (q (q (q (w 0x244a3d4c7e30eb3 0xe443fe87b30ab6 0x176c08287a909a6 0xc743fe47f38fc6) (w 0x6743668725063b 0x176c3a887e30fe6 0x89c0c187f117c2 0x119c22d84350eae)) (q (w 0x7ec2b48ba108da 0x6cc132820103de 0x14fc3018381086a 0x5042e385c50cbe) (w 0xddc0b44141817a 0x6f40e087b8844f 0xa3c439836484cb 0x1a242ac453f8052))) (q (q (w 0x21c445487c509d6 0xa42ed88070d12 0x220c2aa88d30fe2 0x1d4448088008ea3) (w 0x10d41128215063e 0x17fc2fe82d105ae 0x5042928665137e 0xdf20a0c0bd044e)) (q (w 0x14fa0b4c14102d2 0x6cc0f787e3135e 0x1de412c834f06fe 0x89e16882e10552) (w 0x1d4614788b30841 0x20043f885db044d 0x89e0b482d10282 0x1d5e2de83e10b71)))) (q (q (q (w 0x1ada29fc0770a7d 0x245c34247f396ee 0xa42aa88d30dda 0x170c5c183789077) (w 0xdfc3b881b303ce 0x36419e83470d3a 0xf941f6851f0672 0x279c39f86f70eca)) (q (w 0x1a2443887a115b2 0x2214146800f100e 0x1f4c29581591076 0x176c12c82251106) (w 0xa42aa88d30bc6 0x1fc416e82a9017a 0x22d40b482d1044e 0x1dc3f140d98282))) (q (q (w 0x1adc37882a9110a 0x1ecc2aa88d31742 0x1a2431485db05c2 0x9640e2853e8283) (w 0x5043df87ef0bb6 0x1fc406c82e10552 0x2f40b482d1044e 0x5060f5838081b3)) (q (w 0xdc20b4c02910a5 0x169458c42278562 0xde63118914868f 0x2e61eb80b90069) (w 0x6bc0d580df028e 0x1ec440840df822e 0x1a2c415477192e2 0x14dc4d847b18d1e)))))) (q (q (q (q (q (w 0x20ee16783809057 0x2d02421c3231549 0xb541c04845812e 0xe5c2ee842290a7) (w 0x22ce292818c90e7 0x26fe0b180770335 0x14fe2ed82590a7d 0x28124f0c4e713c1)) (q (w 0x8e42cc49fd8446 0xa3c007821e8b33 0x2fc43a7421f851a 0x1b6410f474f8b06) (w 0x25c0d64a058d32 0x28fe4b085b69443 0x4e2520c0a10545 0x57c349413982d6))) (q (q (w 0x29d62ce865682bf 0x1ada542c22117ad 0x71c5154aa5961e 0x162449b4a2b8a8e) (w 0x2b6622e8570926f 0x15c42b68533133d 0x2ba584c9b71362 0xafc5c64b0f80b6)) (q (w 0x4a607b81289627 0x91258cc44515b5 0x264c2b54b3f803e 0x2dde2958b2096bb) (w 0x642249c4930c3d 0x140c4cf4b9d894e 0x2cca5cfc56d0ade 0xc7c4f74ba98bae)))) (q (q (q (w 0x15bc372866e93df 0x191e34386469757 0x2f5e014852b0d49 0x1804494840f071d) (w 0x56e0ad815e97cf 0x139c2ac415f8d32 0x301e190837e97eb 0x17141c74c09842a)) (q (w 0x3036310895a9817 0x124e30884930c29 0x18460f6846d0add 0x2cda4b4c46d12d1) (w 0x128c5f34b378406 0x303e22d860297cf 0x13b2608c6510ad9 0x2a7a276c3870e6e))) (q (q (w 0x172630086030b92 0x1724232c46508d5 0xcd612c833488d7 0x170a2e4cabd16a1) (w 0xfec2e1473794ce 0xfec3b985c294cf 0x1e843b285ba953f 0xd925a8c62f0aea)) (q (w 0xa45d44c13810a 0x9645bf85829753 0x30564c3856c96ff 0x2e7a60bc4691195) (w 0xe442c24b9f83fe 0x306e15787b29833 0x214260ec2b906e5 0x12f64e6855d097a))))) (q (q (q (q (w 0x12f425984b91459 0x12e605089648967 0x2f2225ec04b031d 0x11aa143c28704fe) (w 0x173c40c446b85b2 0x167440248518bb2 0x10fc3de49659006 0x205a516cbb50f6e)) (q (w 0x19625dac5e10bbe 0x18cc4014c1f8cd6 0x16a416f86029843 0x30043f14c2388be) (w 0xbfe17f87c49803 0x20f260cc2171831 0xc8c32c4c258562 0x12d428f4c278c46))) (q (q (w 0x21b45e144b58e7e 0x45434b86bc90db 0x1af61c8887c822b 0x2012614c5d51009) (w 0x2872615c7b3089a 0x12cc42b8871096a 0x1ccc28c84c08967 0x12d64388857143a)) (q (w 0x2062616c6290d6d 0xdc2617c5e10baa 0x16245594c1b9836 0xfc602c83f09567) (w 0x30c6404807b0f69 0x23e23b7c6930edd 0x58c2594c3388b2 0x30d60b18a1c8967)))) (q (q (q (w 0x196a61bc1590fad 0xfdc2904c398b3a 0x14a43d086a51206 0x3de07b800887ef) (w 0x14fa61dc6210cb1 0x1a3c6124c3d855e 0x74c0ed87ac984b 0x2fd621d8bf4987f)) (q (w 0x287e2908a1f0a3d 0x310625184ab028d 0x69a610cc210ffd 0x74c5e241a782d6) (w 0x1c544014c438d22 0x5940b3869c988b 0xe4455689de988f 0x2ab60dd87d493bf))) (q (q (w 0x1f52504c2591411 0x171450b4c498a56 0x2bfc0ca851e9897 0xfb4291419588fa) (w 0x18bc4014c4d82c2 0x314605e8804989f 0x201a619cc330e81 0x55c2a94c5198a2)) (q (w 0x26fc3db455387ce 0x2d343f64c538fce 0x31560fe8a94969b 0x315e40c82b30f6d) (w 0x273a62cc1551431 0x7043e34c5b8376 0x304c3fe4c5d838e 0x71c0ec87c298bf)))))))) (q (q (q (q (q (q (q (w 0x137c08684b498c3 0x318e1cb8826896b 0x1eb216ac2d50281 0x15ce2b987c103ae) (w 0x23e216ac35305a9 0x75c3e14c65810a 0x7043d54c67838a 0x2a52633cc670f5e)) (q (w 0x7dc5374a9583ee 0x2bfc46a892698d3 0x31b621f885898d7 0x145243fc1f710fd) (w 0x2e3c6294515871a 0x2be41d58860971f 0x18bc40b4af9875e 0x285424f8a6c98a7))) (q (q (w 0xebc2694c6f875e 0x24f6354893c98e3 0xebc4344c738b16 0x9426489a298eb) (w 0x31de14182e49347 0x21b6315858b10d9 0xa3a4b6c25912d9 0x5ac47248919122)) (q (w 0x2b8e0468ae291cb 0xf7263cc09f0361 0x6405c424d849a 0xf7614587708173) (w 0xce219bc029066d 0xa419d43398052 0x1dc601488848677 0xa722a7c54f10e5)))) (q (q (q (w 0x1a3c589429d8a96 0x15062a08b7690e7 0x3132442c54718b5 0x77c09c4b138a9a) (w 0x2cce0148b328273 0x21ba2a1c5e10a85 0x15144f0486f8d1e 0x17b634385ec93c3)) (q (w 0x2fd2498c35f1261 0x1406f4b778d12 0x26fe1b389be81bf 0x154a584c1f11611) (w 0xa44f34553836e 0x151e2a388b693cf 0x1d4245bc21312b9 0x1a343a447518bc2))) (q (q (w 0x25763488a2a8e93 0x2f12515c0291549 0x15240ca4aa58052 0x2d462eb8b50832b) (w 0x27fa5e2c1e71131 0xd7c43749ff8ba2 0x278634489e090df 0x2dda2f6c5d10bd9)) (q (w 0x152c5e745458a8a 0xcd6014833496ef 0x28224dfc54d137d 0xd844ae4a098052) (w 0x152e2a58a1e92bb 0x1aae355802114f9 0x1dc250fc1591675 0x2253ec1511536))))) (q (q (q (q (w 0x2e742b64a9b8272 0x6f43d645338a66 0x27464e887c29677 0x15c25cec1b5139d) (w 0x6d459d4bcf9362 0x140c5454b3b93a2 0x1b3c1b245038ada 0x110c2a74bf590e2)) (q (w 0x316e0ac87da989b 0x20b441385dd1031 0x31ce2e88c72905b 0x17221a8c35111b5) (w 0x175c3ed42418482 0x28d61c88a3491b7 0xce25dbcbb70fb1 0xcda63dc2a304a2))) (q (q (w 0x26040764c7d82aa 0x2952076c463133e 0xb845f34a5589ae 0x205a63fc5710ade) (w 0x7243d74c818bb2 0x274659d89d10fa2 0x2dda59dc2c90705 0x5642958b011172)) (q (w 0x32160ac8b769907 0x321e3f589cf0fb5 0x2692429c35310a5 0x31843f24c89838a) (w 0x17c1044c5d98ba 0x2762104c0c9018a 0x10fc14e49d9812e 0x322e385886e98c3)))) (q (q (q (w 0x322a576caed1785 0x1584576874d0c76 0x1a8c437463b8562 0x1aa431c863d1786) (w 0x1f9231cc2b11116 0x71c3e8463d955a 0x31ea31ec63d03a6 0xbe456d4aad8d4e)) (q (w 0xfdc0b48449091e 0x2f5c2a0836f10ae 0xd0c2958c4302b2 0x21c439f86a90e02) (w 0xd043504adb8052 0x215c52a851e98f7 0xfa252ac8710e7e 0x41452a4c8b8106))) (q (q (w 0x1d2c4984a55943a 0x175c407474b86be 0x2b2602c8ac8991b 0xe3a60ec3191839) (w 0x101c4be4c8f8f1e 0x32463cd842b0712 0x324e1c68451191d 0x320264ac95b0855)) (q (w 0x13c34a4c818bae 0x7643d5469580ae 0x2ddc3f347ab83b6 0x1f540e887b4992f) (w 0x143554c3f987e 0x162c18d8a568d57 0x326633f86830cea 0x326e46988cb0ad5)))))) (q (q (q (q (q (w 0x1fc2563c4f5158d 0x13d46474c9d8546 0x327e22d84f709de 0x3286469845b1936) (w 0x1e642038a830c01 0x328e4638b7118ea 0x2be22a6c54d0fc5 0xe944654ca39946)) (q (w 0x290e0918a42994b 0x832653c11d13b1 0x253430d86dd04ee 0x1eec3fb85930b2a) (w 0x19244af864b0fb6 0xdcc38187050f26 0x19ec34186750ff2 0x13245af88f284ef))) (q (q (w 0x1534054897b0762 0x164c13b88068b27 0x1fec65082ff100a 0x7b40f78ca307ea) (w 0x13bc4c081b303c6 0x326c2b784d709f2 0x26642a688d31196 0xc1f94277919e)) (q (w 0x192608d86fa8b27 0x15c421881a312e5 0x15344cc84f5074a 0x9de467827711a6) (w 0x2a6233dc2bf1931 0x233a381c54d0762 0x21cc402470593ee 0x2a8a3fbc7fd0f66)))) (q (q (q (w 0x2b1464d48738b3a 0x9dc46985651332 0x234c13b8705119e 0x15c427b88ce8e0b) (w 0x9de13b88d30e0a 0x19ee13b84350cf5 0x15b2382c9970429 0x234c27c88cf83d2)) (q (w 0x230c469494d8a9a 0x15b2461c99904ee 0x26042b6495f83de 0x15344af88d292e7) (w 0x266422d8804932f 0x1eca54cc8d304ee 0x2a6440388030cf6 0x9dc469899908ba))) (q (q (w 0x116c57c87c50366 0x9dc461894d1332 0x9dc227897311a6 0x19ee46188d31332) (w 0x19ec3fd8981132d 0x234c4cc844f1186 0x19ee2a487ff04ee 0x12742548a1513e9)) (q (w 0xaa452b44a989ee 0x19645b385890622 0x2bdc6378b730b02 0x19fc3418675075e) (w 0x1fec38184350a9a 0x12a42b681b3132e 0x9dc22d84551326 0x19ec46984f71332))))) (q (q (q (q (w 0x13dc4c988631532 0x19ec13b899908b6 0x9de2a487ff11a6 0x12a609180a50361) (w 0x4022a4c93f035d 0x4060a3814d060e 0x134a0a3c1830c01 0x1eca2a6c021003a)) (q (w 0x1eb233ac7fd00f2 0x30d233dc1c30372 0x58c28f467f84ee 0x249c39d868384ee) (w 0x230e0b18a548e07 0x319c3e482650fd1 0x20240ed87b684cb 0x6d43f248d3902a))) (q (q (w 0x1f0249fc7d50f8e 0xc843b0494d837e 0x69c5d88a6892e7 0x7543dc41a78356) (w 0x2dda0eac7ab0f92 0x71c40047ab8e76 0x31a43d947c98fc6 0x11a42b849979492)) (q (w 0x25360dc894c9333 0x15c24fac3251675 0x204252ac46903fe 0x21e23d8c90f0f62) (w 0x18f440043ad875a 0x21e61c48ad08c7b 0x230e13b80291185 0x2042487c3150d31)))) (q (q (q (w 0x1f8a534c68d0d22 0x1a1c3f647038e06 0x1a1c4034a998fde 0x80c4cc4ad1900a) (w 0x2cee0fb883a9333 0x20425b3c4f51195 0xbfc1b9487590ea 0x1f4a633c7fb186b)) (q (w 0x72c3e14c6982ae 0x1f0e49f894d0fa6 0x252113c35f044d 0x1eac0cd40958446) (w 0x1b4c1d1419b84ee 0x127425189f08f57 0x25360e18a18927f 0x11a623481ed0ae1))) (q (q (w 0x31963ed8c650fd5 0x1ebe3e881cf0f5d 0x22f2490c2771241 0x19ec3d748bd84ee) (w 0x27c449f83b88cf7 0x1ebe31488068773 0x24fe59689b90755 0x6720ccc2770331)) (q (w 0x9dc25f419d84ee 0x158613b8560897f 0x67a2aec2770ab9 0x9dc290419f84ee) (w 0x147e13b851e8a43 0x157a28ec2770a39 0x9dc2ac455f84ee 0x130e13b84c28ab3))))))) (q (q (q (q (q (q (w 0x1302262c2770989 0x9dc29144c184ee 0x222e13b888a8a47 0x108a210c2770841) (w 0x9dc20f442384ee 0x1b4613b86d0883f 0x215a492c2771249 0x9dc455485784ee)) (q (w 0x269613b89a49157 0x1aa24dcc277139d 0x9dc42a46a984ee 0x1ade13b86b690ab) (w 0x1e823d1c2770f45 0x9dc43847a184ee 0x1a1613b868490e3 0x29ea4e7c27714bd))) (q (q (w 0x9dc4f34a5f84ee 0x287613b8a1c93cf 0x29e2532c27714c9 0x9dc50d4a7984ee) (w 0x33e13b80ce9437 0x1da253dc2771665 0x9dc1d0476984ee 0x216613b88588743)) (q (w 0x216a590c2771641 0x9dc555485b84ee 0x2cce13b8bd49557 0x1a92552c2771549) (w 0x9dc42646a584ee 0xc7613b831c909b 0x1d223a8c2770ea1 0x9dc0b4474984ee)))) (q (q (q (w 0x194e13b865282d3 0x2ea2103c277040d 0x9dc41e4ba984ee 0x2f5613b8bd6907b) (w 0x1fca5a8c27716a1 0x9dc61647f384ee 0x12ce13b84b297af 0x28aa1fbc27707ed)) (q (w 0x9dc6214a2b84ee 0x12d613b84b4985b 0x2242612c2771849 0x9dc639489184ee) (w 0x2e3e13b8b8e9887 0x20fa5fac27717e9 0x9dc5ce483f84ee 0x24f613b893c973b))) (q (q (w 0x1d2a576c27715d9 0x9dc636474b84ee 0x21b613b886c98db 0x18e231dc2770c75) (w 0x9dc46b463984ee 0x31be13b8c8891af 0x321a56dc27715b5 0x101c518427784ee)) (q (w 0x31ce22d860113e6 0x235a643c73b0a41 0x322633b8671021a 0x3266036807b1939) (w 0x130a64dc01f0451 0xb443f84c9d8e66 0xba617486049943 0xeec4f98003170d))))) (q (q (q (q (w 0xa7c59f82a28777 0x2e1e1f38420967f 0x1ff260fcc1f0ad5 0x1e40ce4ca38846) (w 0x28f651e86c89953 0x108a355c01d0d55 0x17c0c44a35946a 0x139427487169957)) (q (w 0x32be184832c995b 0x1d42658c3910845 0x312a3a8c3e704b2 0x2442184cb388c2) (w 0x32de5f38570996b 0x1dd42af84010be1 0x2b02222c4450e8a 0x2b0632d86590b4e))) (q (q (w 0x10de21b85290abd 0x1a7a3a4c5890e91 0x1d142b04cb9820e 0x8c41464cbb8d8e) (w 0x4c1188b64851b 0xa4414780d10086 0x1164378819d0a1a 0x171c5ab404385fa)) (q (w 0x2d963108a0696af 0x32f650b82831381 0x19f433886390c75 0xa3450246398cf2) (w 0xdcc0218370851b 0x22a42ac40438e16 0x18ee34484dd10e2 0x25aa0c0c1810185)))) (q (q (q (w 0x69e0d3867d8272 0x309235ac0070d69 0xf6c01b4c2586be 0xf6e12c89e6806f) (w 0x30924f3c1e70355 0x24d42194c258baa 0x33060608474997f 0x148a661c47d1241)) (q (w 0x1a3c4024cc588fa 0x19c43c04cc78ff6 0x1a2c40347818ce6 0x332e39d85229993) (w 0x14322e1c76f0b85 0x8123b7c72908b2 0x84c191893b0152 0x14fc3f44ccd8176))) (q (q (w 0x14fc3f24ccf8f72 0x334e485891899a3 0x2b1e4b78ac71195 0xde410a4cd5922a) (w 0x300c2d385c70caa 0xdb41a187d899af 0x203a1b6c6770d22 0x25d4380836d157e)) (q (w 0x1f8c1b286cb0d8e 0x1b405483910c7a 0x19bc4ac8a6d0a7a 0x85418282290616) (w 0x1bcc33986711276 0x162456e83110552 0xe3c2e285fd0c9e 0x256c563824319ae)))))) (q (q (q (q (q (w 0x1ed21b6ccd519a6 0x2224667869119a2 0x1f54481854095bb 0x298c34886e908ee) (w 0x2b7419688010ee2 0x1fc4202842f00da 0x2f7c5ab82c70cde 0x193c154836d0426)) (q (w 0x335c1c785c50bfa 0x334c4ad8ac70486 0x169c605436d99aa 0x256c1b686030c02) (w 0x39c432436d99aa 0x2032432c4cd09a6 0x29a653488230d1e 0x3294534899310c9))) (q (q (w 0xdb453489930ad6 0x2de41098bf286db 0x4ec4d58865865a 0x29a446286210cb2) (w 0x218e3d8886318e2 0x218e4318ac71231 0x13dc48d436d86da 0x2b765ab82e29237)) (q (w 0x246e1b6891b0ff5 0x19ba605c2990b0d 0xb8c1098b5710d6 0x17f42d08c0b10d7) (w 0xebc63a85c50c02 0x13d464788cb071e 0x24543d8845b09de 0x1fea1b6c36d1236)))) (q (q (q (w 0x188432a491b9992 0x32962fd895b191f 0x9e4664cac904c5 0x90c561865c999f) (w 0x1154227829717e2 0x329453482e705d6 0xa5e48d8279199e 0xc144d5827b0429)) (q (w 0x14c4602866f0cb2 0x1154227838f0c42 0x1be419c4ca594d2 0x11f41a181591642) (w 0x9443fd86910fb2 0x2841b146f98a4a 0xd8e13082630006 0x206c22b853b0df1))) (q (q (w 0x246c652845b06da 0x2084348880e8df3 0x171c13d866e999f 0x18845b286f906c6) (w 0x246c1b68ca512b6 0x169c1f989f28df3 0x18043018ac90b8a 0x195448d4ca59382)) (q (w 0x334e23e880a99a3 0x334c347847d103d 0x13140098a3a99a7 0x1d54399857d0b36) (w 0x1da43c1878507da 0x207c41385750c1e 0x28fa009c6730ce2 0x183c3bf87830bca))))) (q (q (q (q (w 0x4c347880f0aea 0x334668861719a6 0x27cc1a48009077a 0x1e6c1f9839113d6) (w 0x18d433986711592 0x15ac29a852504a2 0xa5c37c8ca514d2 0x1e6a009c36d1236)) (q (w 0x14d4009859b970a 0x1be46528a690ad6 0x4e48d836d052e 0x2b7a14bc45b1231) (w 0x169c51945e58b52 0x18044e086030b8a 0x1dfe5ab8a508df3 0x17dc32783bb0cdd))) (q (q (w 0xeee37c85a70b3a 0xea45a48ccd1781 0x19a4171879b140e 0x14d44658c030b8e) (w 0x24644b788950a72 0xa5c37c80130bca 0x2e0a009c36d1236 0xea612c8ccf0ce6)) (q (w 0x19a4519c56b1231 0x28ca51dc5f70cba 0x27cc51783f3080a 0x4c51d8c03142e) (w 0x246c1b682970df2 0xf846624013998e 0xde4191865c852f 0x24542f2877e8cbb)))) (q (q (q (w 0x28ce58280128eff 0x1f3e3e7868b0f8d 0x14044f98cb3071d 0x28cc48d891908b6) (w 0x27ce663836d0026 0x1c403a81090d25 0xbec1478aff0f0e 0x1d9c24c86f10e5e)) (q (w 0x183c2dd87690eda 0x542e1407188fa 0x1004129825b0212 0x16ec57f887d0a3a) (w 0x2584399873f0b6a 0x1d623e87830f0a 0x19342d48add0cdd 0x11442e286f90bfa))) (q (q (w 0x23ca129c01306da 0x2e24396802502a2 0x135c338897b0722 0x116c6498a3084b7) (w 0x28cc1b689150f62 0x2a04102476993e6 0x1ffc1f0847d04b6 0x27cc37c82c7059a)) (q (w 0x19bc1b687690026 0x142c12985fd0c9a 0x101c5868a3312f2 0x27cc3b48013130e) (w 0x1d412c807084a7 0x1c63de87f10ff2 0x96c3f6810d18d5 0x1f3423e857500e2)))))))))) (q (q (q (q (q (w 0x6cc129881f104e 0x19dc3398671161a 0x27cc1f084d706da 0x142c3fd868f0d16) (w 0x14040b787690026 0x24643b48a330026 0x1f7c34587d480e3 0x5640b1890703c6)) (q (w 0x1ffc23e872d00eb 0x10c44da83910ce2 0xfcc3d8805308b6 0x135c1b6838d0a02) (w 0x24644f983e10026 0x1684435860084a7 0x32fa12dc7b10bfa 0x1d439683911816))) (q (q (w 0x180412d87ff08fa 0x23244bc840707de 0x1ec4289845b1362 0x4c26b836d0ce2) (w 0x1c44f983e11466 0x269a12dc2531232 0x98c175820511d6 0xcd23b4c21306ae)) (q (w 0xbb414886e90dee 0x68c3f880eb07ba 0x81408188eb0342 0x85413d835904fe) (w 0x24337833d0ed2 0x161c32685a5042e 0x1b42148b7b0b02 0x121428586770ce6)))) (q (q (q (w 0xfbc203836d04a6 0x27cc00989871966 0x3ae12d80711232 0x40e3ee868f0fa9) (w 0x19c423e81590e59 0x1fb434787e48343 0x40c0b18985040b 0xe4423e81a10e5a)) (q (w 0x261c65980eb10d2 0xf8400984d70ce2 0x96c129807113e6 0x24642b7836d0ffe) (w 0x2464519816e80e3 0x25e403840eb84a6 0x4c51989f301d6 0x1f3434787c68027))) (q (q (w 0x202c347881e80e3 0x21a403689dc81d7 0x55c0758c890722 0x32cc081820500e2) (w 0x19dc27b8501130e 0x7b40d9856b09ae 0x4c2b781ff03f2 0x144c05d8c7482df)) (q (w 0xe241c685c50c02 0xe4464487ce8343 0x1cbc23e84c084a7 0x19dc0d985510d96) (w 0x4340fc810302ae 0x7b410281ff00e2 0x19c427b80eb0026 0x1174534407189ae))))) (q (q (q (q (w 0x10c2075c01308be 0x40e3008a730176 0x1ec407580711619 0xf3c3cd407194d2) (w 0x198429a88cb0caa 0x1ec453480710ad6 0x40c465407181d6 0x4c332891915b2)) (q (w 0x19ba081c07101d6 0x8541bc86590efe 0x2454611860105b2 0x4c07581030ad6) (w 0x218c1dd41ff80e2 0x197c1c786550cb2 0x335c0ff85c50cce 0x40c2b589151846))) (q (q (w 0x40e03880eb0026 0x1fc411289610751 0x21f416985f70e62 0x2a841c8881b0df2) (w 0x3ac2de85c50f36 0x2454611810309ae 0x2aea0ffc0710026 0x1e6c5508b890b26)) (q (w 0x1b41c88868840b 0x1bc44ba87710af2 0x10ba12dc76d0ece 0x16ec1f084150166) (w 0x964102838d04b6 0x162466787f10aea 0x17f450b82a905a6 0x19c448a81ff0c02)))) (w 0x1c407580130ce6 0xb38206 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,23575750664013640577925126),(9,113812339556481),(13,569517707961641409315949715604),(20,63),(21,118209916428351),(27,977373488317800582),(29,13208400242012188368934),(33,71947061692654295009697684350503739406),(45,15717511525130361974661126),(46,1121528814205796553),(50,923333041904107668),(51,4787153802823830214726680507973770),(56,131955288440961),(58,9150598476040017813531),(69,13691871387),(74,1040428282691068039),(83,113811198722191),(85,62871780463815627174445190),(88,1121523863249158325),(89,1008927276703154305),(92,114910240563337),(94,16712081601),(99,62871485144761566481203340),(103,106692426361853992660893725),(108,16175136961),(109,127242468005662085500534803),(111,65289705754905495026737299),(117,114912858210433),(118,8302003221998886633617),(121,9150454358654194024600),(122,386576056749472643801173466243810168381466),(123,707149264137044102),(127,544757696257681158551681302668),(128,534854175943384603354314457224),(129,118761148907649),(138,3172948079714691530758),(148,64683361227659217336443014),(151,5517293305408403032455648127361038),(152,39881383643377748672611224041185083419),(154,15906463915),(155,132506252378321),(156,87421711687819),(158,1777775),(160,869298093987979409),(163,1085481871218172070),(173,213857092198406),(175,1918659564041710821382),(180,4722897968102841401370),(182,10604478619),(183,616563963332227861185025278081),(189,468430992270090319),(192,547232367410423296172934414472),(193,130303940485286),(202,104584701383991391013838879),(204,10551816850933027127318),(205,27808208715940888291000334),(206,10551816850933027094542),(207,10551816850382935736334),(208,41210956502040762162927863289160597649),(211,720663362091032721),(234,1008889889078911009),(259,299617156877461254049102282784),(260,37222603098597377640259602120770150536),(261,596754805312387332284288794768),(262,222104838832168),(271,6126015642295127726076617956868136),(274,127558852395176),(275,96718788444595699669393440),(281,1324116017894711302),(285,96768767614991),(288,1049435481946030249),(290,128108541042822),(294,128103306305670),(297,41210104544258437768820101456775602202),(306,1008893188151312417),(311,7895909110311910826130),(315,86446682316374402262106134),(323,1121528813870096557),(324,1121502422705234089),(326,50180588158495484353449991529799450666),(329,11142328850567594819598),(331,190229135417370),(334,183623811194950),(352,33851841631294956146851856),(362,106114483216529),(365,106114953126033),(371,1080969475564880016),(372,596758434119136660111943434392),(381,112443752355271891363725394),(383,136349642924089),(385,126034796609696959604080660),(389,968388282986913931),(398,1504315532622037006),(410,172627352502319),(411,172627352502298),(412,172627352436762),(413,172626681348122),(419,1121523315305357481),(420,1049465171377447046),(424,869290946961080477),(433,1035945575932330155),(434,157232310509582),(442,968361891486474387),(451,216059672625224),(463,25995004526041467670028294),(464,6937391257021560563716393039151176),(469,127008090284233),(470,968386083560824967),(476,8486497688185728516296),(477,616566985941897781339550613689),(488,109412682498185),(493,4722897968102170288154),(494,1080969473349263407),(500,3099408829990284967942),(504,130305953980587),(507,316948317427456569650144608282),(508,1630363544825077837),(511,1116980128896524377),(527,12322920481182758551622),(528,12322920481182758551566),(529,12322920481182758518798),(530,1085463728604979342),(539,12987084341975443939360),(546,1020101282166840624599320100896),(553,116562259992721),(556,3547423),(562,132505379938449),(564,1013428676904345745),(565,1121528812594897041),(568,188030850367558),(572,15637995687),(573,123159127523403),(585,112443752355271891363463218),(587,4219253764885110528232711839694874),(596,968387730009702535),(601,316945899096179481974768140319),(602,2596440616365724263609980904792089),(604,932341341543014539),(606,66497856824778177679360139),(607,12618104419557713788998),(608,12618104419557713788950),(609,12618104419557713690646),(610,12618104419007622332438),(630,36271058496239748084465688),(633,119311441690777),(641,1085491220019675289),(642,136903761952921),(646,10551816850933027127310),(647,127558852403369),(650,9150593986187239162008),(654,190221686292554),(655,190221686292506),(656,190221686226970),(657,190221015138330),(665,8301994203254759858316),(669,14832697501),(671,216198622784774161),(672,190222021836829),(673,100949106403997718168330257),(674,12987052816778924777545),(675,2596388617443280787467614304813078),(676,7932820615056191471750),(677,12765561273608269152262),(678,118761685377159),(679,12322888959833724805134),(680,86441406115155582617075737),(681,4169319979115862007825),(684,12987084341976316444752),(685,10604478491),(686,12987084341976316444704),(687,12987084341976316379168),(688,12987084341976047943712),(689,544755279439118145865691332752),(697,702645114417979425),(716,36271648864101102483046444),(717,8523409193479966417100),(737,33853944681715447718035462),(740,96768768704678),(754,1121528812326559913),(758,13577348635934797389872),(776,1085491220019667089),(796,299617459219596615550576746528),(797,299617156877461254049572192318),(798,1008911880251736097),(799,111830102957901523339386962),(801,7464243683368047276311046189948976),(803,113643491687329515422146616),(804,932333094467477639),(809,299617156877461251850079027232),(814,616564265526771253498552197249),(826,113259361591311),(829,711654512695713825),(830,716158662683582609),(831,38689980154699575063732246),(833,190221686292511),(834,1909596618669015102),(841,213856219643910),(842,8486466158036507517062),(843,216055242899462),(844,213308745809960),(845,220457719136328),(846,222652312666118),(847,224851335921670),(848,224853617901608),(849,3023169),(850,316948317427456577897690021920),(851,3547451),(852,1860057022767939646),(853,14429577351),(854,3318031),(855,3350799),(857,3481873),(858,96768768565387),(859,1945625415687979070),(860,25390246441290881143463942),(861,3186967),(862,188029843734615),(863,886401642488316187993707397190),(865,3514653),(866,3547421),(867,3383583),(871,3514655),(872,316948317427298918922094559246),(873,3187015),(874,216057524879400),(875,1040449725315334286),(876,3186983),(877,968387729405624455),(878,222656742391880),(881,1013428677173059743),(882,15906513073),(883,3383599),(885,486445390511136847),(886,3481903),(888,3547439),(889,972895730972352647),(890,1288082824104239118),(891,3416379),(892,9187564033879257505968),(893,932333094467453063),(895,3210003707894929006617),(897,711619324162605078),(898,869291496649851040),(901,3547457),(902,1013428677374484683),(903,3099395317538511470598),(904,114363101438023),(905,792729753228730503),(906,1504258906229702735),(907,224306009833544),(908,2842959),(910,30830486416546749686562822),(911,3023183),(914,3481935),(915,3514703),(917,1425519),(919,3449175),(921,3514711),(923,4132561606655254822952),(924,3383643),(925,2842911),(927,3514715),(929,96718788228421268019609629),(932,576914214520111915138866741265),(933,316948317427312442916190027793),(935,9150666051475844939918),(936,2951834870252172599310),(937,2941263),(938,3481959),(939,1630433370860011562),(940,117657944973335),(944,869295895300268189),(945,3383659),(946,3416427),(951,12359597770156563185678),(952,166029477404686),(955,7121168378859754864656),(956,132504104632497),(960,4759782447954044534858),(967,9150670554527931408584),(969,3449209),(970,132507057422504),(971,752189109372567687),(972,1040449725382910156),(973,114363102494918),(974,35667481079691966308540478),(975,1765436345381347334),(976,1873567821650051134),(977,1891582220159533118),(978,1013405584475693119),(979,4722830402015615115326),(980,117658348617751),(981,14352026303791855362054),(983,2031735),(993,864778000343957537),(996,123155906043937),(1008,1842020078430904330),(1017,316948317427298927719261487142),(1019,13577884615420161097793),(1037,1008923977161121878),(1045,1013431426757140633),(1046,131956832059503),(1047,14832836817),(1048,113813011112078),(1049,108203325463028289376108614),(1050,131956831797359),(1051,2629919),(1052,126451958292585),(1053,869298093920878737),(1054,316948317427312446215597457440),(1055,1288063580436160534),(1056,86447346399141264261390358),(1057,136901614207129),(1058,1085463728873529489),(1059,123708951240857),(1060,12886327359),(1061,12986944725439260139551),(1062,4464634545523806371902),(1063,83022926962826),(1064,16107815023),(1065,106114483224721),(1066,316949224417054772337985437752),(1067,316948317427456577898226892832),(1068,316948317427456575698666766368),(1069,576517381850382374),(1070,8486150848330982481935),(1071,95668787273871),(1072,1117024664487002310),(1074,338961783775461592727577434946644863099032),(1075,1121523864993988761),(1076,977397681265098894),(1078,2596448044913134028016010284892207),(1079,11806425149669892284448),(1080,1927611017178497086),(1081,9187564043225710379214),(1082,1080969474155085885),(1083,8301958174457740894356),(1084,123160135016604),(1085,16108011631),(1086,188022394642502),(1087,106114483200145),(1088,16644751479),(1089,16644882551),(1090,1288082821822521366),(1091,91280319559471371099815950),(1092,1008911880251637793),(1093,68457696234292907224231379659481546784),(1094,1013423728900579470),(1095,1013406134097330321),(1096,2231218575475399152275542543384590),(1097,1013416029701980302),(1098,1085491219751624864),(1099,1121530463808848073),(1100,968361891486441614),(1101,87421443301462),(1102,720663361889706070),(1103,932341340871843994),(1104,716152614698401838),(1105,87420771614766),(1106,64987179116067311202762888),(1107,11806492703664571285536),(1108,3514721),(1109,240188176162134634838995894304),(1110,1085491219751575712),(1111,1008911880251514910),(1112,1008911879848861720),(1113,6936696433977169379421),(1114,106115221414045),(1115,73752776972683986297331889),(1116,2892123),(1117,2580767),(1118,12987516704582974177312),(1119,87421711769734),(1120,3099395317540793450536),(1121,532352906872868237027167174687),(1122,123709555335328),(1123,1040449725382910154),(1124,123708950970521),(1125,15101305032),(1126,106115288629401),(1127,1013430876934234265),(1128,1013430876330262681),(1129,8265069192107898028065),(1130,2810143),(1131,2393542236974530736983432948301846),(1132,3383639),(1133,126454307086364),(1134,106114617548960),(1135,123709622001783),(1136,136354475982937),(1137,2892119),(1138,932333094467510411),(1139,123705796796494),(1140,106114953126063),(1141,932341891634380959),(1142,213310893555784),(1143,788217906391629963),(1144,788217356300238987),(1145,932341340804694166),(1146,1085473625686343855),(1147,94018647244934),(1148,10551816850933027151886),(1149,3383631),(1150,2892111),(1151,1085481323139948679),(1152,132506252452049),(1153,3416411),(1154,8620620839985193217753103737831494),(1155,1116998271308406814),(1156,9187582063122851832024),(1157,1121528813467664568),(1158,123709890895984),(1159,14315218372491477352488),(1160,2744607),(1161,2231263150686837168278198202613777),(1162,136354475802753),(1163,16644833409),(1164,15033958529),(1165,16644571265),(1166,132504104575136),(1167,2596440612436383308479007469862934),(1168,38689980154716071093846042),(1169,1035913683047817277),(1170,272361317486784133336708333582),(1171,157232310509590),(1172,132505715417264),(1173,3481969),(1174,16107552879),(1175,1080987070167130256),(1176,96718788228417968880746513),(1177,3449203),(1178,932356736584630410),(1179,132502963200105),(1180,968361341596418201),(1181,7084382987553988771984),(1182,316949224417027747441686331448),(1183,1040455223813529757),(1184,932356186829086859),(1185,113812742193233),(1186,101716906614955),(1187,124524082079557739306483744),(1188,123709555318944),(1189,1918659564040838266886),(1190,86441110980777694820778001),(1191,1878065923584835634),(1192,1013397337870123150),(1193,117657945956491),(1194,936862532081139847),(1195,8265069165717538734161),(1196,96218408665226),(1197,132505379938511),(1198,35667370399212678765019167),(1199,1013430876934512799),(1200,3481963),(1201,103915594293390),(1202,136904834941030),(1203,1085481323139809415),(1204,1085491220019650705),(1205,87421443301514),(1206,1630363545160466479),(1207,1085491220020134095),(1208,1080943079768596527),(1209,1121502422235340957),(1210,3449191),(1211,1040449725315760270),(1212,121510599155912),(1213,936862535235526815),(1214,9150670557827942711496),(1215,134704738697416),(1216,123709622509772),(1217,968387731083485319),(1218,1013430876397363357),(1219,136904298930380),(1220,121510196502728),(1221,136903694680169),(1222,136903694032953),(1223,9187577558973267247304),(1224,1914090322020352042),(1225,123709286916303),(1226,932356186829086879),(1227,1085473624343945232),(1228,1013428676904624273),(1229,515043509754858294182025461899),(1230,1040449175492542598),(1231,123709286916241),(1232,123709823721632),(1233,119310837670039),(1234,12987016787981636993041),(1236,1630363544824963114),(1237,136905573990569),(1238,79167991570447),(1239,95667175546895),(1240,123709622419609),(1241,1013430876196315281),(1243,123708816728209),(1244,1288047087694618646),(1245,8855450584058294812829),(1246,73752592532275843088703636),(1247,1288055334098952209),(1248,1121528813870252208),(1249,2596420805395754710868862205214752),(1250,2596388616234354967852985130106902),(1251,869298094524833945),(1252,511837853857498579794586723521869685981209),(1253,8523206506205483950226),(1254,38689205310397982976507930),(1255,6775131977774495552084508932653128),(1256,711654513233231905),(1257,1040449725517127830),(1258,114363102093451),(1259,1842029975445053484),(1260,788217356233130129),(1261,10589007594799740878880),(1262,26599578044231438469111822),(1263,111229698309274075916787783),(1264,12987052816778052313120),(1265,8855486620551492485288),(1266,9187577559523492823249),(1267,869282149592932502),(1268,118761685926023),(1269,114363102478471),(1270,932356186828890247),(1271,1013416031648391321),(1272,8486475169637500305608),(1274,869290946692645017),(1275,1121520017039089872),(1276,75264635255001721431556248),(1277,9187518998432672325779),(1278,127007485976711),(1279,13208413754460270772294),(1280,136904701575337),(1281,1044962121505947848),(1282,50180588158495484168964535844237295656),(1283,1121530463808970968),(1284,172626681389087),(1285,190221686226975),(1286,75264118786712700272099528),(1287,1121528814004240556),(1288,1884259),(1289,10551929457416385830937),(1290,1040450275608510671),(1291,1121528814205984976),(1292,86441110967250403264249873),(1293,6774859662702258768415709498835023),(1294,316948317427298918922094592022),(1295,4722803380417514962973),(1296,788217906391629969),(1297,130870942632534542473691168),(1298,2941275),(1299,123709555277984),(1300,136902151184556),(1301,4722897968102841335834),(1302,1080977169931051089),(1303,69521130771167260804972683),(1306,827009236169488605247933964302),(1307,26297235985448174767718406),(1308,1666466560221134930),(1310,1292597972026802258),(1311,1914090322020548650),(1312,932341891634380939),(1313,968361891486376071),(1314,86441406115155032525709329),(1315,47690942924517967695585740366639530009),(1316,106115557032093),(1317,215426957192791447697619083270),(1318,68459156684154059158243484557657178192),(1319,72542670448848202592682128),(1321,9187564043225508987080),(1322,1013428676904296593),(1323,21269940117222110271084279698156814368),(1324,106115489857585),(1325,972895730300936330),(1326,436897546729029661),(1327,1012735901500022914025269682194),(1328,62481017786297585044886326282075963464),(1329,972895731106177177),(1330,1927611017379823678),(1331,1639371844329496620),(1332,131956429291649),(1333,15089576277628300705802),(1334,118761685942470),(1335,1085473625686147217),(1336,136904701567177),(1337,132506990485703),(1338,1121530463808970936),(1339,1085495067505336465),(1340,12322920488329584156742),(1341,227057741971559),(1342,11142554083875344474139),(1343,869295895031840913),(1344,103915392925853),(1345,11879637135),(1346,136904701239465),(1347,1040450275608019079),(1348,124524082079557739037982752),(1349,1085491220020101280),(1350,1540287703315832911),(1351,1085491220020125856),(1352,14430118089),(1353,534854176828936409132123234440),(1354,1085473625417687185),(1355,1040450275608092807),(1356,1117024659587473438),(1357,716158662213771398),(1358,1121523866067992750),(1359,1837530227933798444),(1360,136903762043084),(1361,1044962121707339982),(1362,38689980154701225404923933),(1363,1121523865061171353),(1364,1918691091438729510918),(1365,38689980181747565536624702),(1366,15975673097583686287386),(1367,136905640738984),(1368,103915929796765),(1369,132502963167313),(1370,1324083581899038735),(1371,1121524411997741102),(1372,127558852731087),(1373,8486479672687237652682),(1374,96768768655499),(1375,13208400242012188368966),(1376,9187564034978970435768),(1377,136905641001160),(1378,136903627759817),(1379,1085491219751690447),(1380,114363102224523),(1381,3991994022093162792976291258357423073951023175),(1382,179775788908616),(1383,12953559208),(1384,16644964481),(1385,1842034374364004401),(1386,1121502422705086617),(1387,127006881923177),(1389,316948317538195591882875338781),(1391,1085495067505270953),(1392,1117015867454570701),(1393,914318695957930123),(1394,932353985255563403),(1395,869298093987979421),(1396,1121515068162900152),(1397,916111901199642842644521517128),(1398,2596428235151942684898784457383968),(1399,34156139369260888915304480),(1400,1121528813869973672),(1401,1630363544824922123),(1402,14564352146),(1403,8523368657784717525126),(1404,1117024664487125199),(1405,134702590951592),(1406,130306356682952),(1407,188022394642454),(1408,12987016787981905813536),(1409,911162559004888583535002779696),(1410,14564319433),(1411,136903694680245),(1412,123705595469969),(1413,136904298963161),(1414,136904298856608),(1415,370240508544743051130977787889309098033158),(1416,8892375600151817486536),(1417,190221014786059),(1418,1121520016837714127),(1419,213858434236422),(1420,279803768429039432424491483185),(1421,205060126621702),(1422,9187582063123053093072),(1423,79167052029977),(1424,190221686292509),(1425,87421308952662),(1426,1540297598852866070),(1427,79172421034033),(1428,1687663),(1429,13825335343),(1430,123709890822301),(1431,1013428677374443677),(1432,11806492703664101392409),(1433,1860057022230880318),(1434,716150962343518254),(1435,1013430876330533009),(1436,119311374639250),(1437,869298093920854161),(1438,106115020071065),(1439,1049465168827113642),(1440,1085463728873414798),(1441,113809185431598),(1442,1966191),(1443,136903225057464),(1444,1035924132972314758),(1445,1884271),(1446,8855148803289835233310),(1447,869295894964723857),(1448,576517382118817834),(1449,1040428282691272873),(1450,1013416030842986649),(1451,132505111339181),(1452,87420906365006),(1453,716150963417391185),(1454,1013430876934668495),(1455,1035924131965681798),(1456,932353986262196362),(1457,96218408771726),(1458,1121528813870317781),(1459,123709890961623),(1460,1085491218744606873),(1461,968361891486351495),(1462,11806492703663765823505),(1463,79170139185167),(1464,127008023109798),(1465,1040449725315530886),(1466,31131758528153741401669642),(1467,190221686267930),(1468,9187577545776375799960),(1469,15503319175),(1470,136905372786854),(1471,91282459710546695145521199),(1472,1013428677307007133),(1475,1504262754050629646),(1477,927828394320977935),(1478,111225898279992691517685777),(1479,86445796872652265523372064),(1480,123152886276175),(1481,199018853187631),(1482,1080949679992332315),(1483,788217906391621767),(1484,788217906391629970),(1485,129756332163184),(1486,1288046537804554262),(1487,123709823328401),(1488,1294399),(1489,10603733055),(1490,12886196287),(1491,14832787611),(1492,27717009511),(1493,9003024538845316522144),(1494,1121502421899878560),(1495,12416573609),(1496,87421443252359),(1497,7969961829221736317074),(1498,126457662529583),(1499,9150593952648576835612),(1500,1572927),(1501,130304208887976),(1502,10469777501),(1503,1085466478122492072),(1505,111225898279992691584794671),(1506,968380033428299918),(1507,65289410570967669760229521),(1508,1121528814205984944),(1509,1085491220020134100),(1510,1121526065158389941),(1511,1013424279059169433),(1512,1117024664621359272),(1513,131957033476281),(1514,38689980154718819738451997),(1515,1945625415889305662),(1516,1044962119022657703),(1517,1121524415823773900),(1518,1013423729169260689),(1519,1099008064873668765),(1520,8892344068353730928655),(1521,136349643120727),(1522,1117024664621293736),(1523,1085489020795486384),(1524,118761685573767),(1525,1080981022584717456),(1526,8597218685024632193230),(1527,106115221545133),(1528,128104850071694),(1529,9003092095590183960748),(1530,38689980154699575063732238),(1531,1121520015226929305),(1532,1121514518809747640),(1533,131955220553809),(1534,8302025744398761451680),(1535,1013428127618662560),(1536,113260301246479),(1538,131957301805227),(1539,1121502422705283232),(1540,9187347846801076322464),(1541,1040440377453437071),(1542,1121531013564604623),(1543,1085495068646301872),(1544,9187582054325886066848),(1545,1288072927291637791),(1546,1121520017038999712),(1547,123709890896017),(1548,127558851551271),(1549,792325151194808753520040599584),(1550,792320315233275877970132860945),(1551,9187491977384731058360),(1552,15436791927),(1553,1121528812259319953),(1554,4353940543891501867040),(1555,136903694655641),(1556,16107036719),(1557,131951059804241),(1558,35667370399212678899171357),(1559,131955220668463),(1560,7600923328665922953231),(1561,12802319627925592449038),(1562,792356584151846177842567446560),(1563,113260167282715),(1564,1121528813870317752),(1565,136903694917816),(1566,292759816450072593),(1567,864776900026572833),(1568,8154420235271450837128),(1569,316949224417041257690812629048),(1570,1504328725218066511),(1571,27179311110),(1572,864776896872423488),(1573,1121528813870252237),(1574,100949475365900790123339790),(1575,1884279),(1576,12952993904),(1577,126457662595150),(1578,1085473625417654417),(1579,8855364976073895190575),(1580,86441110967250403264274449),(1581,126454307012635),(1582,864778000075071521),(1583,1288142746280001567),(1584,1504264404458922054),(1585,8855473044873370263623),(1586,5801338646820774734514814108164128),(1587,792356585627693824765004742688),(1588,10469236763),(1589,396364598112149526),(1590,2596440617272898288717162313400352),(1591,12987016787981636984849),(1592,1040450275608486038),(1593,72846267147482891965497520),(1594,8523373161384681005198),(1595,8855504605810728960144),(1596,932332544376094859),(1597,1842007985816502312),(1598,1414163271698866205),(1599,8892344067806324850833),(1600,15436726383),(1601,508960089508675613),(1602,190221686267933),(1603,157786093207578),(1605,25390357135280415329894415),(1606,126456723005504),(1607,136904768684245),(1608,9150670554527931424966),(1609,9150670554527864299720),(1610,1085484072322023622),(1611,12766074727397840896026),(1612,792726998207307791),(1613,126455112851599),(1614,15827837888383175671830),(1615,8892366595151921602767),(1616,132504104607790),(1617,12323352843239727611918),(1619,968370137823649937),(1620,86441110967250403264217105),(1621,66496823744058005491163275),(1622,1837521980254421017),(1623,1103487474238554264),(1624,12323321318042336092174),(1626,936862535235281035),(1627,8892344074954157195424),(1628,15089576277628300640262),(1629,10589007612393806233632),(1630,1121528813870252205),(1631,113812742193290),(1632,72543814259587258091184289),(1633,38689980154716071429390362),(1634,190221350682650),(1635,16107700353),(1636,114363102232747),(1637,157785422118938),(1639,1035951072483483750)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2394460,get4 s2394460 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2394460 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f8c3d4816311ad 0x31cc05d84310722 0x19dc3388c9f0ffe 0x2e7c0818b0509ae) (w 0x15bc0d980710c22 0x2ee00980b301d6 0x1e6c3ff807504a5 0x5bc0d08799120e)) (q (w 0x15bc30881b30176 0x3ac00980b3173e 0x1d608184d700e2 0x96427f87c31121) (w 0x1b404c87e30ab6 0x24542ce87f10692 0xb4c64a89eb085e 0x232c29d85fd0552))) (q (q (w 0x19942518be712f2 0x1c40818b0500ea 0x19dc339801301d6 0x16f448287308027) (w 0x19c41cb86eb151a 0x170a038c5750ce6 0x1e0203ac25d04aa 0x19c428c82fb0932)) (q (w 0x19cc2da87671266 0x2a145e68bbe8167 0x29a448a859d1792 0x10843a9857a8177) (w 0xa8c14f806d042e 0x1082075c6730ce2 0x25d4393857b0476 0x15d44d487670ed6)))) (q (q (q (w 0x40e1f386730ce2 0x15d4081825101d5 0x11844c340eb87ce 0xce2081c91b1232) (w 0x1fea0b7c27304da 0x4c3fe41a185fe 0x4c03887fc83ff 0x13dc3ff88731006)) (q (w 0x246426b80131236 0x15ba038ccc70206 0x15b2081c1ed133e 0x289a102c53903f2) (w 0xba211dc1ed08d2 0x78c2b642538cd2 0x2fb432a425b8a72 0x2ec54e426d940e))) (q (q (w 0x29cc5e589f10b3a 0x9b4310865f0cc2 0x246c03884cd0026 0x11f423b8cc70ffe) (w 0x9b64568a268177 0x4dc5e5864f04a5 0x188431180711216 0x94e038890b13f2)) (q (w 0x15e4291839b188d 0x187c4ba873f0f16 0x16d43c087670ed6 0x333c24682f70aea) (w 0x16a42ce838f042a 0x19cc33885890b4e 0xf9c48a8635198e 0xbb632f8a0685d3))))) (q (q (q (q (w 0x10841cd803d0d25 0x1e1c2b58435053a 0x147406b80b30a4a 0x1c9c39f86150a46) (w 0x16d43b3876b1266 0x18d433986710aea 0x316c29140b387ce 0x35e12d83e70e7e)) (q (w 0x1cf43928c990841 0x10d42fc8c5b0a46 0x96c308856b0f76 0x16e4128866505da) (w 0xf9c05980d70ed6 0x2ec48c82ed0b7a 0x2ee3398071198e 0x17f206bcc8f1795))) (q (q (w 0x198406b42ed826e 0x19540388cc71232 0x4dc50b40d780e2 0x15e4512852285ef) (w 0x7a4182825286db 0x1964465826d0cde 0x2ec06b89090b4e 0x246c0388cc71232)) (q (w 0x10844888a188177 0x94e3b7842081af 0x19a40598a071005 0x1c4465805d0b7a) (w 0x159c663891b08fa 0x148c0cb84c48167 0x1c8439189030e5e 0xf9c33883970e2a)))) (q (q (q (w 0x65c52987ba832f 0x11b43f1807908fa 0x2cc2b5843508ce 0x12c405d80710026) (w 0x1c41368cc71236 0x1a443da40b3998e 0x15d41b643798f72 0xe5c1f3816308fa)) (q (w 0x27043018ccf0b12 0x246c66386730ce2 0x65a1b6c0bb115e 0x11945b28ccf08fa) (w 0xde4169836d086a 0x22bc04280790fe2 0x2ec66380710166 0x162407540b39236))) (q (q (w 0x18845b28655199e 0x246c038843508ca 0xba20cbccc705a6 0x16f42e385c508ee) (w 0x2704301860117da 0x246c66380710026 0x1fc41bc82d3032e 0x22bc40d808500f2)) (q (w 0x2ce05980bb198e 0x169c32a866905d9 0x3aa0cbc5311196 0x19543dd85890bf6) (w 0x1e409b862116ca 0x11b45f087f10fc6 0x2cc0cb856b086a 0x246c05d8cc700e2)))))) (q (q (q (q (q (w 0x31740df880c8167 0x4a2075c8af1162 0x93c0a7814d0046 0xb7c195802d10ce) (w 0x2f2c48c41298b52 0x1c466389ab0c42 0x2a4456f414d9236 0x28042d483b90cb6)) (q (w 0x1b343928b86829f 0x18143d48435033a 0x196c33482430656 0x2cc33b86731356) (w 0x53c05d87e30b52 0x1c4663891b029a 0x4a407540138026 0x331c03888890c7a))) (q (q (w 0x4c0d9891b0176 0x1c400981b304da 0x1c41364013998e 0x17fa094c1b3198e) (w 0x197410a85c705b2 0x4c48d8cc700e2 0x2ec09480eb1112 0x2f7c310846a829b)) (q (w 0x309c10a414f8b8e 0x3ac0a685a7029e 0x1c409488890c7a 0x4c48d80bb198e) (w 0x169c23385fc81d7 0x331c2e3891b1232 0x5363108bca8253 0x2cfc3f8896d18c9)))) (q (q (q (w 0xa1c13f827b0caa 0x2ec33b866306b2 0x1164663891b01d6 0x108439087650e52) (w 0x1c448c856b086a 0x2ce05983e70ce6 0x1c4059814d0cdd 0x331c2e389191236)) (q (w 0x2ce48c81291196 0x14c4465813700b9 0x854182890a80bb 0x2ee5e586210cde) (w 0x17d410a86230ca9 0x17405dc56b0176 0x19a444b838e80bb 0x2ec298853500ba))) (q (q (w 0x246c00989190166 0xd92009c071198e 0xbda02ec1631996 0x10d4210407196ca) (w 0x1b3429287250ad6 0x2ce1f3850d0336 0x7fa05dc9e50cdd 0x176c5bf40138026)) (q (w 0xd7c49887010dce 0x234c15482c70fea 0x11ac0388bc90f6e 0x4c40482150b8e) (w 0x188c500859d16ca 0x1c661c8311140e 0x1c44ad8cbd0429 0x281c5b28a010c46))))) (q (q (q (q (w 0x3ae3548a8880e3 0x19542e385e5155d 0x1e52094c5fd0cb6 0x4a20a6c1290b52) (w 0x12745314197941e 0x188432c866f065a 0x10bc51783ef071e 0x2224075419b813e)) (q (w 0xc44327866f1196 0x10520ffc5a70026 0x18841c783ef0cc2 0xaa462781ff0cb2) (w 0x1fc42ed828105b2 0x66c30082c71092 0x16a40a6819716ae 0x14320cdc1290b4e))) (q (q (w 0x66c00441ff80ee 0x1b43b8419b8ff6 0x4642688989085e 0x193c19683bb0cde) (w 0x180415485a90b4e 0x176c00986850dda 0x28443074119989e 0x93e62784d108ee)) (q (w 0x1f443f48c2d0fc9 0x3744448065107e 0x93c082812101c6 0x18841c784310692) (w 0x46432c890b0c2e 0x1b3c3d189330b4e 0x1bb43b8806d10e2 0x1fc462785db0d0a)))) (q (q (q (w 0xb64163819b1092 0xaa40cb8b570252 0x196009814d0c02 0x176c55f885d0fd5) (w 0xe4455f88028233 0x1bb43b8806d0862 0x176c3d1868512ea 0x162400988490fe2)) (q (w 0x180416382a90252 0x65c03286f31842 0x9945fa4065829a 0x536009806d0122) (w 0x824132811917e9 0x25d463c87e3029a 0x176c00487a313aa 0x1fc41c889bd0906))) (q (q (w 0x1be43cd896f095e 0x16240098665028e 0x17dc6278bb9060e 0x8a42d385c5071e) (w 0x93431186590b52 0x4660948065184e 0x4c07588c31019 0xc2c0368958829b)) (q (w 0xdcc38086c706ca 0x5342ed8c8d156e 0x2ee400987e30f86 0x2a44ac414d989e) (w 0x25d455f41978616 0x10c43d188030722 0xb8c3f880990bb6 0x149429d814d032e))))))) (q (q (q (q (q (q (w 0x464300866f0552 0xeec56386f30452 0x84c2d485890026 0x313c5dc8311184e) (w 0x1943118659060a 0xce2032c1290b4e 0x11f426241199176 0x19603880648253)) (q (w 0x22a42af8ba91041 0x22f20a6c7010e12 0x1fec1b787091152 0x116c44484350026) (w 0xcf45d2806508be 0xc4461d895a832f 0x1f620cbc065032e 0x66e009880d0e86))) (q (q (w 0x248c1a188db14f5 0x93e5d4880e849b 0x93a126c013049a 0x157c3a2824d06de) (w 0x19640a683110336 0x10d4009895b0c42 0x2e9422f845b1112 0x14ec31080ba829b)) (q (w 0x534126c45712b6 0x5360388065032e 0x1a9435489471019 0x257462441978026) (w 0x2cfc3f885db1002 0x9ec13f8655189e 0x26ac558833d042a 0x116c3f183050622)))) (q (q (q (w 0x149460680bb0cb2 0x66c1b78c48849f 0x93c0a6427b8026 0x254a0a6c06500e2) (w 0x1a5463c81ad0276 0x9ec0cb424f8006 0x85406f83590366 0x4c3548701086a)) (q (w 0xd6413d40df867a 0x1aa43808197042a 0xcf40098c4f1772 0x27c44c824e832f) (w 0x6cc3248009049f 0xc1419680df032e 0x176c6278bb9086a 0x93c19640df8622))) (q (q (w 0x2032033c21300ce 0x854191857303aa 0x66a033c1b300ce 0x93429280670d4a) (w 0x17ec18880df0176 0x279432a86591356 0x176c3548c0d0e02 0x117c21a80130516)) (q (w 0x313c5dc845108b6 0x2ee0018cbe80cf 0x17ec152824508f2 0x1fc40548c0d0caa) (w 0x1c4032814d00ce 0xf2c2c040658ffa 0x24ac34240679406 0x138c08684c080e3))))) (q (q (q (q (w 0x53615f85f081bf 0x1a14075892b0c85 0x66e39984c4832f 0x13120eac94f0f41) (w 0x916291819f083a 0x1ada126c45f0c01 0x2644342424f9446 0x2da4596850284f7)) (q (w 0xb662d08602850f 0x1f9c3f48c830fd9 0xc1405842e38fa2 0x1954657865a8163) (w 0xbb64b0868485d3 0xa7a17bccb10b09 0x2322195c2a31936 0x142452a434983d2))) (q (q (w 0xdb65cf88cb06b3 0x14821bcc43f0ac1 0x7d414343a98a56 0xeee3938870850f) (w 0x10c220eca830861 0xf9c13d44578132 0x1fdc3fd427b8bb2 0x11ae1f3852288c3)) (q (w 0x1f4a241c7fd08fa 0x7ec3f187b318b2 0x12160d981ef0406 0x6aa271c4050855) (w 0x104387450392d6 0x2c8450580d5091e 0x1434006873f07ee 0x55450e88710d9e)))) (q (q (q (w 0x123e3528857078a 0xfc00682551295 0x1b3c50e850d0672 0xa43d086f710e2) (w 0x136426d87168a33 0x35e03c80d68ae7 0x27222c9c3bb0e29 0x1c5a2d4c7010f22)) (q (w 0xdfa2dcc43d0872 0xea22e1c381128a 0x327443843a982b2 0x179601486a88b8f) (w 0x2daa2fcc5d318d9 0x7343e245fd8146 0xae4487460f8fa6 0xad61b8836f056a))) (q (q (w 0x2bc2b086b30e8d 0x111c22588ec815f 0x10c41e68978888f 0xe743494615885e) (w 0x14945ca8520873b 0x193636489030c87 0x2dc00c81450065 0xf7c2c28431047e)) (q (w 0x168c1d385710cb6 0xf9c06b40198a0e 0x1ef440c8a2d10a2 0x2e8c0dc87428067) (w 0x2e943d040b78326 0xbb42dd41458026 0x17ec02c82a28373 0x2741858ab912ee)))))) (q (q (q (q (q (w 0xf7e020869285db 0x2f1a2c2c33f0419 0x26ec237465d83e2 0x198e0f189a088df) (w 0x15ba334c0771121 0x60234ac53903ea 0x7f4065417d82fa 0xafc4ed8a188303)) (q (w 0x15d441046b38052 0x26dc0fc8c148dd7 0x2c5458646f9965a 0x14d41f9470f918a) (w 0x1c861af87fa8e2b 0x1a92391c01310e2 0x127c244472d8a56 0x1d4e57a86590e63))) (q (q (w 0x208a3b3c5011875 0x24923b4ca2d12ae 0xb3c1c1476b9716 0x14423b7c2030edb) (w 0x27042528929026e 0xdf2252ca751872 0x38c0d7477f9452 0x10c23c0c0a9113e)) (q (w 0x1e0e21984038806 0x1fb22e3c6310b8d 0x1f7441189b903de 0x1dac3f347858366) (w 0x37407e476b83de 0xd3c583830f094e 0x315c3b540dd8c46 0x19a207ec1b3102a)))) (q (q (q (w 0x2c14465430f82aa 0x19a622d88c50ade 0x1bc422c8365110d 0x1e1e2ef874a8ed7) (w 0x2aa3d8c4dd0ab9 0x6dc3da40ab996a 0x19ee33d87d50fca 0x62032c0bd00c9)) (q (w 0x1a3c113401988aa 0x37e31680de844f 0xde23dac02911f1 0xe241d643798d1a) (w 0x1f3e2808c8e875b 0x1d0a222c68d0889 0x1a2c60e47438052 0x1f460148c2c8d17))) (q (q (w 0x20fa3eac62b1885 0x1a34576436786ce 0x19fe014867e8fcb 0x330a3a8c0290ea1) (w 0x18b431d47f58c62 0x2ae00180aa8c77 0x12d2259c0290965 0x1a3c52b44b58382)) (q (w 0x1fde343886c8d1f 0x11ba1afc35f1835 0x17642c9446f8716 0x37619080dc8b27) (w 0x10a07ecc2f01f9 0x1764059404386c2 0xd860e98ada8167 0xdc2247c029091d))))) (q (q (q (q (w 0x26a21b8c3690026 0x1a1c3ea47f98bb2 0x17e634685f88fab 0x11ba3fbc5d50fed) (w 0x18cc2c9446f871a 0x18ce0148bf48b27 0x1fc21b0c69106c1 0x296a348c2a911d6)) (q (w 0x2dec1d7800318ea 0x10ba405cb7316e2 0x15b240dc83115fa 0x1a1c3de482383f6) (w 0x14b436e47bf8f7e 0x258c1c048318a5e 0x544459483f8586 0x1f7242ec5230a3a))) (q (q (w 0x35a431c7df0d0e 0xa420b847b02c6 0x2e1c5c740d78f72 0x1b3c39385db1716) (w 0x5e6096817888f7 0x147e28f873b0a19 0x219e3fe8c611009 0x11aa1a8c1f306a1)) (q (w 0x4641b2486b82c6 0x24ac230411982c6 0x1fa406b881490db 0x1400380ac81af) (w 0x6cc0c6863c815b 0x123e295848e8fd3 0x143240ac6cf0a19 0x2cec3f848879976)))) (q (q (q (w 0xe5e1cb84be9123 0x1d6e1d086d30eb5 0xf6a44bc45b1591 0x1c4443e43db8bb6) (w 0x1b2c481872f0a46 0x2062388c47d0d92 0xc4549489998c6 0x22be2828aa68063)) (q (w 0x22c6251882f1621 0x1f6440681cf0f71 0x261c32d480d987e 0x6cc4fa88889167) (w 0x200c2f688069113 0xf1407a45ed900a 0x996444826481eb 0xf164cf846d08dd))) (q (q (w 0x14e410289a112fd 0x260422e83c488df 0xbd21e2c9b717fe 0x27ec5d940e581ca) (w 0x11dc23e87ff09ee 0x153c38f8bc29113 0x55c643454f8b16 0x1f6c40e87cb1426)) (q (w 0x284a38fc6810fd6 0x207c3e686430e76 0x1c7c2e887ed0fba 0x18541f083a508d2) (w 0x26c5ee83590862 0x20d434085390a4a 0x190e41688cb08aa 0x232c38fc66514e5)))))))) (q (q (q (q (q (q (q (w 0x1744401473b900a 0x30cc290473b8e76 0x1a043ed87eb02ae 0x320422d879a82af) (w 0x23e240ec73b0a6a 0x17443ee87ed0c9a 0x1a0429c852502ae 0x10ac1f0883512f6)) (q (w 0x232c22a843100da 0x55e40e882d0e76 0x6cc326c8c913a1 0x190c22a897b02ae) (w 0x207441688351196 0x1aa0abc5390e76 0x92406480cb011e 0x23741a78215133e))) (q (q (w 0x14e441d82cf0ede 0x1f0a035c5350a62 0x1ae29c806b06da 0x27d410a834f13dd) (w 0x1ac4e8867b11ba 0xc7c1c2406b8a72 0x27441728215069e 0xc4465408f8cf6)) (q (w 0x14e410883251362 0x2ffa018c5350a62 0x32646585351522 0x1f6c431854f0fbd) (w 0x153c3f740cb8fba 0x6dc3f587ed1532 0x6dc3f340cb8196 0x2e2c3d980cb0fae)))) (q (q (q (w 0xc7e21a85708197 0x1ffc18f8a590195 0x26c452783290192 0x1fc4018808f06a6) (w 0x14e44e8864d0cf6 0x19ba018c06b0a6a 0x17ec2d7406b9822 0x1be41ad408f87aa)) (q (w 0x19bc1bb830505d6 0x852064c2470c9e 0x91c46580c9160e 0x1f9a064c5a30b3a) (w 0x1ca421187b70a7e 0x1fc44288b8b0ed6 0x10d415486e30586 0x15ac2b680c10366))) (q (q (w 0x1f4c2a987b28197 0x1ff45d08247900a 0xc1606082eb8fc6 0xedc05687311765) (w 0x2b62c382a70042 0x1ffc318886d0d09 0x23c056847914da 0xc140fa82e90b12)) (q (w 0xe2413c820f1742 0x2144109838d0c4e 0x3041738013089e 0x11843518b6c815b) (w 0x16243fd87d30f66 0x96c467801305d2 0x30410782a9015a 0x19bc1c686270ada))))) (q (q (q (q (w 0xa0c2b5844f0426 0x1d4407e40ad84fe 0x29b42c387a9042e 0x1fc41c8808f1716) (w 0x80416180cb0cb6 0x189c056837b0dc6 0xaa42aa838d089e 0x10d4337820f0426)) (q (w 0xa0c2b5856d0182 0x2b0c5f240ad84fe 0x319a065c20f07aa 0x41449340fd8026) (w 0x6cc07e814b0fc6 0xa41a48c6681fb 0x116407e814b8026 0x4c19786b70e16))) (q (q (w 0x8941d982c3006a 0x83c10982a910c2 0x1ebc256838b0366 0x19bc05680cb0f9e) (w 0x15b40608beb0052 0xd613f82830ad6 0xd9403680bb1691 0x204a00dc1b30036)) (q (w 0x30d43d487c7164a 0xa40d987e30036 0x2d2200dc7ff0026 0x6c26689e9084e) (w 0x1c2c22c872f0296 0x4c19786b70f46 0x83c10982a90586 0x127c1c581b304f2)))) (q (q (q (w 0x32c3e787af095a 0x2fac014866f015a 0xa0c2b5856d0182 0x9da00dc03504fe) (w 0x6cc3c288070fee 0x2a6403b87be81fb 0x1b3c37688710ee2 0x13443d4414b8d9a)) (q (w 0x8040a580fd020a 0x1fc4173882303de 0xaa42aa80350036 0x1f3c3d7849f086a) (w 0xa433780ad0196 0xa0c2b5856d0182 0xbaa00dcb4504fe 0xdec19681f503d2))) (q (q (w 0x6c31389931166 0x15b4060820f0426 0x19bc2b580ad0196 0x204a00dc27f0506) (w 0x4c408880f1606 0x1dc461a8c30806b 0x1c2c378847b03d2 0x6cc44186b70e46)) (q (w 0x1fc42ed80131092 0xb5c22d87cf044a 0x6c5e585fb058e 0x30421a820f0552) (w 0x2f6a00dc56b0ada 0x2b600d85350a62 0xa43fa879b186d 0x8043d487028197)))))) (q (q (q (q (q (w 0x12c4065801303de 0x14942b881b308fa 0x6c0ab85350a72 0x1eec16287a48197) (w 0x3f615487a1171a 0x7bc1618c650fe1 0x6cc07e86770026 0x11644958571104e)) (q (w 0x14743a0873d1206 0x14e406583e702f6 0x169c04781570b12 0x149405688cb079e) (w 0x11f4318801b041e 0x23c53687fe811f 0x6c29888cb079e 0x23c3308654811f))) (q (q (w 0xe04079801b8036 0x37a047c21306a6 0x3ac3fd40ad91aa 0x96451540cb8026) (w 0x3ce1aa80f281bf 0x201207ec1c30d65 0x110c0a6414b844e 0x10c40298af6829b)) (q (w 0x15e2029c6f3118e 0x18bc42c417b9596 0x5641a18a2a8427 0x249c0b1871084ef) (w 0x8c42bd410d821a 0x102c4e042798472 0x137442c427f9792 0x2d2401380ba85af)))) (q (q (q (w 0x2612013c0a9054e 0x45c47b40bb965a 0x27645108845172e 0x2f2411e8af0822f) (w 0x116c1ee42e796fa 0x2b543e942eb88ba 0x74c45543058f8a 0x1ecc0e187e2863f)) (q (w 0x46c0d4432d8ff6 0x75c42c435b8126 0x58c29143778882 0x1c45e1438588fa) (w 0x175c3e540718baa 0xabc03b80428717 0x16c41ec88948087 0x2fc0c340778b5a))) (q (q (w 0x10c35b40bf8182 0x61e00e89548087 0x2b0424f83ef1929 0x3b42b843b3899a) (w 0x1f0c27c867b0366 0x1ad43f840ed8c7a 0xac42ea80ea879f 0x1c840cb8652884f)) (q (w 0x11ee31c82b106d2 0x6a2256c7810011 0x2f92266c16b011a 0x2dcc1858bf105da) (w 0x1da229fc1231572 0x10722a7c43513ee 0xebc55c8b710bf6 0x217c01186da883b))))) (q (q (q (q (w 0xe3a2a9cb7116e6 0x13dc2b8457b8f06 0x16b60548c748b4f 0x25c0ef81390a91) (w 0x15ee1d7857a8a93 0x16be2c089a305d1 0xbda2d8c1ed1441 0xdd217bc06d0532)) (q (w 0xac4a9463983c2 0x664039815a8c87 0xf12039c029033a 0x1845f9415b83f2) (w 0x26dc4cf846f0a66 0x22030c5390ade 0x290c09c837586ea 0x57e598815e8273))) (q (q (w 0xf162b689b3130d 0x1c5a299cc070b85 0x215c42c85270876 0x21c44548437195a) (w 0xab418b80ea8b87 0x193e65b856e8c9b 0x57450e80d50a45 0x23ba06ac8710e7e)) (q (w 0x1094105468182d6 0x804468420b854a 0x1ace30a85708d47 0x912120c20f0481) (w 0x19a122c47f021e 0x1cb223fccbd0b3a 0x16465f46b583a6 0x32e465646db8866)))) (q (q (q (w 0xa9423c84308dc7 0x322381c6030de7 0x13dc218801b0dca 0xebc55c8af91816) (w 0x1c4627b8bd08193 0x2f3a396c8ad1659 0xe243c7473b8402 0x18dc320824e8e7b)) (q (w 0xb5a31bc3690026 0x1c9414e42d78c5a 0x110c43086850722 0x18a42ec85e30d0e) (w 0x14e1d780528c5b 0xeec14e468788b6 0x173c55243bb8bb2 0x1e451a8ca88e83))) (q (q (w 0x102454884728ed7 0x149c29488ec88e7 0x201434688008edf 0x1a2634485608d1b) (w 0x1f4c3d98259061d 0x2a3a187c0290fe2 0x245a136c26d16ce 0x1cec3d44785817a)) (q (w 0x19ba39dc01304da 0x4a3c7c5350b8a 0x1e9634687858f0a 0x1efe00986770909) (w 0x1e6a3e1c45b085d 0x1ff429a88cb0e3e 0x364009471f9202 0x327c2d085528f8f))))))) (q (q (q (q (q (q (w 0xd9c3f1455392de 0xe44094873508b2 0x144c1c686710f36 0xf642a987ff0f52) (w 0x116c4b781b303de 0x1f1c3fe8669108e 0x4c05e828b0e3e 0x80419841298f0a)) (q (w 0xcc6009838106fa 0x144e00981ef0701 0x19dc3ff89dd0fc5 0x1f142d0c9810aa7) (w 0x80c2b58b8b09ae 0x27bc1c085f50366 0x1e5428980d90cca 0x1e1409484170026))) (q (q (w 0x17dc06c471f8b8a 0x29ba38fc0130e3e 0xcc239ac0130406 0x19bc06c86250bf6) (w 0x4c05e88cb026e 0x119e3c2871f08ce 0x17ee2b883d91195 0x67a312c55b192d)) (q (w 0xd940b181b30e76 0x1bbc48186cf0c4a 0x19cc5c5828f0dd2 0x4a420b82590cee) (w 0x1e1429c85350a4a 0x67c0f785fa833f 0x180415480d90e6a 0x1c7c23387850026)))) (q (q (q (w 0x1bbc36787be833f 0x15bc0f78b8b051e 0x119c30082a9033e 0x19dc339871f0e6a) (w 0x4a420b801304b2 0x67e0098acf0f0a 0x232c09b85ab0c09 0xb743c285310cda)) (q (w 0x15ba09bc013033e 0x21403d8be10eee 0x1f8a233c5550026 0x6cc0f784670232) (w 0x96406c824b0706 0x67c16e87850252 0x46609b8013067a 0x362094c1ef0fc5))) (q (q (w 0x4c16e837d0496 0xc3a08cc119033e 0x19cc40287b30566 0x2b4209bc1190516) (w 0x2f642c1419f8232 0x1ac585801a8497 0xdec1218c7705ca 0x305c1e2401b8026)) (q (w 0x4da035c203161a 0x4de3d98173036e 0xe0400dc01b06fd 0xa2c09b87d303f6) (w 0x4c08c868d00d6 0x7bc00d851285cb 0x1a3403582e50fc6 0x6e08c828b0026))))) (q (q (q (q (w 0x1ff421a807b0ea1 0xacc0f7870f161a 0x1ac09b87b30fc6 0x46434688050fa6) (w 0x67c009801b06aa 0x15943358b788037 0xd1417883368233 0x67e170824c826f)) (q (w 0x1fc41be8baf0661 0x93648b80130036 0x135c3e286750b41 0x11e42b5879b0fc6) (w 0x2b443c780d90bea 0x934184866f0306 0x8040d9837d0a26 0x6c3f883810406))) (q (q (w 0x1802126c9170026 0x4c1c085670cca 0x9365688917049a 0x1fc412682d115a1) (w 0x2c1a126c0130036 0x4343fe42e58642 0x13dc0fd87ff048e 0xb941bf88b709ae)) (q (w 0x8540de83210c46 0xb0c14487c50f66 0x9345fb80bd059e 0x4c33b801b0fe2) (w 0x4c12680bd0d1a 0x93405e868c821b 0x18845ae42c38026 0x278c32a430f8cc2)))) (q (q (q (w 0x15942b3859b0e2a 0x97c5dd866f0a6a 0x4c12680bd0512 0x17ba198c01b0fe2) (w 0x162421a820d057a 0x4dc32a856b1062 0x24ac2de84d709c2 0x19bc3ff85530dee)) (q (w 0x232c4fd86c90d9a 0x6400487b50a3e 0xcac111806d1112 0xcc414f8a410546) (w 0x64c2ad81b30ce6 0x1ecc19487c5100a 0xc8410a82670fa6 0x91c3fe828906fa))) (q (q (w 0xe0416181fb0406 0x4c12680bd021a 0x88e33b801b0fe2 0xdf41118651061d) (w 0x7ec10182470ffa 0x19dc08683810586 0x436009824d017a 0x2372111cbef0429)) (q (w 0xb0c00d87f10252 0x1f8a094c013021a 0x7bc604410d821a 0xa241618129021a) (w 0x4c126801b0fe2 0x4a603c8c4c821b 0xa7c25c87130011 0xd4c00d87f106c6)))))) (q (q (q (q (q (w 0x362126c013021a 0xd4c10a82c90482 0x1fc4009810d069e 0x28f428642418036) (w 0x2834508867508ee 0xd1c5ae8617168e 0x4643b389ab183e 0x2d5433887ff09ee)) (q (w 0x5540d9806b064e 0x2b445d681ef0fc6 0x6c3f882c90482 0xd3c1a982150cee) (w 0x4341aa87d30f4a 0xe742be41198026 0x284409b82170d32 0x1ff4126829f019a))) (q (q (w 0x25d439288030252 0x1b2c3668b530dee 0x94412e82550d92 0x1f1437f8a450962) (w 0x1ecc3f181550232 0x2b445d6806b03de 0x1e945aa8241100a 0x8543e9822d0592)) (q (w 0x6c3f886730ce2 0xd541a9833d0cee 0x4e009810d069e 0x6e3fe82db16dd) (w 0x166a086c81510e1 0x21408641198a6a 0xc72086c0130bc2 0x3e42b141298cea)))) (q (q (q (w 0x8b60ae824481f3 0x10d440081cd0fc9 0xf644cd84d70e22 0x2c402486590b12) (w 0x1f140718009061a 0x6b452181af06fe 0x7ac5e287d3100a 0x1ecc3f1876105c2)) (q (w 0x1ec04282110642 0x18c43ff87fd0036 0x6e03682a90f5e 0x1582024c01306e5) (w 0x4c2ae40b18026 0x916009864a8483 0x17c2126c0130c89 0x4c2f5425d8026))) (q (q (w 0xa7e009855e8513 0xdba15ec0130ab1 0x4c2f942c38026 0xc3600988a68593) (w 0x247a187c0130da1 0x4c42b43278026 0xcc600989c28657 0x273219bc0131389)) (q (w 0x4c35443458026 0xd8e0098854869f 0x1ada1b7c01314c1 0x4c3d143738026) (w 0xe7600987a086f7 0x1a121e2c01310e1 0x4c50e43d98026 0x12e60098a6488cf))))) (q (q (q (q (w 0x33a270c0130f4d 0x4c53d40cf8026 0x147e0098b308a27 0x2db22a9c01310b1) (w 0x4c5e145598026 0x157e009885a8abb 0x2cca2b0c0131555 0x4c55245638026)) (q (w 0x15f600986a48acf 0x5a22a3c0130a8d 0x4c5d441698026 0x1686009883c8b37) (w 0x2d422d5c01317a9 0x4c3f945eb8026 0x17c60098bd68bdf 0x24c2259c0130965))) (q (q (w 0x4c1fb45f38026 0x17ee0098a2a87ef 0x18ca25ac0130969 0x4c50f46058026) (w 0x1896009893c8c47 0x19fa319c0130e95 0x4c61a46458026 0x198600989208c97)) (q (w 0x1fd221bc013086d 0x4c075466b8026 0x2de00980b681d7 0x1d0a28cc0130a31) (w 0x4c1af466d8026 0x65e009819686bf 0x2ba15ac0130569 0x4c0dc40af8026)))) (q (q (q (w 0x9ee009827a8373 0x1792247c013091d 0x4c2c945e58026 0x19c600987b08b27) (w 0x7522e3c0130b8d 0x4c07e41d58026 0x19ce009888681fb 0x93a13bc01304ed)) (q (w 0x4c0a6424f8026 0xf6e00983da829b 0x84a33bc01317e9 0x4c32642138026) (w 0x10e00980428c9b 0x109a06fc01301bd 0x4c3c344278026 0x11ee009847a8cff))) (q (q (w 0x1c22e1c0130b85 0x4c0af40718026 0xdde009837682bf 0x1ad206ac01301a9) (w 0x4c16b46858026 0xeee00983ba85af 0x1a02009c0130e81 0x15d43fc468d83c2)) (q (w 0x5ae0b588f08d4b 0x9041548aad0e99 0x16447546a99156 0x1ad605489770012) (w 0x2a4406080c908e9 0x1e0c35a82ed15ca 0x1c00183af12f6 0x1ebc07540c1813a))))))))) (q (q (q (q (q (q (q (q (w 0x15243e940c985fe 0x1dd41b884610686 0xda45dc80030e02 0x2e42176c8ef0366) (w 0x1ff423082c903da 0xf040584475900a 0x1da4400829d139e 0x1f4c369854912a2)) (q (w 0xc5c1a083430d32 0x22a4024851f06e2 0x11d43be877b0e16 0x16241f382ed11f6) (w 0x1f143fe8a850b5e 0x12c433c87af0182 0x2ee42bb809d0006 0x47447781b306d2))) (q (q (w 0x15425e409d91e2 0x1ebc5508a0685db 0x11d64bb87fd04f6 0xa943fe86e50615) (w 0x11d4627822904f6 0x84600185bd0422 0x19ac3e1852b1001 0x12bc13d813d0ffa)) (q (w 0x8443ff848b0c62 0x16f43e9802902b2 0x15d451f4211800e 0xa440b830b87b2) (w 0x9ea23acc531902 0x313c12885bd0052 0x11d62de825108ea 0xc1c1c782ed0421)))) (q (q (q (w 0x94406c88f50b3e 0x984028847507e2 0x197c332866704fa 0x9ec40443f18b8a) (w 0x16f44e5802907e2 0x98423a800704a2 0x17dc2c143f184fa 0x1ebc13d44af8306)) (q (w 0x3ee07d818e897b 0xd740c7c4bd0ff9 0x9442de87af07e2 0x11d413e8261095e) (w 0x281c550806686bb 0xa541ae859d1382 0x98423a85c5095e 0x19ca1aec65f04fa))) (q (q (w 0x4c41f8c0d70cea 0x23c4076876905c6 0x13245dc82ed018a 0x28a418384d7006e) (w 0x160432b86551086 0x12c02a80030b7a 0x214432f866700a2 0xa5423a8a851776)) (q (w 0x19944fb827d04c2 0xde1ae8c050816 0x1ff44b28aef1001 0x49447781b3018b) (w 0x29b426a84d709fe 0x16f44fb803708f2 0x199402a80030aee 0x30141c684890816))))) (q (q (q (q (w 0x98423a800706ba 0x9ec3fe403784fa 0x1dfc5dc40ed8c62 0xa5401b87ff01da) (w 0x9f413082510b7a 0x79c06e40378cce 0x2ee45cc88f10d1a 0x312076c0071742)) (q (w 0x14cc17281b309ae 0x160c33385770b7a 0x3014205866513ee 0xc01b899d06ba) (w 0x98423a8a851776 0x309c5d9413184fa 0x3163f480c509ae 0x9ee13d80eb1011))) (q (q (w 0xc4413d809d0ff5 0x23c40d984c90cb2 0x3b409880c511de 0x267415489f705ea) (w 0xdc0c185870b06 0x9442de8a851776 0x15400184750aee 0x199c13e82610096)) (q (w 0x102c428865f0cca 0xd74602838d0912 0xac1be4037800e 0xedc0c78ba11772) (w 0xdc3a78861052a 0x16f41ae8c050712 0x144001847504a2 0xae333827d04c2)))) (q (q (q (w 0x23c40f3864306f9 0x1c5d08bb91732 0xdf4514818e806f 0xa5433382510b7a) (w 0x9f413084750b06 0x1da40b183f0813b 0x8243f482e310a2 0x2a8447885c50816)) (q (w 0x2a8c27b89a307a2 0x63c32a884309ae 0x9442de830705da 0x197c33280510096) (w 0x1c4e5850f0b02 0x160c14a8037013a 0x9f4130866708ea 0x276015858900aa))) (q (q (w 0xdc04e8657031d 0xac2c48583052a 0x16f413086670cbe 0x15423a827d04a2) (w 0x21aa015c27d04c6 0x33c14f403788ee 0x204c3ef852b0c46 0x238c43e409d904a)) (q (w 0x200429584dd0ce2 0x27623e809d0fa6 0x27403284a70421 0x272c3ff80fb101a) (w 0x199c20b825112ee 0x1c2e2865f0cca 0x206c44b804b00aa 0x10cc1c8845f086a)))))) (q (q (q (q (q (w 0x17d406c813500a2 0xac56486e5157a 0x1e13e826104c6 0x85c003855f1005) (w 0x10cc3728391157a 0x98409a80511592 0xac014827d04c6 0x30142058cc8800f)) (q (w 0x1e13e802b000e 0x752015c62f0615 0x1a9c17883350602 0x7f43b6404b86e6) (w 0x18a42c5803a80a3 0x31626a87fe813b 0x41423b83910976 0x3b60368942819f))) (q (q (w 0x2f7a07dc4491631 0x7643e241318b96 0x85409887d2826b 0x60e21f83308263) (w 0x1ff421f83e70661 0x2d620c7c851100a 0x74439f87b316ee 0x4f43e9852b078a)) (q (w 0x134427f87af0052 0x544027817101d2 0x183c5e2811d13ce 0x14462a892c81d3) (w 0xb543ff88cd0cd6 0x1f143f187b301d2 0x7340dd81d10a56 0x2812028c0290fa6)))) (q (q (q (w 0x12c37880e98b2a 0xdcc31287d504b2 0xd4449688050fe2 0x2cf4466877904ce) (w 0x5c615483110052 0x189440185890449 0x20145a28b3b0faa 0x1f140eb89970f66)) (q (w 0x1ffc470847d02e2 0xc442aa88070052 0xd541bf83810486 0x4e43d941718366) (w 0x6cc0e081d70fc6 0x1fdc17880e883ab 0xf6c378892b0aba 0xdcc1ec844d04b2))) (q (q (w 0x20145a287b30fe2 0x1de416d826706a2 0x2cf446687af100e 0x5cc01487c5060a) (w 0x5c2074c2a906aa 0x1ffc16d86310642 0x3a40eb81d50f66 0x1441aa837f0702)) (q (w 0x69c3e940518366 0x4d40e987c90f66 0x6cc02887fb03b6 0x11f405640518aaa) (w 0x237419740ad8aa2 0x290c3d940e9842a 0xa443c8377117e 0x13d427e87c51002))))) (q (q (q (q (w 0x63a09ac13d09ae 0xe441958c4f142e 0x13fc3e284d5039a 0x4f426b8ba70a4a) (w 0x128c1c7840f105e 0x12e439f8b7682e3 0x5444008171100e 0x1f4c09e85250ffa)) (q (w 0x22a42a2854a82e3 0x1eca0c7c4b90e7e 0xed40638c4f06ee 0x13fc3e284d50d56) (w 0x22fc005818f100e 0x104429a880102e2 0x1ff40a88029071e 0x20bc09e84d70a4a))) (q (q (w 0x2e5d384d10946 0x2c27d87af0269 0x2e5d387fd09a2 0xa4005866b0ffd) (w 0x2e09e852502a2 0x1ecc170813f0705 0x74440287c50ff6 0xcac3ce81cd03a6)) (q (w 0x4d609e84d70052 0x14d45b389b104dd 0x2c07181351002 0x1ebc0b687d30ffa) (w 0x69430a400b8a4a 0x27fc303884c826b 0xe3c64988050cc2 0x135c2928391079a)))) (q (q (q (w 0xdec4ba88070946 0x4fe401813d0f5e 0x1494014866b0189 0x4d45d38151027a) (w 0xebc57040c5905e 0xf3409f838f1196 0x5440b6800b018a 0x19aa005c0290946)) (q (w 0x22743e240c582b2 0xcac0dd81cd0fc6 0x1ebc0058b671002 0x12c409e84d70a4a) (w 0x3212005c7d30052 0x231c39c87fd0a4a 0xcac1208c4f0e8a 0x1f142028801039a))) (q (q (w 0x2c27f8aa109ee 0x20bc09e84d70a4a 0x1fea005c7d30052 0x7240e587b31366) (w 0x4fe3d78276826b 0xac18982ab0e6d 0x200c12787d10c9a 0x178c2e282e7189e)) (q (w 0x74c09f83f50686 0x29720b6c7f104b2 0x1f140b688050562 0x4f426b813f09fe) (w 0xa43f882590fa6 0x200427b813e82db 0x1f4c09e825902da 0x14ac195413f8fe2))))))) (q (q (q (q (q (q (w 0x4f426b87af02db 0x1f4c0e981718052 0x5540bc8884831f 0x16b464187fc82f3) (w 0xb0c40281790fc6 0x1c2c22c86c504fe 0xc7c3a68c4f0552 0x1f145de82410656)) (q (w 0x135c0e9818f09fe 0x1f4c1a18029027a 0x4d41274179871a 0x13e43e287af0342) (w 0x5e440084f70a6a 0xda4014813d027e 0x93a09fc7d30686 0x20043d781a103a6))) (q (q (w 0x4f44c08aa109e6 0x1f4c1a183690052 0x2c09a413f827e 0x1f144c087d30366) (w 0x1594005413589f2 0x293431688388017 0x201421a89930ffa 0xa426b8a8b0ade)) (q (w 0x179440384ef09ea 0x1ecc09e84f70f5e 0x1fec4c0800b1366 0x9440dc4179827e) (w 0xec41f08b491422 0x26bc36b8783085e 0x2e743da810500da 0x7bc24287e30ffa)))) (q (q (q (w 0x2c4d981790ad2 0x1ebc1e286cf026a 0x13dc4c084f90f8a 0x1fec01487d3027a) (w 0xe2428a400b827e 0x5e62fc8804826b 0x2c40081cd02e1 0x135c0b641718fa6)) (q (w 0x20040e68029027a 0x88a0b6c7d30016 0x3945e985a501ba 0x1ff44e98ab91016) (w 0x20143118c8308ee 0x73409584d7017a 0x13c43e9800b1002 0x313c09f87fb02e2))) (q (q (w 0x315440240dd82da 0xb545e288cd16b6 0x6ec0e887e30f66 0x1d142958241057a) (w 0x1f1427f87af0bca 0x1fec005880101ba 0x1f4c09e84d7027e 0x4f45de80c48017)) (q (w 0x2c3ff80290fa6 0x2cdc58f87c481bb 0x1c5c1c987fd11ce 0x331417980450d3e) (w 0x14b40ba81690672 0x3140ac85250a5e 0xdcc35383c50e7e 0x3960d987ff0c62))))) (q (q (q (q (w 0x1f1409fc36d0f65 0x3943fd81cb039e 0x33140228b1681cb 0x56413b82b502d2) (w 0x1cfc1a787010686 0x201c3d98631078a 0x54072850b06da 0xf14399887d15fe)) (q (w 0x20043ff84d70c62 0x1f4c014800b01ba 0x16c0bb4045827a 0x19b428f8317025a) (w 0x1b04380834302b2 0x21f400a80e5069e 0x4243e980dd1002 0x1ccc57f80450f8a))) (q (q (w 0x4f40148631078a 0x16e00587ff09ae 0x149461286111009 0x1fc431880c50686) (w 0x1ea402d87b3111e 0x540728105008a 0xf14399887d15fe 0x20043ff84d70c62)) (q (w 0x1f4c014800b01ba 0x292c3fe4045827a 0x545cf8b370f8a 0xacc2ca8b0e80b7) (w 0x19a440388050c4a 0x28dc3fe88a30e1e 0x15bc0368435025e 0x1ea408481ef1126)))) (q (q (q (w 0xd3c35884d70f8a 0x1ecc00a8105027a 0x120a02dc7ff00b6 0x4dc662805b108e) (w 0x3140ac85250a5a 0x5407280450ff6 0x1cfc3538aff10fa 0x135c1e283730e66)) (q (w 0x18c401487d3027a 0x374400800b0ffe 0x7bc0f481a08017 0x2c54201842c808b) (w 0xc3c1c8806d0cea 0x1f8c09e84d70b8e 0x2c28386f9130e 0xa427b87ff0c62))) (q (q (w 0x1be43ac87b3037a 0x2c3f184f70a0e 0x1ccc57f405b8f8a 0x1d6401480c5878a) (w 0x1f8c09e84d70ffe 0x1afa06ec05b0f5e 0x200c50888050722 0x31d42278c9f0862)) (q (w 0x19dc4ba806d0cea 0x1ecc0de8ba106f6 0x3744c084ef02b6 0x1f1402d88070f5e) (w 0x16e3f1800b027a 0x19d421a8727170d 0x234434a83c511ce 0xa40fa836d11be)))))) (q (q (q (q (q (w 0x4f43f1853900b6 0x18b4622405b8016 0x142c40384f90ffe 0x2c243d98287100a) (w 0xf1439380bb086a 0x1ff409e802911be 0x78c2848b2d11a2 0x3fa05dc05b0016)) (q (w 0x1a206ec38f081a 0x6a41428047016a 0x1ff2034c1890316 0x22fc6628a370df6) (w 0x414084806902a2 0x1cfc25f84c1002a 0x1ffc25c847d0e66 0x13bc25388070f5e))) (q (q (w 0x135c1c6848d0a02 0x2ec3e28029027a 0x16c00581e30ade 0x2d631880c480d3) (w 0x31608281230ffe 0x13840388ad71005 0xacc35587ff0c62 0x28c00f80210fe2)) (q (w 0x40c3d98435035e 0x264c3fe8a8b100a 0x22fc062856f00d2 0x16c00581e30052) (w 0x1a406e84d7027a 0x16c0f186630ade 0x2c29c80bb0016 0x860208cc4803f)))) (q (q (q (w 0x1dbc34981610a1a 0x444329832b077e 0x1cfc36780b5021e 0x12d202dc631078a) (w 0x31c26a40698c62 0x1b433a810508ee 0x231c1b289270d06 0x13fc55084050822)) (q (w 0x1d143ff84590e72 0xcac12086310e9a 0x7c400813d09ae 0x20bc29287e30052) (w 0x1fec194837e8177 0x3160e081c70f8a 0x135c19580bb189d 0xa400f8801027a))) (q (q (w 0xb40c040bb8a4a 0x6141a68a4905b6 0x3143e287fb0f66 0x2ec0e081c7038a) (w 0x1f8c00f88010016 0x6543ff402d905e 0x7043e2853b09fa 0xf1419587330e7e)) (q (w 0x135c292802d0f5e 0x7c400800b027a 0x1732016c7e30052 0xe0414188cd026a) (w 0x185c2c4866f01b2 0xdfc18883630c4a 0x1fec05dc4d706aa 0x1ebc403801f0016))))) (q (q (q (q (w 0x1ffa062c029027a 0x1c5c24883a115f2 0xd0436a86a10e36 0x17a440187fd06e2) (w 0x1c04402884d06f2 0xf14399834f0e8a 0x20043d7832b07fa 0xf1c26b813d003e)) (q (w 0x201c3208319062a 0x1c5c63d8370818f 0x17ea06cc44901f6 0x37612a834102c6) (w 0x1ffc36b873d09e5 0x1ff443e806d020a 0x10ec1df86f50c8a 0x201406e86a10e2e))) (q (q (w 0xc5418c861901b2 0x201c122824d0342 0x1ccc36787910e02 0xff421a8369078a) (w 0x1d1426b884b0656 0x71c09e87af069e 0x36600f88010fc6 0x1c5c1a089d701d5)) (q (w 0x186430d86370c82 0x15dc508856081bb 0x1d7438b836f0922 0x1e4426b86d50d42) (w 0x3962f1813d069e 0xd0418682a90c05 0xc5418c80c701ca 0x16241e380dd06c6)))) (q (q (q (w 0xcac21a83fd01b2 0x1d1406281c71096 0x201c3d7834f0e02 0x7c400813d09ae) (w 0xb601687e30052 0x2e6a062cb1d0cdd 0x20042a984350bf2 0x31e09e84d7003e)) (q (w 0xd541bf887f1199 0x1fec3e987b301b3 0x20043e481bb038a 0xc2072c7e30366) (w 0x232c136836d0756 0xc641781b301ca 0x229426780e10201 0x232c29883cb07ae))) (q (q (w 0x38608e882f04b6 0x47441783cb09a5 0x2e45e287fa81cb 0x31040e981490492) (w 0x14ec1c787d30956 0x474070880101ca 0x102441781b30062 0x1f4c0e688008063)) (q (w 0x1ffa05cc53b1196 0x2fc31d88bf152e 0x2fe2928435105e 0x38652186391535) (w 0x1e743fe83a708ad 0x200c05f80e11102 0x175440384eb0faa 0x20143f88973060e)))))))) (q (q (q (q (q (q (w 0x29bc1888b3b05b6 0x1f4c45a83550702 0x7343f187fb0f66 0xa40e081d903ae) (w 0x2fe05c85250366 0x1ecc3f1800b08d1 0x14e43e981c9036a 0x1f1405c80bf1002)) (q (w 0x233453f8b4e8173 0x174c33540bf85aa 0x239c5b4880502b2 0x1ecc0e888011196) (w 0x14940d98029017e 0x2002070c7ff0172 0x74c0e780e5827e 0x6ec0db80e481f7))) (q (q (w 0x200429a8bfe81cb 0x2fc3d9803103a2 0x1fec07287e301c2 0xc605c81b301f6) (w 0x47427e8a87117d 0x1fdc3ff889d1006 0x20142ea844d0c76 0x201c48e87f10552)) (q (w 0xc9446680e915ce 0x22d41aa8b3d0652 0x7140ed87e30ff6 0x2e429281b30052) (w 0x1f4c29c88010a76 0x3dc32e40e18062 0x3a629d867d099a 0xd6c08d817f0cb9)))) (q (q (q (w 0x5f2074c53b01d2 0x25aa049c35b0126 0x17e0d480c300be 0x22fc02f808d0a05) (w 0xbc074882f0126 0x3643fd402f8a76 0x1ecc017805f8f92 0xc43e9853901c2)) (q (w 0x17a017c1b30172 0x6cc0d3836d0366 0x1fec05f87e28063 0xc43e980fb01ca) (w 0x2c11d40318366 0x6d40e687e31002 0x17e01887c50fa6 0x19bc0c884130b99))) (q (q (w 0x29bc16d8309060e 0xd5416a88b50282 0x24e00f8204811b 0x2343fd81d91002) (w 0xc43e2802f0366 0x2eac1c0408d80be 0x1fec4db835508de 0x1f8c0e081bf1002)) (q (w 0xc43e2805f011a 0x21da018c02f0366 0x15b41bf89b10286 0x7141aa87c51002) (w 0x6cc3f1832d037a 0x17e01887b3005e 0x1944184814301e5 0xd544118bab10ee))))) (q (q (q (q (w 0x2cf43138130811b 0xd540b987c5060a 0x2e61c683890486 0x2e40eb808d1001) (w 0xc43d9802f0366 0x17c1aa8ae7116a 0x208c4bf8baa811b 0x14205cc3551342)) (q (w 0x2334140818d02a2 0x2e440081d70f8a 0xd5445a8ae7011a 0xc43d9802f0366) (w 0x7c12d405180be 0x1fec0ed8801011b 0xc43d9805f00a2 0x200400588ce80a3))) (q (q (w 0x6dc0e887c50fc6 0x1ecc02887d30392 0x15c2017c02f0062 0x1cb42b6403188da) (w 0x17e5248b3a80a3 0xbc3f187a90c89 0x2ff441140b9811a 0x11545ff40bf83f6)) (q (w 0x7ec05f8b2d0a6e 0x201400f896e817f 0x1c0432582bf0a72 0x24c3d9802f069e) (w 0x2e405f87fb0052 0x41463887a88173 0x4f44b78b44817f 0x1ebc05c40c38a72)))) (q (q (q (w 0xe4453640b98186 0xc444c582c88187 0xd3c06480eb0eea 0x7d421a82bf01b3) (w 0x15b42b587b30ff6 0x174429c82051046 0x7c014802f100a 0xfa2070cc4f1006)) (q (w 0x1c9c2108423072a 0xc3c1e2810b020e 0x1ff433a848d0bba 0x15ac4b78bcb086a) (w 0xa43f1802f0a72 0x7d43e28093011a 0x3846278803003e 0x14600f80e100a2))) (q (q (w 0x24c01786750ced 0x38604680290fc6 0x7d415f802f01b1 0xa4411856d0ff6) (w 0x11743d98435003e 0x1154596845b100a 0x6405c40d981c2 0x7c2b88b2f03ea)) (q (w 0x38406c801980a2 0xc442c4868e8173 0x201432c8655057e 0x28543438b5d093e) (w 0x3664fb8435005e 0x38636388fb0ed5 0x3962c4859d08c1 0x1dd40728a0105d1)))))) (q (q (q (w 0x7d406c87fd01c2 0x208c2b684350ff6 0x24c49f89f70f66 0x2e43d786310ffe) (w 0x23401487e3005e 0x2ca4028c051003e 0x23422d8018811b 0x2e0200cc051168a)) (q (w 0x1460fa88d11056 0x23644184f71841 0x83c5e482c715e1 0x1f8c2eb86768127) (w 0x13c43ff40b99006 0x154c1c786310f5e 0x135c017843507a6 0x36600f8801027a))) (q (q (w 0x18c43d78aa10ffd 0x21cc546880281d3 0x135c20b843f100a 0x2a843ff801f1002) (w 0x36435e879a81e7 0x3cc3fe8aa10ffe 0x20042a9837b0e5e 0x4f401784d7003e)) (q (w 0x11f41d040f381d2 0x1ff43cc87ff01ef 0x29dc06540fb8aee 0x165c3d982370472) (w 0xbc21f8441100a 0x32e2c484350aee 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,23575750664013640577925126),(3,1941675),(5,1777820),(9,4353940543890696437789),(12,1843357),(13,7600927850411183169551),(15,1843417),(16,1558293301570953227),(19,1035941725494132895),(20,63),(21,495455339551375402),(22,136354005778590),(23,33),(24,1085491219751239825),(25,4868288379698048492103010839945242),(26,7464540824947335808532202278879280),(27,190229672222751),(29,13208400242012188368934),(33,292187097129745125778307407889),(34,1117016413451837497),(36,11806208975238511067168),(37,4353927042438602858543),(40,123708950945945),(41,1040450275608494287),(45,2454443938170193049422029985677343),(46,369335853522345998),(47,869290946625511569),(48,8855450568661574852753),(50,136905372663886),(51,1044962121505972430),(52,4058720593212873105433),(53,136904298733713),(56,35667481111210564885282863),(57,14352854936433725718545),(58,4132561606654650630150),(59,74961998034796980729086112),(69,13691871387),(70,126458938466423),(71,8302007716803293479064),(73,1121528814205984941),(74,1040428282691068039),(78,13208413754460740575270),(83,113811198722191),(85,7674777888649368551563),(86,36573216056052129160445977),(87,240186966941090537341242687500),(88,1585320401054597152),(89,557138302587545118097312792590),(90,495444343361355798),(91,1441187618644811805),(92,8486213907522865332238),(93,337597330832120370517100727118818024734782),(94,16712081601),(95,8523368653383382794263),(96,8523364149784896331915),(97,118761685942343),(98,75264524664624667032158396),(99,71334630036889522158420000),(100,74959009121737113835274272),(101,59819945339126756422181545884544204862),(103,5570617367),(106,35667370295628236188803091),(107,554659403109380222675447316512),(108,119311039037502),(109,127242468005662085500534803),(110,20106967050291302001757062828558630944),(111,531485233196163098),(112,68625776815218136004058402853277130769),(114,111230362932560312026005648),(116,14564294775),(117,35667370255095841153220640),(118,113812741693455),(121,136903761952830),(122,47189460052425859396275059923991371802),(123,846849518679389717250536226888),(124,4462657536922256616090412386558096),(125,6937391291177626200007893257404488),(126,34155069282443883503108113),(134,35666226543444224330948634),(138,3172948079714691530758),(139,8892118861434395500689),(140,1040455223813472463),(148,12323352861933438631967),(154,1117015867454496920),(156,968361891486474385),(158,1777775),(162,1873603008706560110),(163,1085481871218172070),(165,11806997106822836772896),(166,111225344864161880372420625),(167,9187564026180326891665),(171,126458938499183),(175,6490532018673301534517907301801990),(180,531485233196187674),(181,788217356501565579),(183,172630640795674),(188,72539903045376693605220384),(189,487303957775044286251988678998708871331912),(193,279807697917600054932044038176),(195,114363102060679),(203,20106967040387781097196220820677328928),(204,10551816850933027127318),(205,15827837887833084313622),(206,10551816850933027094542),(207,1085497266461483153),(208,136352327991353),(211,720663362091032721),(220,4353927051235501260842),(255,86440483710397902728937489),(259,299617156877461254049102282784),(261,596754805238559823592804253838),(262,222104838832168),(265,33249260505579034207830048),(271,6126015642295127726076617956868136),(275,11806425149670160719904),(278,7018560560292899092697763843137555),(281,1324116017894711302),(285,123709554942097),(288,1585320401323098144),(291,8855139796092593881119),(293,127558852419758),(295,35667370255095841421721632),(297,2231263150686984742230787879026702),(302,13577312605488510795824),(306,8264929567876005888033),(315,531485233531666461),(316,108203214782563297027104809),(319,1121528813870227632),(323,132506251927705),(324,13577312605488510992464),(326,50180588158495484353449991529799450666),(329,11142328850567594819598),(331,190229135417370),(334,183623811194950),(335,1585320401323032608),(346,960738189015429097558074720273),(352,33851841631294956146851856),(353,11806208975238779568160),(356,13577312605488242360368),(363,36574064763935746616180768),(364,1085494517749383337),(370,136903694753973),(371,1121528814205984942),(372,9187523502581048737944),(373,8301976199303757439023),(379,6774899281619883356401420397576271),(381,112443752355271891363725394),(383,136349642924089),(385,126034796609696959604080660),(390,1441187618913386528),(391,35667370241568547918757902),(398,1504315532622037006),(403,292183168969494213759305252886),(405,35667370399227524051091488),(410,172627352502319),(411,240186966941153587736965496854),(413,172626681348122),(418,3579082729849385910298),(419,1121523315305357481),(420,123708950962329),(423,227057070882878),(428,123708548259985),(431,11806564761258609205280),(432,4353940568632996667421),(433,36574359997421963809636408),(434,157232310509582),(435,1288055334098952214),(438,15100747921),(439,7627077364375673550625158113984584),(441,237502431346750),(442,7932820615057198104710),(443,292187098310453857680229605393),(444,12987016787981637378080),(445,230905361580094),(450,190221350682655),(451,216059672625224),(453,126454038650904),(459,103367511472571335861485647),(462,228706338324542),(463,25995004526041467670028294),(468,190222021771293),(469,127008090284233),(470,118210990121095),(473,5050926654774266365506549070626955),(476,8486497688185728516296),(477,531468741797003326),(482,235303408091198),(487,96767426256942),(492,233104384835646),(493,64874541867034),(494,1080969473349263407),(495,1751941487941246982),(507,35667370399219275968806938),(508,1630363544825077837),(511,1116980128896524377),(526,1085494518219399345),(527,12322920481182758551622),(528,12322920481182758551566),(529,12322920481182758518798),(530,1085463728604979342),(531,35667480935560283410522144),(539,1585320400450592800),(546,124523528879916753845878816),(547,1747449987371507729),(553,116562259992721),(556,3547423),(560,13577884615423382650984),(562,132505379938449),(563,35667370241568547918790678),(565,190221015179290),(568,188030850367558),(569,8855432569109761081488),(573,299615645720186729164557377568),(575,9187564043225508987053),(577,190229336743962),(578,10552551026191699140670),(583,4353927050682926620701),(585,112443752355271891363463218),(587,4219253764885110528232711839694874),(594,75264524642103368145567896),(596,968387730009702535),(598,7637740264422145867910),(601,4058720595963329904671),(604,235303609417790),(609,12618104419557713690646),(610,12618104419007622332438),(624,463919145969901630),(625,995409880751382726),(630,36271058496239748084465688),(633,119311441690777),(641,720663361889706122),(642,136903761952921),(646,10551816850933027127310),(649,27716862055),(652,2393596698175345829450936234491922),(654,190221686292554),(655,1441187618443493401),(656,190221686226970),(657,190221015138330),(671,614088082884663645424086794379),(672,190222021836829),(673,100949106403997718168330257),(675,240188175866973202366140203030),(677,12765561273608269152262),(678,118761685377159),(679,75264487699076176057335889),(680,86441406115155582617075737),(681,35667370399225324490965024),(684,1441187618107924497),(685,10604478491),(687,56629546958886),(689,227056533823550),(691,4353927033091814326301),(697,1837521980254511180),(701,8523364152535823220878),(702,35667370399227523514220576),(706,1819489987679584296),(713,463918595744325694),(716,36271648864101102483046444),(717,3383399),(720,35667370255095841421656096),(723,1121520016703488160),(724,68460130358657278209707725683519914009),(725,4353927050686147854365),(726,69823472938063306794852511),(728,1013406134097363089),(732,1837530776011939919),(737,1010194739427269524693165801497),(739,4058680060816763895830),(740,96768768704678),(754,27716927598),(757,56629815394346),(758,13577920662914649129008),(759,35667370241577345085685798),(760,237502632673342),(761,11806208971939372072977),(764,35667481079689766681165856),(765,531485233196122138),(766,968370137890807943),(770,531485231316983822),(785,436897547869749277),(786,36574359970397067510530104),(793,35667370255092542014226449),(798,1008911880251736097),(799,111830102957901523339386962),(802,531485231316983830),(803,113643491687329515422146616),(804,932333094467477639),(806,292187097129745125778911395865),(807,1085491219214500000),(809,299617156877461251850079027232),(821,495446542384611354),(822,1441187618644819997),(824,12987052816778924843040),(825,240186966941153587736965496846),(826,113259361591311),(827,4353927031441473134606),(829,864778000343892001),(830,716158662683582609),(831,35667112000675510080503825),(832,788217906391654539),(834,35667370399220925437820957),(836,12987052816778656350240),(837,96718529974004235079254033),(840,932338592024764462),(841,213856219643910),(842,123709018054809),(843,216055242899462),(844,213308745809960),(845,220457719136328),(846,222652312666118),(847,224851335921670),(848,224853617901608),(849,1013430876330533017),(850,199018517487658),(851,3547451),(852,29079742750146929419105614792310915098),(854,3318031),(855,3350799),(857,8302030243050049241230),(858,571993285550394749589646360710),(860,25390246441290881143463942),(861,3186967),(862,188029843734615),(865,3514653),(867,3383583),(871,3514655),(873,3187015),(874,216057524879400),(875,1040449725315334286),(876,3186983),(877,113812742430862),(878,222656742391880),(881,240187269024894923367306575878),(883,3383599),(885,126458870390880),(886,3481903),(888,3547439),(889,8597119600882410184846),(891,3416379),(897,8892267506061763010702),(898,869291496649851040),(901,3547457),(902,1013428677374484683),(903,136904298848416),(907,224306009833544),(908,2842959),(910,30830486416546749686562822),(912,12885418031),(913,1927646201550585903),(914,3481935),(915,3514703),(917,1425519),(919,3449175),(920,16443400338),(921,3514711),(923,4132561606655254822952),(924,3383643),(926,1117025214175772877),(927,3514715),(932,576914214520111915138866741265),(936,360331404120547342),(937,136903359135890),(938,3481959),(939,1630433370860011562),(941,7322796653572199433940187585560648),(945,3383659),(946,3416427),(947,136904298897592),(948,1080987069696835665),(951,213311766110280),(952,166029477404686),(960,932341340871843987),(961,113813212414094),(969,3449209),(970,132507057422504),(971,752189109372567687),(972,1040449725382910156),(973,114363102494918),(975,1765436345381347334),(980,117658348617751),(981,14352026303791855362054),(983,2031735),(986,1288047087694618638),(1000,4353927050685141352477),(1002,4464621029226359275576),(1008,1842020078430904330),(1019,36574175471417937138941999),(1020,199018181943338),(1029,1040449725651345582),(1046,131956832059503),(1049,108203325463028289376108614),(1050,131956831797359),(1051,2629919),(1055,869290946961080462),(1056,86447346399141264261390358),(1059,123708951240857),(1061,12986944725439260139551),(1063,83022926962826),(1064,16107815023),(1065,106114483224721),(1070,104579020093099399841464394),(1074,338961783775461592727577434946644863099032),(1075,1504334230762299462),(1076,977397681265098894),(1079,11806425149669892284448),(1081,9187564043225710379214),(1082,1080969474155085885),(1085,16108011631),(1086,188022394642502),(1088,16644751479),(1089,16644882551),(1093,68457696234292907224231379659481546784),(1094,1013423728900579470),(1095,1013406134097330321),(1096,869298092712796206),(1098,1085491219751624864),(1100,8855473096552094556231),(1101,87421443301462),(1103,932341340871843994),(1104,716152614698401838),(1105,87420771614766),(1108,3514721),(1111,1121523864255864985),(1112,1085495068377948360),(1114,106115221414045),(1116,2892123),(1119,87421711769734),(1120,3099395317540793450536),(1122,123709555335328),(1123,1040449725382910154),(1125,15101305032),(1126,106115288629401),(1127,1013430876934234265),(1132,3383639),(1134,106114617548960),(1136,136354475982937),(1138,932333094467510411),(1139,123705796796494),(1140,106114953126063),(1141,932341891634380959),(1142,213310893555784),(1143,788217906391629963),(1145,932341340804694166),(1149,3383631),(1150,2892111),(1151,1085481323139948679),(1153,3416411),(1158,123709890895984),(1161,2231263150686837168278198202613777),(1166,132504104575136),(1169,1035913683047817277),(1171,157232310509590),(1173,3481969),(1174,16107552879),(1175,1080987070167130256),(1177,3449203),(1178,932356736584630410),(1179,132502963200105),(1180,968361341596418201),(1181,7084382987553988771984),(1184,932356186829086859),(1188,123709555318944),(1190,86441110980777694820778001),(1193,117657945956491),(1196,96218408665226),(1197,132505379938511),(1199,1013430876934512799),(1200,3481963),(1203,1085481323139809415),(1204,1085491220019650705),(1205,87421443301514),(1207,1085491220020134095),(1208,1080943079768596527),(1210,3449191),(1211,1040449725315760270),(1212,121510599155912),(1213,936862535235526815),(1214,9150670557827942711496),(1216,123709622509772),(1217,968387731083485319),(1220,121510196502728),(1222,136903694032953),(1223,9187577558973267247304),(1225,123709286916303),(1226,932356186829086879),(1228,1013428676904624273),(1231,123709286916241),(1234,12987016787981636993041),(1238,79167991570447),(1239,95667175546895),(1240,123709622419609),(1241,1013430876196315281),(1244,1288047087694618646),(1247,1288055334098952209),(1248,1121528813870252208),(1251,869298094524833945),(1255,6775131977774495552084508932653128),(1263,111229698309274075916787783),(1264,12987052816778052313120),(1269,114363102478471),(1270,932356186828890247),(1272,8486475169637500305608),(1275,1121520017039089872),(1278,127007485976711),(1279,13208413754460270772294),(1280,136904701575337),(1283,1121530463808970968),(1284,172626681389087),(1285,190221686226975),(1288,1884259),(1290,1040450275608510671),(1291,1121528814205984976),(1292,86441110967250403264249873),(1293,6774859662702258768415709498835023),(1296,788217906391629969),(1308,1666466560221134930),(1312,932341891634380939),(1315,47690942924517967695585740366639530009),(1316,106115557032093),(1325,972895730300936330),(1327,1012735901500022914025269682194),(1331,1639371844329496620),(1333,15089576277628300705802),(1334,118761685942470),(1335,1085473625686147217),(1336,136904701567177),(1339,1085495067505336465),(1340,12322920488329584156742),(1342,11142554083875344474139),(1344,103915392925853),(1346,136904701239465),(1347,1040450275608019079),(1351,1085491220020125856),(1354,1085473625417687185),(1355,1040450275608092807),(1359,1837530227933798444),(1360,136903762043084),(1364,1918691091438729510918),(1369,132502963167313),(1370,1324083581899038735),(1372,127558852731087),(1373,8486479672687237652682),(1378,136903627759817),(1380,114363102224523),(1382,179775788908616),(1385,1842034374364004401),(1392,1117015867454570701),(1393,914318695957930123),(1396,1121515068162900152),(1397,916111901199642842644521517128),(1400,1121528813869973672),(1401,1630363544824922123),(1402,14564352146),(1404,1117024664487125199),(1405,134702590951592),(1408,12987016787981905813536),(1414,136904298856608),(1417,190221014786059),(1421,205060126621702),(1425,87421308952662),(1427,79172421034033),(1428,1687663),(1429,13825335343),(1434,716150962343518254),(1436,119311374639250),(1437,869298093920854161),(1438,106115020071065),(1439,1049465168827113642),(1440,1085463728873414798),(1441,113809185431598),(1442,1966191),(1444,1035924132972314758),(1445,1884271),(1446,8855148803289835233310),(1455,1035924131965681798),(1456,932353986262196362),(1457,96218408771726),(1458,1121528813870317781),(1459,123709890961623),(1464,127008023109798),(1465,1040449725315530886),(1466,31131758528153741401669642),(1467,190221686267930),(1470,136905372786854),(1475,1504262754050629646),(1481,199018853187631),(1483,788217906391621767),(1487,123709823328401),(1495,12416573609),(1496,87421443252359),(1498,126457662529583),(1499,9150593952648576835612),(1508,1121528814205984944),(1510,1121526065158389941),(1518,1013423729169260689),(1521,136349643120727),(1524,118761685573767),(1525,1080981022584717456),(1532,1121514518809747640),(1533,131955220553809),(1535,1013428127618662560),(1536,113260301246479),(1543,1085495068646301872),(1545,1288072927291637791),(1548,127558851551271),(1552,15436791927),(1553,1121528812259319953),(1554,4353940543891501867040),(1555,136903694655641),(1556,16107036719),(1557,131951059804241),(1559,131955220668463),(1564,1121528813870317752),(1566,292759816450072593),(1571,27179311110),(1573,1121528813870252237),(1575,1884279),(1576,12952993904),(1583,1288142746280001567),(1588,10469236763),(1589,396364598112149526),(1591,12987016787981636984849),(1592,1040450275608486038),(1594,8523373161384681005198),(1597,1842007985816502312),(1598,1414163271698866205),(1599,8892344067806324850833),(1600,15436726383),(1601,508960089508675613),(1602,190221686267933),(1605,25390357135280415329894415),(1608,9150670554527931424966),(1609,9150670554527864299720),(1615,8892366595151921602767),(1616,132504104607790),(1617,12323352843239727611918),(1619,968370137823649937),(1621,66496823744058005491163275),(1622,1837521980254421017),(1624,12323321318042336092174),(1631,113812742193290),(1632,72543814259587258091184289),(1634,190221350682650),(1637,157785422118938)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2394460 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa6404d86011855 0x2dc42bd84071016 0x1ff407b87ff118e 0xe341c484350aee) (w 0xc6412c821e81ff 0x201c3fd87f10c4a 0x285c15482e105a6 0x20143d985c50c02)) (q (w 0x3fc21f84410196 0x1b7436986d90ebe 0x1cbc2bb85270ede 0x154c1fe843506f6) (w 0x135c00f88010656 0x4f41b986f1005e 0x12443ad836e8197 0x1b4c07d40ff8932))) (q (q (w 0x1e643ff80ff11da 0x3643c9872f07fa 0x135c195837b0aa6 0x200409e802f0aee) (w 0x1ff401480e9003e 0x3da07dc8070bc6 0x1ffc07bc76f0da6 0x11241bd872f0656)) (q (w 0xa426b802f0aa6 0x7c4008805027a 0x3a42bb80f315f2 0x11c207fc7fd0052) (w 0x1cbc07d83bf0f32 0x154c06c80f301fe 0x135c01487fd06f6 0x7c400813d005e)))) (q (q (q (w 0x59419d40fb81d2 0x834089825505e6 0xefc3b786dd0d76 0x1ffc05a887d002a) (w 0xc6c18c831509e6 0x14a429385530342 0xe7437b837b0e5e 0xcac0798193100e)) (q (w 0x135c00f88010052 0x1fec074813d005e 0xd8c1e380dc81ff 0x1fec07f80dd8c4a) (w 0x3cc40385290aa6 0x7c40080290656 0x3a409e802f09ae 0x3fc0f080ba81ff))) (q (q (w 0x201c19585250016 0x7c400802901e6 0xbc09e84d701d2 0x157c4df8ab481ff) (w 0x5ec1c880b90b22 0x1b644018a111922 0x111c40287fd01f6 0x1a422684410896)) (q (w 0x7cc0fb87c50f66 0x3642a9800b0176 0xcac29485270a4a 0xf14367837b12ea) (w 0x200401480f3100e 0x4f426b80e9003e 0x1a607f87e3005e 0x37202dc05b10f9))))) (q (q (q (q (w 0x16c3ff84f30342 0x3fc3f180690ff6 0x3cc294872f100e 0xa4195837b0aa6) (w 0x200409e802f09ae 0x187a02dc0e9003e 0x59430981690602 0x1f41b2406985e6)) (q (w 0x1aec03481130d26 0xefc36e88ed0f16 0x11f443e8527002a 0x1cbc2a9832b016a) (w 0xf14367837b1266 0x18d409580290c62 0x135c3ff8ae10a22 0x7c400813d005e))) (q (q (w 0x1fc41fa838d0712 0x69c016406980b6 0x7c09a800b03e2 0x32c649402d80b6) (w 0x110422588050ffa 0x154c01687b3089a 0x4f401784d70f5e 0x16c1c4801f1002)) (q (w 0x24cc28b8aea8177 0xdec0dc844b0a4e 0x313c50882130656 0xc7206cc02f1006) (w 0x110403d80b111fa 0x96406c880b0ffa 0xe3401487f1005e 0x31a06cc63507ea)))) (q (q (q (w 0xd5c627821505be 0x53c2e280c5142e 0x2004017843f100a 0x2c29e8389003e) (w 0x2a02063c43500b6 0x53c2e280c51846 0x313a062c53d0712 0x28440dc40dd9016)) (q (w 0xf8412c80dd0196 0x1fc402d838d027a 0x96401540cb8052 0x231c20a88030b7a) (w 0x31440284490196 0x18c21a80c70ffa 0x135c09e80d90f66 0x14f403480290176))) (q (q (w 0x200402d87f10016 0xe3406e40c5803e 0xcd419e885c818f 0xf9c3fc860b0c12) (w 0x304c3f181df04b2 0x1ce43b180c70ffa 0x1d343a284590d4e 0x18c06280b10aa6)) (q (w 0xa405d80d90f66 0x200409e802f09ae 0x16c00587f1003e 0xb4c13f406380d2) (w 0x23b41ef8cc480d3 0x58c1df8015021e 0x21f405a86770a4e 0xe742a9872f1206)))))) (q (q (q (q (q (w 0x1ffc318832b06f6 0x200409e802f09ae 0xa402d83f5003e 0x18340dc40158fc6) (w 0xfc020833b0a46 0xe7448186f702c6 0x205dc02f0cee 0x1a7c34985c3088e)) (q (w 0x149c08581070176 0xcac2a986770c8a 0x33c0c140c5805e 0xde43a287390a46) (w 0x10fc19b802f07ce 0x1ff433a8069100a 0xe34017806d18ea 0x1f140628c4f02c6))) (q (q (w 0xa43f1801509fe 0x7c400805b0516 0x1a603184d7027a 0x1ff43d9809b18e9) (w 0x312c402843f089a 0x313c0348673086a 0xbc26b8163018a 0xe3400f8801027a)) (q (w 0xa4031828b00b6 0x5427f87c50fc6 0xb42178674802b 0x19dc0368553086a) (w 0x1ebc00f88010fc6 0x4f426b8029002a 0x3543494069805e 0x1a43d983e1088e)))) (q (q (q (w 0x2ec293800d005a 0xcac2a986770c8a 0x135c3f180150f5e 0x7c400813d005e) (w 0x2e5c45f40158052 0x2b8409a893903ba 0xddc1da8c4e805b 0x77c57a87b309aa)) (q (w 0x48c4c181af0ffa 0x4f426b80050146 0x13fc3e280291002 0x16c0318015005a) (w 0x1602002c00b003e 0x1662034c1b10992 0xf0c02480af04ea 0x201423082bf029a))) (q (q (w 0x1b417b842304fe 0x24ac28f80e500d2 0x1d143a3870b11f6 0x1ff422080b10e9a) (w 0x135c3178c4f0b5a 0xe34400813d005e 0x13fc3e286350052 0x7c02d8063005a)) (q (w 0x77c3d98005117e 0x5400581e10ff6 0x6c4264897a80d3 0xddc21a8b350ffa) (w 0x77c3d980690aa6 0x200409e802f09ae 0x13fc3e280290516 0x7c02d8063005a))))) (q (q (q (q (w 0x2c00a8005117e 0xb43408374805b 0x18c00a800b000a 0x25ac45f81b0800b) (w 0x154c3408b97166a 0x1ffc288863103ba 0x4f401784d7000a 0xe2400f88010016)) (q (w 0xa4145805b071a 0x2002002c063002a 0x5601787fd02f2 0x281a016c8b9053d) (w 0xb341638c3915f6 0x18e21a828880b7 0x19ea034c09f109d 0x332a051c1b30312))) (q (q (w 0x2082057c92702c6 0x11c05140bb8bae 0x15c0c44047809e 0xf12026c1f5009a) (w 0x7c4655404f8336 0x31622e89ac8147 0x122a063c9af061d 0x210440940cb81ce)) (q (w 0x29e07380a6819f 0x107405086db1481 0x99405740d996e6 0x8ac114894107c2) (w 0x1e6c52d845f01b2 0x8aa06cca6d071a 0xb3c52040dd96e6 0x28c06e80af0c7a)))) (q (q (q (w 0x10cc1f0805900ae 0x1e6c06c892f0122 0x41452d8023024a 0xe3407387e308ee) (w 0x132c536849d0942 0xa9a011c0cb098e 0xd9a048c0a10db6 0x176c1e286cf005e)) (q (w 0x41401480910fe2 0x2dc462784cb0fc6 0x22011c0cb0046 0x39c01183f313da) (w 0x131c2658a6d071a 0x7465f40238196 0x7626580e70012 0x32c26580a7197d))) (q (q (w 0x10b438683f28123 0x24b462780c68147 0x2d343fb87ee814f 0x6cc05387eb0fda) (w 0xfcc4bb898f0ada 0x116c227849f093a 0x10d422a845d1326 0x213c01487f10146)) (q (w 0x131c07381050122 0x24601180cb0996 0x24b43f180c5061d 0x1ebc22d80290fe2) (w 0x264c24e856d0366 0x24426581050156 0x28e06584c70046 0x32c04884cb0155))))))) (q (q (q (q (q (q (w 0x1d4c09d856c814f 0x28c0538993093a 0x49401180cb098e 0x28e07380910006) (w 0x11c33d804d0865 0x11c05787e2808f 0x264c4c484a10d46 0x10c41f0845508ba)) (q (w 0x49405180a11282 0x132c01180910006 0x39c23b81050196 0x1640608b488047) (w 0x48c2658009132a 0x122c01180a901ce 0x1dd401a404781ce 0x263c44180c9069e))) (q (q (w 0x39c014812716e6 0x48c0654035925a 0x6cc0f480350046 0x127c22d8455086a) (w 0x126c24e895f05d6 0x11c3f880231326 0x264c24d849d0ada 0x7a459c8570806b)) (q (w 0x10c2023c0e7024e 0x131c26585710346 0x11a026c0350046 0xd4011804d030e) (w 0xffa023c801006b 0x13645480b100ca 0x1c2402485f30d21 0x10d422f87b3009a)))) (q (q (q (w 0x2404f80590862 0xa409184c70996 0x13601180e7082e 0x254c05280251269) (w 0x39c0268025824e 0x92023c0470046 0x22012c02301ce 0x131c26586590766)) (q (w 0xc440d080250246 0x1fec01180e7008e 0x6840738752804b 0x1fec40284270622) (w 0x1365a487f0808f 0x27c0918029008e 0x23ba023c023003a 0x2dcc1ea86b51982))) (q (q (w 0x28602980919572 0x48c01a80e7008e 0x11e011801d098e 0x16402380a1189d) (w 0x131c00e805707de 0xd401180e70246 0x254c1f9401d804a 0xe342434025803a)) (q (w 0x39c00e8025008f 0x254c02383f2803b 0x564291402581ce 0x132c53640478fb2) (w 0x242050c025098e 0x313c3d78053140e 0x14fc2ce80908147 0xd407380531572))))) (q (q (q (q (w 0x8c04f84c70246 0x154c2958bb680a7 0x10d405e851d008e 0xa41e2873f0862) (w 0x11c497879a808f 0x14c5a487f10bb6 0x6b40f581e10146 0xfcc04f805700b2)) (q (w 0x11dc050838d093e 0x741f0803501ce 0x132c26380230246 0x474245401d804a) (w 0x760738023003a 0x1a02012c0690865 0x132c245403583ba 0x39c012404781ce))) (q (q (w 0xbc011801d008e 0x8e52489c6803b 0x961e287271945 0x11e19e815101bd) (w 0x7650a801d18e1 0xb3415240539542 0x16608c856a80af 0x21a2034c34318f9)) (q (w 0x2461d7801d09de 0x28603f81610a19 0x15a051c10714d5 0x25343dd40578442) (w 0x70c07540a7902e 0xab439b40ab857e 0x2602057c2710562 0x72c33640c19366)))) (q (q (q (w 0xd3c380814a818b 0x14d41c740c78e42 0x12344008359173e 0x16e421f84610193) (w 0x200c35087f70b16 0xa3c118880704d6 0xf64376892b0522 0x1ff415880c705fa)) (q (w 0x220c21381a1106a 0x1b72065c28b06d2 0x10e421f843d0192 0x9cc18c87f7041a) (w 0x24ac2f688071006 0xac4441883507b2 0xa2c1b481a105fa 0x109c065807b0f66))) (q (q (w 0x1ff41458835018e 0x326402888306d2 0x1c72065c1050dad 0x136c01e815d0022) (w 0x2d41878467009e 0x1a2201ec47d0c62 0x137c058404f89ba 0x1dbc1e083ba8163)) (q (w 0x6a206cc0290aae 0xe5a06ec1e50132 0x1c9c399841f0a2e 0x209c4168899078a) (w 0x2882073c0291032 0x14d42b740e983be 0xa414840f397fe 0x3fe014828e81f7)))))) (q (q (q (q (q (w 0x662024c0290091 0xa40ce41018052 0x426014850c8207 0x222a08cc0290585) (w 0xa4187411b8052 0x49e0148550824b 0xcda096c0290655 0xa41b9412f8052)) (q (w 0x4d6014837a8263 0xf1209bc0290739 0xa41ec413b8052 0x5060148466827f) (w 0x28620a1c0291225 0xa425c41498052 0x5360148a468297 0x154a0a7c02909c1))) (q (q (w 0xa42af415b8052 0x586014856282bb 0x151a0b2c0290af9 0xa4329416d8052) (w 0x5d6014820682e3 0x17aa0bbc0290b41 0xa42f741798052 0x5f601485f082f7)) (q (w 0x1f520bfc02907ed 0xa431241818052 0x61601485f88307 0xa320c3c0290cd5) (w 0xa407541898052 0x2ce01480b281d7 0x16a2019c0290065 0xa40cb418b8052)))) (q (q (q (w 0x63e014868a831b 0x6e20c8c0290569 0xa424241958052 0x6660148592832f) (w 0x171a0cdc02904a5 0xa4339419d8052 0x69601482468347 0x84a0d3c029049d)) (q (w 0xa432641b18052 0x10e0148042836b 0x7fa0dbc029084d 0xa403841b98052) (w 0x6f6014837680e3 0x1a1206ac02901a9 0xa408641bf8052 0x70601483ba821b))) (q (q (w 0x8b20e1c02905ad 0xa401241c58052 0x38601480e0804b 0x2b205cc0290171) (w 0xa401540ad8052 0x71e01482928057 0x1aa2025c0290095 0xa400a41c98052)) (q (w 0x28601480a0802b 0x2aa053c029014d 0xa405a40ab8052 0x32601480c8816b) (w 0x462014c0290079 0x17645c3403d8e02 0x72e31586468233 0xea015c5d70055))))) (q (q (q (q (w 0x173c04e403b8c5e 0x6ee0dd848e813b 0x17ea0e6c2f307b5 0x83c11441cf82aa) (w 0x74e0bb87fa83a3 0x4220eacb2702ed 0x75e09d86cf135e 0x3fa0ecc62f0275)) (q (w 0x4fa0edc2af00f6 0x7c601d862f0eaa 0xc0a0fbc3eb15e5 0xc5430e80f105de) (w 0x1a5c1c386d5067e 0x22078c21d0dbe 0x192425641fb8f2e 0x7444ac41fd91ca))) (q (q (w 0x13fc54341d184c6 0x47e1d6811f0b66 0xde417e83c90b31 0x1c043a2830d0092) (w 0x81616f82d883ff 0x81e08585290dc5 0x10841d183e31599 0xa7c3a288fb0846)) (q (w 0x284081810b040e 0x10fc27484e508b2 0x97413981fe8207 0x1ca408c42078592) (w 0xa72081c43f0206 0x4cc49342098e52 0x82438584590092 0x13a43b786d30746)))) (q (q (q (w 0x1260818083087e 0x4ce14f88b90a95 0x36e07780db0d95 0x28e05080a30201) (w 0x3be11d8b670181 0x25e416e88c700ed 0x193c27a84f71162 0x1de22d8895151e)) (q (w 0x4062b689990771 0x309a060c0c10ad9 0xb4c3f8420989fe 0x84e23189808423) (w 0x256209cc1df0271 0x87e0018be90a9a 0x60e0ad8ab30305 0x3e007801102b9))) (q (q (w 0x88e08784b714bd 0x53e3fe814f1005 0xc32112c3410311 0x10d40c542298682) (w 0x2b2115c32711b2 0x2b600c87e30ab6 0x2ca400c8c690281 0x21f41df80f6845b)) (q (w 0x4ec096815b0e66 0x8c663587e281ef 0x15ca11bcb130d25 0x3dc014817f0fc2) (w 0x90e2eb88288053 0x1dbc0878111046d 0x33c3f7847d0966 0x33e3ff84db09ba)))))))) (q (q (q (q (q (q (q (w 0x85c015893703e1 0x643e9423784a2 0xa40108604848b 0x4ec39f880102c6) (w 0x52010c7ff0c62 0x6ec3e9402991c2 0xd0c0d341bb9002 0x59420d8520848f)) (q (w 0x31618d80c48493 0xde002803709a1 0x120c3ff8141020a 0x514481841702c6) (w 0x93601787af0326 0x23b41f380d50d25 0x278409d86cf0142 0x10dc12488070a4e))) (q (q (w 0x1b3c08480831152 0xbfc05b40a18276 0x92633a87d306da 0x93612684171651) (w 0x72065c06d0195 0x93e2bb8021000a 0x93c22d801f00b1 0x1812127c24d0ffa)) (q (w 0x10aa065c6450196 0xf8421a872f0d7a 0xd9402e81a30d96 0x1ff202ec47d02c6) (w 0x4f400e41a3849a 0x94e24b8430849b 0x6440c783410b09 0x1bc38586930d3a)))) (q (q (q (w 0x117c02787b30e9a 0x1740368253086a 0x31ac400810f0222 0x1fec23e816311c2) (w 0x162027c679100e 0x1ffc027845b027a 0x13e12781a3049a 0x13a088c4e30f35)) (q (w 0x30bc23d404f805e 0x13e02788048323 0x1ffc26983910381 0x19140e184d7020a) (w 0x13c2e9843f030a 0x20043fe88070f5e 0x1c2c00c82488347 0x13c2e9817d0c0a))) (q (q (w 0x1ff40d187af100e 0xafc226811a8347 0x92600e87fe8237 0x82127c4d709ba) (w 0x68c20b85770196 0x32e02785cf0f5e 0x1ebc0ea83430489 0xa5c3ff42458b9e)) (q (w 0x1cfc0368091085e 0x96e0b1813b0c0a 0x11f4129836d17c5 0x1fc404d80910ffe) (w 0x91422e825b0baa 0x1ebc0d1804f02c6 0x13e3fd802f0196 0x26e21f81ff0591))))) (q (q (q (q (w 0x1462065c2590311 0x1124087871718f6 0x70c322817f0a4e 0xc5418c8b450966) (w 0x1f4a0c4c1631002 0x645a281a3848e 0x174c3ba809a83ff 0x29e204dc7010452)) (q (w 0x282114c40113be 0x1cfc40087fd02c6 0x13c4418c810276 0x73e1a181ce8143) (w 0x6542da80d500e9 0x1d63228605001a 0x1b8c1e484b109d9 0x6c42468579019e))) (q (q (w 0x10cc21a895b0722 0x1d41f083ed085e 0x1b3c39f89750eca 0x5140bf806d001a) (w 0x19140ec8575026a 0x20a412181630c0a 0x178c02788830326 0xec40e187fe819f)) (q (w 0xfcc2178433086a 0x90e00189671926 0x16d4505840100e9 0x63c2c786b8848b) (w 0x12340ae8579187a 0x117c4ad83910f72 0xf841f2842f0866 0x344ba8765048a)))) (q (q (q (w 0x51439f870b00da 0x5f43028645026a 0x209441080bb0296 0x178c44181930dd6) (w 0x15e428b863e8177 0x10d41c8817502e2 0x1d41f0842f0866 0x5fc4ba89330eca)) (q (w 0x175c0368135028a 0x200c0b18a110172 0x220c0c980bb019e 0x1d605085e3009e) (w 0x2012050c2f30229 0xe6c07840bb80ea 0xaec0fb883307f2 0x6342c58575056e))) (q (q (w 0x6145808803013a 0x201c4f080bb087e 0x17943a280c90ffa 0x5143b2813512ea) (w 0x220c03a887b0326 0x35400040bb809e 0x32fc219803907c2 0x603684170516)) (q (w 0x1f40c4831b0141 0x43f881b71412 0x19144ff800f0722 0x64c4018a110172) (w 0x4c4353813512ea 0x2ec40388050236 0x13c43d88830bca 0xe7a000c80100ea)))))) (q (q (q (q (q (w 0x5d424684e707f2 0x10d422981b10386 0x299c0ca4039882e 0x1e3424983330b6e) (w 0xcfc1a086a10ee6 0x16da03ac1351266 0x7c2050c25504e2 0x1bc08440bb845e)) (q (w 0x41c0af869d0193 0x1a6416080730216 0x1e41b24073841a 0xe940c387fe80f3) (w 0x1494465811102c6 0x116c39e89b112de 0xdb43d680790fae 0x1b3c3e28079850e))) (q (q (w 0x33e02788830276 0x33a06ac36d0f59 0x33e1a180010636 0x1f0403985910175) (w 0x1c042f180190fb6 0x3ac09d86cf0bca 0x1b3c03c828b1106 0x65203cc8830276)) (q (w 0x9643508b93153e 0x3c63ed80bb8aea 0x14e44b480bb0f75 0x1fc415782ad01e2) (w 0xd0406780eb00f2 0x201c0008343067e 0x64c0a287650bc6 0x146203cc04f1106)))) (q (q (q (w 0x3455440bb85e6 0x1ed40348269007e 0x1b3c3e981cf1372 0x220c09886a70276) (w 0x69c18c831502ee 0x64000403f9106 0x201c0278079007e 0x5340b18126807f)) (q (w 0x32044b784d708b6 0x26c43ff838b02ae 0x116c4b7873d193e 0x220c01f8c8102ae) (w 0xfe4038001009e 0x1e643a80ab01a9 0x352031c5bd00c5 0x872067c7dd057e))) (q (q (w 0x5c3d686df0086 0x2741b686d513fe 0x25d443a89230aea 0xc6c18c87c5026a) (w 0x1440b180a68087 0x39c0c340a786da 0xb22028c16300a2 0x1ffc05380510b16)) (q (w 0x15b421a84d709f2 0x10c29c81f50d2a 0x1dd418d836b0f8a 0xd0c09d86cf0bca) (w 0x1e7a021c341067e 0x1b542bc80d5802e 0x21bc15d809d0aea 0x39e43a89230b16))))) (q (q (q (q (w 0x1ca030c1f900c1 0x1844b887bd0572 0x1843dd40738f9a 0x15ac031866e80c3) (w 0x6040e584d70c2e 0x1cc05580610b16 0x1dd438080e70a72 0x4ec36785e50f22)) (q (w 0xcfc19e813512ea 0x18602180eb0682 0x13e40c080510ffd 0x15b421a80a709ae) (w 0x1e429c81f50d2a 0x1b3c1a1804300c2 0x3544ff40438276 0x27405082b10daa))) (q (q (w 0x1463e687cb0aea 0x33c0aa80bb00d1 0xc6418a81310d4e 0x14400c8177034e) (w 0x5dc18a831b0632 0x201c0008043034e 0x1d9409a8975007e 0x13c4418193028a)) (q (w 0x1fec027803f10f6 0x34c17885188003 0x1ff201fc14102d2 0x20dc113404388d6) (w 0x60178000809f 0x1465508b65071d 0x8f45e680930429 0x9fc62585c50812)))) (q (q (q (w 0x2df42ce8a7100a2 0x16c49d40518002 0x11fc43989c11872 0x4028859d00ce) (w 0x8141698af080a3 0x13c45b240619382 0x1674030846500ce 0x146000805100c3)) (q (w 0xa7c3a3892b01c9 0x1ff4070877480c7 0xca033c0e50f66 0x7043db403382c6) (w 0x17943ba82c9057e 0x19e033800080d3 0x56c03484b70c89 0x19c3ff40698c62))) (q (q (w 0x19e019858900d2 0x1ecc3fe81630285 0x1ce536839100d3 0x10dc49382230e2d) (w 0x1c9c26c84db0f6e 0x56c05587450d9e 0x1ffc31885e50276 0x1954188862100e6)) (q (w 0x35c01980670cb6 0x402887690326 0x1445fd4033800a 0xbcc06d40679002) (w 0x1a4c0518ad30902 0x14a43b787170dc6 0x1fc04181330092 0x126274810309ca))))))) (q (q (q (q (q (q (w 0x219a039c3e70335 0x14a439284ed0782 0x249c0b686cd0a4e 0x2412f82a080f3) (w 0x45426980cd0afe 0x1fc0418079020a 0x854162807300da 0x1243e28209023e)) (q (w 0x169425885770c6a 0x41439c80368093 0x124425812f0e8a 0x334398404982c6) (w 0x12c4082811509a2 0x24c03c812e8127 0x4ac039807f0106 0x1954258863505d2))) (q (q (w 0x88416585c880e7 0x1240b18073041e 0x40198067100a 0x1d42019c7fd00a2) (w 0x1fc415887fd010a 0x19c40288010066 0x1812019c00500a2 0x1b3c0e283851916)) (q (w 0x18c409d873f0e66 0x18c40ad84db09b2 0xcc3ff80211002 0xda019c57700ce) (w 0x1914082813b0e7e 0x120c3ff87fd189e 0x313c09d873f02c6 0x1e545e440338066)))) (q (q (q (w 0x30e402d82e90646 0xde2ce80051402 0x17943ba820702ed 0x263c23b8a388093) (w 0x232a02dc9f100a3 0x65c33a856d1332 0x1b3c00f87fd06ca 0x19d2033c7af0276)) (q (w 0x30a039c60500d6 0x153c4fb806917d6 0xeac03580bd1196 0x7c03986310ffe) (w 0x224433a406780ce 0x1814086835500d3 0x58c3fe87af0376 0x434524806880d7))) (q (q (w 0x58c3fe81bb0c0a 0x10c38c886680d3 0x134c23b8391017a 0x1eca039c00509a2) (w 0x2fec220859d14ee 0x4a203cc7fd086a 0x21418e407f9676 0x1f4c524807f0fe2)) (q (w 0x1c9403c816d0a56 0x1cc08289270d9a 0xd1c03486310ffe 0x1ff40b1800500d6) (w 0x56a033c0671002 0x239a034c12501da 0x64c05f80210402 0x1400e84170aee))))) (q (q (q (q (w 0xe44034406b80ce 0x20044708069833a 0x1ac4dc87d30032 0x1ffc318813b0d9e) (w 0x1ce0338005003a 0x1a2011c3290045 0x200401187c509be 0x1ac4dc87d30032)) (q (w 0x4ec3678073068e 0x1400e87ff0c62 0x1a65a2806780ce 0x117c48e835501f1) (w 0x94c0f9895b08a2 0x188c03685250fa6 0x11f402e87a9068a 0x64c47081630462))) (q (q (w 0x19c33c87ff0aaa 0x176033824d00d2 0x174035cb2900cd 0x2b442387c480bb) (w 0x201c400801d0ffe 0x64c033805d027a 0x2f4034405d80d6 0x1bf202ec02f00ba)) (q (w 0x34c178834b0d3a 0x37c0b7808100fa 0xac0b986451412 0x200c0dd81630172) (w 0x1a9c12c819306d2 0x174627802f0262 0x19e3f8805d10f6 0x7cc59e88e90701)))) (q (q (q (w 0x31bc03786e30f8a 0x341aa8b3b0f66 0x2e4322817f0e8a 0x21ec0c985e50376) (w 0x2014033880100ba 0x174401862f02c6 0x1a846564067805e 0xf0c25b839e80d3)) (q (w 0xec0ad848d07f6 0x256c015819502ba 0x1c0c1288217086a 0x3433a82a3054a) (w 0x504084814900da 0x4d4367897502c6 0x200c50887b30276 0xb4402e8c4f1696))) (q (q (w 0x2ebc02f403b80ce 0x8dc5a0405f952a 0x1f4c3da806d084a 0x200c0ec86cf00be) (w 0xec168805d1696 0x67c3fe403b80ce 0x16f40b1810d03ae 0x9643958c4f0056)) (q (w 0xec02e88030fe2 0xee017880100ce 0x31fa02fc1530191 0x6401d406788da) (w 0x1c0c14d8b3e80d7 0x1741688147181e 0x2d22037c03b08b6 0xe65f86db0006)))))) (q (q (q (q (q (w 0x7e01d801f1189 0x28440ae82330af1 0xc34e83910dc2 0x1b400689af020e) (w 0x1ecc3e281b900be 0x25d440180b90fa6 0x4ec09a81410d9e 0x8040c9816300ba)) (q (w 0x313c001c03b0406 0x1ac02e887b003e 0x3043d4400d805e 0x1cfc5bb836d0a4a) (w 0x234080401f8276 0x7c116405f9842 0xec0c987fd00be 0x58c006805d10f6))) (q (q (w 0x17e0d287fc803f 0x7e035800d003e 0xec00f820300bd 0x36017806b001a) (w 0x7e00680670075 0x44435984291575 0x116c03b88950ade 0x181404680b280bf)) (q (w 0x7c033c7fd0cea 0x3402f8c8102c6 0x7e017805d0076 0x176c00180bd1105) (w 0x3402e806f0fe2 0xe00f81b300d6 0x80c0018c8100cd 0x1740b1801f0366)))) (q (q (q (w 0x7ec5b140038076 0x3644f80a90f02 0x7e44f802700aa 0xaa40d680470701) (w 0x1bc40e3817b00da 0x1c1201dc2590262 0x2a4168883f00ae 0x143188248808f)) (q (w 0x12c28d833a80ab 0x12e09886a705e2 0x8345ba8c470399 0x17041f6804b00af) (w 0x1d94508802b0b76 0x200c10d8219026e 0x1fc412c803b00bb 0xc3f1887b003e))) (q (q (w 0x8c3e2405f900a 0x238426f87d31402 0x1ffc23e80f70a82 0x200420b8005003a) (w 0x8e09d873f0aee 0x313a02fc05f168a 0x5ba02fc05f00aa 0x12c02b80a114fa)) (q (w 0x1bc4353876507da 0x4dc0ca82190436 0x2844015803b0262 0x9645a58803189e) (w 0xc3f1801f0fe2 0x15439580228077 0xc3f1803b008e 0x1b4c4e7402380be))))) (q (q (q (q (w 0x22fc6628b228077 0x1b40d681af02a2 0x320c1f3831d0fa6 0x1ff409d87270e7e) (w 0x201459480030fc6 0x1d42023c80117f6 0xe043f882b30036 0x214c1a988dd0f66)) (q (w 0x1ebc1728347042a 0x20145fd8047189e 0x6e00287fd1002 0x1f143d984eb0379) (w 0x22d41aa88cd14de 0x1cfc1f383a90fa6 0x24743d788070276 0x1ff4400801b017a))) (q (q (w 0x8c59480030fc6 0x1fc4054820a8037 0x11e16888ea8047 0x3bc025c4730ad9) (w 0x15e0f785a709ee 0x1fc202fc28b1069 0x2a43f84067812e 0x1be5b087f080d7)) (q (w 0x1fc2039cb5f0fe1 0x2f743f84077972e 0x1f647987f080f3 0x1fc203fc97b0fe1) (w 0xa2c5784081911e 0x21654287f08107 0x1fc2046c0950fe1 0x329c3f84093967e)))) (q (q (q (w 0x25e14582e6812b 0x1fc2013c0270fe1 0x16c43f840a1822e 0x29e145824a8147) (w 0x1fc2054c6f30fe1 0x7243f84035806a 0x2b64fe87f08157 0x1fc2059c16b0fe1)) (q (w 0x7443f840bb81d2 0x30610f87f0817f 0x1fc2061c1fd0fe1 0x11c3f840c98bfa) (w 0x3600687f0808f 0x1fc200fc01f0fe1 0x168c5744037806e 0xca44578505019f))) (q (q (w 0x11342758c5081a7 0x14ac01785ab025a 0x1f4c4008c4f01ab 0x1f140f587b303c2) (w 0x1f8c017801b03ce 0x15406a40d78006 0x7843e9880101ae 0x79c3e281eb0f66)) (q (w 0xc3f1802f0036 0x135c26f824881ab 0x17fc2bf86da81af 0x8c0238ca1000e) (w 0x2d145a585db1146 0x79c0f0841701aa 0xc3f1802f0036 0x14ac0168b76800f))))))))) (q (q (q (q (q (q (q (w 0x1c3fe844102b2 0x7840f587d30f66 0xbc3f188010036 0x142c4a440078006) (w 0x32143fe401b81a6 0x2c4af8525118a 0x1cfc0f780190fa6 0x220c5a580238276)) (q (w 0xb600380030fc6 0x15c21a81990ffd 0x7bc3878b0d0ffa 0x200c00380030fc6) (w 0xb601680bd005a 0x2d14011c6290045 0x201c00380030fc6 0x8c44a8b28808f))) (q (q (w 0x11c0f780190016 0x1c00187e3100e 0xb9404782148047 0x6400583470036) (w 0x1f8c016802303de 0x30a001c003000e 0x1acc2b7400783ba 0x6e0a880dc8017)) (q (w 0x2ca011c1e50141 0x33c32d402d92a6 0xc3fd40478a0a 0x8ec10980f280af) (w 0x1c016408f83da 0xebc3c18052805b 0x2b8c03c405380d6 0x2a84252400d801a)))) (q (q (q (w 0x1714500823f008e 0x160c04b8083014e 0x43f140478b3a 0xe403f40838006) (w 0x15e43d980170722 0x284408d809d0b16 0x201440088071006 0x25d42f280030ff6)) (q (w 0x21ec09b8765026a 0x3da00bc0831106 0x2d143d787ff11c2 0x15dc20b8af91002) (w 0x2c6c17d4017802e 0x11f408785271626 0x191409a89330966 0x1fe05f804c8073))) (q (q (w 0x1ffc562805109a1 0x3c32281050072 0x1440086350172 0x200c0ec873f1422) (w 0x5c62781351266 0xfa007c7e310f6 0x1634034403984f2 0x17042bc851f134a)) (q (w 0xe443e287b30b7e 0x1b6c00381df0056 0xd8401387d304a2 0x7644548a11100a) (w 0x25d440185130e02 0x1ac43d8c4f026a 0x1fec400800f003e 0x2d14010400f8006))))) (q (q (q (q (w 0x15dc3f1801d082e 0x1f12010c00f000a 0x3dc3e980d7000e 0x18c42bb841706c2) (w 0x1fec4028801168a 0x8402987ff0006 0x3e017800f002e 0xe442da85e70af1)) (q (w 0x1e45a1888d07c2 0x25d43b282bf0f66 0x313c09a81370026 0x643e988030aea) (w 0x3c00187fb100a 0xfa009c02f10f6 0x1540e980178576 0x1f8c0aa80030ff6))) (q (q (w 0x1f4c1a188050026 0xc3fd800f0032 0x1140064021968a 0x201444081ff03aa) (w 0x1fec00c87d30686 0x1ac0488b450006 0x36009800f0042 0x196c3d9845d0151)) (q (w 0x5dc18882a9057e 0x4c002805503fe 0x643e98343100a 0x2d1400187fb001e) (w 0xbc006802100d6 0x3e0028064801b 0x3420b80030002 0x10d41ff81708027)))) (q (q (q (w 0x1fc0398ac900fa 0x2d2c0068243004e 0x201c00987e300d6 0x19b43e94021989e) (w 0x200400c8027808a 0x7c00187fb0042 0x166c38080130fc6 0x105c00280651006)) (q (w 0x8ac2624013801a 0x1bc03e8391020a 0x1c01688bf0f8a 0x238423e86230fa6) (w 0x743ff80551002 0x1f8c0568807000a 0x343fd800f0002 0x1e0098003082e))) (q (q (w 0x14003845b00b1 0x2a003c013001a 0xbc003400b88b6 0x2240208178800f) (w 0x1dc435688010236 0x684378820d0692 0x86c10c833f0682 0x6dc0bd85e50262)) (q (w 0x1f8c40180c70562 0x201412c88071106 0x420b87fb005e 0x6003805f0006) (w 0x7743d981a10cfd 0x1fec45f81a903be 0x3d4120400d8006 0x19b42958159037e)))))) (q (q (q (q (q (w 0x22a436183430fa2 0x4e2f287010276 0x37c1af801b0f89 0x343e98343018a) (w 0x1c0440380030ff6 0x3600385df0bca 0xe443e284c31135 0x5c421a84310316)) (q (w 0x1ccc2f2880707fe 0x2a00dc1050276 0x6c4008019004e 0x1fec0418001001a) (w 0x220c2f287010006 0x2e00388030bbe 0x3fc07d825716e9 0xabc19f8341019a))) (q (q (w 0x27c3d9835f0012 0x1bc4005806d0132 0x20c2f281310e02 0x177c44180030ff6) (w 0x25f2005c0071006 0x10ca006c9eb0eae 0x1ffc25483b10116 0x6e05288070386)) (q (w 0x114400d845b1001 0x23fc12c800d086a 0x177c09b800b0eca 0x400388831006) (w 0x892000c02f0106 0x30940db86f1067e 0x1ffa005c2b10262 0x1402a801d01ee)))) (q (q (q (w 0x41278577082e 0x200400385db100e 0xaa4022864e8003 0x20142b381a708b6) (w 0x1f4c1a18c250bb6 0x1c00187fb0032 0x201c31480010106 0x1540054001805e)) (q (w 0x420b800e8017 0x361a18c248003 0x964158805d02f5 0xc3fd8805189e) (w 0x2a007c00700be 0xc3fd880504b2 0x1c614800f0aee 0x343e940018002))) (q (q (w 0xc3fd88050032 0x60178000800f 0x1fec3f188510065 0x108a005c0010006) (w 0x1f12006c0fb1832 0x46c27587b3012a 0x1ebc01485e5002a 0x44028851100e)) (q (w 0x2fe2007c0570016 0xbec07584770622 0x1a6c28f878915a6 0x16c1de84ed0e2e) (w 0x201431a8a1107f2 0x1c0424a84b1000a 0x1d9409a89330bca 0x6e0008851026e))))) (q (q (q (q (w 0x36400883c10f55 0x6c2bb81190382 0x5409d81650e4e 0x21445fd87fd001e) (w 0x4625880570002 0x26c3b788fb0075 0xba415f84e900c6 0x22fc49c87b30f8a)) (q (w 0x320c1f387d30272 0x43fe86350006 0x6e0028a970962 0x1ecc17482bf0e91) (w 0x1f4c09c88bf1272 0x2a5c0428c830036 0xc0088c4f0c5e 0x2fec3fe8005001e))) (q (q (w 0x15c402800110a2 0x66440140118016 0xe640b380868037 0x70408c84830d5e) (w 0x8a40248573057e 0x1c9c39f801b0aee 0x5409d81650eea 0x443ff863102c2)) (q (w 0x20143fe885117f6 0x15c00581930002 0x3e400800f0c6a 0xac40db898d00e1) (w 0x4e464187d28023 0x1b9c12c81db0f66 0x30bc008862f0136 0xac43fe80050016)))) (q (q (q (w 0x3c5fd8191100e 0x201400187fb0002 0xd0422288c08017 0x136426d82fd0472) (w 0x6dc61280710bca 0x2c3ff8631002a 0x1fec4028bfb0562 0x40078c2f0006)) (q (w 0x15d401c400b9002 0x55405b83430eaa 0x17943e9813f0e02 0x1f8c00c8803189e) (w 0x20b400580030ff6 0x8ec3d9400f8002 0x1f4c1a18177057e 0xc3fd8019000a))) (q (q (w 0x2c000882d0c5e 0x3e4028803001e 0x5541a180170acd 0x6442887e30fa6) (w 0x400187fb100a 0xf3c00440118016 0x204051808d01c6 0x5dc15482bf0f66)) (q (w 0x6442887d30686 0x400187fb100a 0x26008800f0016 0x1e00480070015) (w 0x188443240098f5e 0x27dc2b6899f0ece 0x214538836d1196 0xc00286310ffe))))))) (q (q (q (q (q (q (w 0x2c0078009000e 0xd0c0aa80fd0f66 0x643fe87e30fa6 0x2c00080030ff6) (w 0xd0c02787b48023 0x643f18c010fa6 0x5600080030ff6 0x5e27b804b0b4d)) (q (w 0x201400580150021 0x18c404787fe8023 0x21407282e8802b 0xafc2ac87071256) (w 0xc3fd87b30fa6 0x5c0f481e30002 0x440078001002a 0x1c31887ff09ee))) (q (q (w 0x3200ac00b0012 0x1b9c47d892b01ca 0x1ec2ac87010e0e 0x1ff43d987d30886) (w 0x78c00080030ff6 0x42006c3dd002e 0x1c31887ff011e 0x1ffc00a800d0016)) (q (w 0x3c00080030c62 0x2c00480070cf2 0x1e01788050022 0x2600080030065) (w 0xb02005c0571696 0x9a411a82f90292 0x69c0bb816908b2 0x5541a18131039e)))) (q (q (q (w 0x1ff440187d30c5e 0x6400385e30002 0x2e5a580570016 0x1c8c367800118bd) (w 0x2c0008bb50006 0xda005c7e3189e 0x22006c0070006 0x400680571656)) (q (w 0xf2004c00b0106 0x1ed461c86c70622 0x30043e980050686 0x400187fb0032) (w 0x2c041800d000e 0x2601787e30012 0x6843e284eb0305 0xc40088071696))) (q (q (w 0x2ea005c883000e 0x844005400f917e 0x2e00380090046 0x13440a884770085) (w 0x5c43ff83ff1436 0x1104392873f0386 0x143d9813f0276 0x20043fe88071696)) (q (w 0x2400588830002 0x258412c86a48017 0x220c3fe8803027e 0x2e0058001176a) (w 0xd0c29581590155 0x201c3e287d309d6 0x844046800f1002 0x2400380670046))))) (q (q (q (q (w 0xffc269400f80ae 0x70c0b883910ffe 0x1ecc2208b290382 0x1ff43d78807000a) (w 0x2400780011002 0x344089400b8016 0x10640c586bb198a 0x2d421a876f0732)) (q (w 0x23840e1867110fa 0xc3fd80070ffe 0x278409d873f0e66 0x20043d785e50e8a) (w 0x3e40380010ffa 0x1ecc03d84410639 0x1c943e9800f0272 0x1ebc2f0813f0026))) (q (q (w 0xc3fd88010ffa 0x2c00481930002 0x1ebc0d081a28017 0x3e00187fb0032) (w 0x233c0f4890d0ae1 0x1c2f18005001e 0x2ca2005c00b0012 0x2e017800b0002)) (q (w 0x3e0ee80350a05 0x13450882510ff1 0x1ffc50d81211142 0x110400787c50162) (w 0x1ff445f80bb0f66 0x17943a280050002 0x313c09f89610e4a 0x460ee8076801f)))) (q (q (q (w 0x3243ff84df029d 0x5600887c50002 0x110405880c10ffd 0x1f1400a81df0f66) (w 0x17943a2800f0022 0x20043fe8c4f000a 0x64017800d0002 0x345a5800b0012)) (q (w 0x1104658400f8016 0x4743d984d300f6 0x178440087ff0272 0x6aa008c0010ffa) (w 0x150c3d981dd0cfa 0x1400c88010022 0x1c944018009117e 0x1ff42f08c4f027e))) (q (q (w 0x5da00ac00f0002 0x1d42dd83fb015e 0x147c50882591726 0x258400a87c5036a) (w 0x313c2f2813f0e02 0x1fec01786350bc6 0x1784003800b0006 0x5600780010ffa)) (q (w 0x5400bc047000d 0x2200ac00b001e 0x313c09f401b9762 0x1ffc0088a970e4a) (w 0x43fe85e1000a 0xd042a180ca8023 0x5dc378872505fa 0x18c4098813f0c66)))))) (q (q (q (w 0x6c3d982af0022 0x200400187fb005e 0x1ff42f080090032 0x4600a800f0002) (w 0xe4403d84410049 0x48c26987b3189e 0x20043ff8139152e 0x43fe85e1000a)) (q (w 0x1ecc030814e8037 0x6c31884df037a 0x178400a80110f8a 0x6400088010ffa) (w 0x3c0058009000e 0x24c1288276801f 0x69c15483110cb6 0xd0c5a58c4f02ee))) (q (q (w 0xbc00287d3001a 0x3c00580030ff6 0x3c00987d2801b 0x345da8c4f005e) (w 0x4600187fb0002 0x4440081ed0061 0xd0c0bb82af0f66 0xbc00287d3189e)) (q (w 0x1c00480030ff6 0x40068bb5001e 0x3400b800a8003 0x2) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h27 h91 h95 h125 h126 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have u93 := (R u127 (R u126 (R u125 Z3154 125) 126) 127)
  have u29 := (R (R (R Z4034 u27 27) u91 91) u93 93)
  have u45 := (R (R (R Z4040 u27 27) u91 91) u109 109)
  have u53 := (R (R (R Z4045 u27 27) u91 91) u117 117)
  have u57 := (R (R (R Z4047 u27 27) u91 91) u121 121)
  have u113 := (R (R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117) u121 121)
  have good : Claims4 f s2394460 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z4041 u27 27) u91 91),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z822,(R u34 Z1922 34),(R (R Z2909 u119 119) u128 128)⟩,⟨Z317,(R u82 Z1114 82),(R u57 (R u45 Z2083 45) 57),(R u63 Z3245 63)⟩,⟨(R Z510 u66 66),(R u18 Z1306 18),Z2261,Z3614⟩,⟨Z706,(R (R Z1656 u95 95) u128 128),(R (R (R Z2641 u113 113) u119 119) u123 123),Z3837⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4135,(R u65 Z127 65),(R u65 Z127 65)⟩,Z950,Z1982,(R u126 Z3003 126)⟩,⟨Z342,(R Z1178 u119 119),(R u98 Z2152 98),Z3328⟩,⟨Z551,Z1433,(R (R u45 Z2300 45) u61 61),Z3682⟩,⟨Z752,(R Z1769 u33 33),Z2680,Z3882⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1000 82),Z2020,Z3086⟩,⟨Z399,Z1205,Z2193,Z3451⟩,⟨Z604,(R u29 Z1502 29),(R u63 (R u45 Z2385 45) 63),Z3741⟩,⟨Z784,(R u34 Z1801 34),(R u53 Z2757 53),Z3918⟩⟩,⟨⟨Z287,(R (R (R Z1071 u81 81) u93 93) u117 117),Z2051,(R u126 (R u125 Z3209 125) 126)⟩,⟨(R u65 Z441 65),Z1228,Z2232,Z3505⟩,⟨(R u45 Z633 45),(R u63 Z1563 63),Z2460,Z3800⟩,⟨Z806,Z1852,(R u63 Z2826 63),Z3963⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4067,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z826,(R u98 Z1942 98),(R u57 Z2926 57)⟩,⟨Z322,Z1126,(R (R (R Z2115 u97 97) u109 109) u121 121),(R u63 Z3270 63)⟩,⟨Z516,(R u82 Z1329 82),Z2267,Z3618⟩,⟨Z719,(R u98 Z1735 98),Z2647,Z3847⟩⟩,⟨⟨⟨Z146,Z4156,Z146,Z146⟩,(R (R Z967 u81 81) u91 91),Z1997,(R u63 (R u57 Z3019 57) 63)⟩,⟨Z346,Z1182,(R u98 Z2160 98),Z3341⟩,⟨(R Z564 u91 91),Z1439,(R u45 Z2331 45),Z3688⟩,⟨(R Z772 u111 111),Z1779,Z2691,Z3886⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1010 82),Z2028,Z3094⟩,⟨Z404,Z1213,Z2205,Z3462⟩,⟨Z614,Z1514,(R u63 (R u45 Z2394 45) 63),Z3762⟩,⟨Z788,(R u34 Z1813 34),Z2795,Z3931⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1077 18),Z2055,(R u126 Z3220 126)⟩,⟨(R u65 Z450 65),Z1233,Z2241,Z3538⟩,⟨Z645,Z1606,Z2479,Z3806⟩,⟨Z810,(R u45 Z1867 45),Z2878,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4075,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z907 82),(R u98 Z1949 98),(R (R u57 Z2934 57) u61 61)⟩,⟨Z330,Z1154,(R u34 Z2122 34),(R u63 Z3274 63)⟩,⟨Z530,Z1394,Z2271,Z3633⟩,⟨Z723,Z1746,Z2656,Z3858⟩⟩,⟨⟨Z187,(R u18 Z972 18),(R (R Z2009 u111 111) u119 119),(R u63 (R u57 Z3030 57) 63)⟩,⟨Z378,Z1191,Z2170,Z3392⟩,⟨Z573,(R Z1444 u91 91),(R u126 Z2367 126),Z3721⟩,⟨(R (R Z776 u95 95) u111 111),Z1790,(R Z2697 u114 114),Z3900⟩⟩,⟨⟨(R u65 Z232 65),Z1023,Z2040,Z3113⟩,⟨(R u1 Z417 1),Z1217,(R (R Z2219 u111 111) u123 123),Z3467⟩,⟨Z618,Z1540,(R u63 Z2401 63),Z3786⟩,⟨Z792,(R u98 Z1829 98),(R u63 Z2811 63),Z3940⟩⟩,⟨⟨Z303,(R u18 Z1089 18),Z2059,(R u63 Z3233 63)⟩,⟨Z469,(R u57 (R u29 Z1242 29) 57),Z2252,Z3543⟩,⟨(R (R Z669 u93 93) u109 109),Z1630,(R (R Z2486 u111 111) u128 128),Z3816⟩,⟨Z814,(R (R Z1901 u97 97) u117 117),Z2883,(R (R Z4017 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4110,(R u65 Z115 65),(R u65 Z115 65)⟩,Z924,Z1959,(R u57 Z2968 57)⟩,⟨Z335,Z1161,(R u34 Z2134 34),Z3321⟩,⟨Z542,Z1412,(R u45 Z2283 45),Z3642⟩,⟨Z747,Z1764,(R Z2671 u50 50),Z3868⟩⟩,⟨⟨Z194,(R u18 Z985 18),Z2014,Z3079⟩,⟨Z386,Z1199,Z2180,Z3417⟩,⟨Z590,(R (R u29 Z1471 29) u61 61),(R u126 Z2371 126),Z3733⟩,⟨Z780,(R Z1795 u97 97),(R (R u53 Z2724 53) u61 61),Z3909⟩⟩,⟨⟨(R u65 Z239 65),(R u53 (R u29 Z1038 29) 53),Z2044,(R (R Z3120 u123 123) u128 128)⟩,⟨(R u1 Z426 1),Z1224,Z2224,Z3495⟩,⟨(R u45 (R u29 Z628 29) 45),(R u126 Z1546 126),Z2456,Z3792⟩,⟨Z796,(R u98 Z1839 98),(R u63 (R u53 Z2820 53) 63),Z3952⟩⟩,⟨⟨Z309,(R u82 Z1103 82),(R u45 Z2065 45),(R u63 Z3241 63)⟩,⟨Z498,(R u18 Z1290 18),Z2256,Z3595⟩,⟨Z694,Z1644,Z2615,Z3830⟩,⟨Z818,(R u34 Z1910 34),Z2901,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4044 u27 27) u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,Z823,(R u98 Z1932 98),(R (R Z2910 u119 119) u128 128)⟩,⟨Z318,(R u82 Z1115 82),Z2094,(R u63 Z3246 63)⟩,⟨(R Z511 u66 66),Z1311,Z2262,Z3615⟩,⟨Z716,(R (R Z1657 u95 95) u128 128),(R (R (R Z2642 u113 113) u119 119) u123 123),Z3839⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4137,(R u65 Z128 65),(R u65 Z128 65)⟩,Z962,Z1983,(R u126 Z3004 126)⟩,⟨Z343,(R (R Z1179 u95 95) u119 119),(R u98 Z2154 98),Z3335⟩,⟨Z556,Z1436,(R (R u45 Z2302 45) u61 61),Z3683⟩,⟨Z755,(R Z1770 u33 33),Z2681,Z3883⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1007 82),Z2021,Z3091⟩,⟨Z401,Z1210,Z2195,Z3456⟩,⟨Z607,(R u29 Z1503 29),(R u63 Z2388 63),Z3756⟩,⟨Z785,(R u34 Z1802 34),(R (R Z2779 u50 50) u62 62),Z3919⟩⟩,⟨⟨Z288,(R (R (R Z1074 u81 81) u93 93) u117 117),Z2052,(R u126 (R u125 Z3210 125) 126)⟩,⟨(R u65 Z443 65),Z1229,Z2233,Z3506⟩,⟨(R u45 (R u29 Z634 29) 45),(R u63 (R u29 Z1568 29) 63),Z2472,Z3801⟩,⟨Z807,(R u45 Z1854 45),Z2859,(R (R Z3964 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4068,Z88,Z88⟩,Z829,(R u98 Z1943 98),(R u57 Z2927 57)⟩,⟨Z323,Z1129,(R (R (R Z2116 u97 97) u109 109) u121 121),(R u63 Z3271 63)⟩,⟨Z517,(R u82 Z1331 82),Z2268,Z3619⟩,⟨Z720,(R u98 Z1736 98),Z2652,Z3848⟩⟩,⟨⟨⟨Z159,Z4163,Z159,Z159⟩,(R (R Z969 u81 81) u91 91),(R (R Z2005 u111 111) u119 119),(R u63 Z3023 63)⟩,⟨Z347,Z1184,(R u98 Z2161 98),Z3385⟩,⟨Z565,Z1440,(R u45 Z2333 45),Z3716⟩,⟨(R (R Z773 u95 95) u111 111),Z1780,Z2692,Z3895⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1011 82),Z2029,Z3096⟩,⟨Z405,Z1214,Z2211,Z3463⟩,⟨Z615,(R Z1526 u62 62),(R u63 (R u45 Z2396 45) 63),Z3763⟩,⟨Z789,(R u98 Z1826 98),(R u126 Z2799 126),Z3934⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1081 18),Z2056,(R u126 Z3222 126)⟩,⟨Z455,Z1234,Z2242,Z3539⟩,⟨Z646,Z1617,(R (R Z2482 u111 111) u128 128),Z3808⟩,⟨Z811,(R u53 Z1868 53),Z2880,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4077,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z910 82),(R u98 Z1950 98),(R (R u57 Z2935 57) u61 61)⟩,⟨Z331,Z1155,(R u34 Z2125 34),Z3317⟩,⟨(R Z533 u27 27),Z1406,Z2273,Z3637⟩,⟨Z724,Z1751,Z2664,Z3860⟩⟩,⟨⟨(R Z188 u66 66),(R u18 Z974 18),(R (R Z2010 u111 111) u119 119),(R u63 Z3035 63)⟩,⟨Z382,Z1192,Z2173,Z3395⟩,⟨Z575,(R u29 Z1452 29),Z2368,Z3722⟩,⟨Z777,Z1791,(R Z2699 u114 114),(R (R Z3901 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z233 65),(R u53 Z1027 53),Z2041,Z3117⟩,⟨(R u1 Z420 1),Z1218,(R (R Z2221 u111 111) u123 123),Z3488⟩,⟨Z620,(R u126 Z1541 126),(R u63 Z2402 63),Z3787⟩,⟨Z793,(R u98 Z1836 98),(R u63 Z2814 63),(R (R Z3944 u27 27) u91 91)⟩⟩,⟨⟨Z305,(R u18 Z1094 18),Z2060,(R u63 Z3234 63)⟩,⟨Z472,(R u57 (R u29 Z1254 29) 57),Z2253,Z3546⟩,⟨Z671,Z1631,(R Z2487 u128 128),Z3817⟩,⟨Z815,(R (R (R Z1903 u97 97) u109 109) u117 117),Z2884,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4115,(R u65 Z118 65),(R u65 Z118 65)⟩,Z936,Z1962,(R u57 Z2969 57)⟩,⟨Z336,Z1167,(R u98 Z2145 98),Z3324⟩,⟨Z543,Z1413,(R u45 Z2294 45),Z3644⟩,⟨Z748,Z1765,(R Z2673 u50 50),Z3875⟩⟩,⟨⟨(R u1 Z201 1),(R u18 Z986 18),Z2016,Z3080⟩,⟨Z387,Z1200,Z2185,Z3422⟩,⟨Z597,(R (R u29 Z1473 29) u61 61),(R u126 Z2374 126),Z3735⟩,⟨Z781,(R Z1796 u97 97),(R (R u53 Z2726 53) u61 61),Z3912⟩⟩,⟨⟨Z249,(R u53 Z1039 53),Z2045,(R (R Z3122 u123 123) u128 128)⟩,⟨Z429,Z1225,Z2228,Z3496⟩,⟨(R u29 Z630 29),(R Z1547 u93 93),Z2457,Z3793⟩,⟨Z797,(R u98 Z1840 98),(R u63 (R u53 Z2821 53) 63),Z3955⟩⟩,⟨⟨Z310,(R u82 Z1107 82),(R u57 (R u45 Z2070 45) 57),(R u63 Z3242 63)⟩,⟨Z504,(R u18 Z1297 18),Z2257,Z3596⟩,⟨Z695,Z1649,Z2616,Z3831⟩,⟨Z819,(R u34 Z1911 34),Z2904,(R (R Z4035 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4046 u27 27) u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,Z824,(R u98 Z1936 98),(R Z2911 u128 128)⟩,⟨Z320,(R u82 Z1119 82),(R (R (R Z2111 u97 97) u109 109) u121 121),(R u63 (R Z3247 u61 61) 63)⟩,⟨Z512,(R u82 Z1325 82),Z2265,Z3616⟩,⟨Z717,(R Z1658 u128 128),(R (R Z2645 u119 119) u123 123),Z3840⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4139,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z964 u81 81) u91 91),Z1985,(R u126 Z3010 126)⟩,⟨Z344,(R (R Z1180 u95 95) u119 119),(R u98 Z2157 98),Z3337⟩,⟨(R Z559 u91 91),Z1437,Z2329,Z3684⟩,⟨Z761,Z1777,Z2682,Z3884⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1008 82),Z2025,Z3092⟩,⟨Z402,Z1211,Z2196,Z3458⟩,⟨Z608,(R u29 Z1506 29),(R u63 Z2390 63),Z3758⟩,⟨Z786,(R u34 Z1810 34),(R u126 Z2793 126),(R (R Z3923 u27 27) u91 91)⟩⟩,⟨⟨Z293,(R (R (R Z1075 u81 81) u93 93) u117 117),Z2053,(R u126 (R u125 Z3211 125) 126)⟩,⟨(R u65 Z446 65),Z1231,Z2236,Z3528⟩,⟨(R u45 (R u29 Z637 29) 45),(R u63 (R u29 Z1569 29) 63),Z2474,Z3803⟩,⟨Z808,(R u53 (R u45 Z1860 45) 53),Z2870,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4070,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1944 98),(R u57 Z2932 57)⟩,⟨Z328,Z1151,Z2117,(R u63 Z3272 63)⟩,⟨Z519,(R u82 Z1332 82),Z2269,Z3620⟩,⟨Z721,(R u98 Z1739 98),Z2654,Z3849⟩⟩,⟨⟨Z184,Z970,(R Z2006 u111 111),(R u63 Z3024 63)⟩,⟨Z348,Z1187,(R u98 Z2163 98),Z3388⟩,⟨Z568,(R Z1441 u91 91),(R u45 Z2336 45),Z3718⟩,⟨(R (R Z774 u95 95) u111 111),Z1781,(R Z2695 u114 114),Z3896⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1012 82),Z2031,Z3111⟩,⟨Z406,Z1215,(R (R Z2217 u111 111) u123 123),Z3464⟩,⟨Z616,Z1538,(R u63 (R u45 Z2398 45) 63),Z3764⟩,⟨Z790,(R u98 Z1827 98),(R (R Z2802 u114 114) u117 117),Z3936⟩⟩,⟨⟨Z300,(R u18 Z1083 18),Z2057,(R u126 Z3223 126)⟩,⟨Z460,Z1235,Z2247,Z3540⟩,⟨(R (R Z667 u93 93) u109 109),Z1627,(R (R Z2484 u111 111) u128 128),Z3809⟩,⟨Z812,(R u53 (R u45 Z1872 45) 53),Z2881,Z3977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4105,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1955,(R (R u57 Z2938 57) u61 61)⟩,⟨Z332,Z1156,(R u34 Z2128 34),Z3318⟩,⟨(R Z536 u27 27),Z1407,Z2275,Z3639⟩,⟨Z725,Z1752,Z2665,Z3861⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z981 18),Z2011,Z3071⟩,⟨Z383,Z1196,Z2174,Z3399⟩,⟨Z581,(R (R u29 Z1469 29) u61 61),(R u126 Z2369 126),Z3724⟩,⟨Z778,Z1792,(R (R u53 Z2721 53) u61 61),Z3903⟩⟩,⟨⟨(R u65 Z237 65),(R u53 (R u29 Z1032 29) 53),Z2042,(R (R Z3118 u123 123) u128 128)⟩,⟨(R u1 Z421 1),Z1222,(R (R Z2222 u111 111) u123 123),Z3489⟩,⟨(R u29 Z621 29),(R u126 Z1542 126),Z2435,Z3789⟩,⟨Z794,(R u98 Z1837 98),(R u63 Z2815 63),Z3946⟩⟩,⟨⟨Z306,(R u18 Z1095 18),Z2063,(R u63 Z3235 63)⟩,⟨(R Z483 u2 2),(R (R (R (R Z1287 u81 81) u91 91) u93 93) u121 121),Z2254,Z3564⟩,⟨Z687,Z1632,(R u57 (R u53 Z2499 53) 57),Z3826⟩,⟨Z816,Z1905,Z2897,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4118,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z938 u17 17) u27 27),Z1971,Z2981⟩,⟨Z340,(R Z1176 u95 95),(R u98 Z2148 98),Z3325⟩,⟨Z545,Z1414,(R (R u45 Z2297 45) u61 61),Z3651⟩,⟨Z749,Z1766,Z2678,Z3880⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z997 82),Z2017,Z3081⟩,⟨Z388,Z1201,Z2186,Z3424⟩,⟨Z598,Z1500,(R u126 Z2375 126),Z3738⟩,⟨Z782,Z1799,Z2753,Z3914⟩⟩,⟨⟨Z261,(R u53 (R u29 Z1043 29) 53),Z2046,(R Z3123 u128 128)⟩,⟨(R u65 Z434 65),Z1226,Z2229,Z3498⟩,⟨(R u45 Z631 45),(R u63 (R u29 Z1557 29) 63),Z2458,Z3794⟩,⟨Z804,(R u98 Z1841 98),(R u63 Z2823 63),Z3957⟩⟩,⟨⟨Z314,(R u82 Z1109 82),(R u57 (R u45 Z2076 45) 57),(R u63 Z3243 63)⟩,⟨(R Z507 u66 66),(R u18 Z1299 18),Z2258,Z3603⟩,⟨Z701,(R (R Z1654 u95 95) u128 128),Z2620,Z3832⟩,⟨Z820,(R u34 Z1916 34),(R (R Z2906 u119 119) u128 128),(R (R Z4038 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4048 u27 27) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,Z825,(R u98 Z1937 98),(R u57 Z2920 57)⟩,⟨Z321,(R u82 Z1120 82),(R (R Z2112 u97 97) u109 109),(R u63 Z3269 63)⟩,⟨Z513,(R u82 Z1328 82),Z2266,Z3617⟩,⟨Z718,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R Z2646 u113 113) u119 119) u123 123),Z3842⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4154,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z965 u81 81) u91 91),Z1991,(R (R Z3015 u114 114) u121 121)⟩,⟨Z345,(R (R Z1181 u95 95) u119 119),(R u98 Z2158 98),Z3339⟩,⟨(R Z562 u91 91),Z1438,(R u45 Z2330 45),Z3686⟩,⟨(R Z771 u95 95),Z1778,Z2690,Z3885⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1009 82),Z2026,Z3093⟩,⟨Z403,Z1212,Z2200,Z3460⟩,⟨Z613,(R u29 Z1508 29),(R u63 Z2392 63),Z3761⟩,⟨Z787,(R u34 Z1811 34),(R u126 Z2794 126),Z3925⟩⟩,⟨⟨(R Z295 u66 66),Z1076,Z2054,(R u126 (R u125 Z3212 125) 126)⟩,⟨(R u65 Z447 65),Z1232,Z2240,Z3536⟩,⟨(R u45 (R u29 Z638 29) 45),(R u63 Z1573 63),Z2476,Z3805⟩,⟨Z809,(R u53 (R u45 Z1866 45) 53),Z2872,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4073,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z906 82),(R u98 Z1948 98),(R (R u57 Z2933 57) u61 61)⟩,⟨Z329,Z1153,(R u34 Z2119 34),(R u63 Z3273 63)⟩,⟨Z525,Z1337,Z2270,Z3632⟩,⟨Z722,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2655,Z3854⟩⟩,⟨⟨Z185,(R u18 Z971 18),(R (R Z2008 u111 111) u119 119),(R u63 (R u57 Z3029 57) 63)⟩,⟨Z377,Z1190,Z2166,Z3390⟩,⟨Z571,(R Z1442 u91 91),(R u45 Z2338 45),Z3719⟩,⟨(R (R Z775 u95 95) u111 111),Z1789,(R Z2696 u114 114),Z3897⟩⟩,⟨⟨(R u65 Z231 65),Z1021,Z2039,Z3112⟩,⟨(R u1 Z415 1),Z1216,(R Z2218 u111 111),Z3465⟩,⟨Z617,(R u126 Z1539 126),(R u63 Z2399 63),Z3784⟩,⟨Z791,(R u98 Z1828 98),(R u63 (R u53 Z2808 53) 63),Z3938⟩⟩,⟨⟨Z302,(R u18 Z1088 18),Z2058,(R (R u126 Z3229 126) u128 128)⟩,⟨Z462,(R u29 Z1241 29),Z2250,Z3542⟩,⟨(R (R Z668 u93 93) u109 109),Z1629,(R (R Z2485 u111 111) u128 128),Z3810⟩,⟨Z813,Z1882,Z2882,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4108,(R u1 Z104 1),(R u1 Z104 1)⟩,Z917,Z1958,Z2965⟩,⟨Z334,Z1158,(R u34 Z2132 34),Z3319⟩,⟨Z539,Z1411,(R u45 Z2281 45),Z3641⟩,⟨Z735,Z1763,(R Z2670 u50 50),Z3866⟩⟩,⟨⟨(R Z191 u66 66),(R u18 Z983 18),Z2013,Z3073⟩,⟨Z384,Z1197,Z2179,Z3405⟩,⟨Z588,(R (R u29 Z1470 29) u61 61),Z2370,Z3726⟩,⟨Z779,(R Z1794 u97 97),(R (R u53 Z2722 53) u61 61),Z3906⟩⟩,⟨⟨(R u65 Z238 65),(R u29 Z1037 29),Z2043,(R (R Z3119 u123 123) u128 128)⟩,⟨(R u1 Z423 1),Z1223,Z2223,Z3493⟩,⟨(R u45 Z622 45),(R u126 Z1545 126),Z2446,Z3791⟩,⟨Z795,(R u98 Z1838 98),(R u63 (R u53 Z2817 53) 63),Z3949⟩⟩,⟨⟨Z308,Z1100,Z2064,(R u63 Z3236 63)⟩,⟨Z486,Z1288,Z2255,Z3591⟩,⟨Z692,Z1643,Z2594,Z3829⟩,⟨Z817,(R u34 Z1906 34),Z2898,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4120,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z941 u17 17) u27 27),Z1979,(R (R Z2991 u50 50) u62 62)⟩,⟨Z341,(R (R Z1177 u95 95) u119 119),(R u98 Z2151 98),Z3327⟩,⟨Z547,Z1432,(R (R u45 Z2299 45) u61 61),Z3680⟩,⟨Z750,(R Z1768 u33 33),Z2679,Z3881⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z998 82),Z2019,Z3085⟩,⟨Z395,Z1202,Z2191,Z3439⟩,⟨Z601,(R u29 Z1501 29),(R Z2377 u109 109),Z3739⟩,⟨Z783,(R u34 Z1800 34),(R u53 Z2756 53),Z3916⟩⟩,⟨⟨Z275,Z1052,Z2047,(R u126 (R u125 Z3208 125) 126)⟩,⟨(R u65 Z437 65),Z1227,Z2230,Z3500⟩,⟨(R u29 Z632 29),(R u63 Z1562 63),Z2459,Z3799⟩,⟨Z805,Z1850,(R u63 Z2824 63),Z3959⟩⟩,⟨⟨Z315,(R u82 Z1113 82),(R u45 Z2077 45),(R u63 Z3244 63)⟩,⟨(R Z509 u66 66),(R u18 Z1302 18),Z2259,Z3613⟩,⟨Z704,(R (R Z1655 u95 95) u128 128),Z2630,Z3835⟩,⟨Z821,(R u34 Z1918 34),(R (R Z2907 u119 119) u128 128),(R (R Z4039 u27 27) u91 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
