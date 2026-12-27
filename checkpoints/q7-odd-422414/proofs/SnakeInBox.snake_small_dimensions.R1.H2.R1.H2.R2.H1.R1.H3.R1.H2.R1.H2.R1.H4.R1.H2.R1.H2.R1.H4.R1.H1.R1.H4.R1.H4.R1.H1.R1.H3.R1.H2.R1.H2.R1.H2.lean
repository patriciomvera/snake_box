import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s798032 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 118761685926038) (lf 1015928) (lf 1161964990027153414)) (node (lf 1288047087694561294) (lf 1657386792527921232) (lf 1288047087694561294) (lf 1288047087694561294)) (node (lf 1450033) (lf 3506535) (lf 1450033) (lf 1450033)) (node (lf 117661570236615) (lf 10604216350) (lf 117661570236615) (lf 117661570236615))) (node (node (lf 11611021453) (lf 1810525) (lf 11611021453) (lf 11611021453)) (node (lf 10805829777) (lf 1693419987324829752) (lf 10805829777) (lf 10805829777)) (node (lf 16443187381) (lf 83572547584016) (lf 16443187381) (lf 16443187381)) (node (lf 129207314784459) (lf 113262180548666) (lf 129207314784459) (lf 129207314784459))) (node (node (lf 7674638256168252833928) (lf 128658297356515) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 126455515512999) (lf 3482023) (lf 126455515512999) (lf 126455515512999)) (node (lf 103366643826858) (lf 95667712540696) (lf 103366643826858) (lf 103366643826858)) (node (lf 114363102478534) (lf 119861129461846) (lf 114363102478534) (lf 114363102478534))) (node (node (lf 32437673631771) (lf 127008761233574) (lf 32437673631771) (lf 32437673631771)) (node (lf 11879686315) (lf 3244363) (lf 11879686315) (lf 11879686315)) (node (lf 103366442483872) (lf 119857237147676) (lf 103366442483872) (lf 103366442483872)) (node (lf 133055538430163) (lf 16241279072) (lf 133055538430163) (lf 133055538430163)))) (node (node (node (lf 1171597) (lf 53332287348821) (lf 1171597) (lf 1171597)) (node (lf 87971601760398) (lf 1990771) (lf 87971601760398) (lf 87971601760398)) (node (lf 11879702697) (lf 3457393) (lf 11879702697) (lf 11879702697)) (node (lf 14027399367) (lf 113261375242286) (lf 14027399367) (lf 14027399367))) (node (node (lf 43433863553039) (lf 68725987057749) (lf 43433863553039) (lf 43433863553039)) (node (lf 352291) (lf 1024059) (lf 352291) (lf 352291)) (node (lf 12416606359) (lf 102264245534736) (lf 12416606359) (lf 12416606359)) (node (lf 15772278987) (lf 15369453626) (lf 15772278987) (lf 15772278987))) (node (node (lf 1237015) (lf 1876195) (lf 1237015) (lf 1237015)) (node (lf 11342766217) (lf 3522847) (lf 11342766217) (lf 11342766217)) (node (lf 12685107381) (lf 119856968712216) (lf 12685107381) (lf 12685107381)) (node (lf 62128917192783) (lf 128657222615126) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 12550643867) (lf 1925227) (lf 12550643867) (lf 12550643867)) (node (lf 15906349229) (lf 3342675) (lf 15906349229) (lf 15906349229)) (node (lf 1679561) (lf 10469965852) (lf 1679561) (lf 1679561)) (node (lf 16443416787) (lf 16242221170) (lf 16443416787) (lf 16443416787)))) (node (node (node (lf 1269903) (lf 66526963769369) (lf 1269903) (lf 1269903)) (node (lf 53328528793629) (lf 134156727763122) (lf 53328528793629) (lf 53328528793629)) (node (lf 797232803100295312) (lf 3252619) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 15638077641) (lf 11677769774) (lf 15638077641) (lf 15638077641))) (node (node (lf 13892722831) (lf 121510733389981) (lf 13892722831) (lf 13892722831)) (node (lf 1482921) (lf 876603) (lf 1482921) (lf 1482921)) (node (lf 12349390998) (lf 9664462864) (lf 12349390998) (lf 12349390998)) (node (lf 15906480331) (lf 133053390143546) (lf 15906480331) (lf 15906480331))) (node (node (lf 14429708439) (lf 1892455) (lf 14429708439) (lf 14429708439)) (node (lf 10994736881380184383522) (lf 3522863) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 12684992669) (lf 133051108442136) (lf 12684992669) (lf 12684992669)) (node (lf 114912858316945) (lf 14362312790) (lf 114912858316945) (lf 114912858316945))) (node (node (lf 14698143899) (lf 129758144315562) (lf 14698143899) (lf 14698143899)) (node (lf 1360113478899417102) (lf 3318163) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 1630279) (lf 113260301500446) (lf 1630279) (lf 1630279)) (node (lf 16443482325) (lf 15436054630) (lf 16443482325) (lf 16443482325)))) (node (node (node (lf 1663131) (lf 990912328639266970) (lf 1663131) (lf 1663131)) (node (lf 53328528777233) (lf 68727597867061) (lf 53328528777233) (lf 53328528777233)) (node (lf 16308986035) (lf 3473785) (lf 16308986035) (lf 16308986035)) (node (lf 1663051) (lf 11677859886) (lf 1663051) (lf 1663051))) (node (node (lf 13892968591) (lf 1585320401323032608) (lf 13892968591) (lf 13892968591)) (node (lf 10846892702916925472774) (lf 8389501021) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1515689) (lf 9664659472) (lf 1515689) (lf 1515689)) (node (lf 15906480269) (lf 13825343566) (lf 15906480269) (lf 15906480269))) (node (node (lf 7969822190145161576596) (lf 127008828350631) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 129205167038635) (lf 3260741) (lf 129205167038635) (lf 129205167038635)) (node (lf 1548449) (lf 95667980976156) (lf 1548449) (lf 1548449)) (node (lf 133605092925651) (lf 14630748250) (lf 133605092925651) (lf 133605092925651))) (node (node (lf 8117288054694580748428) (lf 68727060930605) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 97318524477583) (lf 3490145) (lf 97318524477583) (lf 97318524477583)) (node (lf 56630687948871) (lf 15369224222) (lf 56630687948871) (lf 56630687948871)) (node (lf 1540279456911474710) (lf 983152) (lf 1540279456911474710) (lf 1540279456911474710))))) (node (node (node (node (lf 1543626759) (lf 118761685827734) (lf 1543626759) (lf 1543626759)) (node (lf 88521357615255) (lf 1657386792527921200) (lf 88521357615255) (lf 88521357615255)) (node (lf 62125695688721) (lf 3285391) (lf 62125695688721) (lf 62125695688721)) (node (lf 126457663258823) (lf 11677319203) (lf 126457663258823) (lf 126457663258823))) (node (node (lf 1171471) (lf 68725987057755) (lf 1171471) (lf 1171471)) (node (lf 10805813401) (lf 1024115) (lf 10805813401) (lf 10805813401)) (node (lf 12685058197) (lf 85771570872336) (lf 12685058197) (lf 12685058197)) (node (lf 14698520779) (lf 117660227125306) (lf 14698520779) (lf 14698520779))) (node (node (lf 5570224147) (lf 133056343867619) (lf 5570224147) (lf 5570224147)) (node (lf 3825541159) (lf 3547567) (lf 3825541159) (lf 3825541159)) (node (lf 103366643826842) (lf 102264782405656) (lf 103366643826842) (lf 103366643826842)) (node (lf 114363102478478) (lf 14362083414) (lf 114363102478478) (lf 114363102478478))) (node (node (lf 50031738740763) (lf 1908841) (lf 50031738740763) (lf 50031738740763)) (node (lf 12684992683) (lf 3342667) (lf 12684992683) (lf 12684992683)) (node (lf 614467) (lf 10469769244) (lf 614467) (lf 614467)) (node (lf 7852433491) (lf 983136) (lf 7852433491) (lf 7852433491)))) (node (node (node (lf 1269901) (lf 66526963769431) (lf 1269901) (lf 1269901)) (node (lf 87421510402190) (lf 133605898215603) (lf 87421510402190) (lf 87421510402190)) (node (lf 11879702673) (lf 3482023) (lf 11879702673) (lf 11879702673)) (node (lf 14564270279) (lf 117659421818926) (lf 14564270279) (lf 14564270279))) (node (node (lf 43433863667727) (lf 68725987057741) (lf 43433863667727) (lf 43433863667727)) (node (lf 827437) (lf 942187) (lf 827437) (lf 827437)) (node (lf 12013854871) (lf 113259361976336) (lf 12013854871) (lf 12013854871)) (node (lf 15772377291) (lf 126456320278586) (lf 15772377291) (lf 15772377291))) (node (node (lf 47830836387863) (lf 1908965) (lf 47830836387863) (lf 47830836387863)) (node (lf 15637749927) (lf 3309861) (lf 15637749927) (lf 15637749927)) (node (lf 12685107373) (lf 10201333784) (lf 12685107373) (lf 12685107373)) (node (lf 53331750412305) (lf 14362214486) (lf 53331750412305) (lf 53331750412305))) (node (node (lf 14698127515) (lf 129207851638955) (lf 14698127515) (lf 14698127515)) (node (lf 15906218125) (lf 3359063) (lf 15906218125) (lf 15906218125)) (node (lf 1745097) (lf 10469998620) (lf 1745097) (lf 1745097)) (node (lf 14295916693) (lf 1876088) (lf 14295916693) (lf 14295916693)))) (node (node (node (lf 1400975) (lf 119311240331416) (lf 1400975) (lf 1400975)) (node (lf 53328528793625) (lf 133605831098546) (lf 53328528793625) (lf 53328528793625)) (node (lf 12550840499) (lf 3375481) (lf 12550840499) (lf 12550840499)) (node (lf 14027399305) (lf 15369355310) (lf 14027399305) (lf 14027399305))) (node (node (lf 113811198713999) (lf 121510263619740) (lf 113811198713999) (lf 113811198713999)) (node (lf 1876137) (lf 745531) (lf 1876137) (lf 1876137)) (node (lf 1515577) (lf 15369109520) (lf 1515577) (lf 1515577)) (node (lf 14832771277) (lf 12483231802) (lf 14832771277) (lf 14832771277))) (node (node (lf 117658348617879) (lf 1612345848116297798) (lf 117658348617879) (lf 117658348617879)) (node (lf 102816082665643) (lf 3350935) (lf 102816082665643) (lf 102816082665643)) (node (lf 851282596235411612) (lf 10201530392) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 114912656949392) (lf 14630518874) (lf 114912656949392) (lf 114912656949392))) (node (node (lf 120409073901723) (lf 129207784521898) (lf 120409073901723) (lf 120409073901723)) (node (lf 1360113478899384334) (lf 3375457) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 47834058006599) (lf 117658348077086) (lf 47834058006599) (lf 47834058006599)) (node (lf 14832803989) (lf 133056611369066) (lf 14832803989) (lf 14832803989)))) (node (node (node (lf 1663147) (lf 120960977617050) (lf 1663147) (lf 1663147)) (node (lf 53328528744465) (lf 134705476960436) (lf 53328528744465) (lf 53328528744465)) (node (lf 133053390684339) (lf 3506553) (lf 133053390684339) (lf 133053390684339)) (node (lf 12175328519691929477186) (lf 133052584837166) (lf 12175328519691929477186) (lf 12175328519691929477186))) (node (node (lf 6493974569610265067656) (lf 1585320401054597152) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 11745435815) (lf 68727329366109) (lf 11745435815) (lf 11745435815)) (node (lf 1515673) (lf 9664692240) (lf 1515673) (lf 1515673)) (node (lf 1504246261309063238) (lf 133054732320846) (lf 1504246261309063238) (lf 1504246261309063238))) (node (node (lf 7969822186296669536392) (lf 127558852821190) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 129205167055019) (lf 3293509) (lf 129205167055019) (lf 129205167055019)) (node (lf 1515697) (lf 102265050841116) (lf 1515697) (lf 1515697)) (node (lf 133605361361107) (lf 15435874400) (lf 133605361361107) (lf 133605361361107))) (node (node (lf 8117414157133615939724) (lf 130307833233612) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 96768768688294) (lf 3514795) (lf 96768768688294) (lf 96768768688294)) (node (lf 56630687883271) (lf 128653464518686) (lf 56630687883271) (lf 56630687883271)) (node (lf 1540279456911376406) (lf 1015920) (lf 1540279456911376406) (lf 1540279456911376406))))) (node (node (node (node (lf 92919001391241) (lf 118211594469526) (lf 92919001391241) (lf 92919001391241)) (node (lf 87971601793174) (lf 1657386792527724592) (lf 87971601793174) (lf 87971601793174)) (node (lf 11879702701) (lf 3375473) (lf 11879702701) (lf 11879702701)) (node (lf 126458200129735) (lf 102266258800686) (lf 126458200129735) (lf 126458200129735))) (node (node (lf 25840603766799) (lf 53332555816989) (lf 25840603766799) (lf 25840603766799)) (node (lf 10805813393) (lf 1024107) (lf 10805813393) (lf 10805813393)) (node (lf 16443220149) (lf 86871082516496) (lf 16443220149) (lf 16443220149)) (node (lf 129207314800843) (lf 119859250413626) (lf 129207314800843) (lf 129207314800843))) (node (node (lf 116560313385109) (lf 133056612303075) (lf 116560313385109) (lf 116560313385109)) (node (lf 3825606697) (lf 3359007) (lf 3825606697) (lf 3825606697)) (node (lf 103366643761306) (lf 113259898847256) (lf 103366643761306) (lf 103366643761306)) (node (lf 113813011087502) (lf 15369683030) (lf 113813011087502) (lf 113813011087502))) (node (node (lf 10671595675) (lf 66528037642343) (lf 10671595675) (lf 10671595675)) (node (lf 15906218155) (lf 3359055) (lf 15906218155) (lf 15906218155)) (node (lf 680003) (lf 10469900316) (lf 680003) (lf 680003)) (node (lf 14564368595) (lf 1015904) (lf 14564368595) (lf 14564368595)))) (node (node (node (lf 1400973) (lf 53332287348761) (lf 1400973) (lf 1400973)) (node (lf 1318945) (lf 134156727894226) (lf 1318945) (lf 1318945)) (node (lf 11879686289) (lf 3506545) (lf 11879686289) (lf 11879686289)) (node (lf 15638012103) (lf 119858445107246) (lf 15638012103) (lf 15638012103))) (node (node (lf 10671497359) (lf 68725987057693) (lf 10671497359) (lf 10671497359)) (node (lf 10773348927599370633250) (lf 942171) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 12349489318) (lf 117657408552976) (lf 12349489318) (lf 12349489318)) (node (lf 1679437) (lf 128655343566906) (lf 1679437) (lf 1679437))) (node (node (lf 10671562903) (lf 1941733) (lf 10671562903) (lf 10671562903)) (node (lf 15637815465) (lf 3326247) (lf 15637815465) (lf 15637815465)) (node (lf 12685107357) (lf 126454038577176) (lf 12685107357) (lf 12685107357)) (node (lf 62128917192781) (lf 133055269191766) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 120409073885339) (lf 129758144512202) (lf 120409073885339) (lf 120409073885339)) (node (lf 8707709976289488486540) (lf 3424599) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1745101) (lf 95668115193886) (lf 1745101) (lf 1745101)) (node (lf 14832836821) (lf 1876092) (lf 14832836821) (lf 14832836821)))) (node (node (node (lf 1663119) (lf 1794139) (lf 1663119) (lf 1663119)) (node (lf 53328528793617) (lf 2007157) (lf 53328528793617) (lf 53328528793617)) (node (lf 16308936883) (lf 3424633) (lf 16308936883) (lf 16308936883)) (node (lf 15638143177) (lf 126455514972206) (lf 15638143177) (lf 15638143177))) (node (node (lf 11745353871) (lf 1585320401323098192) (lf 11745353871) (lf 11745353871)) (node (lf 125356406571176) (lf 8389566573) (lf 125356406571176) (lf 125356406571176)) (node (lf 1515701) (lf 9664593936) (lf 1515701) (lf 1515701)) (node (lf 15906513101) (lf 12483264570) (lf 15906513101) (lf 15906513101))) (node (node (lf 1253401) (lf 1612345848116297766) (lf 1253401) (lf 1253401)) (node (lf 11745468587) (lf 3178821) (lf 11745468587) (lf 11745468587)) (node (lf 1548473) (lf 10201563160) (lf 1548473) (lf 1548473)) (node (lf 1728595) (lf 133055537627226) (lf 1728595) (lf 1728595))) (node (node (lf 14698373275) (lf 1941613) (lf 14698373275) (lf 14698373275)) (node (lf 1360112928808026126) (lf 3440993) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 56630151028807) (lf 119857371365406) (lf 56630151028807) (lf 56630151028807)) (node (lf 1761367) (lf 15704490090) (lf 1761367) (lf 1761367)))) (node (node (node (lf 909820593553129612) (lf 120960977551514) (lf 909820593553129612) (lf 909820593553129612)) (node (lf 10805829789) (lf 1693419988130267224) (lf 10805829789) (lf 10805829789)) (node (lf 12148170901) (lf 3187075) (lf 12148170901) (lf 12148170901)) (node (lf 120410416455883) (lf 11677925422) (lf 120410416455883) (lf 120410416455883))) (node (node (lf 7674566190327676371080) (lf 1859683) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 15503532199) (lf 3326211) (lf 15503532199) (lf 15503532199)) (node (lf 103916399648923) (lf 85772107743256) (lf 103916399648923) (lf 103916399648923)) (node (lf 1504246261309063182) (lf 13825409102) (lf 1504246261309063182) (lf 1504246261309063182))) (node (node (lf 7969822190145161576584) (lf 127558852821158) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 15772016811) (lf 3342661) (lf 15772016811) (lf 15772016811)) (node (lf 1515681) (lf 113260167282716) (lf 1515681) (lf 1515681)) (node (lf 133605361377491) (lf 15704342624) (lf 133605361377491) (lf 133605361377491))) (node (node (lf 1288047087694594070) (lf 130307430383788) (lf 1288047087694594070) (lf 1288047087694594070)) (node (lf 96768768688270) (lf 3539297) (lf 96768768688270) (lf 96768768688270)) (node (lf 127008023060679) (lf 10604118046) (lf 127008023060679) (lf 127008023060679)) (node (lf 118211661586583) (lf 16241328242) (lf 118211661586583) (lf 118211661586583))))) (node (node (node (node (lf 109962438312073) (lf 1777753) (lf 109962438312073) (lf 109962438312073)) (node (lf 87971601793166) (lf 1657386792259289136) (lf 87971601793166) (lf 87971601793166)) (node (lf 97318524526737) (lf 3441009) (lf 97318524526737) (lf 97318524526737)) (node (lf 1646665) (lf 11677491246) (lf 1646665) (lf 1646665))) (node (node (lf 43432789811215) (lf 68725718605853) (lf 43432789811215) (lf 43432789811215)) (node (lf 10805780625) (lf 1024091) (lf 10805780625) (lf 10805780625)) (node (lf 12416606375) (lf 95667175669776) (lf 12416606375) (lf 12416606375)) (node (lf 14698537163) (lf 12483035194) (lf 14698537163) (lf 14698537163))) (node (node (lf 116560313417877) (lf 860261) (lf 116560313417877) (lf 116560313417877)) (node (lf 11879653543) (lf 3440927) (lf 11879653543) (lf 11879653543)) (node (lf 102816283967642) (lf 117657945423896) (lf 102816283967642) (lf 102816283967642)) (node (lf 1712209) (lf 126458199326806) (lf 1712209) (lf 1712209))) (node (node (lf 120407194837147) (lf 128108407095464) (lf 120407194837147) (lf 120407194837147)) (node (lf 15906250925) (lf 3277139) (lf 15906250925) (lf 15906250925)) (node (lf 11953940565911115726914) (lf 133051376877596) (lf 11953940565911115726914) (lf 11953940565911115726914)) (node (lf 14832804051) (lf 15436914790) (lf 14832804051) (lf 14832804051)))) (node (node (node (lf 1663117) (lf 66526426882073) (lf 1663117) (lf 1663117)) (node (lf 18144022470673) (lf 134156727894194) (lf 18144022470673) (lf 18144022470673)) (node (lf 11879653521) (lf 3539313) (lf 11879653521) (lf 11879653521)) (node (lf 14564335817) (lf 11677728814) (lf 14564335817) (lf 14564335817))) (node (node (lf 11745239183) (lf 121510733455517) (lf 11745239183) (lf 11745239183)) (node (lf 1417385) (lf 942139) (lf 1417385) (lf 1417385)) (node (lf 12349489302) (lf 119856431841296) (lf 12349489302) (lf 12349489302)) (node (lf 14832738507) (lf 12483166266) (lf 14832738507) (lf 14832738507))) (node (node (lf 14429659287) (lf 2007269) (lf 14429659287) (lf 14429659287)) (node (lf 1400875) (lf 3326251) (lf 1400875) (lf 1400875)) (node (lf 12685058205) (lf 10201464856) (lf 12685058205) (lf 12685058205)) (node (lf 62128917192721) (lf 14362280022) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 12550660251) (lf 129758144512170) (lf 12550660251) (lf 12550660251)) (node (lf 1433647) (lf 3473751) (lf 1433647) (lf 1433647)) (node (lf 125358554317000) (lf 102265185058846) (lf 125358554317000) (lf 125358554317000)) (node (lf 16443449557) (lf 133056342933606) (lf 16443449557) (lf 16443449557)))) (node (node (node (lf 1400987) (lf 120960977617098) (lf 1400987) (lf 1400987)) (node (lf 53328528777241) (lf 68727597867093) (lf 53328528777241) (lf 53328528777241)) (node (lf 133603213615283) (lf 3449251) (lf 133603213615283) (lf 133603213615283)) (node (lf 14564270217) (lf 128654538260526) (lf 14564270217) (lf 14564270217))) (node (node (lf 13892837519) (lf 1585320401323098144) (lf 13892837519) (lf 13892837519)) (node (lf 1368103) (lf 8389566557) (lf 1368103) (lf 1368103)) (node (lf 12416622745) (lf 133050571571216) (lf 12416622745) (lf 12416622745)) (node (lf 15906611405) (lf 117661569302606) (lf 15906611405) (lf 15906611405))) (node (node (lf 31338296188951) (lf 128108608643271) (lf 31338296188951) (lf 31338296188951)) (node (lf 12550774955) (lf 3227973) (lf 12550774955) (lf 12550774955)) (node (lf 1548465) (lf 86871887822876) (lf 1548465) (lf 1548465)) (node (lf 102158438020455122562727954) (lf 14630715482) (lf 102158438020455122562727954) (lf 102158438020455122562727954))) (node (node (lf 6936696433977169445004) (lf 68727060930637) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 97318524510375) (lf 3473761) (lf 97318524510375) (lf 97318524510375)) (node (lf 56630687899719) (lf 10603986974) (lf 56630687899719) (lf 56630687899719)) (node (lf 1540279456911474758) (lf 16241279088) (lf 1540279456911474758) (lf 1540279456911474758)))) (node (node (node (lf 10537279629) (lf 120410617757850) (lf 10537279629) (lf 10537279629)) (node (lf 10805829785) (lf 1693419988130267192) (lf 10805829785) (lf 10805829785)) (node (lf 16443154611) (lf 3383707) (lf 16443154611) (lf 16443154611)) (node (lf 129206509478091) (lf 11677958190) (lf 129206509478091) (lf 129206509478091))) (node (node (lf 7674638256168252850316) (lf 133606435250403) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 15503581351) (lf 3350935) (lf 15503581351) (lf 15503581351)) (node (lf 102816351084699) (lf 86871619387416) (lf 102816351084699) (lf 102816351084699)) (node (lf 1504246261309030414) (lf 13825441870) (lf 1504246261309030414) (lf 1504246261309030414))) (node (node (lf 1269787) (lf 127558852591782) (lf 1269787) (lf 1269787)) (node (lf 15772115115) (lf 3162443) (lf 15772115115) (lf 15772115115)) (node (lf 1450145) (lf 117658213859356) (lf 1450145) (lf 1450145)) (node (lf 133055269994707) (lf 917600) (lf 133055269994707) (lf 133055269994707))) (node (node (lf 1288047087694594062) (lf 62129722499121) (lf 1288047087694594062) (lf 1288047087694594062)) (node (lf 96768768655502) (lf 3359079) (lf 96768768655502) (lf 96768768655502)) (node (lf 127008023109831) (lf 133051511095326) (lf 127008023109831) (lf 127008023109831)) (node (lf 118761685926086) (lf 16241361010) (lf 118761685926086) (lf 118761685926086))))))
set_option maxRecDepth 65536 in
private def p798032 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ea201c1dd03fd 0x63c0b741bb8392 0x7140c481c2880b 0x102618f82fe880f) (w 0xd3a162c31f0589 0xf7e1fc83df0422 0xc520e8c1d10385 0x63c10943f9862e)) (q (w 0xc5418b82f48817 0x1036132829c862b 0x204162c2c505e5 0x104618f8312881f) (w 0xc4a209c31f05e5 0x99420682530812 0x105e0d28216882b 0xc12065c0cb04cd))) (q (q (w 0x101c0c24419863e 0xb0c164441b838a 0x107608c812e8593 0x71220fc1190281) (w 0x144045442182e2 0x8040f7828c8117 0x48414d442383b2 0x6240c782028243)) (q (w 0x106620c82fe831f 0x3f4212c01504e1 0x10a605f825c884f 0x8e2215c2fb05f1) (w 0xa9c1da442d858a 0x1ac1d2442f874a 0xafc16e43a580d2 0xb760bf81c0857f)))) (q (q (q (w 0xb1c176c31705d9 0xc7c17542c783f6 0xb0e16182d085d7 0xbca168c0d501f9) (w 0x41405a431785d6 0x10ce1f6839f0863 0x10ce2198109073d 0x59a1e2c3c50169)) (q (w 0xfb405a42d585aa 0x50c00b8140886b 0x10e611f826e886f 0x20218fc31f05c9) (w 0x69c10b443b858e 0x11e08e8046887b 0x476124824f0519 0xe72160c2c10611))) (q (q (w 0xf4a21fc38b0416 0x89e1b183e5044e 0x38e07180e904e1 0x110612681b504f9) (w 0x74e0b5816d03a5 0x3600680130075 0x90a221c1e70465 0x6413942438492)) (q (w 0x111e0d281c4888b 0x1126009801504e5 0x112e00b8013010d 0xc1216fc31d05bd) (w 0x77410f431d85d6 0x113e0bf81c4889b 0x114607e8017010d 0x804229c1ed02dd))))) (q (q (q (q (w 0xb920c7c1b3031e 0x65c0b742e58822 0x49414d419783de 0x115608c81468823) (w 0x90222bc14b0289 0x73c11d42418492 0x116e17d830c88b3 0x115222ec1f10519)) (q (w 0x6940e0445581be 0x1186162823688bf 0x118e10f81af0435 0xa4a232c04b00f9) (w 0x96412144678232 0x86c00c821688d3 0x7ec18b823a88d7 0x47c092814088db))) (q (q (w 0x11c6162823a88df 0x1194025820d058d 0x6400881c2858f 0x116e22d82f888e7) (w 0xa3a0cec19d03a1 0x19c04341d18232 0x11d6238807c80cf 0xd0223bc2a7073d)) (q (w 0x15e02b808d00b2 0x94a02cc4770719 0x9940e482810832 0x11ee154838488f3) (w 0x16410f839f00ea 0x11fe0d4838888fb 0x11f623e81ab00b1 0x1206140845b0469)))) (q (q (q (w 0xa6a241c18303fd 0x47e1468293023e 0x1fa0c2c1850381 0x73c04a8239058a) (w 0xc41b6832700c6 0xe140e18023006e 0x18c239845480c7 0x1216060812c80c7)) (q (w 0x72424044878162 0x47a244c223087e 0x60c101448b847e 0x81c1088341009e) (w 0xe240e484890902 0x6d41cf822300c6 0xe3c1ce826504ea 0x7da031c3950732))) (q (q (w 0x7240bc8281063a 0x4cc0248056863b 0xbdc15081f90476 0xc24185831905de) (w 0xe240c281c70502 0x7941c5843f063a 0x18c0b781d903d6 0xe4c1cc839d04ca)) (q (w 0xe5423e81d504ea 0xc7423f4057871e 0xe641ce843f04ca 0x7641c581d504ea) (w 0x11f41c981b102de 0x2541b64063872a 0x18c02b41eb864e 0x6141c44057871e)))))) (q (q (q (q (q (w 0xe7421f8265063a 0x5bc0d881b50732 0xe340ee81db0716 0x9d41c9838f00ae) (w 0x15e1ca847d03aa 0x872031c1390259 0x6dc0dac273002e 0x8fc0ed816f0362)) (q (w 0xb5e16b816685df 0x982184c18104b5 0xe32065c25b0196 0x15c23e847705de) (w 0x5c23140578726 0x67c13882a7071a 0xbbe1c9816f00ae 0xbc40ba82db02cd))) (q (q (w 0x2b411e82cb04a6 0xa5c14c80c5051a 0x10341508287052a 0xbec18d8301061a) (w 0x120411a827905f2 0x85a056c1c904ca 0x884111838d0342 0xe242418207015a)) (q (w 0xe0c1c3838f05de 0x5bc0d683950722 0x3161ce83990726 0x2e40b382bf0599) (w 0xa5c0bb817b0186 0x1034150825304aa 0xbe417d831b0602 0x67c0c281c7046a)))) (q (q (q (w 0x10fc11180ad0712 0x6b41c88383070e 0xe2c1ca839d04ca 0x8f41cc816f071e) (w 0x2e60628393023e 0xe3c1c4843f0159 0x85c11081b3030a 0x31405c838d0342)) (q (w 0xe541c88383070e 0xe641c9816f035a 0xa7205cc39f073a 0x24411b40c3862a) (w 0x5d603a821e818b 0x9c410f813f08f5 0x6ec172840c827f 0x5ee13b848082ef))) (q (q (w 0x9bc0c2c01b04d9 0x2b40e4817a833f 0xaec20a40ad84ca 0x2b60bc80ad08f2) (w 0x2b41c481a5027d 0x15c1c88383070e 0xa3411e8291072a 0xe341c5838f087e)) (q (w 0xe7c1cc839d08ee 0x10fc0bb8398815b 0x6641c48179071e 0xa540f88217082e) (w 0xe541ce80b9015a 0x2b61c58477071a 0x85a0bbc4170905 0x2b424181ed0356))))) (q (q (q (q (w 0x5ee05c8477071a 0x5ec0d2813f073d 0xa4423b838d00ae 0x7bc0f88176827f) (w 0x11dc1c680ad027e 0x104c17f40ad8172 0x4fe0bf81fe8173 0x2b421c823f0309)) (q (w 0x93c09040ad80ae 0x5de127829a8243 0x9f20bdc24b04cd 0x93413d4185849a) (w 0x65e12781968333 0x66a0d0c1f10821 0x2a4068419b82c6 0x3460b281d68153))) (q (q (w 0x59a000c2bd0001 0xc4416b416585b2 0x596181816482cf 0x20d6c2d3059d) (w 0x924122400185a6 0x68612781a08377 0x11720ebc093058d 0x7a4149424583ce)) (q (w 0x1fc1b6424f851e 0x99e0bb829084a7 0x1e403d81230089 0x17c0ea821a80f3) (w 0x3940c2412383f2 0x694136827304f7 0xa560f081fe84fb 0x214cc23f04d9)))) (q (q (q (w 0x342000c1bf0006 0xe0fb81fb0086 0x10c068800105d1 0x592000c1f703f6) (w 0x75417380ad030e 0xe1c1c881f70006 0x77423540038736 0x113403582328087)) (q (w 0x2b40d5816902d6 0x77410040d183ba 0x1d40d5821c82cb 0x11e023805a830f) (w 0x16e1cd82a3073d 0x15c07281690309 0x15e11f829904e6 0x97214dc05b0356))) (q (q (w 0xe7a14ec261031a 0xa6e14d8397054a 0xa861c282a9073d 0x11bc056816b02ed) (w 0x119c148824104d6 0xa6c15082170232 0x78c20642a180b6 0xbac1fc800103ee)) (q (w 0x8d417982f5063e 0x50a000c1790392 0xa4411981a100da 0x2b408c816902d6) (w 0xa941548397070a 0x41cc40ad873e 0xe1c15080018442 0x85421f839d0706))))))) (q (q (q (q (q (q (w 0xa6c1ca805b0512 0x4940bb41a18716 0x50c0a3826b051e 0x312092c119043a) (w 0x1cc1ac836d045a 0x76c092406d80da 0x1b4152839700b6 0xbd41cf82a9070a)) (q (w 0x6840ea81f705da 0xe2c14d839502f2 0xa6c1ca8001087e 0xe1c10a805b0512) (w 0x10fc1c5839d0706 0x10c02d400180b2 0x10b403e40438002 0x16c0ee80ac80db))) (q (q (w 0x512000c0010086 0x162021c0df00d2 0x5c412d40018002 0x52c06c814480b3) (w 0x5ac0be829480d3 0x31608c812c815b 0x5ba000c001071d 0x9ea092c231045e)) (q (w 0x6861368273036e 0x78e11482090469 0x8260f681b30809 0x85a114c1df042d) (w 0x5ba117c1b70362 0x46424241b38366 0x6840b682288463 0x5fc12d422984fa)))) (q (q (q (w 0x8c01b825284d7 0x7c40f4841684a7 0xc9c01881c283d3 0x694114426d839e) (w 0x9cc00981c28453 0xa56220827b8352 0xa6e0d284730439 0x17c0fb82530841)) (q (w 0x69420b821d03aa 0x94e0d382dc83ef 0x15a0d7c1af08a5 0xa941cb4057834a) (w 0x11dc1c680570543 0x16c1cf80010712 0x774068841680af 0xa9c1c682a101a3))) (q (q (w 0x16c1cf80010712 0x7040b880028577 0xa5c24081c7039a 0xbac1fc840d056a) (w 0x69413282f305ea 0x71c1364003871a 0xe240d28003046a 0xe541cc82890002)) (q (w 0xe2c15382a1071a 0xe3c1cf80570576 0x70a001c39d00b6 0xa9c1c640578352) (w 0x41c4838b01a2 0xe74105839f00b6 0xe7c150838f0006 0x346105823a8007))))) (q (q (q (q (w 0xbcc16482eb03ed 0x71c1c7823b05fa 0xe2400182210536 0xaec1c582a10002) (w 0xe3c1cf8223071a 0xe3c15d843f0006 0x7de0f281e0839b 0x9b612d81950195)) (q (w 0xa1a061c0c30475 0xa260e7845908b6 0x6740b781a7080d 0x6761c981db0062) (w 0xde018803703d5 0x254193819d0879 0xdc046806706da 0x8b41ac805b039a))) (q (q (w 0xe7c111838d0442 0x41c4838f0006 0xe11f82728003 0xde0f781e50519) (w 0x103202dc04b0875 0x120417a82b507f2 0xd5a033c265046a 0x4410c419d8132)) (q (w 0x69c0e081c50412 0x73620c82548383 0x4fe0bf81c1027d 0x80a0e0c2450879) (w 0x79c0d941db83ee 0x6260c4821f043a 0x60a038c071010d 0x60e10282010316)))) (q (q (q (w 0x6120d9c1dd0525 0x5fc13041e5836e 0x7140c481c283d7 0x92c13583e68313) (w 0x3a40c241f78492 0x80e109820081d3 0x5d40ef81e70439 0x6d60d081b48413)) (q (w 0x9ca0efc1e703bd 0xc920d8c26f0362 0xcaa0f3c0290056 0x79e0f38371004a) (w 0xe841b8806106b9 0xdf403083648427 0x3a40a24219875e 0x2d2074c1b104de))) (q (q (w 0x424218429787d2 0xaee1d480b48543 0x2d215ec01101f9 0x93c09042bf86f2) (w 0xa740c042c7851e 0x72c0e783b88303 0x88c112836a8597 0xf5c1088348844b)) (q (w 0xb3e10883b2859b 0x5a40b681e10405 0xd8411683d883c3 0x4c0a24203844a) (w 0x1132112c06f010e 0x80c11342d3802a 0x70e0d281c28407 0xd2a0c8c19102f5)))))) (q (q (q (q (q (w 0xf8a107c20b041e 0x83e1078353041a 0xf3c1e18211068d 0x6342414227841e) (w 0x4c07d41ff83fe 0x46e08d812c85af 0xb6604280110111 0xafa16dc09f009a)) (q (w 0x109a15fc151029e 0xb5c07f42e581ba 0x8d415c828481ff 0xb5e18f82f3060a) (w 0xb5411182df0335 0x88e0b181e3046a 0x66c05481ad05c5 0xb0c07882a70552))) (q (q (w 0x9dc13c822305fa 0x88e1438285048e 0x59c0d680ab0151 0x8ac0cd82e105c6) (w 0xa9c15481e3046a 0xc34161842b01e2 0x58c0b98223061e 0x72416b81bd037e)) (q (w 0x2ae08e811e8153 0x5e40e58029037d 0xf94048836a81e3 0x93c0bb828e823f) (w 0xefc0e5833a82c7 0xc8c0e5835c82cf 0x4e409a80b482e7 0xefc0bc83f082ef)))) (q (q (q (w 0x97414e817a8337 0xfc41328400835b 0xd601a8450837b 0x6120f1c28b0485) (w 0x982111c26f0362 0x6a420d41818302 0x5260a484368457 0xb1a11ac04f025d)) (q (w 0x2f412042478232 0x464062824f82c6 0x8c406380c484bb 0x5de1248176818f) (w 0x2d2130c2490169 0x77414642778226 0xa160d5817484f3 0x114a147c1130541))) (q (q (w 0x62e10082050316 0x9ba14ec14b0445 0xc92137c22301ce 0x3340d642d58206) (w 0x4c405e8276819b 0x2f40c042d7825e 0x37c152837a8303 0xa9c1c042df8702)) (q (w 0xb8e151837e85c3 0x51c03a82e106e9 0x46417142df85be 0x113216fc38105be) (w 0x58a00bc0170036 0xeb200dc13904c2 0xc82170c2af0556 0x86a04bc099012e))))) (q (q (q (q (w 0x2660ee84630316 0x6360c681950805 0x100c12b81a703fd 0x6340b781af048a) (w 0x77410d8463089a 0x63615483e482df 0x37c13981e3028d 0xf920bac17500ea)) (q (w 0x9440ba83dd054a 0xf920c6c18d074e 0x6360c683d3054e 0xa941e981ab07b9) (w 0x6360c683e5054e 0x6c0cac0d9083d 0x6120d3c155026a 0x49c07d41af8372))) (q (q (w 0x35c20f41b98282 0x121c0b141e38296 0xf341d18119058e 0x7fe1e882a30552) (w 0xe8c06d81ab04e5 0xf4415382a90782 0x21409e82248437 0x89c026809f025e)) (q (w 0x99414f840d0266 0xa941e8404d879e 0x58c06f846e813f 0xf3409ec1d10232) (w 0x89605f80fe83a3 0x89421480bf0199 0x91615483d0819b 0xf241e882a303a1)))) (q (q (q (w 0x8f412283a3013e 0x91615183cc83a3 0xedc19680330385 0xce0e381c9039e) (w 0xedc19680310385 0xc60e381c9039e 0x70e22480dd01f9 0xf2212bc02f05a1)) (q (w 0x86e1e882a50436 0xe606e803901f9 0x86c1e8823f0489 0xb4615283c8848b) (w 0xf12122c3d1048a 0x4240828141022e 0x95405b80fb02ae 0xcc14383050812))) (q (q (w 0xa9c1d183c101b6 0x90412182650552 0x74410d8245078e 0xce1e783d10786) (w 0x3ee01981010449 0x45e01981010385 0xaf40a3828b0509 0xaa41e083a301b6)) (q (w 0xf4408b8243054e 0xb4407d80330202 0x4f41d1403387a2 0x8fc09e40db847e) (w 0xaa406d83cc81f7 0x7fa08bc3d10546 0x6940ba40338066 0xaa41d182a70782)))))))) (q (q (q (q (q (q (q (w 0x2dc09980c4827b 0x10241fc8255053e 0x7241438305060e 0x74415a813d076e) (w 0xe8c12183c704ca 0x69c062413d8552 0xa0a0a0c0b70232 0x4f61e38265027a)) (q (w 0xd7c048804d06e5 0x2340998161029a 0xae415a8239053e 0xf3c13283c304fe) (w 0x1361e882a90746 0x4f402680310501 0x102421583050626 0xe8c0a082550602))) (q (q (w 0x90c15382a90782 0x45c1e382650066 0xf3c1e883c303a2 0x27c06d83c88063) (w 0xf4415482a3079a 0x5040e6813c809b 0x1341e3803304ca 0xa8c15483cd0746)) (q (w 0x27c1e480310202 0xf3c1e883c303a2 0xce0bd83088063 0xf2a026c1ab02e9) (w 0x39c13840318062 0xa8c1ea409f81c2 0x39e207823a81b7 0x8e410581cb0779)))) (q (q (q (w 0xa9c06d4117846e 0xa9415183f281b7 0x8dc10583388267 0x5cc0684117822e) (w 0x59c068413d86d2 0x45c09e822d0802 0xcac0e4833481a3 0xab41ff41178596)) (q (w 0x20206dc0db07b2 0x3c209ec04b0056 0xaa41ec4141863e 0x46e05e811a828f) (w 0x5120b3c1c700d9 0xaa41d7417381ae 0x4c20bdc3fb02eb 0xacc0a341a78192))) (q (q (w 0x4dc08a8234828f 0x1760d3805c826f 0xb841d882b107e5 0x70e15583f4834f) (w 0x72e04880950645 0x3cc03f82d506f9 0xeb20e6c2c30592 0xa941da41d18552)) (q (w 0x47c1c041ff8562 0x13c0238234823f 0x72c0ce8324808f 0xe84015836e833b) (w 0xee4081832a8437 0x51e0a3842e848b 0xffa13fc24d0169 0xec2141c2af0552))))) (q (q (q (q (w 0xa0e14183b50546 0xcca143c2a7065d 0xa1c19d429f812a 0x23e0478362850f) (w 0x40c19480610645 0xaa41df40618432 0x24c048833c8433 0x4f40e484708557)) (q (w 0xd1410883bc855b 0xcf404d8322855f 0x39414c4097812e 0x84420040038006) (w 0xb3c1a140e586aa 0xd5409e83808533 0xdbc09e83428563 0xbf416482b10552))) (q (q (w 0xd7411683be827b 0xabc0e483de8563 0xcfa11cc2370472 0xc82157c0950136) (w 0xabe15783250126 0xa5a15ac1270359 0x7cc02242978546 0x4ba022c07700f6)) (q (w 0xaa41d0407780a6 0x1ec0e4817480f7 0x4f403d41758476 0x4f60ba807b80aa) (w 0x2940bac10d02c1 0x7460ff81d083e7 0x7440d283a50439 0x4f411082150552)))) (q (q (q (w 0x4f4154835a827b 0x48c232413d845a 0xbac17e82c90096 0xdba091c23b05e6) (w 0xae604982158552 0x1ec11b413d827a 0x111c0e8407b827a 0xbcc17581fb02e2)) (q (w 0x12c0408023046e 0x4f411b82fd0592 0x1ee15c821500f6 0x24c1df82ad07f5) (w 0x7fc14d83f4827b 0x48e0498123038e 0x69402f80230311 0xb241fa84650102))) (q (q (w 0x88411b82fd03fe 0x24c025813d0246 0x8e03d83ed0702 0x1ee0f3811701cd) (w 0x24c1dd82ad07ed 0x46403b40e7841a 0xe8415683ae8247 0x83401181468313)) (q (w 0x7ee0a581948047 0x5240b181e304c1 0x8c14dc119042b 0x4f415180e6855b) (w 0x70c1ff40e7841a 0x9dc03b41338266 0x1d403441c38492 0x9820e1c1c304ef)))))) (q (q (q (q (q (w 0x8a40e1813504ee 0x7d402a80e70266 0xab406d82ad0046 0x4f415481888047) (w 0x1da09ec20d0126 0xa2c0d040778272 0x117a0c4c21d043e 0x75c23a8171038e)) (q (w 0x69403b818900be 0x8340fa809300aa 0x7441fa404b8096 0x4f4025807783fe) (w 0x90a025c1470046 0x69a08dc0b10236 0x46c0fa80e70452 0x51c01181390096))) (q (q (w 0x7d402a81228097 0x46e02580230272 0x8a4121805305ad 0x15409980b3015e) (w 0x39c06d813903ea 0x8e02580230236 0x122c211812b0365 0x77408e823f035a)) (q (w 0x1f416282388097 0x14e10b805f0442 0x60c02481ab0312 0xc40ee804b090a) (w 0x3bc02a80930046 0x14e029821e81cf 0x1ec05281ed0465 0x1ec205803d040e)))) (q (q (q (w 0x81c0f7846b032e 0x100c0d18015001e 0xa44024825900a6 0x774097812d0526) (w 0x1f40158212801f 0xbf409282c90102 0x4ac12f823902fa 0x11ac04c816f0442)) (q (w 0x77408e80530032 0x96401b80aa807b 0x1240988165040a 0x3e0ee800f007a) (w 0x2ac0b581ef0905 0x3e007824104f2 0x8c073803103ba 0x11aa01bc0550126))) (q (q (w 0x62a01ec12103e2 0x2c10b80ed036e 0x4a404c80170032 0xf4146829104c2) (w 0x56c0aa81dd023a 0x8c01b81350062 0xf60118030806f 0x2bc11f80170445)) (q (w 0x14e0d580528133 0x77404c81830092 0x4e401e81dd001e 0x3e0498055006e) (w 0x4c4024816708e5 0x48201bc05f0182 0x63c239403d83d2 0xdc01e82910252))))) (q (q (q (q (w 0x105c226804b0442 0xde0ee811d034a 0xf612081c10155 0x77408e8037027e) (w 0x26622082708097 0x694226801708e6 0x2bc09f803d0157 0xc40ee811d0096)) (q (w 0x8c04980ef001e 0x3cc0df8244801f 0x51a01ec1e7022e 0x5440f9400f801e) (w 0x4c412c82048097 0xec220842481cf 0x99a00fc01f0082 0x15c0e281d303fa))) (q (q (w 0x93c03140418352 0x4d400d40578162 0xec02081168037 0x2c008820300da) (w 0x5640a6805f00ea 0x10dc22a80b10192 0xc407d8485018e 0x6c062812f0092)) (q (w 0x972020c11903f6 0x18e0a4829b0272 0x3bc00781190082 0x10d2007c0230126) (w 0xaa4200406d852e 0xa8c1fb411b8766 0x724158411d87f6 0x86a090c2370476)))) (q (q (q (w 0x3ce079802b0432 0x48e1dd82a3077d 0x32c0c882530159 0x5fc0fb826b04da) (w 0x6940da40ad84a2 0x49600782828197 0x118209ec1130291 0x17c03a807d0406)) (q (w 0x124130804b00d2 0x10dc06f829c80fb 0x4f403e81ad0256 0x1b40a5843680fb) (w 0x6ec09e81ad0256 0x1f6024807b00fa 0x1f40aa8129086d 0x1a413080e880fb))) (q (q (w 0x11a40ed80e681d3 0x3a403a801904e6 0x4bc098811301be 0xb5c125825a81cf) (w 0xf4067845702e2 0x73418f80f500be 0x8ec17e82f30586 0x4c405b81e7022e)) (q (w 0x1d40f08198807b 0x35c010845701da 0xf4036814b021a 0x4bc08980e70376) (w 0x1fc02f81728043 0x72411d82fd0592 0x1b4091802b023a 0x1f4010813502aa))))))) (q (q (q (q (q (q (w 0x8c00781250062 0x3a2010c0550126 0x6a406f844f0022 0xc405681bb027a) (w 0x49400780230042 0x1a406c84448043 0x1a60608130807b 0x4ca03ec11300d9)) (q (w 0x121403e803d807a 0xf4036407d8486 0x84121807d026a 0x86092800f01de) (w 0xf60a680a502c1 0xb24040802b0245 0xf408e812105fa 0xb72015c07b021e))) (q (q (w 0x6ec0d480df0132 0xb5c024802b03d6 0x4e405980af017a 0x36c02681328057) (w 0x8c018802b007b 0x3c04981250042 0x8e06f82228043 0x394015c2a307f9)) (q (w 0x84108800f00aa 0x8615a82c6801f 0x1361b782a90701 0x3e00782df001e) (w 0x1560ca8241048d 0x1f61a182a906a9 0x4dc0194081801e 0x61405a827b02d2)))) (q (q (q (w 0xce126823f0882 0xcc00181ab028d 0x20403b823f033e 0x67c14a81808067) (w 0x582049c0af047e 0x24c03b409982a6 0xcc05e8131009e 0x9fc0cf40338102)) (q (w 0x53c0a8809384c2 0xce0198282814b 0x1fc05b806101e5 0x12416182c90262) (w 0x18611d807b05fa 0xc2034c04f00d1 0xbcc175844d03f2 0x75409782370092))) (q (q (w 0x87410f81890442 0x1ee0a381ab00d6 0x4540b0809f0169 0xca204fc485014a) (w 0x1ec04a833b0552 0xc4105811a80f7 0x3bc056c069012b 0x17402780948183)) (q (w 0x28c03d82070182 0x18202ec0330102 0x1860ce81e7022e 0xdc0c480110455) (w 0x6742428147034a 0xcc077805d00c2 0x9c40f2821c806f 0x2ac20d80130022))))) (q (q (q (q (w 0xdc05781a9028e 0xde02e803300c2 0x11a030c0690061 0x80409881d90192) (w 0x81c0568095009e 0x204077805d006e 0x38413740378066 0x11e05281610222)) (q (w 0x24a01bc0370505 0x7a02ec485022a 0x174002810f001a 0x16077804b014e) (w 0x2c4057810f0131 0x51c0d580e2801b 0x3402e810d02c2 0x29c01980ef000a))) (q (q (w 0x1dc14180370102 0x4ec03e4005809a 0xa22002c00f000a 0x3c1a9400d8206) (w 0x4f40f180b4803f 0xce06280bd07d6 0x14019802b0801 0xf5a019c01f0276)) (q (w 0x15c22a8075054e 0x100409d81190462 0x7c01984010056 0x10da00fc00501de) (w 0xa8c1a8402b8232 0x140a6802b0067 0x3ec031402b801e 0xcc00280378232)))) (q (q (q (w 0x8da025c00f06aa 0x8f410782550172 0x2c402b81630082 0x4640628231016e) (w 0xac19e822d0066 0x12c1a6834f04ca 0xd5400f800501de 0xa6c0024041801e)) (q (w 0xd5401980410272 0xac1554033801e 0x3e00783550066 0xae0a680430265) (w 0x37c074807501b5 0x4cc0028037027a 0xa12019c005006e 0x36c099818703be))) (q (q (w 0x2bc05982d7009e 0x4ec00280370066 0x110c10f4033801e 0x17c1dd81a5043a) (w 0xb2418f807f01e2 0x9411b82fd05e6 0xd9c1f78337045a 0x9609980db0546)) (q (w 0x3441df814105e5 0x82c01283f10676 0xec1658286804b 0x1d40ac84750456) (w 0x82c02f800b0022 0x1240188455086e 0x107411a80570192 0x46411880c5018e)))))) (q (q (q (q (q (w 0x36408840418276 0x28c0b0404384de 0x2bc011404b829a 0x9f401280608047) (w 0x12c03680d90362 0x4ec24280430226 0x10409980db0486 0x1400f800f0066)) (q (w 0x52c0ba402581de 0x9408980a700da 0x90c0998023090a 0x1407780330082) (w 0x7e007813b003e 0x72c00580110075 0x904064804b08aa 0xdc0b18231018e))) (q (q (w 0x4ec08c80c5027a 0xa8c1b34011811a 0x44048802b023e 0x14007801f01de) (w 0x3c16f8004801f 0x3e15982cc800b 0x3619d800d07f5 0x11c057844b0445)) (q (w 0x6dc03c4011813a 0x9c4057818502da 0x44124823f013e 0x21c00980150012) (w 0x3bc03b809d00ca 0x640014011800a 0x1124126808b016a 0x4c408a80bd033e)))) (q (q (q (w 0xe11f8051025e 0xe8408180290151 0x4e1548329075e 0x98c0148059037d) (w 0x4c19d800d077e 0x45c06882f3063e 0x8fc13481470196 0x140018031044e)) (q (w 0x19a001c011012e 0xecc1d581cf045a 0xaa4194835b075e 0xfec0de800c8027) (w 0x4404b800d8026 0x59400740038006 0x81c14c822700a2 0xa0c03b80050006))) (q (q (w 0x51c01680708007 0xb6c00280030142 0x54400d4003800a 0x21c0948009008a) (w 0x4ec09a8065010a 0x8fc0104009813a 0xc0048004801f 0x25c113800c8013)) (q (w 0x460ae8002801b 0xc09c800f00ed 0x6602882d8801f 0x24008800f001a) (w 0x26001813b000a 0xec01f8193000d 0x4a4005801b021a 0x4ec0168089010e))))) (q (q (q (q (w 0x2405080030272 0x6ba001c283000a 0x41c12b400781d6 0x2e00a82088013) (w 0x50a006c06f0109 0x464097808302b2 0x37c099400f82ba 0xc0078159028a)) (q (w 0x14001806f000a 0x1cc0058086801f 0x14001800f01b6 0x1bc22a80568017) (w 0x2c08c80370462 0x46001800501de 0x2c08c81e30035 0x32005c0030022))) (q (q (w 0x2c0288003001e 0x9941444003800a 0xca404d8342800b 0xf9415183e08017) (w 0xaa41d3400d8006 0x3ec0c683da801f 0xa9415483dd074e 0xe001800d07ca)) (q (w 0xefc0cd802700b5 0xf441c0833b06aa 0xcc40478376801b 0xaa42194011833a) (w 0x3c1f240158576 0xebc00283aa801f 0x72423640058766 0x7e1d383a102f2)))) (q (q (q (w 0x852000c0030001 0xe08c80c50176 0xc0aa80550035 0xe000803d0232) (w 0x2fc096828f0449 0x5dc06981b88043 0x924010815b02aa 0xe0008003019a)) (q (w 0xc03b40218506 0xa6400580048047 0x45400a40058652 0x2e084810501de) (w 0x440fc831701a1 0x74117806b03aa 0x6ac1388007030a 0x57c0a380710456))) (q (q (w 0x3e409780490216 0x84005812d01ee 0x408280230006 0xc08d80310416) (w 0x3940de8288802b 0x1415483fb0676 0x760ee8052800b 0x2c11a82af0009)) (q (w 0x42c01080150032 0xc000810102be 0x6ac15e8188800b 0xc03b814701ba) (w 0x2e01080050002 0x1241d58039003d 0xe40cd40158062 0xaa419d81cf08da))))))))) (q (q (q (q (w 0x1dc1058001002a 0x4bc0248031011a 0xc00281610016 0xc08d800302f6) (w 0xe400e8380802b 0x6603b81470552 0x6401c801d06dd 0x8d40288077028e)) (q (w 0x2c0978049002a 0x58404680010006 0x1da005c021000a 0x5601780fd01ba) (w 0xc00080050016 0x19c15b80c2800b 0xeac1948265039e 0x9d4172400b876a))) (q (q (w 0x116417b82c10502 0xaa419d81bd039e 0x82c0bd80770016 0x140ab80030002) (w 0x2e001811b0062 0x2ec15f829f0169 0x440a8814f01fe 0x55c0ac80350016)) (q (w 0xb4a005c001000a 0x4600b80fd057a 0x840088003028d 0x400281570016) (w 0xc0028157002a 0x16001800f0002 0x92415081150505 0x2fc09680cd044a)))) (q (q (w 0x160018001000a 0x1c02280130019 0xb9401c82af057a 0x6c120800901aa) (w 0x3fc01a8127058e 0x5540ae815b026a 0x4010813b044e 0x51a003c0050006)) (w 0x56c00180010022 0x8940108007000a 0x3c002815b0002 0x6))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok798032 : (runProg 5 (evenMask 217) (s798032,get4 s798032 0) p798032).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h61 h69 h91 h96 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u59 := (R u63 (R u61 Z3237 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s798032 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R (R Z2219 u111 111) u123 123),(R (R Z4167 u124 124) u126 126),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z2880 u55 55) u64 64),(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,⟨Z1182,Z3791,Z1182,Z1182⟩,⟨(R (R Z1794 u67 67) u97 97),(R Z3980 u126 126),(R (R Z1794 u67 67) u97 97),(R (R Z1794 u67 67) u97 97)⟩⟩,⟨⟨(R u69 Z276 69),Z2329,(R u69 Z276 69),(R u69 Z276 69)⟩,⟨(R u96 Z811 96),(R (R Z3096 u59 59) u64 64),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨(R u82 Z1329 82),Z3895,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z1886,Z4053,Z1886,Z1886⟩⟩,⟨⟨Z405,(R (R Z2537 u81 81) u97 97),Z405,Z405⟩,⟨(R (R Z966 u67 67) u81 81),Z3335,(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3922,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R (R Z2005 u111 111) u119 119),Z4114,(R (R Z2005 u111 111) u119 119),(R (R Z2005 u111 111) u119 119)⟩⟩,⟨⟨Z621,(R (R Z2646 u119 119) u123 123),Z621,Z621⟩,⟨(R u82 Z1103 82),Z3665,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z3951,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R (R Z2115 u73 73) u97 97),(R Z4138 u112 112),(R (R Z2115 u73 73) u97 97),(R (R Z2115 u73 73) u97 97)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z2224,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,⟨(R (R Z775 u95 95) u111 111),Z2912,(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨(R u96 Z1213 96),Z3829,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u98 Z1826 98),Z4022,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨Z310,Z2341,Z310,Z310⟩,⟨(R u18 (R u1 Z836 1) 18),(R u63 (R u61 Z3128 61) 63),(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,⟨(R u91 Z1370 91),Z3902,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u69 Z1894 69),Z4058,(R u69 Z1894 69),(R u69 Z1894 69)⟩⟩,⟨⟨Z512,(R u98 (R u82 Z2577 82) 98),Z512,Z512⟩,⟨(R u82 Z999 82),Z3467,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u96 Z1527 96),Z3930,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2019,Z4119,Z2019,Z2019⟩⟩,⟨⟨(R u69 Z652 69),Z2700,(R u69 Z652 69),(R u69 Z652 69)⟩,⟨(R u82 Z1120 82),Z3706,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u98 Z1735 98),(R Z3959 u124 124),(R u98 Z1735 98),(R u98 Z1735 98)⟩,⟨(R u98 Z2151 98),Z4148,(R u98 Z2151 98),(R u98 Z2151 98)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z2242,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,⟨Z781,(R (R Z2961 u123 123) u125 125),Z781,Z781⟩,⟨(R Z1231 u120 120),Z3854,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u98 Z1837 98),Z4026,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨(R u69 Z330 69),Z2364,(R u69 Z330 69),(R u69 Z330 69)⟩,⟨(R u82 Z907 82),(R u63 (R u61 Z3139 61) 63),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R (R (R u91 Z1392 91) u95 95) u123 123),(R Z3909 u112 112),(R (R (R u91 Z1392 91) u95 95) u123 123),(R (R (R u91 Z1392 91) u95 95) u123 123)⟩,⟨(R u98 Z1937 98),Z4062,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩,⟨⟨(R u91 Z557 91),Z2594,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1048 u5 5),Z3543,(R Z1048 u5 5),(R Z1048 u5 5)⟩,⟨(R u96 Z1540 96),Z3937,(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨Z2041,(R Z4123 u126 126),Z2041,Z2041⟩⟩,⟨⟨(R u69 Z659 69),(R (R Z2750 u119 119) u125 125),(R u69 Z659 69),(R u69 Z659 69)⟩,⟨(R (R Z1153 u31 31) u55 55),Z3756,(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨Z1746,Z3969,Z1746,Z1746⟩,⟨(R u98 Z2160 98),(R Z4157 u126 126),(R u98 Z2160 98),(R u98 Z2160 98)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),(R Z2324 u111 111),(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,⟨Z792,Z2978,Z792,Z792⟩,⟨(R u91 Z1274 91),Z3862,(R u91 Z1274 91),(R u91 Z1274 91)⟩,⟨Z1852,(R Z4030 u120 120),Z1852,Z1852⟩⟩,⟨⟨(R u69 Z342 69),(R (R Z2459 u47 47) u64 64),(R u69 Z342 69),(R u69 Z342 69)⟩,⟨(R Z938 u27 27),(R u61 Z3185 61),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z3916 u124 124),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R u98 Z1950 98),(R Z4110 u120 120),(R u98 Z1950 98),(R u98 Z1950 98)⟩⟩,⟨⟨Z614,Z2636,Z614,Z614⟩,⟨Z1058,Z3637,Z1058,Z1058⟩,⟨(R u128 (R u96 Z1648 96) 128),Z3943,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2093,(R Z4132 u126 126),Z2093,Z2093⟩⟩,⟨⟨Z719,Z2768,Z719,Z719⟩,⟨Z1161,Z3762,Z1161,Z1161⟩,⟨Z1763,Z3974,Z1763,Z1763⟩,⟨(R (R Z2193 u47 47) u59 59),(R (R Z4163 u120 120) u124 124),(R (R Z2193 u47 47) u59 59),(R (R Z2193 u47 47) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z2221 u111 111) u123 123),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z751,(R (R Z2881 u55 55) u64 64),Z751,Z751⟩,⟨Z1192,Z3823,Z1192,Z1192⟩,⟨(R (R Z1795 u67 67) u97 97),Z3981,(R (R Z1795 u67 67) u97 97),(R (R Z1795 u67 67) u97 97)⟩⟩,⟨⟨Z300,Z2332,Z300,Z300⟩,⟨(R u96 Z815 96),(R u63 (R u61 Z3125 61) 63),(R u96 Z815 96),(R u96 Z815 96)⟩,⟨(R u82 Z1331 82),Z3896,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R u69 Z1887 69),Z4054,(R u69 Z1887 69),(R u69 Z1887 69)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z2538 u81 81) u97 97),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u18 Z972 18),Z3339,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3924,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R (R Z2008 u111 111) u119 119),(R Z4115 u112 112),(R (R Z2008 u111 111) u119 119),(R (R Z2008 u111 111) u119 119)⟩⟩,⟨⟨Z634,Z2647,Z634,Z634⟩,⟨(R u82 Z1107 82),Z3670,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u34 (R u1 Z1666 1) 34),(R Z3952 u112 112),(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩,⟨(R u34 Z2125 34),(R (R Z4139 u112 112) u124 124),(R u34 Z2125 34),(R u34 Z2125 34)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z2229,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,⟨(R (R Z776 u95 95) u111 111),Z2958,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨(R u96 Z1216 96),Z3830,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u98 Z1827 98),Z4023,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨Z320,Z2343,Z320,Z320⟩,⟨(R u18 Z896 18),(R u63 (R u61 Z3135 61) 63),(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R u91 Z1381 91),Z3906,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u69 Z1898 69),Z4059,(R u69 Z1898 69),(R u69 Z1898 69)⟩⟩,⟨⟨Z519,(R u98 (R u82 Z2583 82) 98),Z519,Z519⟩,⟨(R u82 Z1000 82),Z3495,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u96 Z1528 96),(R Z3931 u112 112),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2020,(R Z4120 u120 120),Z2020,Z2020⟩⟩,⟨⟨(R u69 Z653 69),Z2745,(R u69 Z653 69),(R u69 Z653 69)⟩,⟨(R u82 Z1121 82),Z3716,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u98 Z1736 98),(R Z3960 u126 126),(R u98 Z1736 98),(R u98 Z1736 98)⟩,⟨(R u98 Z2152 98),(R Z4150 u124 124),(R u98 Z2152 98),(R u98 Z2152 98)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R (R Z2275 u112 112) u124 124),(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,⟨Z784,(R (R Z2964 u123 123) u125 125),Z784,Z784⟩,⟨(R u91 Z1262 91),Z3858,(R u91 Z1262 91),(R u91 Z1262 91)⟩,⟨(R u98 Z1838 98),Z4027,(R u98 Z1838 98),(R u98 Z1838 98)⟩⟩,⟨⟨Z336,(R (R Z2381 u112 112) u126 126),Z336,Z336⟩,⟨(R u82 Z909 82),(R u63 (R u61 Z3140 61) 63),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1394,Z3911,Z1394,Z1394⟩,⟨(R u98 Z1942 98),(R Z4063 u124 124),(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R (R Z2615 u55 55) u59 59),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1051,Z3613,Z1051,Z1051⟩,⟨(R Z1551 u126 126),(R Z3938 u124 124),(R Z1551 u126 126),(R Z1551 u126 126)⟩,⟨(R (R Z2063 u112 112) u120 120),(R Z4124 u112 112),(R (R Z2063 u112 112) u120 120),(R (R Z2063 u112 112) u120 120)⟩⟩,⟨⟨Z660,(R (R Z2752 u119 119) u125 125),Z660,Z660⟩,⟨(R (R Z1154 u31 31) u55 55),Z3758,(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨Z1751,Z3970,Z1751,Z1751⟩,⟨(R u98 Z2161 98),Z4159,(R u98 Z2161 98),(R u98 Z2161 98)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),(R (R Z2325 u111 111) u125 125),(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,⟨Z795,(R (R Z3017 u124 124) u126 126),Z795,Z795⟩,⟨(R (R Z1286 u73 73) u81 81),Z3863,(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩,⟨(R Z1877 u5 5),Z4031,(R Z1877 u5 5),(R Z1877 u5 5)⟩⟩,⟨⟨Z400,(R (R Z2460 u47 47) u64 64),Z400,Z400⟩,⟨(R u91 Z948 91),Z3194,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z3917 u126 126),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R (R Z1979 u47 47) u55 55),Z4111,(R (R Z1979 u47 47) u55 55),(R (R Z1979 u47 47) u55 55)⟩⟩,⟨⟨Z615,(R (R Z2641 u119 119) u123 123),Z615,Z615⟩,⟨Z1064,Z3639,Z1064,Z1064⟩,⟨(R u128 (R u96 Z1650 96) 128),Z3945,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2096,(R Z4135 u112 112),Z2096,Z2096⟩⟩,⟨⟨Z721,(R (R Z2800 u120 120) u126 126),Z721,Z721⟩,⟨(R (R Z1177 u95 95) u119 119),Z3763,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1766,Z3976,Z1766,Z1766⟩,⟨(R (R Z2195 u47 47) u59 59),(R (R Z4164 u120 120) u126 126),(R (R Z2195 u47 47) u59 59),(R (R Z2195 u47 47) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨Z184,(R (R Z2222 u111 111) u123 123),Z184,Z184⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z2883 u55 55) u64 64),(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨(R u96 Z1210 96),Z3826,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R Z1796 u67 67) u97 97),Z4018,(R (R Z1796 u67 67) u97 97),(R (R Z1796 u67 67) u97 97)⟩⟩,⟨⟨Z308,Z2333,Z308,Z308⟩,⟨(R u96 Z817 96),(R u63 (R u61 Z3126 61) 63),(R u96 Z817 96),(R u96 Z817 96)⟩,⟨(R u82 Z1332 82),Z3897,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z1892,Z4055,Z1892,Z1892⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R (R Z2539 u81 81) u97 97),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u18 Z981 18),Z3460,(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3928,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R (R Z2010 u111 111) u119 119),Z4117,(R (R Z2010 u111 111) u119 119),(R (R Z2010 u111 111) u119 119)⟩⟩,⟨⟨(R u69 Z646 69),Z2652,(R u69 Z646 69),(R u69 Z646 69)⟩,⟨(R u82 Z1109 82),Z3680,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u34 (R u1 Z1668 1) 34),(R Z3957 u120 120),(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩,⟨(R u98 Z2145 98),(R (R Z4140 u112 112) u126 126),(R u98 Z2145 98),(R u98 Z2145 98)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z2230,(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,⟨Z777,(R (R Z2959 u123 123) u125 125),Z777,Z777⟩,⟨(R u96 Z1222 96),Z3831,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u98 Z1828 98),Z4024,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨(R u69 Z328 69),Z2345,(R u69 Z328 69),(R u69 Z328 69)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u63 (R u61 Z3136 61) 63),(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R (R u91 Z1389 91) u95 95) u123 123),Z3907,(R (R (R u91 Z1389 91) u95 95) u123 123),(R (R (R u91 Z1389 91) u95 95) u123 123)⟩,⟨Z1905,Z4060,Z1905,Z1905⟩⟩,⟨⟨(R u91 Z544 91),(R u98 (R u82 Z2586 82) 98),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u82 Z1009 82),Z3506,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u96 Z1529 96),Z3934,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨Z2025,Z4121,Z2025,Z2025⟩⟩,⟨⟨Z654,(R (R Z2747 u119 119) u125 125),Z654,Z654⟩,⟨Z1126,Z3719,Z1126,Z1126⟩,⟨(R u98 Z1739 98),Z3963,(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨(R u98 Z2154 98),(R Z4152 u126 126),(R u98 Z2154 98),(R u98 Z2154 98)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z2276,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,⟨Z786,Z2965,Z786,Z786⟩,⟨(R u91 Z1265 91),Z3860,(R u91 Z1265 91),(R u91 Z1265 91)⟩,⟨(R u98 Z1839 98),Z4028,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨(R u69 Z340 69),(R (R Z2456 u47 47) u64 64),(R u69 Z340 69),(R u69 Z340 69)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u61 Z3182 61),(R u82 (R (R Z916 u66 66) u81 81) 82),(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z3914 u120 120),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R u98 Z1943 98),(R Z4064 u126 126),(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩,⟨⟨Z565,(R (R Z2616 u55 55) u59 59),Z565,Z565⟩,⟨(R u69 Z1052 69),Z3632,(R u69 Z1052 69),(R u69 Z1052 69)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z3939 u126 126),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2064,Z4130,Z2064,Z2064⟩⟩,⟨⟨(R u69 Z664 69),Z2753,(R u69 Z664 69),(R u69 Z664 69)⟩,⟨(R (R Z1155 u31 31) u55 55),Z3760,(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨Z1752,Z3971,Z1752,Z1752⟩,⟨Z2170,(R Z4161 u126 126),Z2170,Z2170⟩⟩⟩,⟨⟨⟨(R u69 Z244 69),(R (R Z2326 u111 111) u125 125),(R u69 Z244 69),(R u69 Z244 69)⟩,⟨(R u96 Z806 96),(R (R Z3092 u59 59) u64 64),(R u96 Z806 96),(R u96 Z806 96)⟩,⟨(R u82 Z1322 82),Z3866,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z1880,(R Z4032 u124 124),Z1880,Z1880⟩⟩,⟨⟨Z401,Z2488,Z401,Z401⟩,⟨(R u91 Z952 91),Z3327,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1479,Z3918,Z1479,Z1479⟩,⟨(R (R Z1982 u47 47) u55 55),(R Z4112 u124 124),(R (R Z1982 u47 47) u55 55),(R (R Z1982 u47 47) u55 55)⟩⟩,⟨⟨Z616,(R (R Z2642 u119 119) u123 123),Z616,Z616⟩,⟨(R u69 Z1065 69),Z3641,(R u69 Z1065 69),(R u69 Z1065 69)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z3949,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2102,(R Z4136 u112 112),Z2102,Z2102⟩⟩,⟨⟨(R (R Z747 u31 31) u47 47),(R (R Z2805 u120 120) u126 126),(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,⟨(R (R Z1179 u95 95) u119 119),Z3764,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1780,(R Z3977 u120 120),Z1780,Z1780⟩,⟨Z2211,(R Z4165 u124 124),Z2211,Z2211⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z2223,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z2884 u55 55) u64 64),(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨Z1211,Z3828,Z1211,Z1211⟩,⟨Z1799,Z4020,Z1799,Z1799⟩⟩,⟨⟨Z309,Z2339,Z309,Z309⟩,⟨(R u96 Z820 96),(R u63 (R u61 Z3127 61) 63),(R u96 Z820 96),(R u96 Z820 96)⟩,⟨(R u91 Z1369 91),Z3900,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u69 Z1893 69),(R Z4056 u112 112),(R u69 Z1893 69),(R u69 Z1893 69)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u34 (R u18 Z2557 18) 34),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u82 Z997 82),Z3463,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3929,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2011,Z4118,Z2011,Z2011⟩⟩,⟨⟨Z648,(R (R Z2699 u120 120) u124 124),Z648,Z648⟩,⟨(R u82 Z1115 82),Z3703,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3958,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩,⟨(R u98 Z2148 98),Z4142,(R u98 Z2148 98),(R u98 Z2148 98)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z2233,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,⟨Z779,(R (R Z2960 u123 123) u125 125),Z779,Z779⟩,⟨(R u96 Z1225 96),Z3832,(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u98 Z1836 98),(R Z4025 u112 112),(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨(R u69 Z329 69),Z2362,(R u69 Z329 69),(R u69 Z329 69)⟩,⟨(R u82 Z906 82),(R u63 (R u61 Z3137 61) 63),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R (R (R u91 Z1390 91) u95 95) u123 123),Z3908,(R (R (R u91 Z1390 91) u95 95) u123 123),(R (R (R u91 Z1390 91) u95 95) u123 123)⟩,⟨(R u98 Z1936 98),(R Z4061 u120 120),(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩,⟨⟨(R u91 Z548 91),(R u98 (R u82 Z2587 82) 98),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1023,Z3525,Z1023,Z1023⟩,⟨(R u96 Z1538 96),(R Z3936 u120 120),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨Z2031,(R Z4122 u124 124),Z2031,Z2031⟩⟩,⟨⟨(R u69 Z658 69),(R (R Z2748 u119 119) u125 125),(R u69 Z658 69),(R u69 Z658 69)⟩,⟨Z1129,Z3721,Z1129,Z1129⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3965,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩,⟨(R u98 Z2157 98),Z4155,(R u98 Z2157 98),(R u98 Z2157 98)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),(R (R Z2323 u111 111) u125 125),(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,⟨Z790,Z2977,Z790,Z790⟩,⟨Z1268,Z3861,Z1268,Z1268⟩,⟨(R u98 Z1840 98),Z4029,(R u98 Z1840 98),(R u98 Z1840 98)⟩⟩,⟨⟨(R u69 Z341 69),(R (R Z2458 u47 47) u64 64),(R u69 Z341 69),(R u69 Z341 69)⟩,⟨Z917,(R u61 Z3183 61),Z917,Z917⟩,⟨(R u91 Z1423 91),Z3915,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u98 Z1948 98),Z4103,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩,⟨⟨Z571,Z2623,Z571,Z571⟩,⟨(R u69 Z1057 69),Z3635,(R u69 Z1057 69),(R u69 Z1057 69)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z3940,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2089,(R Z4131 u124 124),Z2089,Z2089⟩⟩,⟨⟨Z718,Z2767,Z718,Z718⟩,⟨Z1156,Z3761,Z1156,Z1156⟩,⟨Z1754,(R Z3972 u112 112),Z1754,Z1754⟩,⟨(R (R Z2191 u47 47) u59 59),(R Z4162 u120 120),(R (R Z2191 u47 47) u59 59),(R (R Z2191 u47 47) u59 59)⟩⟩⟩,⟨⟨⟨(R u69 Z275 69),(R (R Z2328 u111 111) u125 125),(R u69 Z275 69),(R u69 Z275 69)⟩,⟨(R u96 Z809 96),(R (R Z3093 u59 59) u64 64),(R u96 Z809 96),(R u96 Z809 96)⟩,⟨(R u82 Z1323 82),Z3881,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z1881,(R Z4033 u126 126),Z1881,Z1881⟩⟩,⟨⟨Z403,Z2525,Z403,Z403⟩,⟨(R u91 Z961 91),Z3328,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1490,Z3919,Z1490,Z1490⟩,⟨(R (R Z1983 u47 47) u55 55),(R Z4113 u126 126),(R (R Z1983 u47 47) u55 55),(R (R Z1983 u47 47) u55 55)⟩⟩,⟨⟨Z618,(R (R Z2645 u119 119) u123 123),Z618,Z618⟩,⟨(R u69 Z1069 69),Z3661,(R u69 Z1069 69),(R u69 Z1069 69)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z3950,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R (R Z2114 u73 73) u97 97),(R (R Z4137 u112 112) u120 120),(R (R Z2114 u73 73) u97 97),(R (R Z2114 u73 73) u97 97)⟩⟩,⟨⟨(R (R Z748 u31 31) u47 47),Z2875,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,⟨(R (R Z1180 u95 95) u119 119),Z3784,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1789,Z3978,Z1789,Z1789⟩,⟨(R (R Z2217 u111 111) u123 123),(R Z4166 u126 126),(R (R Z2217 u111 111) u123 123),(R (R Z2217 u111 111) u123 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p798032 ok798032)
