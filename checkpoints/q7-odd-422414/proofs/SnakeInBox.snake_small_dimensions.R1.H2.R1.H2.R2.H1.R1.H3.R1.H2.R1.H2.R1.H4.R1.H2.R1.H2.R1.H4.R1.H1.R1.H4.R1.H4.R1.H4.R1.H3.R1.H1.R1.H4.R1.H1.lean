import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1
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
private def s2577738 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 106114751733905) (lf 66526963769431) (lf 3162439)) (node (lf 1812111379) (lf 136901614297257) (lf 193520556802136) (lf 123154966773776)) (node (lf 50031738724379) (lf 127008023060679) (lf 647215) (lf 16644333688)) (node (lf 1384611) (lf 132505178595533) (lf 1711436585126035516) (lf 119860592590926))) (node (node (lf 13355786375) (lf 102816619585683) (lf 123709622493337) (lf 3244381)) (node (lf 15944596496403) (lf 35738222026781) (lf 1941733) (lf 126454038577176)) (node (lf 120409073901723) (lf 14564270279) (lf 1666395641519816754) (lf 16241279022)) (node (lf 1035927981061849222) (lf 63228026216531) (lf 3522833) (lf 14630559834))) (node (node (lf 13624254603) (lf 16443154581) (lf 1558295504352788506) (lf 3359091)) (node (lf 47830836371475) (lf 139100905971869) (lf 132506789404873) (lf 10469851164)) (node (lf 87421510402190) (lf 7315497035) (lf 112434676543674628493180980) (lf 13087752250)) (node (lf 58827831861259) (lf 6241820755) (lf 3522847) (lf 131956831289446))) (node (node (lf 25840603750411) (lf 1515577) (lf 123709890977997) (lf 3416479)) (node (lf 118209782145159) (lf 1728707) (lf 1941613) (lf 12482723875)) (node (lf 12953264273) (lf 5302214671) (lf 136904835801273) (lf 131954281152576)) (node (lf 3288719399) (lf 1540279456911474758) (lf 3391803) (lf 3288719399)))) (node (node (node (lf 1597575) (lf 1080961228892078224) (lf 53332287332377) (lf 3162451)) (node (lf 3422773267) (lf 136902151184537) (lf 15101305041) (lf 138548129792016)) (node (lf 50031738740763) (lf 127007486173319) (lf 7584161841) (lf 12885426222)) (node (lf 1876137) (lf 114912858284177) (lf 3162371) (lf 133054732320846))) (node (node (lf 11208417415) (lf 3825639475) (lf 136904298930329) (lf 3440993)) (node (lf 99516339658901) (lf 68723570860061) (lf 6913024071) (lf 138548666662936)) (node (lf 10478164998020038606868) (lf 15638077641) (lf 16443662547) (lf 105565330604086)) (node (lf 7046897705) (lf 120410953392339) (lf 3424537) (lf 136354072559706))) (node (node (lf 7453250302387237781643) (lf 1396146674501828646) (lf 1810525) (lf 3342709)) (node (lf 118207768879251) (lf 175926223011896) (lf 136905372803273) (lf 102265185058846)) (node (lf 15100797085) (lf 14027432139) (lf 139104933028053) (lf 123157785346106)) (node (lf 3020251149) (lf 7852433429) (lf 3326245) (lf 16107044970))) (node (node (lf 113810124972175) (lf 66524279136281) (lf 121510733389981) (lf 83572547584016)) (node (lf 1253401) (lf 1646787) (lf 139104396091597) (lf 1597603)) (node (lf 1008893188419813520) (lf 114363102478534) (lf 136904768684216) (lf 14362001475)) (node (lf 3154436111) (lf 1540278906820018198) (lf 3375425) (lf 3154436111)))) (node (node (node (lf 1335443) (lf 63225878470707) (lf 136903762043093) (lf 3424599)) (node (lf 10403111059) (lf 1414163272303001626) (lf 1035953273856082082) (lf 100065759117336)) (node (lf 87421711769739) (lf 8486466154191170060422) (lf 132506789224625) (lf 14362001454)) (node (lf 1026919682631073954) (lf 132505178579089) (lf 3293443) (lf 123159664394326))) (node (node (lf 40133852274697) (lf 7852171285) (lf 9150593986187843240088) (lf 3342691)) (node (lf 954862087519248530) (lf 106115557187757) (lf 127008828350631) (lf 100066027552796)) (node (lf 8117414155484147122316) (lf 58829979639883) (lf 16309313715) (lf 119858981978166)) (node (lf 12416589993) (lf 120410819158163) (lf 3375389) (lf 136354475212896))) (node (node (lf 112709673787531) (lf 101717107957927) (lf 53332555816989) (lf 3424633)) (node (lf 118207768879239) (lf 106115490054320) (lf 9150666052578913616040) (lf 123155906297886)) (node (lf 15100797073) (lf 14832771277) (lf 9298262528114529304756) (lf 131953878499386)) (node (lf 7315234829) (lf 14295916693) (lf 3277107) (lf 136355548954736))) (node (node (lf 927820697673220230) (lf 66524816023593) (lf 123709890863261) (lf 9664053264)) (node (lf 12416393367) (lf 1876169) (lf 1135037413527748780) (lf 14630469667)) (node (lf 352291) (lf 1712209) (lf 1990875) (lf 1876163)) (node (lf 35737416622121) (lf 118761685926086) (lf 3522881) (lf 35737416622121)))) (node (node (node (lf 2617319431) (lf 92487031319405306755432466) (lf 123709622509721) (lf 3391835)) (node (lf 14161240211) (lf 846779546229620890) (lf 893029) (lf 113259898847256)) (node (lf 102815008776339) (lf 7047094345) (lf 132506722107568) (lf 1876014)) (node (lf 127005875314855) (lf 8265082710607389065360) (lf 3514795) (lf 131955757547606))) (node (node (lf 1006739467) (lf 16443154611) (lf 1794139) (lf 3260781)) (node (lf 30238650343447) (lf 139101174472885) (lf 127008761233574) (lf 113260167282716)) (node (lf 157232243359758) (lf 120410416439435) (lf 68727597867123) (lf 131953610063926)) (node (lf 32438747504683) (lf 8043744303020015894674) (lf 3359007) (lf 1876074))) (node (node (lf 17043571204107) (lf 101167352135846) (lf 68725987057741) (lf 3187075)) (node (lf 118209782145171) (lf 680003) (lf 59930565173323) (lf 376867)) (node (lf 15100780697) (lf 8707854109071898132620) (lf 1693419988130136120) (lf 113262583201856)) (node (lf 15906250925) (lf 16443482325) (lf 3424567) (lf 15906250925))) (node (node (lf 11879456911) (lf 136901614297269) (lf 9298154428528259072156) (lf 13087408144)) (node (lf 1269787) (lf 1630279) (lf 876647) (lf 15436374118)) (node (lf 1400995) (lf 53331750363153) (lf 68727329235005) (lf 16107724912)) (node (lf 35737416605713) (lf 118211594469526) (lf 3227973) (lf 35737416605713))))) (node (node (node (node (lf 1138823) (lf 132504104607913) (lf 53332287348761) (lf 3342663)) (node (lf 3422724115) (lf 136901614297241) (lf 193520556802128) (lf 9664544784)) (node (lf 32437673615379) (lf 118210990497927) (lf 1974385) (lf 16912769148)) (node (lf 1482915) (lf 114912858316945) (lf 16980549821) (lf 123159127523406))) (node (node (lf 10134610055) (lf 133603213631667) (lf 136903762026649) (lf 3318163)) (node (lf 10182981059645553156114) (lf 68723839311931) (lf 2007269) (lf 10201415704)) (node (lf 120409073868939) (lf 15638012103) (lf 1666395641519685682) (lf 16643981358)) (node (lf 3288670247) (lf 50033618214931) (lf 3178773) (lf 15369715802))) (node (node (lf 10403045515) (lf 9002857885867424759956) (lf 14832853203) (lf 3391859)) (node (lf 47830836371463) (lf 139100905906333) (lf 132506789404841) (lf 136349911810076)) (node (lf 10671595673) (lf 6241787981) (lf 139104933028083) (lf 113262180548666)) (node (lf 90068884478223274941366282) (lf 5704933397) (lf 3178789) (lf 133056342933606))) (node (node (lf 43433863667727) (lf 35737953558553) (lf 139103322218715) (lf 3441021)) (node (lf 7895918115861830975622) (lf 1859779) (lf 68727060930667) (lf 12483584058)) (node (lf 15100747921) (lf 114912858300615) (lf 136905574121688) (lf 136352327729216)) (node (lf 3288719375) (lf 12617969311018801217558) (lf 3506491) (lf 3288719375)))) (node (node (node (lf 1204363) (lf 1466419) (lf 53332287234073) (lf 3277139)) (node (lf 5570453523) (lf 9150449853405299277976) (lf 15101272273) (lf 86871619387416)) (node (lf 50031738707987) (lf 127008023044231) (lf 7583965233) (lf 548910)) (node (lf 1482925) (lf 132506252353743) (lf 3187075) (lf 136353267253326))) (node (node (lf 13355901063) (lf 4094074931) (lf 136903761928345) (lf 3490145)) (node (lf 117108525703317) (lf 68723839311925) (lf 128108608643271) (lf 86871887822876)) (node (lf 10478164998020038606860) (lf 15638143177) (lf 16443662515) (lf 13087719478)) (node (lf 11879653543) (lf 133605092925651) (lf 3490073) (lf 138553095848026))) (node (node (lf 42333143965709) (lf 1396146674501828630) (lf 53332555817045) (lf 3252619)) (node (lf 87421443301511) (lf 175926223011888) (lf 136905372803241) (lf 113260301500446)) (node (lf 12953313433) (lf 14832738507) (lf 139104933028021) (lf 12483076154)) (node (lf 7315234859) (lf 14564368595) (lf 3326251) (lf 16241279082))) (node (node (lf 113810124955787) (lf 35737953542169) (lf 139103322218709) (lf 85771570872336)) (node (lf 10330573011789929414664) (lf 1679555) (lf 139104396091565) (lf 13825064995)) (node (lf 1008911880251736208) (lf 114363102478478) (lf 2072819) (lf 14362894422)) (node (lf 11142049619144025096206) (lf 119311441748119) (lf 3408193) (lf 11142049619144025096206)))) (node (node (node (lf 1597587) (lf 63225610002451) (lf 119311441764505) (lf 3490135)) (node (lf 12013723795) (lf 1414163272302936090) (lf 1089996469384528034) (lf 102264782405656)) (node (lf 120407194837147) (lf 5436416071) (lf 132506990739664) (lf 14630469678)) (node (lf 1368103) (lf 132506252353737) (lf 3326211) (lf 14362124374))) (node (node (lf 900812294115631238) (lf 12416622771) (lf 9150562459341049888920) (lf 3211625)) (node (lf 1237015) (lf 106115557187741) (lf 127558852821190) (lf 102265050841116)) (node (lf 1302559) (lf 99740291179273090748661770) (lf 16309182643) (lf 123157516910646)) (node (lf 15637815465) (lf 133604958691475) (lf 3391773) (lf 138553498501216))) (node (node (lf 95118293049483) (lf 101717107957911) (lf 68725718605909) (lf 3449251)) (node (lf 118209782161559) (lf 1597507) (lf 7315742819) (lf 10604068894)) (node (lf 15101075615) (lf 15906513101) (lf 9298276040562678857908) (lf 136351925076026)) (node (lf 15906218155) (lf 14832836821) (lf 3309875) (lf 138554572243056))) (node (node (lf 1187857) (lf 66524816023577) (lf 8265136760400524181660) (lf 100065222246416)) (node (lf 14563877015) (lf 1745101) (lf 925803) (lf 14631067738)) (node (lf 417827) (lf 62128917192783) (lf 1990843) (lf 15436636262)) (node (lf 35737416622097) (lf 972895731106496662) (lf 3547567) (lf 35737416622097)))) (node (node (node (lf 1543626759) (lf 102816619602099) (lf 136903762043081) (lf 3440987)) (node (lf 14161436819) (lf 1548349) (lf 958565) (lf 117657945423896)) (node (lf 120407194820755) (lf 5436416009) (lf 1990771) (lf 15435874350)) (node (lf 127005875298439) (lf 8855446076609772716176) (lf 3547567) (lf 136353804124246))) (node (node (lf 2885787659) (lf 12685090997) (lf 1558296054712647754) (lf 3309933)) (node (lf 47830836387863) (lf 106115557073053) (lf 1908841) (lf 117658213859356)) (node (lf 157232243326990) (lf 927853687049044106) (lf 66528306159701) (lf 136351656640566)) (node (lf 58827831877675) (lf 8929188018558074372242) (lf 3408159) (lf 16644874360))) (node (node (lf 17043571204103) (lf 101167352135830) (lf 68725987057693) (lf 3219847)) (node (lf 100615985488007) (lf 811075) (lf 59930564976683) (lf 1335342)) (node (lf 12953297041) (lf 1695823) (lf 1693419987324829752) (lf 119859653066816)) (node (lf 15906349229) (lf 9003002018649834406036) (lf 3506487) (lf 15906349229))) (node (node (lf 14027202705) (lf 106115288719529) (lf 1843297) (lf 113259361976336)) (node (lf 32437673631771) (lf 98531217785703672605851654) (lf 876623) (lf 868387)) (node (lf 1466531) (lf 62128917192721) (lf 1711436585663037532) (lf 16644595832)) (node (lf 35737416572945) (lf 1777753) (lf 3260741) (lf 35737416572945))))) (node (node (node (node (lf 1204359) (lf 132504104607889) (lf 66526426882121) (lf 3342667)) (node (lf 1812127763) (lf 136902151184565) (lf 193520556769360) (lf 131951059927056)) (node (lf 32437673615371) (lf 127008023109831) (lf 7584194641) (lf 12214255662)) (node (lf 1417385) (lf 123709085573321) (lf 16980484285) (lf 13825294414))) (node (node (lf 11208351879) (lf 133602945163411) (lf 136904298930377) (lf 3375457)) (node (lf 99516339626131) (lf 68723570860085) (lf 1892455) (lf 131951596797976)) (node (lf 8043618172539877081226) (lf 13490512009) (lf 1666395090623021106) (lf 16912449582)) (node (lf 7046766631) (lf 63227757748243) (lf 3277077) (lf 126458467762266))) (node (node (lf 13624270987) (lf 1499191) (lf 14698569931) (lf 3539315)) (node (lf 47832447049751) (lf 9298023808194401697964) (lf 136904835915977) (lf 138548935098396)) (node (lf 10671595665) (lf 5436448781) (lf 136905641320661) (lf 117660227125306)) (node (lf 102266125508770) (lf 7852499029) (lf 3227941) (lf 136354877866086))) (node (node (lf 113809185431691) (lf 66524816023607) (lf 123709890977949) (lf 3539325)) (node (lf 7896026202252887867526) (lf 630857) (lf 68726792478765) (lf 12885426211)) (node (lf 15101075609) (lf 114912858267791) (lf 136905574121656) (lf 138551351017536)) (node (lf 3154468903) (lf 1540279456911474710) (lf 3522875) (lf 3154468903)))) (node (node (node (lf 1335435) (lf 32439284441139) (lf 66526963769369) (lf 3359063)) (node (lf 12013707411) (lf 32439015923739) (lf 123709823844560) (lf 10939990040)) (node (lf 85232590957988797898440714) (lf 7896134315035445444742) (lf 132507057856721) (lf 1597486)) (node (lf 1876141) (lf 132505178595473) (lf 3227907) (lf 138552290541646))) (node (node (lf 13356032135) (lf 7852171315) (lf 9150593986187843240136) (lf 3514795)) (node (lf 117110136348821) (lf 68723839311917) (lf 128108608643239) (lf 10940022812)) (node (lf 12684861595) (lf 14564270217) (lf 134706483585203) (lf 113261912113206)) (node (lf 12416524455) (lf 118211795902611) (lf 3522841) (lf 15033253984))) (node (node (lf 9887797121270329483274) (lf 1396146674501730326) (lf 53332555817037) (lf 3375481)) (node (lf 100615985504407) (lf 175926222979120) (lf 8855486620552901755048) (lf 117658348077086)) (node (lf 15100797081) (lf 15906480331) (lf 9298276040563618513076) (lf 15369453626)) (node (lf 4094042157) (lf 14832804051) (lf 3359023) (lf 16643981418))) (node (node (lf 113810124955783) (lf 66524816023605) (lf 123709890928797) (lf 86871082516496)) (node (lf 10330573028832560988180) (lf 1679561) (lf 132507057627309) (lf 14362001443)) (node (lf 1008911880251703440) (lf 114363102445710) (lf 2072795) (lf 14631329882)) (node (lf 1450033) (lf 119311441649815) (lf 3440961) (lf 1450033)))) (node (node (node (lf 873787397950750854) (lf 92484965266054652776169490) (lf 123709622509769) (lf 3539287)) (node (lf 14161207443) (lf 1414162721943142426) (lf 827491) (lf 105563317338136)) (node (lf 120407060603027) (lf 7047028807) (lf 132506990739632) (lf 15033172014)) (node (lf 30239724216359) (lf 132505178546321) (lf 3350935) (lf 15369683030))) (node (node (lf 900812294652502150) (lf 12685058227) (lf 9150593986187843141784) (lf 3309929)) (node (lf 17044108140563) (lf 103916399665309) (lf 127558852821158) (lf 105563585773596)) (node (lf 17044242358287) (lf 120410416455883) (lf 1099011914909499570) (lf 12214640694)) (node (lf 12416524425) (lf 120410953375891) (lf 3490077) (lf 15436914790))) (node (node (lf 918828891648401546) (lf 101717107859607) (lf 68725718605853) (lf 3506553)) (node (lf 100615985488019) (lf 581699) (lf 7315742795) (lf 136350046027806)) (node (lf 10537345169) (lf 15906611405) (lf 2039929) (lf 138550948364346)) (node (lf 12685025453) (lf 16443449557) (lf 3326259) (lf 138555109113976))) (node (node (lf 10035389090457605750792) (lf 106115288719541) (lf 9298167940976811344028) (lf 102264245534736)) (node (lf 14564139161) (lf 1876181) (lf 925799) (lf 1335397)) (node (lf 811043) (lf 53331750412305) (lf 1794235) (lf 868419)) (node (lf 62126769446959) (lf 118761685926038) (lf 3178821) (lf 62126769446959)))) (node (node (node (lf 2617368583) (lf 100617462112403) (lf 119311441666201) (lf 3490139)) (node (lf 7748434236364146507923) (lf 35738222026805) (lf 1876195) (lf 119856968712216)) (node (lf 102815008776331) (lf 7047028745) (lf 64329148424243) (lf 868398)) (node (lf 819747502366670982) (lf 1728595) (lf 3383707) (lf 138552827412566))) (node (node (lf 1812062219) (lf 16443187381) (lf 1558296054712647706) (lf 3342701)) (node (lf 47830433718279) (lf 139101174472877) (lf 108807456308923179341512744) (lf 119857237147676)) (node (lf 1288046537603203086) (lf 981896882577490058) (lf 68727597867061) (lf 138550679928886)) (node (lf 32438747488267) (lf 8929206032956583854226) (lf 3440927) (lf 16913309820))) (node (node (lf 25840603766799) (lf 101167352037526) (lf 105181121517887267174711324) (lf 3375485)) (node (lf 118208171532423) (lf 1630403) (lf 7181459531) (lf 12214255651)) (node (lf 15100780689) (lf 5436465227) (lf 136905641238745) (lf 123158187999296)) (node (lf 15906218125) (lf 1761367) (lf 3522871) (lf 15906218125))) (node (node (lf 7674638247921714299016) (lf 106115288719513) (lf 53332555800657) (lf 117657408552976)) (node (lf 50029859676187) (lf 118211393167559) (lf 876591) (lf 1335402)) (node (lf 1859747) (lf 101553901283135817486237712) (lf 1711436585663037500) (lf 16913031292)) (node (lf 62126769446929) (lf 53332287348821) (lf 3293509) (lf 62126769446929))))) (node (node (node (node (lf 1335431) (lf 864788446778294416) (lf 66526426882073) (lf 3244369)) (node (lf 5570224147) (lf 136902151184553) (lf 15101305049) (lf 136349106503696)) (node (lf 50029859659787) (lf 118211393151111) (lf 7584161873) (lf 12482723886)) (node (lf 1482921) (lf 132505178595529) (lf 1139544861982818492) (lf 131955220676686))) (node (node (lf 13355835527) (lf 8929061900174174208146) (lf 123709622395033) (lf 3408225)) (node (lf 117108525670547) (lf 68723570860077) (lf 7047274535) (lf 136349643374616)) (node (lf 51131384569877) (lf 14564335817) (lf 16443662563) (lf 102266795671606)) (node (lf 3288670217) (lf 102158438002440724053245970) (lf 3375385) (lf 14630600794))) (node (node (lf 13624369291) (lf 31339772796951) (lf 990912328639266970) (lf 3309941)) (node (lf 87421443301523) (lf 9298010295745849426076) (lf 136904835915945) (lf 10603577374)) (node (lf 12953313437) (lf 7315496973) (lf 136905641320629) (lf 119859250413626)) (node (lf 94569476931722) (lf 6241820693) (lf 3309861) (lf 138553901154406))) (node (node (lf 113809185431687) (lf 66524279136297) (lf 121510733455517) (lf 3383707)) (node (lf 7896026205551422750854) (lf 11953940565911115726914) (lf 110016382146554406048989228) (lf 12886237248)) (node (lf 15101075601) (lf 113813078204559) (lf 136905573990584) (lf 13826023502)) (node (lf 3154468879) (lf 1540279456911376406) (lf 3350935) (lf 3154468879)))) (node (node (node (lf 1597579) (lf 32439284424723) (lf 123709622509781) (lf 3408215)) (node (lf 14161191059) (lf 1414163272303001642) (lf 106993846205060452603936802) (lf 10200924184)) (node (lf 87421711769747) (lf 8486430125394151096454) (lf 132507057856689) (lf 13825065006)) (node (lf 1876149) (lf 132506252353741) (lf 3260675) (lf 119861129461846))) (node (node (lf 13745036271623) (lf 4094074901) (lf 8265118743802991411352) (lf 3539297)) (node (lf 810733705035423890) (lf 68723839311901) (lf 128108608413863) (lf 10469359644)) (node (lf 12684861581) (lf 1663051) (lf 16309313747) (lf 117659958689846)) (node (lf 15637749927) (lf 133605361361107) (lf 3244315) (lf 131956428636256))) (node (node (lf 95117487743115) (lf 1396146124410372118) (lf 68725987057755) (lf 3408249)) (node (lf 118208171548823) (lf 12953526449) (lf 9150634525732254580904) (lf 119857371365406)) (node (lf 12953313425) (lf 13758980237) (lf 9150688575524852891828) (lf 12483117114)) (node (lf 7315365933) (lf 16443416787) (lf 3162419) (lf 16912449642))) (node (node (lf 711647915559436422) (lf 35737953443865) (lf 139103322218701) (lf 10939924496)) (node (lf 10330573028832560988168) (lf 1745097) (lf 1135039063399366828) (lf 14362632278)) (node (lf 1008911880117485712) (lf 113813011087502) (lf 2072763) (lf 1597541)) (node (lf 35737416622125) (lf 118211661586583) (lf 3506497) (lf 35737416622125)))) (node (node (node (lf 1006706695) (lf 92487031301390908245950482) (lf 136904298930391) (lf 3359067)) (node (lf 12013756563) (lf 12685107379) (lf 860261) (lf 13087473688)) (node (lf 120407060603019) (lf 5973352521) (lf 132506990543024) (lf 827438)) (node (lf 30239724199943) (lf 132506252353681) (lf 3449251) (lf 14362165334))) (node (node (lf 1138699) (lf 12148170901) (lf 9150593986187708924056) (lf 3244397)) (node (lf 17044108140551) (lf 106115557138589) (lf 127558852591782) (lf 13087506460)) (node (lf 157232243359766) (lf 113813212455051) (lf 2007157) (lf 12214681654)) (node (lf 15637881001) (lf 133605092909203) (lf 3522845) (lf 868453))) (node (node (lf 1171471) (lf 100617327796375) (lf 68725987057749) (lf 3539321)) (node (lf 118208171532435) (lf 614467) (lf 7315742763) (lf 138549069316126)) (node (lf 12953297049) (lf 15906480269) (lf 1693419988130267224) (lf 13087801408)) (node (lf 11879686285) (lf 14564368533) (lf 3359031) (lf 11879686285))) (node (node (lf 97316511015049) (lf 101717107974297) (lf 9298167940976811278492) (lf 105562780467216)) (node (lf 7969822186296669536392) (lf 1026937276964864194) (lf 925743) (lf 1876131)) (node (lf 1368227) (lf 53331750395921) (lf 138554707230906) (lf 1597546)) (node (lf 62125695688721) (lf 118761685827734) (lf 3195205) (lf 62125695688721)))) (node (node (node (lf 4764917767) (lf 133602945179827) (lf 136904298930389) (lf 3539291)) (node (lf 1220629) (lf 35738222026797) (lf 1908965) (lf 123155503644696)) (node (lf 120407194820747) (lf 14027399367) (lf 1666395641519816786) (lf 16107044910)) (node (lf 1035920284480454790) (lf 50033618231379) (lf 3244301) (lf 123159932829786))) (node (node (lf 5033385995) (lf 16443220149) (lf 1558296054712582170) (lf 3285391)) (node (lf 47832447000599) (lf 139101174472861) (lf 136905372803303) (lf 123155772080156)) (node (lf 10671546511) (lf 5436448843) (lf 112434528969722038816768052) (lf 105565599039546)) (node (lf 58827831894059) (lf 8929206034056095482002) (lf 3490079) (lf 15435907174))) (node (node (lf 43433863553039) (lf 100617260679318) (lf 123709890978005) (lf 3391869)) (node (lf 118209782210711) (lf 1663171) (lf 7181262891) (lf 12215148598)) (node (lf 15101075613) (lf 5436465167) (lf 136905641107641) (lf 12885770304)) (node (lf 3288719403) (lf 48934106587159) (lf 3359035) (lf 3288719403))) (node (node (lf 1543675923) (lf 136902151184567) (lf 1585320401323098192) (lf 119856431841296)) (node (lf 50029725442067) (lf 127007486189767) (lf 843823) (lf 16107462768)) (node (lf 10773348927599370633250) (lf 123709085573325) (lf 1711436585662906428) (lf 117661569302606)) (node (lf 132504104607917) (lf 53332287348809) (lf 3342661) (lf 132504104607917))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7de0fb81fd0e11 0x7dc33881f50ced 0x7f619382f683ef 0xdaa3ebc37106d5) (w 0x1c6a3ecc36f063e 0x1c7a3e0c7c109ee 0x13d63e084f509fe 0x17a43e0c6670b71)) (q (w 0x1a923eec2cb0fb7 0x1a963e887af081a 0x17c23d7c109026d 0x16642f745f18b36) (w 0x19423efc5bf059a 0x1f8e2f687e18ca6 0xbda3f2c327086d 0x199c2e6441d883a))) (q (q (w 0x1f9e32986288b9b 0x1fae24287e98ca2 0x1f0431247ed8ab2 0x12143f8c13b0fdf) (w 0x1fd6333864c8fe7 0x177a3fbc7ef0909 0x1fe631285df8cce 0x5fc2fe86230b8d)) (q (w 0x1fdc09b47fb85ce 0x1fd63fa85d68ffb 0x13423ffc26104b5 0x8c1b64801835e) (w 0x20161a481fc9007 0xe2417b480786da 0xcdc17b43838706 0x17062cd85c09013)))) (q (q (q (w 0x1eba405c2f906dd 0x42409c480d818a 0x201e403836e901f 0x170c2e7c6590b9d) (w 0x502408c17f042e 0x12bc267481381be 0xcdc1b448158646 0x8f42a948178702)) (q (w 0x14f4152857c8aa7 0x14641a985148a7b 0xc7c19383f69033 0x207605c813a9037) (w 0x4ea40fc5df0bd1 0x12fc28a48218b7a 0xb2c3ed813a9047 0x197c3308626904b))) (q (q (w 0x1bbc00a48278906 0x167432e476b8ed6 0x18ae316862a8b3b 0x165c2ec48298bde) (w 0x16e2416c24d1057 0x1fbc241459d8b3a 0x197c33085ea8b73 0x185a418c2cb105f)) (q (w 0x20ce31286178cce 0x178241ac5990bc5 0x20de2dd85e18cc2 0x5241ac8350c39) (w 0x1972379c76d0de6 0x1df400a48398c2e 0x1b9c00a477d8e06 0x1b8c00a46e78eae))))) (q (q (q (q (w 0xc141b446e38e82 0x11bc23582f68eaf 0x1076209841c9077 0x5241ec37f05ed) (w 0x175a37bc2f70dee 0x1f8c2ac45d78cce 0x21062eb85e8907f 0x176a421c20b0521)) (q (w 0x16fc12688458b32 0x21263298610908f 0x21361f3884b8b7a 0x1934306c6670c19) (w 0x214641585bc909f 0x1b7e39586df0029 0x1ccc39784010e75 0x1cbe30686248e57))) (q (q (w 0x197a429c48307ce 0x16642df48558cc2 0x1e5437781908b33 0x1bbe2fa82e68b7f) (w 0x1c0e3de87030321 0x1e5627b84ff0979 0x16560bf85950b91 0xb2a2e4c5430acd)) (q (w 0x1ac37347bd9052 0x5dc0bd825e90af 0x216e274851290b3 0xfe242bc8570eb1) (w 0x186242ec2dd05c2 0x2186307885f8cc2 0x158a431c30506d9 0x194c41045438a86)))) (q (q (q (w 0x11403745d98bb2 0x21961b683691043 0x4ea433c2dd0621 0x1b1c3888869909a) (w 0x21b627d871c90d7 0xa84362486f8e1e 0x13f43a748718546 0x1c9243ac70710e7)) (q (w 0x1d6243bc6af055e 0x4ea43cc7090a02 0x1c3400a47df8fbe 0x216400a46db8db6) (w 0x8dc058485990ba 0x1afc07e879e8163 0x67e0bb819e846f 0x145c28a8329099d))) (q (q (w 0x127c251856490f7 0xc9c195851890fb 0x1f2427e871e90ff 0x13dc279871c9103) (w 0x100439148819102 0x13f43d648838e22 0x1e7a443c715110b 0x222635f87b308aa)) (q (w 0x222e17782f30735 0xdb2446c5390ab1 0x6fc149488f8612 0x7cc16648918552) (w 0x190633386409127 0xb22333c1b1040d 0x198a44ac57f105e 0x165e328857f0b2e)))))) (q (q (q (q (q (w 0x13c2328c37106d9 0xcbc40548978942 0x226632c85889017 0x226e0bf80010b86) (w 0x156229dc53b0ab1 0x1984321489d881a 0x1f34132875e8c87 0x162c2c48000913f)) (q (w 0x162e18f88668b13 0x148a450c02b06d9 0x1fd42ad48a38a72 0xdaa452c24d0feb) (w 0x1a9a2c5c36f0b16 0xa4a453c26304ca 0x99438448a9903e 0xe1c17b48ab8e0a))) (q (q (w 0x166e2cd85e4915b 0x19722f2c2691139 0x994166489d8bbe 0xb24420824a915f) (w 0x22ce10882909163 0x144a45ac3cf0775 0x138428948b78982 0x22ee0f685189173)) (q (w 0x18262fa86590c11 0x1b6a45ec38b0919 0x7cc34248bf80da 0x9320fac1f50e3e) (w 0x138c2c048c18326 0x2316105825a9187 0xbda463c2690ec5 0xfe41fa82fd081e)))) (q (q (q (w 0x105417e83f69193 0x67c0d6825a9197 0x233e182836e919b 0xbda468c04306d5) (w 0xaa435a48d388c2 0xa401683f891ab 0x23661e982f691af 0x215a46dc2fd06d1)) (q (w 0x133a3acc75900da 0x215e28985170366 0x2376207841505ed 0xbda46fc30707f1) (w 0x6141454425884a 0x15a411e855091c3 0x117c46948e38ac6 0x159c0db84cc91a7))) (q (q (w 0xe1441e48e58ac6 0x20f61c58368870b 0x52473c8cd04bd 0x17d2346c6970d1a) (w 0x17d617380011132 0x83e106820f1135 0xbda0c0c1810029 0x98c34743938726)) (q (w 0x127424846978e0a 0x1ef63de84808923 0x11d623a82f308ed 0xf241a381d10ff5) (w 0x15fc2c0826d04e2 0x197416481290256 0x120223bc5e90b62 0x1fee09b85b18fde))))) (q (q (q (q (w 0x96a44cc0bb026d 0x19842dd48e9843a 0x23b641b813891d7 0x11de15780fd08ed) (w 0x23be194831f096d 0x2264478c8370525 0x176412548f381f6 0x20fe41f82c88bb3)) (q (w 0x155a278c35509e1 0x80c28a48f58a6e 0x84192803491ef 0x12fc28c4021836a) (w 0xc963978484836b 0x23ac30c48f987ce 0x42421f87af0c33 0x109c21082f691d7))) (q (q (w 0x23ee25d8518884f 0x23fe2ad88fd83da 0x1092480c273059a 0xe3c1c94425883e) (w 0xcc407e843e8727 0x144c0ec84f09207 0x1fdc09c44f18a32 0x241607d81368fef)) (q (w 0x2192483c30507f1 0x2342484c36d004a 0x20cc24048d1808e 0x1812485c43d1067) (w 0x419985930bce 0x181642286128667 0x4dc309c8510495 0x18443f38480908b)))) (q (q (q (w 0xf94425813a8c23 0x31442681368fcf 0x66426184b4909b 0x2436206848090a3) (w 0x1202487c14b0d1d 0x197e32f86610c4e 0x16022ffc5ff05cd 0x51c384482f905e)) (q (w 0x244e0a680e49223 0x1ba2eec5f30bb9 0x9c1b4491582c6 0xa8c384491786d6) (w 0x246e15482909233 0xc461b489170621 0x120c3f7c7ef0271 0x247e20b848c923b))) (q (q (w 0x248635781490d8d 0x248e35781450d8d 0x96412d8029033d 0x209e4138580924b) (w 0x1232493c0c5026d 0x191a494c35506a6 0xb9c2a085fd0c46 0x191e42483e48a83)) (q (w 0x96a495c27b04b1 0x6b42b4492d812a 0x12d2497c4c7096a 0xb9a498c4c70332) (w 0x189424045f98bf2 0x20ce419843a9267 0x12cc25a802d0619 0x24d618484b8861b))))))) (q (q (q (q (q (q (w 0x200625988010971 0xa5249bc4bf0ac5 0x21dc38449398212 0x24f60d784cc9277) (w 0xfc41fc80d3086d 0x17f62fe82e6927f 0x250638482730591 0x1872304c60905cd)) (q (w 0x424490461d8c5a 0x1fe414849218202 0x1a3a3fcc1090902 0xa8c3fc49438286) (w 0x113c31484808ff3 0x156c3f182c8928b 0x12ec28a494784e6 0x22ac166855b03da))) (q (q (w 0x9a434749498e12 0x25361b884849297 0x144a4a7c30507e1 0x9fc2b34951897e) (w 0x2c604680b092a7 0x89a248c17d0921 0x5dc0ce422782f6 0x6860bb81a0833b)) (q (w 0x153a1dcc2e10771 0x128c2a8454f8946 0x124e0be84928aa3 0x7121dec2e10779) (w 0x5e40e341c582f2 0x71e17083ba82f3 0x20521ddc2e1077d 0xb7418743bf893e)))) (q (q (q (w 0x1536251854c861f 0xcf22a9c4a30aa5 0xb7c19d433d85be 0x201616f88048677) (w 0x1342266c49f0999 0x128427744d1893e 0x133e24f84ce89df 0x22d240ac06b117d)) (q (w 0x5c40e148b585c2 0x70e24b84bc82e3 0x86225ec49b0a7d 0x5cc10b421982e6) (w 0x8560b98214842f 0xe9a273c49909cd 0xb5417d43a785b2 0x5d60ba848e85f7))) (q (q (w 0x2042247c4970f29 0xb5c199453f82e6 0xcce42e88c885af 0x22c8c5910001) (w 0x163400045938b26 0x62c780008b1b 0x5fa2c7c5c302fd 0x171c0bf45c38b8a)) (q (w 0x17162fb82e682ff 0x16ca173c5fb05cd 0x194c2d445b38cc2 0x16ae31685aa8b53) (w 0x16822dac62d0b69 0x17cc2d645a18be6 0x16de2f985b68b5b 0x17122e3c6590c01))))) (q (q (q (q (w 0x192c2c645c58cb6 0x170e32585c28b1b 0x18e22f9c64b0bf1 0x18fc00045f78c7e) (w 0xb9e31f82e68003 0x17f22c8c6230b21 0x179c2e545f98c46 0x17562f385d48b97)) (q (w 0x522c9c5e70b25 0x60c00a417782ee 0x5f60be80148307 0x520bdc17b0029) (w 0x1be400a45e78dea 0x17f637f80148bf7 0x52300c6ad0029 0x1bf400a46238e02))) (q (q (w 0x5633780148c5b 0x642003c0070321 0x440c8400d801a 0x64637481908023) (w 0x5d624a82db02e9 0x124a16dc2e30921 0x6bc1df4491893a 0x5f6171817c877f)) (q (w 0x642249c76f0bcd 0x1dcc2fd41918ee2 0x179e3bc85fc892b 0x188a2fdc6b70c01) (w 0x1ddc31645fd8ef6 0x5633c80148c03 0x1462311c2f906d1 0x225c0ec8185099e)))) (q (q (q (w 0x246a31cc8570c5b 0x13e438d463f8202 0x1c72329c71d0c97 0x9412f465989f2) (w 0x34003817a8cb7 0x1b1c08488988cc3 0x19be0ac81490d1e 0xb2a33cc2a10591)) (q (w 0xfac12d46ad8be2 0x174e2c885d28d6f 0x249a374c3350621 0x1abc36386f581fa) (w 0x1bf609c86c68df3 0xda437fc0450679 0x76444b470186da 0x164a3b7c5130a32))) (q (q (w 0x1dc609d80c30182 0x10fa156c2ad0b29 0x115408085811072 0x2ec47545958552) (w 0x1abc363868f08aa 0x1dce0af815302ca 0x5f23bdc545126d 0x16023cac0db01aa)) (q (w 0xa442ef865d09aa 0x1dbc25585350416 0xcbc440838b107a 0xf341ec84490e3a) (w 0x1abc08087250552 0xb2c384481188da 0xe2c28b877303da 0x138c30f871f0be2)))))) (q (q (q (q (q (w 0x20442ca843f09c2 0x253c15481010e22 0x112423683cd0d5e 0x1602408c7250e3a) (w 0x115408088990b3a 0x1abc363868f0552 0x16760af815302ca 0x204445fc8bd1101)) (q (w 0x1dcc26a859c9023 0x1c2415189468b3b 0xe2c3b784bb0b3a 0x1c4434787231102) (w 0xfec2078421084a 0x194c38e886f1022 0x1c94386871905ee 0x1c4c2b987070ad6))) (q (q (w 0x1154481459d8ae2 0x232641782ca9023 0x1c3a481c0950771 0x246e19783310eae) (w 0x42415188ed0525 0x15c26f85730e0e 0xcbc198870f06d6 0x1f8c2ad48ed8d8e)) (q (w 0x7b425d8947859a 0x1b6a4aac5170a26 0x255e0068011000e 0x256625d8193096d) (w 0x3e4220495b85f2 0x1abc07e889892bb 0x257e0b2815f0d1e 0x137c2c0889d0525)))) (q (q (q (w 0xaa4080844909aa 0xa4a4b0c4710d5e 0x10fc30f859b09ae 0x40422489610b2a) (w 0x167423886af0552 0x1c1c2b587250e3a 0xe3c44049618ae6 0x23b4384438f8b3a)) (q (w 0x246c219814d02ca 0x167417986530e3a 0xe3c246856b0e4a 0x7b435648ed92c2) (w 0x10fc27085170c3e 0x11542ca88810d5b 0x1b1c35788770212 0x1dcc0a681590e12))) (q (q (w 0x258e39287110866 0x145c14882cf1189 0x2e438f859b0e0a 0x1384271861f0166) (w 0xaa42ca843f11d6 0x1b1c357810908aa 0x4e2462c15302be 0x19c4363800100b6)) (q (w 0xe9c0ae81490c16 0x114c22a808b0d5e 0xa4421f84410382 0x248436c870b0526) (w 0x17a43e085df0c2e 0x1c2415182730592 0xf7420c868f118a 0xe3c24688ed12c6))))) (q (q (q (q (w 0x1c7428d872312c2 0x15ac392859d05e6 0x96a02dc5730e0e 0x13c20e0c22501aa) (w 0x1c644408453897e 0x1b1c05d886a8c17 0x231634780570e22 0x146427081ed1191)) (q (w 0x2204464c4bf0a26 0x1c2435782a308aa 0x10a446281530292 0xbe4305848d07f6) (w 0x246c387836b06d2 0x1c9438e832f0662 0x1c7c27185948c17 0x1c6423884530d5e))) (q (q (w 0x1c7a462c7250e3a 0x11542ca88c909c6 0x9bc29f44e38546 0x6ec1d1826304d6) (w 0xa4c14884410592 0x4242f0885f0bd2 0x19bc36385bb0f82 0xa8c27186af0292)) (q (w 0x1c4434787730e12 0x2314246891f0852 0x1c1c02d838f0c16 0x1c5c2b585730e4a) (w 0x1674329871d0a36 0x16f4203864680b7 0x36407086da8377 0x1b1c44c868e84d7)))) (q (q (q (w 0xe3e19a836a84df 0x16e02d85710e25 0x1dea1d1c30b07f1 0x186421e44e3883e) (w 0x1a3c07e88990b3b 0x182e0a981650d8e 0x10ec28f84d90af5 0x193c30b864110aa)) (q (w 0x10f226cc5390c9a 0x1b1c23b80fd0c2e 0x1a3c0b2814d0e12 0x13642ab8407080a) (w 0x1c74244876f0976 0x1c2c38b87110742 0x11b435784490db2 0x1c8c29c845f0e26))) (q (q (w 0x11ac392805b0e42 0x2204386871905ee 0x10144a7886e880b 0xbdc1e683d30ca6) (w 0xdb2202c70d0e32 0x11ae022800310ce 0x101444089370ca5 0x1c6417b83d307b2)) (q (w 0x147421e44058e1a 0x15fa236c57f0c7e 0x14e422a82af1062 0x6ee05d81ba88ef) (w 0x54c36383a112be 0x1562244c1650d1e 0x14e422a82af0b2e 0x101c05d87e689b3)))))))) (q (q (q (q (q (q (q (w 0x1b1c05d83e48b2f 0x17e431d46478c1a 0x12a428f463b89ce 0x193e02286da8953) (w 0x1f043f085e91201 0x22fc437471f8b7a 0x46c36d4405880a 0x5243234773823e)) (q (w 0x13642ac86af0c9a 0x136613983a10a72 0x185c14984df0881 0x40416485e90bbe) (w 0x1c7c33786af0542 0x15bc38e87071102 0x1c2413984d90e4a 0x15f226cc3a10912))) (q (q (w 0x135c2dd864790aa 0x2ec07d88f3026e 0x54c35786c70552 0xa8c41f466f82be) (w 0x14e4337870904e6 0x15b438e87070e4a 0x122c26c87130aea 0x103c21087110d1e)) (q (w 0x1c6417b840507f6 0x16c39087230e1a 0x1154080846c8843 0xbdc20f840488db) (w 0x1016210870d0e32 0x10f220fc27f0ad1 0x144a210c0fd08aa 0x1f842ab848b8976)))) (q (q (q (w 0xcbc1a4843b0c36 0x19be38c895689b3 0x70a1d3c609074d 0xb2438446098352) (w 0xa6c15f89408e3f 0xf5420985870d1e 0x20c642a857a857f 0xfdc1f880950779)) (q (w 0x18de31b84e690df 0x231618084c10965 0x155c2bd84bb1171 0x50c0a5893a91db) (w 0x247e069819c91e7 0x1452490c14b040d 0x146249dc5170652 0x50c3634941840a))) (q (q (w 0x1a3c05d86c692af 0x1c244afc157028e 0x258e2b6871292c3 0x130617684c10edd) (w 0x1c924b2c5710e41 0x18242ac49678ada 0x246410a46098aae 0x856115824712be)) (q (w 0x8ae2e286330c11 0x11762f9862108b9 0x82c123825b0e09 0x91e13080b30a46) (w 0xf921d1c0e10745 0x18441f04247848e 0x171632f857e8a47 0x12d2058c0b101ed))))) (q (q (q (q (w 0xfda304c4b90646 0x16e409b430b8616 0x34406486da8b73 0x346259871a8193) (w 0x1886177830110dd 0x23b2319c5750e0d 0x962476c8550fc2 0x119c17b49198446)) (q (w 0x14dc2b2446788d2 0x2154164857f04c2 0x120c31786270be2 0x11a625f88c906e2) (w 0x209a464c27f05a1 0x672413c45b0552 0x25a625a84b3005a 0x97c12e8233044d))) (q (q (w 0x25ae06d819b0467 0xbda402c3cb1009 0x104417b496d8992 0x1314259496f8836) (w 0xc2e070830a92e3 0x10ae215842305ed 0x159412d82390aa1 0x31434787050506)) (q (w 0x238a4b9c0b30176 0x25d625f893707b2 0x7f61e9835103f9 0x159a471c4c511c5) (w 0xa8c16449778aa2 0xb2a4bdc70912f3 0x9e42b2497d8546 0x2ec47c497f8a96)))) (q (q (q (w 0x260e110825e9303 0x10124c2c2790acd 0x19ba4c3c2ef05e6 0x1ef2160c2c10586) (w 0x9e433742c38546 0x262e08486c69313 0x26124c6c2c10b0d 0x24bc4b449858a8e)) (q (w 0x26461518468931f 0x19ba4c9c3270981 0x15cc383499589da 0x266605c8136932f) (w 0xb424cdc2830acd 0x4d421e42b18562 0x188e1978622826b 0x248a236c2a908d9))) (q (q (w 0x10ea491c1090202 0x183430b83e10c46 0xfec499c9330c47 0x220425f871a933b) (w 0x12ca4cfc71d09f2 0xe8429149a1860a 0x1dcc4b986c69347 0x1dbc1a6844705e6)) (q (w 0x13c638c851309e2 0x3e43b9842304dd 0xe041b1844705ee 0xf9c1ce84f103fa) (w 0x18942e0860d07c2 0x1c6438684810c5e 0xc2417c899307f6 0x268c389886d0e1e)))))) (q (q (q (q (q (w 0x12cc4d082f90e22 0x124427c88810e36 0x1c3c386899f0e3a 0xfec390871510da) (w 0x1dce42d888084df 0x267c3b983811101 0x1c3c38c870d12de 0x3423b9c26f10da)) (q (w 0xbe438e849109f2 0x11fc312860d07c2 0xe844cf899d06e2 0x1c3c38687730e22) (w 0xfec390871510da 0x15c40a86fc81a3 0x9bc06889628dfb 0x180c17282fa81a3))) (q (q (w 0xfc042859305ae 0xf8421d843d003e 0x20544c5403f87ca 0x2161ce83ad087a) (w 0x9be183880307ed 0x267c27c89a10e35 0xbda172c71d0922 0x19436d4603879e)) (q (w 0x1c34172406780ce 0x148a172c86d0e1e 0xbe4141868f0806 0x15a438d84b3131e) (w 0x1c74248899f09f2 0x1c3417287110742 0x148e06887210e2a 0x15a44c781d91311)))) (q (q (q (w 0x22044cf85130a32 0xa0c4c74773925e 0x264438348038ad2 0x263c13f85750e12) (w 0x1c94440899f0ad2 0x1c5438684910ada 0x194c291871301a2 0x9bc327836c81a3)) (q (w 0x1be2291c3050eae 0x2052327c1570296 0x7c17d40c7818e 0xfda00fc3e507c2) (w 0x253c1828523012a 0xfe1d0803e85f7 0x148e31388ed0c51 0x32434746f98902))) (q (q (w 0x216e1fd840d07ee 0x14262ad85090599 0x1f843ffc7ff0ab5 0xe7404d843b0c36) (w 0x674179826b127e 0x114012833d0db6 0xdb448d83fb0656 0x34439182fb0eae)) (q (w 0x12e40d784bb0e3a 0x1c3424889a1060a 0x9ae389886d0e1e 0x107415f80df02d1) (w 0x1c344a7890703fa 0x1c1c04282bf8e32 0x674436870f0ade 0xafc0ce4085804a))))) (q (q (q (q (w 0xcf421d8003073a 0x1c94042836f065e 0x185c3f085570a72 0x18bc31286290be2) (w 0x1c84391871508fe 0x1c4c25c81af0976 0xbdc1c6850d06e2 0x34418288010702)) (q (w 0x12444d0826b0652 0x1c3438c886d0e1e 0x1a3c001891e810b 0xfec206885b07ee) (w 0xafe06c890684d7 0xbdc36d819d0752 0xcac19a8339004a 0x1c3417d875706da))) (q (q (w 0x186e0d783050e32 0x1f842ab853912cd 0x186c1b8847f0c52 0x12ec0d7826b010a) (w 0x1c5418289a10972 0x124439080d10e46 0x216436870f0e1a 0xe8443689330e1d)) (q (w 0x1ffc0ce485b8e26 0x6bc25d80250416 0x12e4259836f0a4a 0xbe4059832f09ba) (w 0x1f841f083e50876 0x18a430686170c82 0x216c1b8847f0c4a 0x1c3c38e87130742)))) (q (q (q (w 0x14e437c44dd90da 0x1374440856d0e4a 0x1c8438684910e22 0xe9410a88528df3) (w 0x148435782f90b9e 0xa94259858f0a3e 0x6a427284d30552 0x15ec2bf85590976)) (q (w 0x1c1c39285390aae 0x1b6438b85750ada 0x18a432088550fc2 0xdc423f86250c4e) (w 0x1c4444184dd0df2 0x3443918715010a 0x1c8438e870d0922 0x3463f48480810b))) (q (q (w 0x92a042c0850ca5 0x31409d41a98a3a 0x8a6114853e842b 0x156a152c0250339) (w 0x3641fa43a592b2 0xd3428944dd876e 0xe0425f875709cb 0x14fe40786c68a3f)) (q (w 0xcdc1b5805700d6 0x10bc079825a866f 0x9fc2b285450a56 0x12fc38a89910e12) (w 0x25bc28f86528df3 0x21b438787190e1a 0x98446084b68fd3 0x15141f3856505f2))))))) (q (q (q (q (q (q (w 0x1c44347842f017e 0x17042ee860d0c9e 0x18bc31287090e0a 0x1c5424089910df2) (w 0x15cc38384bf0e22 0x1fa44c985710e26 0x1be644080850e4a 0x194a3f4c3811159)) (q (w 0x13243b746f98df2 0x236a3ffc2f7070e 0x6c44ca485b870e 0x144c28c876f0a8e) (w 0x192c25f89370ad2 0x1dec32541b18e3a 0x1c740d883810ffe 0x1c3c38c870d0df2))) (q (q (w 0x1be6440808510da 0x6c639183fb0361 0xe1c17b877b0ca5 0x1be41fd81b10702) (w 0x1c3c04287190e1a 0x15ac440872310da 0x9425c41b1810a 0x241c1db852f0db6)) (q (w 0xc1440388170192 0x192c17987190e1a 0x220417682f3086e 0x6c42aa886d0e1e) (w 0xdb2064c0850e3a 0x1be618287570dfe 0x2142b880c90ca6 0x932064c86d0e1e)))) (q (q (q (w 0x37c3828269074a 0x241c05987af0d8e 0x1c1c3898653060a 0x21b438785730ae2) (w 0xeac2e085dd0fc2 0xbdc31786290d1e 0xe041c3847f083a 0x1c6438680c906e2)) (q (w 0x1c3c44080850e2a 0x3261fd81b110da 0xe9617682f30859 0xbe436380c706d9) (w 0x31e05983e70f5e 0x18fc06289570d5d 0x31c1f3825d0e0a 0x18343f0855b04c2))) (q (q (w 0x189431485c10b36 0x21b438784810c5e 0x12ac1df85350416 0x1dbc25d870105f2) (w 0x1c942aa886d0e1e 0x15c438985730e0e 0x1b1c3fc8708818f 0x18fc357814302ae)) (q (w 0x156c130825b0416 0x9f44bd46ff8976 0x14c412d87f984c2 0x15cc38386ff0966) (w 0x252237fc5710e26 0x193e382850d0c9e 0x209a3ffc14b1155 0x205e21f86af09aa))))) (q (q (q (q (w 0x1ffc479814b0e3d 0x1bfc382880d0d8e 0x15cc383872501e6 0x17042f885710e26) (w 0x18a43f0862f0b36 0x1bfe1fd837108fe 0x174414a853d042d 0x10fc00084df09aa)) (q (w 0x203c08480c300b2 0x3e4421825a8003 0x1b1c0a080f511e6 0x1b6438582450002) (w 0x18bc2cd85c10e4a 0x189c42a86250c2e 0x135605983fb08fe 0x52c2c084e11291))) (q (q (w 0x1c1440686c711e6 0x214c1f0808709aa 0x146c37f82f906ca 0x1c4c2b987070e4a) (w 0xe34338871d0ae2 0x17042f8886d0e1e 0x2154312860d0c5e 0x11fc31487e10c4e)) (q (w 0xf2c06383fb06e2 0x264c216843507aa 0x220404287150ca6 0x3241d2871107f6) (w 0xa3a063c1b10aaa 0xa8c064c58109ae 0xbec1d587e8885b 0x135638c870d129e)))) (q (q (q (w 0x194a29ec2fd0e01 0x1356436870f09aa 0x2442316c34d0c59 0x4040f686af12fa) (w 0x203c21f85170d8e 0xda402b832f069a 0x1bfe436870f06da 0xdac05f890f00dd)) (q (w 0x250412f834d0e0a 0x14d425584b10a26 0x1a3a38fc0b30612 0x1abc05f880d12ae) (w 0x82c112863f0e0a 0x15c438985730e0e 0x20640f6897c8fff 0x14d438f84ab0e12))) (q (q (w 0xc241f386db0ffe 0x1c3c19b86ff05f2 0x1c4c2b9870710da 0x258435743378ae2) (w 0xf9c105863f085a 0x1c0425582f90a6a 0x215429b83370ede 0x17042cd860d0c2e)) (q (w 0x189431385230be2 0x21b438784810c5e 0x15cc38387250e3a 0x251219bc5710e26) (w 0x12ae29b85570fc2 0x155444183370e21 0xcdc1ce8932866f 0x21b438785710e26)))))) (q (q (q (q (q (w 0xcde2aa88830e22 0x215a272c4e50edd 0xcdc32545238c5a 0xa6c06443378e3a) (w 0x98429a82d10416 0x12ec288855b0956 0x2154317859b0966 0x1c6c31487e10c4e)) (q (w 0x1c1c1b8847f09f2 0x3262b887130ae6 0x964382864f1295 0x12ec256855b04c2) (w 0x12ae2aa88830e22 0x1ebc00080871215 0x702000c80d0212 0x7fc0ce866f04ea))) (q (q (w 0x1aba043c51511ee 0x1384413862d828e 0x2052327c3710e4a 0x18b2043c025010e) (w 0xdbc197843f0202 0x12ac25b864f010e 0x1f842f880c90a62 0x1b1c27c871b0c52)) (q (w 0x1c1c2b887130002 0x185c31388550ae6 0x18bc2e0859b0c4a 0xe34338837108fe) (w 0x1c74436870f066e 0x1c9438885551106 0x21e38586d90a36 0x22ac34780cd04b5)))) (q (q (q (w 0xb24105826104e6 0x32638482a3085a 0x10ec40a832f06dd 0xbdc043839d0766) (w 0x32438687190702 0x15c438980010d8e 0xe3433885c10c2e 0x146c388886d0e1e)) (q (w 0x15cc383870b0db2 0x166c312862710aa 0xdc423f862f0be2 0x1c742aa8883066e) (w 0x3e440b40878e4a 0xf9c0598141028e 0x32404382f906ca 0x1b6438580010d8e))) (q (q (w 0xe3433887110a36 0x17042f8886d0e1e 0x185c306862f0b36 0x2154392871d0c4a) (w 0xcdc1b8847f0c4e 0x15cc38385551106 0x1c6a000c5710e26 0xe1c043c6590982)) (q (w 0x1354000886d0e1e 0x1c04191876e8003 0x3261c382ed0ae2 0x42421f86190279) (w 0x1c540638000827b 0x15ac0d88881010a 0x185c01f4001810a 0xfe24086250c1a))))) (q (q (q (q (w 0x2682042c4010909 0xd9c22340c7897e 0xdc43f541b187f2 0x12e425d861b0aae) (w 0x13e438d83051342 0x1c7417287230a72 0x1c9422787130922 0x1c8438687150002)) (q (w 0x9aa19bc86d0e1e 0xc144d084b90986 0xb94391864b04d7 0x21b43878711066e) (w 0x1c5424888810e3a 0xe3c3b742e58e1a 0x23e4435837100ae 0x108c401433787ba))) (q (q (w 0xcdc05d89730d1e 0x267c38d84b305f2 0x4cc436870f09f2 0xe3e38684910e3a) (w 0x121402b82f90ca1 0x1834315813b07ce 0x195c32686550b82 0x12ec18a8336885b)) (q (w 0x1c5c216822b0aae 0x4cc436870f0e16 0x55448443378a06 0x1fe412e442d8972) (w 0x12141b8842d077e 0x195c32a85f10c56 0x21b438784bb0aae 0x15d4383845b0d5e)))) (q (q (q (w 0x4392844f0e26 0x2582216c7230e2a 0x1484269857d0546 0x1564130825b0416) (w 0x18a432088550fc2 0x2cc29c86250c4e 0x3dc03b803288ff 0xdac33782770152)) (q (w 0x14641d2833509da 0x12141b8876f0a26 0xbfc184819908fe 0x1a3c21684b3096a) (w 0x2cc06280bb0e0a 0x14e427c871b066e 0x116422b838f0e46 0x21b4387845b0d5e))) (q (q (w 0x1c742ba87070266 0x113c38984911102 0x1c9438687150002 0x1de39082e507ba) (w 0x13e44cf88030e35 0xfec44184030d1e 0x124417283dd00ee 0x1de38a870d0e3a)) (q (w 0x2a6063826b0e45 0x12142ab83190455 0x6c207bc6250c9a 0x35e40a80d7076a) (w 0x6c615182111161 0x37c38487050d2e 0x5040a381430166 0x15d4383811301ae))))))))) (q (q (q (q (q (q (q (q (w 0x5041b284f081af 0xf9c1f080b3073a 0x9ae18482f9097e 0x13b40d58921085d) (w 0x1dbc289851905e6 0x18a424283710ee6 0x12d417f826b1092 0x1c3424884bf0966)) (q (w 0x1c4408981451102 0x1abc03b86c701ae 0x21b4387844908b6 0x422787210e26) (w 0x502135c7150e4a 0xe74059844706ce 0x91c25983e704ef 0x8ac2ac84bb062a))) (q (q (w 0x129438587170aae 0x10d42a683da8457 0x29c04e8143043a 0x20540ce82f701aa) (w 0x130c0128445066a 0x12cc25c836906da 0x1c3424881130e32 0x9dc1f042478982)) (q (w 0xdc412382f907ce 0x8ac32a862b090a 0x14e407b860d0c82 0x1c5c252826b0e46) (w 0x140c38684910e16 0x35c38881131102 0x116c35780770d8e 0x1c4c436870f0892)))) (q (q (q (w 0x113c22b84590e42 0x192c38a87250002 0x100c4a141138e3a 0x112406b87110226) (w 0x1b1c390886d0e1e 0x1abc227871300ee 0x1c54000872508b6 0x35e0cd893480ef)) (q (w 0x44e0cd8309096d 0x113c389857100ed 0x1de00087150e4a 0x8ae03480570a7d) (w 0x241c123c3cb0779 0xdb402286db0046 0x9ae182875705f6 0xc141fb8095129d))) (q (q (w 0x674047893e84ef 0xd3c01282f30262 0x1d5c1b686f904d6 0x124425984b9035e) (w 0x253a047c3050e1a 0xbdc2c383cf07aa 0xb0404783810a1a 0x12cc06388c5035e)) (q (w 0x1c3444084910972 0x1abc03b84490e32 0x1c54000871308a2 0x1c44436870f060a) (w 0x2640488906811f 0x2661a4833c8123 0x170437e836f008e 0x9ac1b884850c5e))))) (q (q (q (q (w 0xc1404780f90122 0x21b438787110e2a 0x9542b3408f8ca6 0x20040d78029033a) (w 0x2a443783f7079e 0x253c31084b90966 0x192c1fd8719060a 0x1c44047871d0922)) (q (w 0x1c54436870f0e1a 0x12cc1958800811f 0x1bbc2e3801e8123 0x19bc4bf819c8153) (w 0x146428981ab03b2 0x2124314848506e2 0x12d417c830907c2 0x2632063c4bf0966))) (q (q (w 0x155c26184e90a6e 0xbe418a84b30e02 0x18343f083e10152 0x1c2c38b86250c52) (w 0x4c2135c70f094a 0x3dc120861712ba 0xb042c385370a9e 0xbcc274832f069e)) (q (w 0x12cc38083690986 0x1244389870b0e2e 0x1c8c28184a50e1a 0xcbc115836a8483) (w 0xb02115c9230882 0xb0628985870986 0x43c02a80a70261 0x203c363881500d6)))) (q (q (q (w 0xbc075405580ae 0x27c055868f017a 0xdc098810b0b26 0xcf402380410882) (w 0xbdc02a836b065e 0xb0427584e90b0a 0x8ac33883790bfe 0x16b442f80f70a6e)) (q (w 0x1854307860d0b82 0x90417c82ff07c2 0x15bc383826b090a 0x1b6438587170e32) (w 0x140c22886af0892 0x129444080c70e46 0x1244000844d0896 0x1c8438983a10e1a))) (q (q (w 0x1c3c38a8077011e 0x14344c6402f90da 0x22ac25c84b30332 0x156c2ab853712be) (w 0xf8405482f9062a 0x18a430687e107ca 0x1c5c1b884850c4a 0x31c39184a50e16)) (q (w 0x21b4440802f0e1e 0x112c22680770892 0x1c5400084510d5e 0x1c4c390808f0742) (w 0x1c74325870d0922 0x200c25f88808003 0x1a3c329870d0922 0x41fd88830806)))))) (q (q (q (q (q (w 0x638a808f07ba 0x672017c2ff12e1 0x15b400040478356 0xa042b2400180ee) (w 0xd343ab4055898e 0x1dc2b58000811f 0x1de1d083e48003 0x20fa04fc3a107c1)) (q (w 0x57400040a78a72 0xc144aa84f48153 0xfec391843304e6 0xc84202834d0d1e) (w 0x261c1c2836b06da 0x1c3c38687190002 0x267c28940ab90da 0xd340558881017b))) (q (q (w 0xdac1b68321080a 0x1c3c0008987070a 0x2ae386871910da 0x31e05d83a10fcd) (w 0x13e44aa808f0e35 0x1c8c139871d1102 0x31c388841711ba 0x1c3c0008987070a)) (q (w 0xfec386871910da 0x3ae1908700811f 0x1c8402d80f785da 0x1c4c0558057011e) (w 0x1c3c0008987070a 0x1a3c386871910da 0x2ec17c886a811f 0x105c19a871106d2)))) (q (q (q (w 0xfec38c870d084a 0xa8c319410b8d8e 0x42c3918273014e 0x1c240a4848d07f6) (w 0xe140ac868f02be 0x25943868719130e 0x1b1c04780ab00ae 0x57c0a481590e12)) (q (w 0x44c38385091a 0x1c3438c886d0e1e 0x21841f4408f8e4a 0x15cc39040ab8876) (w 0x23ac38380ab0742 0xbe417e87110176 0xe141b5836d065e 0x1c64436870f130e))) (q (q (w 0x1a3c00084050e1a 0x8c1de83f28457 0x90617e8865000a 0x9ae19782f91079) (w 0x238c21d83e909ea 0x16f4391885f1092 0xe8409d85970b76 0x146c12087110176)) (q (w 0x1c3c0008987070a 0x1c4c386871910da 0x2192120c0570d8e 0x265a160c2fd04de) (w 0xe141b4832f11d6 0x21b43878001130e 0x2ec390870d0e32 0x13d2172c6c70d1e))))) (q (q (q (q (w 0x1c4417282ff0192 0x8ac12087210582 0x5240ac86c70d1e 0x11942028713090e) (w 0xe14047844908e2 0x21b43878001130e 0x23e054870d0e32 0xc1417684911001)) (q (w 0x1c64436870f09ea 0x4fc48340a98e1a 0x12e41ce80791212 0x148c24884d90a2e) (w 0x8ae1b68369069a 0x2a411583050ca5 0x105446e87230a72 0x44c38385082e))) (q (q (w 0x1c3438c886d0e1e 0x1c9438984550a36 0x2a61fd808f0d5e 0x7b427085171101) (w 0x197443b82cb0b02 0x182c31187090bd2 0xfec05487110742 0x1c3c0008987070a)) (q (w 0x1154386871910da 0x23c35787250e26 0xd2c3ab84f48153 0x2a4246808f08f2) (w 0x1c3438c8987070a 0x8ae436870f0002 0x8ac289899f10ad 0xd2c49482ed0eae)))) (q (q (q (w 0x2a4246808f08f2 0x1c3438c8987070a 0x8ae000886d0e1e 0x11da120c8350525) (w 0x25d428b872303da 0xe8430587091102 0xd2c11587110622 0x123423c82ed1252)) (q (w 0xe1438984550152 0x21b43878001130e 0x23c357870d0e32 0x194a054c7250a36) (w 0xe1446e83350eae 0x21b43878001130e 0x1dba115c70d0e32 0x261c1c284050656))) (q (q (w 0x81a160c70d0e32 0x13b403c81ab02a6 0x144c28c84b50216 0x15c21484bf0d1e) (w 0x111a085c33506d6 0x1bc00588d1038e 0x42c219814d02c6 0x1ba448b836b0922)) (q (w 0xb041768461066a 0x261c1c2822b1102 0x1c64436870f0002 0x42e054851b0e1a) (w 0x118420280871101 0xe14054810b091a 0x21b43878001130e 0x1232043c70d0e32))))))) (q (q (q (q (q (q (w 0x261c1c2847901d6 0x1c3438c886d0e1e 0x1c8402d82ed011e 0x1c842b88001010e) (w 0x13a405e405b810e 0x1c644c38385084a 0x1c3c000805b0e1a 0x9cc4aa408790da)) (q (w 0x1e448481530e12 0xc14347836d0972 0xe1428b83fb0832 0x23e3868719130e) (w 0x62c0ea854f0b0d 0x10cc2448163040e 0x215c0d9808f0e22 0x13a424885170a26))) (q (q (w 0x261c1c284051076 0x402d870d0e32 0x21c391886d0e1e 0xe1444080f70e42) (w 0x21b43878001130e 0x21e389870d0e32 0x1c7438082ff0c95 0x21c246883b08de)) (q (w 0x21b43878987070a 0x402d870d0e32 0x16c2b6805b0ad6 0x16e05c85d88003) (w 0x21e17b83550a25 0x12ca047c9090971 0xf542a840a9897e 0x1592075c565017b)))) (q (q (q (w 0x116c2e2410b847e 0x8fe080843c8457 0x5da160c29704b1 0xfda172c029012a) (w 0x13ec39642fb860e 0x113c16143158e6e 0xcde20c83f68587 0xb2a1a7c2730e75)) (q (w 0xaa42c043558542 0xfdc1e5880686cf 0x25f21c7c8df060e 0x7c42c743a5905e) (w 0x22a44be43f383de 0x9402344058546 0x1cdc27e8704808f 0xa5626f8294882b))) (q (q (w 0x12fc25985710921 0x1ce42798736884b 0x11961e583b8885b 0x15f2238c4fd0e6d) (w 0x2ec434447789ae 0x11fe1e5890288f3 0x121e220886107c1 0x10c621882ef0869)) (q (w 0x4e221ac1011121 0x2274461448981fa 0x111a255c2a91122 0xda41b781fd0086) (w 0xb941fb40438672 0x64c45244c787e2 0x134e25984b90976 0xdb226ac09302f5))))) (q (q (q (q (w 0x20141fb40998132 0xc8418744d986da 0x67226fc3f907ea 0x67625984b9035e) (w 0x12e2278c32b096d 0xc140ce4521860a 0x6b4113825a8a7f 0x1536119819f030e)) (q (w 0xe6a2a7c87d0f75 0x844124435186a2 0x127c4d087b48493 0x14bc4a74593893a) (w 0x233c26c89068b2f 0x7fc15844d9860a 0x186e18284b68c17 0x188e195832307ed))) (q (q (w 0x1362c6859f0099 0x74e0e981dd0091 0x15362a680250465 0x9601280270971) (w 0x14f22cfc43707e9 0x25f229ec2ed1036 0x3543b5462d83e6 0x2c072463381b6)) (q (w 0x36c26a464b8006 0xdb2327c25d04b2 0xe1e1c3876f0646 0x23ea328c4bf0969) (w 0x1b4447465386e2 0x13c617f84f08cb3 0x4a2338c2ff1075 0x19b2050c0ff0142)))) (q (q (q (w 0x19ea02fc05f00c6 0x17e02f86cb00ba 0x1d0c36580fb0d71 0x176606285d881ff) (w 0x1d3400680070dc5 0xd4c44b466d8022 0x15621a9c5150a32 0xf341dc40d181a2)) (q (w 0xdd41bd87868d1f 0x113c22886c48d2f 0x1b661e584368d5f 0x1ba63d4840d0d39) (w 0x15da267c623099d 0x216219dc33b088e 0x15844d046fd81be 0xeb417b46ff84ee))) (q (q (w 0x1c16098816e875b 0x1c1e26a80710281 0xbb417983bd0b3d 0x1af422d87aa8b3f) (w 0xf4c23946af8d5e 0x1846308807688e7 0x24f2357c6af1111 0x1c2e2b285670656)) (q (w 0xf54177893d0ad1 0x1302386c70b0aa2 0xba617782e90726 0x1b1c260c4fd0da5) (w 0x1c4e198843e8d8f 0x13421cac39505ed 0x6de2b081b70656 0x962158c27f0561)))))) (q (q (q (q (q (w 0xb4263456184fe 0x1c5e19484d08e2b 0x1a7e20084070d3d 0x1a7c35384030f61) (w 0x1e44206869a8d3f 0x14b404d82268d37 0x47c0bb452d8472 0x1a6c3cd411b8236)) (q (w 0x21643b5469b8d3e 0x1eb420186a28d4f 0x1c6e00681768e33 0x97412c8093044d) (w 0xe2c1cb805e8e3b 0xb06160871c872f 0xd4a176c2ed070d 0xc8c2b443878996))) (q (q (w 0xb8c248432387e2 0xb9617082e48923 0x18ca23fc3eb08fd 0x44330463381be) (w 0x3de19380f68cc3 0xe9a191c41b0645 0x144b543a785b2 0x1c8e20189808e3f)) (q (w 0xe1a385c87d0e15 0x3c0214387830a 0xe3e004838e8087 0x19b2330c1910cc1) (w 0xdd4344466d8e9a 0x9d4168472d8f1a 0x1dce06a88e88e9b 0x67a3c8c23504b5)))) (q (q (q (w 0x14523cdc227000a 0x1452250c49f0942 0x89412f45858b0a 0x6440bb47eb81aa) (w 0xcbc24347f9801a 0x27a3ffc36b05f2 0x182426848039092 0x1dcc00844d1896a)) (q (w 0xaa429c822a8ee7 0x201625f85648457 0x20562b2823904b5 0x1c00680110bf9) (w 0x3540a045fd8f76 0x1dac319885c8f77 0xd5c3b746338012 0x113c3b243578a26))) (q (q (w 0x108441c857e8ed7 0xe341c58168902f 0xac60ff82b09037 0xb02417c0d304b5) (w 0x440be4835835e 0x20e624e8007001a 0x5da41dc21b0cc1 0xf3c2a8483f8022)) (q (w 0xad410d82989087 0x214e24884b8856b 0xfe442e832111b1 0xc9c2b4485787ea) (w 0xb0446443278652 0x218606c825a8653 0x96c12e81991075 0x3ae075841e90d3))))) (q (q (q (q (w 0x2f42b4486b8996 0x844125486d8aca 0x35406d868c90ef 0x3400386008d1b) (w 0xb42441c7b90022 0x13f430048898406 0x1efa36dc6db113b 0x43dfc4ff09fa)) (q (w 0x22a607d86bc914b 0x2292455c139101e 0x25a2456c565097e 0x13f433748c1897e) (w 0x152c44181ff1187 0xb440ff8889115a 0xaf446188829113 0x1592456c8890572))) (q (q (w 0x22b444484cb0b06 0x1e0c198879e9113 0x22a608488a88f07 0x19ba456c2cf0a29) (w 0x2224143828509d6 0xa14275888309fa 0x1252461c889050e 0x13fc3da48d989fe)) (q (w 0xa1446c80070f6b 0x3246dc889050e 0xa1414388db0f6a 0x1ed400848db9112) (w 0x2224143828511b6 0xa1c41c827f1182 0xa143378889050a 0x1a82143c889050e)))) (q (q (q (w 0x12fc3df466f89fe 0xa1c0ff85150d43 0x1f12143c0011186 0x25a43df47b589fe) (w 0x220a3e2c0010922 0x43e2827509fa 0x230e27e87a68f8b 0x1f140d684b50f7d)) (q (w 0x1c523e2c4910002 0x1aaa38ac0030012 0x1e0246dc1010212 0x3f435948e389f6) (w 0x1b2405d874491d3 0x13ac3e248ed8d26 0xb423e2c56b115a 0x31a2c2c7c50b0a))) (q (q (w 0x1a8c3cb805d080e 0x54c0b283050da6 0x1a0c3e687850966 0x140427e87bf0f96) (w 0x8142b58491050e 0x446185850002 0x1e123e2c8870ada 0x14043df87971342)) (q (w 0x1a8c206890b0742 0x1b0422881010296 0xa1c27e87cb0f9a 0x1f14000856b0922) (w 0x15bc0008873028e 0x22b6000856d1186 0x16f2479c05d101d 0x1e5c09c84011006)))))))) (q (q (q (q (q (q (q (w 0x2684084805d05f2 0x1e1434186d30966 0x81428084fd0f7e 0x23de27e87ca9007) (w 0x200c47dc4fd0f99 0x230c439849111ee 0x16143e28001115a 0xa1c2b7856d0ad6)) (q (w 0x1f161c685188b0b 0x154a401c0c50499 0x794126455387aa 0x16f42f0882b0526) (w 0x175432441e58b76 0x12f61168217097a 0x158e251849f0ac5 0x7d60fa81f70ec1))) (q (q (w 0x14040fbc4fd0f09 0xabc22a88168bab 0x205e0c588e08c93 0x4e2120c241087d) (w 0x17436648ad80ba 0x240e22b85f891c3 0x17fa155c2ab0559 0x240a156c45908ae)) (q (w 0x56c35d490388b2 0x24462278482921f 0xb92323c6470bd5 0xce41b549178672) (w 0x162248fc0651237 0x10a42b34921820a 0x170e2e186369247 0x10fa31bc0fb0d75)))) (q (q (q (w 0x1eba26dc58109b6 0xe4a494c44f0b62 0xdec48844e389c6 0x6c18b85f486f7) (w 0xd1401c83c900fe 0x4dc24084830afe 0x197409581290272 0x177c2da85990c56)) (q (w 0x3ec22d82910bc6 0x113c2dc401b8552 0x177c45940398212 0xd441b5407f8bd2) (w 0x1fd412443178fb2 0x1e5a1a2c1930976 0x16d6388835189fa 0x24822dcc2050f89))) (q (q (w 0x65410741038206 0x6560dc81bd032e 0x12320cbc5490fd1 0xe2c28c41bd87f6) (w 0x136e26d8292841f 0x145c28c84ed12d9 0x13b41c8839489db 0xe560df828e8723)) (q (w 0xa4c14780890451 0x1c2c11c870c8453 0x8d411d825889db 0x1976031880e8bbf) (w 0x16c622785b111e5 0xd1c01d81d10099 0xa4c2c080b5016e 0x166c42a89050256))))) (q (q (q (q (w 0x18bc31385c10b6e 0x1ac2026c0fb0552 0x174c10c40b784ca 0x1f5422787a883a3) (w 0xb242bc85588ba7 0x13e430047118c9a 0x16bc0864495892a 0xb641f4410d8b1a)) (q (w 0x2240e842d585aa 0x7ec166408982e6 0x314309892683a3 0x163602e882489f3) (w 0x7560ed81d51045 0x1a122c6c1f30b19 0x16be34b867b06e6 0x1fea342c3a10841))) (q (q (w 0xdd43c0469781fa 0x1fd62408485089e 0x15941e9832b085d 0xd3c34847fb8ace) (w 0x231c34a434f914e 0x6ac4b44691914e 0x1bec228803e904b 0x231e3e586c10eea)) (q (w 0x1a5a488c2f9013d 0x13dc3c3469788a2 0x5dc12c47878a02 0x1a24227867e9243) (w 0xa4c0ef82ca9267 0x16ec3e085e10bd2 0x24f60cc871c926b 0x203c0f181e70809)))) (q (q (q (w 0x10161518109126a 0x125e24d84970aad 0x15a224dc4fd0d05 0xb74259493f897e) (w 0x2104401494185c6 0x7844164943859a 0x20ec492482d8b7a 0x1e9c20088c69077)) (q (w 0x1409248c78f9a 0x6bc38e41258006 0x24860bd8920928b 0x11342f9860706f9) (w 0xf9c24083c10626 0x189424b82d507ca 0x16f43e087e11092 0x42420087af0ffa))) (q (q (w 0x2de05b86c285ab 0xdf63e7844f0f4d 0x24e21e0c5470ac9 0x76c28a4497837e) (w 0x181e0ab86c08be7 0x1f3c3e482870f99 0x1b4c47986829273 0x23cc33d49498e9e)) (q (w 0x18c455467b8d96 0x252e3a387810d9e 0x1ea24abc1ff1071 0x1f343ea86c3086a) (w 0x12244a546c38ea6 0x34c058882e92b3 0x61c0c582088163 0x1d0c03186c892bb)))))) (q (q (q (q (q (w 0x25664ac86b292bf 0x18dc3a249619156 0x25264a487a68c6f 0x1e5a1bdc37b0cf9) (w 0x7fc1684963918e 0x20c1e184bc92cb 0x18fc210846d0afe 0x178442f88550252)) (q (w 0x17424485bb0b66 0x197434543c38552 0x108634c869d0d26 0x4400680070de5) (w 0xb44102816888db 0x1a64206878a897b 0x11b63d1846c8c7f 0x1974345c40d0ea5))) (q (q (w 0x1086374863f0842 0xdd4343840d0cd1 0x1e8e24084830c7e 0x259e09d805d0ce9) (w 0x25a6354840d0fa9 0x2566364895f12b1 0x4ea345c68b0d25 0x257e05d815b00be)) (q (w 0x3fe34c80ff1131 0x42447988990cd1 0x1a6447689668d33 0x113c396469987ba) (w 0x132396c4850902 0x197435c878d0dd6 0x25a2375c62f0b82 0x1e72476c7a3089e)))) (q (q (q (w 0x1cb24b3c6a90806 0x22b4366472d91da 0x13f44b146cd8cfa 0x206e40d8516915b) (w 0x6ac0d9891901d5 0x1a92476c27b030e 0x1204241863f06e6 0xc9c45b437388f6)) (q (w 0xf542bd842f09c2 0x12fc40285690a6e 0x1b2c4af80fe864f 0x18bc2e0850101d2) (w 0x153e2a7866081ff 0x17423c82f9011d 0x12443df808f8d06 0x1b022bdc15b09fa))) (q (q (w 0xdc4260857b09fa 0x15ee2b8845b0baa 0x2204352c38d0d05 0x15c02e836d09fa) (w 0x2ec391813b05f2 0x1304242862f0b82 0x12022bdc5d50af6 0xdb207fc57b01fe)) (q (w 0xf9c17c88810d4a 0x1204312860d09fa 0x2ec09d805700ba 0x15ec240862f0b82) (w 0x1e3207fc4c101fe 0x13f43e7457b8a02 0x11b207fc0ff0d4b 0x1e02365c2bb056e))))) (q (q (q (q (w 0x230a391c7431252 0x1fca45bc0ff089e 0x1c8a3f9c05f0b5e 0x100c07f857b0a02) (w 0x197c19348c38176 0x13f4440837d0f9e 0x1efc193c3dd08f6 0x100c074856b01fe)) (q (w 0x3a4193465f84fe 0xc9e20180ff04fe 0x1e943e188b70c21 0x100c07f80bb0f8e) (w 0xc9e32f832709fe 0x9fc19388891101 0x1d3c2d882d4864f 0x13dc3e787a70f9a))) (q (q (w 0x3fc461835b09fa 0x3fe19380bb0806 0x1a6433f465f8ad6 0x17417c836d071a) (w 0x183409d83e700ae 0x1a6631786250b82 0x1eba3d2c56d01fd 0x1e243e1c0771096)) (q (w 0x1e9428087430f02 0x1e0632f80bb0806 0x1d3c047807305a9 0x12443df87a70f9a) (w 0x1a6424284fd06e2 0x2ec20180e90a06 0x1e04440856d06b6 0x3fe193865f01fe)))) (q (q (q (w 0x15d407f42d58ae6 0x1f2c1be8610864f 0xb5419384fd0f4e 0x3fc2b780bb0806) (w 0xb4415d86ba81ff 0x1e4c3a281ff0036 0x16fc3ce86ed0ed2 0xfe401684de85ab)) (q (w 0x8040b4402d84ba 0x6140c382c705a2 0x217c38987968403 0x424227865d0b76) (w 0x1e3c3ce87450efe 0x159420d84cc858f 0x252a193c27f12a6 0x18bc2e089590f5e))) (q (q (w 0xb440eb81308837 0x106c1b941d78576 0x252a20dc47b0d5e 0x170430b8961026a) (w 0x106c1b9862f0c4a 0x1ba209ac47b0d5e 0x1f0431284850e5a 0x56c02f85af0272)) (q (w 0x23aa20dc13101f2 0x1ba43fa45af865e 0x1e8c39689330f56 0x189448686c28c23) (w 0x1abc2dd87c10bc2 0x424485465d88f6 0x197421089591296 0x1086074847b0d5e))))))) (q (q (q (q (q (w 0x113c084840d1215 0x11b4381866d0bfa 0x17c3f8861088db 0x1e3431f87228bfb) (w 0x1a660ad85fc8cbf 0x254a374c25b0166 0x14a629485330d6e 0x1ade2b284ad0a69)) (q (w 0x15761f8855d0965 0x15741f684af083d 0x96c2b086b70a4e 0xfb425c455d8a52) (w 0x12bc1fc46b784ae 0x159435b825d0e27 0x1574298852b12a6 0x18c4b0455d8a52))) (q (q (w 0x1ba4059865d0cbe 0x4ea35bc0e904b6 0x197c0ad80630cba 0x3a405980638bfa) (w 0x7fc2f982d08cbf 0xaec029841a8be7 0x252c02e86ea8837 0x1ba616c896112b2)) (q (w 0x1abc09a865d06e6 0xf4c33085f30836 0x12bc21b82f507ae 0xfe41fa88590602) (w 0x14cc1d1865f04ba 0x157435b821f044a 0x15c416380e908f6 0xfbc25c413581fe)))) (q (q (q (w 0x12bc40c437384aa 0x7fc21b82f707ee 0x1e1c20dc18d118a 0x14bc236837304be) (w 0x11ec170839d0756 0x3fc2b882c701d2 0xdce09a827f04ea 0x14d2031c0e900c5)) (q (w 0x12c421b865f87aa 0x97c1fc83f50602 0xb1c074847b06e6 0x9fc03180b301fe) (w 0x1842180c571026a 0x56c07c805f0fde 0xdce15d80530262 0x197421086e90901))) (q (q (w 0xf4c33083730d5e 0x127c42c83fb07ae 0x12d41d183f5086e 0x14c429982510c12) (w 0x18c0598301044a 0x11ec09a827504fe 0x3fc2b882c701d2 0x1db43758740826b)) (q (w 0x1204039839105a6 0xb4415d86af02d2 0xc9c0ff83fb0822 0x87c295854f12a6) (w 0x155413f887d124a 0x15c416380e908f6 0xb2128c13501fe 0x249429980630166))))) (q (q (q (q (w 0x4d407f8571058e 0x21fc3c342d384a2 0x235c1d58437059e 0x11ec12f88e70e2a) (w 0x4d407f82c701d2 0x94416980630166 0xb6437543018ae2 0x1abc21089591296)) (q (w 0x76c31781310b82 0x21ec242807303ba 0x18e40ff83710732 0xf4c330878708f6) (w 0x10dc17a82f307ae 0x137c18183fb024a 0xc0429983f907ea 0xb4c13a80630166))) (q (q (w 0x3a423d813504a2 0x18e07f8571058e 0x2cc2ae86990401 0x9ec23d819904ba) (w 0x6bc2968564824b 0x4d612d825d005a 0x1fcc0eec203070d 0xc8c18783f107f6)) (q (w 0x4d405980e10a52 0x9ec23d820102b6 0x56c1004135824a 0x96c299802c84a3) (w 0x4d412885fd0166 0xb1c031827b024a 0x15c407f80e908f6 0x102420583a6805b)))) (q (q (w 0x125c21e84810116 0xcfc2f0885f0c4a 0x23ac01c85bb0f82 0x18e084844f0f5e) (w 0x1e640ad862b06f5 0x125c16a86bb0bc6 0x96c105821f0036 0x1d143cb80630166)) (w 0x1e7437687690f26 0x45c51b0f1e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,46),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(13,2535548817783202240660741470543901),(15,846849518089030855946956030024),(16,109413823348873),(18,127008760782983),(22,343045005335332217419932153583228112068633),(23,1121523315976560841),(28,37782510941179011878084630),(31,156547503123621811077211596800599509188642),(33,68916852369334729495330955),(35,100067437764751),(38,58654720843010786032086032033536745488),(42,1121530463137489065),(45,2066283061724846432270),(47,927828394320977935),(49,1393951761447932819056810514858050677622644758),(51,932325396946477102),(59,12618090910408166268950),(63,11843327642267988451354),(66,1585333595798167632),(67,596757225045801650684908077250),(68,282270278373146871828672757766),(69,188590986242171921623703078186524175572496240682983449),(71,2576043720254110241646692597205146464665460761),(72,74962256293719262833090758),(76,8043712772873949134986),(79,12618090910408166268998),(80,85837127803408787347546131),(83,37783396492985339442855992),(84,1121528813870399686),(85,27808651550416138681237526),(88,534855084556336815274632355976),(91,9150404801458388541468),(94,1135041812513890484),(99,34759975017706601956188174),(100,1135040712935071945),(104,4464634536726975152184),(107,1040455772629557383),(117,623997044361371742119478616244),(123,119861331747017),(127,477900169350012179683788185625),(129,117570471193471488694116358),(133,1121523863249158325),(134,1825580289944514897476308764278790),(137,1044962121035997319),(141,8080547694432385982598),(158,27808651491856696255627278),(184,10994736874783114616842),(186,194620672491619),(187,873790146729820294),(188,11544125578),(189,873796743799586950),(190,124804368777350),(191,14905419600110310195234),(192,873791246241448070),(193,873797843311214726),(200,107214464712872),(202,2028404386284037923464322595741730),(203,626472924550663518751311913154),(206,1040455772025569414),(207,126455112851590),(208,126456052375686),(212,93696068076206599713513494),(216,37783174906860530037088278),(218,1121528813870252208),(219,131957033476281),(221,10588976081698453446681),(222,123709823778905),(224,1094475876803010707),(225,13282160193960348811304),(226,12483657899),(227,1089988771796639890),(232,1441187618644893713),(233,8744666513181148037259),(234,1121528813870096557),(235,66498041350774506225090708),(238,1135044011469840553),(242,710595718614070529746301829142),(250,1080969473349263407),(251,13825065007),(254,1026942225639678146),(256,5111721875595354611154390537699480),(263,1085495068646301872),(266,1288077325875011598),(267,11289920813158069854226),(268,11289920815357093109778),(275,1089973376486105234),(276,52174511276858908223245567086349860904),(277,37783396492990288788676637),(281,8929061901822569136274),(283,8265123215508995563547),(287,12765561280206010277917),(288,27808651491857247890653210),(291,1089990971155439762),(292,11437499272096421175334),(296,5111721875595354611154390537666705),(309,1085491219146563655),(311,972895730972352647),(315,1040450275608486035),(323,139104932995265),(330,11585037204685372932122),(338,100066833784975),(341,123617277192009961460531234),(342,123315045737123898500644930),(344,9187564022332975931565),(346,6899906541816393212058),(351,8523364151436311453843),(352,8929075413172348158118),(353,37782510941183410327478320),(362,2810221962777334153381595411492178265740034079),(363,262466865186225991416331452422),(365,1884387),(370,116009685147786),(371,14794739153262386675778),(372,9298244507668705976521),(374,1135039611141693582),(381,972895730904776839),(389,1040450275608289415),(390,70126220951341723301773506),(392,69521130771167260737863874),(394,13825916982),(395,72543814313632103021019278),(402,188572754444368),(403,616567892894588970784754426024),(404,616567286697478037365551661222),(409,68917073721256414755258518),(411,1013428126947156118),(413,5111766449597903710057007028584586),(414,119860459298954),(418,576930535424586147048366473271),(423,1116992773347090489),(424,14362001455),(425,1135039612819210412),(426,1441187618846277661),(427,1135039612819472525),(435,14020088505352482938909),(446,1135026959979126877),(449,8412670175645416308881),(450,8412728724089973891266),(451,1135044011469701289),(455,8412683685340961161351),(457,8892357587952331268290),(458,11585037196439035723823),(459,8892344068353730928655),(465,1040449725516931207),(466,37782916774043986845720624),(470,68916704768357243050016915),(476,981902380739747986),(477,1089990970954113170),(478,1089990970819895442),(479,136355079839911),(480,1121529913448792245),(481,170161123746613011926532778396934891323409),(505,117269494144196338226946082),(514,4612095881731566329887),(522,1490998),(525,22655962932883880441865863589815444796818695848086),(526,8412692696941886718105),(527,1121523865061171383),(530,9187564043225844465858),(531,8412728726838417309849),(533,9187505488733100589209),(534,16107618358),(536,1117015867454570648),(538,94905289007702009469853725),(553,76171514199764864455123152),(558,2515266406971510306941989988876316),(562,981904030141407378),(563,8412710713539151020189),(564,616566985867709923647262564412),(565,69521130771167260804972683),(566,343045836346201165261828255470592465297433),(568,12214255663),(569,8265136760400859725980),(570,1135030266232520860),(571,14020088509751536091179),(572,3247018808625449869326),(575,119861331779735),(579,27506309415048039130251290),(580,1288079523287638030),(581,132506990542953),(583,1621353595046060072),(584,1982691),(585,80273610948709),(586,126453636219014),(587,94904624852840169098043423),(589,9664061456),(592,16175112368),(596,13651113095330674655303),(597,309519165923766777377276010522),(606,596754805902741702082668232856),(608,10603585566),(611,7969961822627082592394),(614,1080992019110232232),(615,9150634525731381903510),(616,9150666051479267508390),(617,571996609764109550677930729494),(618,873796744135131270),(620,8523422700980246069390),(621,63145348290970494991996903881989120026),(622,1094493471136735379),(623,8486470663288824971398),(625,616567590700032066023480500418),(626,1135039612819472587),(627,13429734148749316948012),(630,5111783787408652626005323712716967),(631,138554573168812),(632,1040450824827379878),(634,1966310),(636,3209985700644520189978),(644,113650833504979999760326712),(655,9187564043225576104141),(656,1040455773166624934),(657,623996742093014362358575358152),(669,13872496542212319518776),(670,981902930159935638),(671,8523413693780991590534),(672,2515308503280075497729613917339700),(673,1139547611231748312),(678,73148498426729117535846543),(679,6789212565475876470904),(680,1135041812513849524),(681,1135043461982658745),(686,75264598429080213343633591),(688,1121502422369714342),(689,16711983320),(701,138552290541615),(706,139104396050625),(708,14351864145614343323654),(709,8486466158039661658246),(710,2398346971400487747601),(711,14315123789751604543522),(712,14942159955973048975366),(713,125908511481958),(714,4612172457219889520669),(715,8966158076145831698639),(716,3514655),(717,3547451),(718,1292583676697788442),(719,5030636812392518036413970671386770),(720,3547409),(724,3449113),(725,3514649),(726,3547417),(727,7489792475123534782486),(728,309514329630174494103362068497),(729,3416349),(730,1753174),(731,3547421),(732,1085495067438227601),(735,963869287847886934),(736,3547423),(737,2271899778577775211286597128749090),(738,4612208489316651565116),(739,3187015),(740,1139547611231617208),(741,3350827),(742,3383599),(743,3186995),(745,9298276025712023183453),(746,1687599),(747,3383607),(748,3209985700644520189966),(750,3547447),(751,103916131229862),(752,3416379),(754,13872496542762679066649),(755,1080944184179867760),(760,3547457),(761,1085495066498629805),(762,2028448957264014187361744988487686),(763,3285357),(764,14942313105852063088706),(765,702641815480746012),(767,15052993570294320398402),(768,80273610948714),(769,9039931532844889342146),(770,2810167),(771,106113140604956),(773,1085473625619234989),(774,3383639),(776,871585959134110393705593700449),(777,1292563883072307222),(779,3383643),(780,2842911),(781,1044962121573064870),(782,3514715),(784,8929264583050610270409),(785,128107534688406),(789,3514721),(790,11806479192865622056977),(793,7195054434899507363926),(795,7896044218846057586715),(797,2271899778577775247328590166507564),(799,9150512885652569923662),(800,3383667),(801,3416435),(803,1445724207648178236),(804,37783211917454912755327005),(805,963870386017198219),(807,7158165463547197513866),(808,1121528813870399654),(809,132502963167313),(812,1040445877024710791),(813,824256598411174023),(814,5821675552989273677609855581806617),(815,8966135552649935339698),(816,1026919683100868776),(819,864792845160382608),(822,837768498281513018),(823,126454038126616),(824,626467483757213892971438072002),(828,1441187618846343197),(829,708163967980767366316370124847),(834,104576695600647841765384221),(837,9150422813660022513722),(838,6752224486891466080280),(839,995415378779332754),(840,1116998270905163831),(843,3579078226246335963158),(845,1117015867252736089),(847,1117015863091470423),(848,136905372803119),(850,16912449583),(851,6752183951195412414550),(854,4888575730483018485642105547358234),(855,1135030266030686301),(865,777502516148421481818412220463),(867,1294366),(869,8043649714780571410522),(870,86446092020557445413068826),(876,9150593986187641815192),(877,9799024774),(879,819735405792378934),(881,837749804301860922),(883,864771402066083904),(887,14315123807345938333762),(889,981864992377716826),(890,10551947485560401289245),(891,64080595611984007657504902),(892,8523377664984039940300),(894,7932924197847889428614),(895,75264155684704447117074579),(896,981899081869263046),(897,1135006073687965820),(898,4543804502870635753196970512089228),(899,510089935692478518174243963014),(901,9187577558973266985127),(902,5111783787408652626005323712725159),(904,1020159311048953521966351392824),(905,8597223188074167853206),(907,1117024664621293736),(908,1008889886528970839),(909,564559297457987292910505312390),(910,8929061902373466046630),(911,8929264565456209174663),(917,9150593984536427307062),(919,2892119),(934,869298094457921712),(939,1040449725382910154),(940,7084265876919165763648),(949,9298023757610624966720),(951,1135039612819472588),(952,1012721393541574235948121702410),(953,68915560944106289157628051),(957,9187573055923462799573),(958,1134987379708313724),(961,8265123242997524987979),(963,16107814959),(968,851281496925184150),(970,1022417731398590602),(973,73148498426727470214742183),(983,1288079525166702614),(986,136354877866031),(989,824246153319178382),(990,3579082729848245289008),(991,1884207),(992,3383583),(993,34759975017706603835285526),(994,1085495067438088337),(1003,113813010628689),(1004,113813011112078),(1005,2629919),(1006,157784281153584),(1007,2398328957551734079502),(1008,3449209),(1009,3088705),(1010,9150593986187708997784),(1011,3247018815222519611406),(1012,8892357580805304344770),(1013,1094475325906346131),(1014,4464634536726706651192),(1019,3579064711049407315982),(1020,68915413320611904489668742),(1021,75264635291046463315312792),(1022,3579064711049407315990),(1023,4219253764885110406635521900691482),(1024,74962256293719262832951494),(1025,11437373169657520111647),(1026,1121530463808970936),(1027,68916778559838786648817806),(1028,68916594069877852527411339),(1029,113808983547975),(1030,10551947485560669921311),(1031,1288079525166702606),(1032,104576695564619044209549341),(1033,968374535870169230),(1034,9187523484988258820246),(1035,1116998273120706712),(1036,132506722082992),(1037,72846488427326089177825432),(1038,1288059732078305294),(1039,2629947),(1040,914317595439652998),(1041,1121528814205984944),(1042,8560329705972183736487),(1043,4612172460518827057181),(1044,2892097),(1045,3449143),(1046,10588683330128273858582),(1047,968375087236792473),(1048,1878069771875745884),(1049,3579082731499056414794),(1050,73148609120704910645952681),(1051,2580767),(1052,124806650757288),(1053,69521647185413086771511464),(1054,1085491219147604166),(1055,564559297457987292910505246854),(1056,2629943),(1057,1135041812513841332),(1058,2066283061724846440470),(1059,1292563883072208918),(1060,3449175),(1061,2810143),(1062,3247018808627060531226),(1063,3088727),(1064,1085494518957400233),(1065,133056410730662),(1066,3416445),(1067,8412710711340798935190),(1068,7932924192900087103622),(1069,1085485721589465289),(1070,14430003350),(1071,3416411),(1072,968375087236792467),(1073,1040449725382910094),(1074,7674777888648294695046),(1075,1035945575462789254),(1076,69823878640316744065187990),(1077,5111783787408689352836095596200105),(1078,9298280542513306992820),(1079,8929206035155875692742),(1080,1134992872366907451),(1081,12482723887),(1082,1523770),(1083,11437499272096421175318),(1084,13825998912),(1085,74962293209726508034556072),(1086,16711983288),(1087,132505715417264),(1088,240),(1089,98967590600810),(1090,15033172015),(1091,1835104),(1093,1080987070167130256),(1094,13872514559911175847992),(1095,1040445877024571527),(1096,94905289007684416478355482),(1097,1441187618644942865),(1098,4612208486566060326968),(1099,138554371571884),(1100,1288077324264357913),(1101,2028404384168011861222355525255174),(1102,80273610948655),(1103,1116998267818156087),(1104,936862532081139847),(1105,13651153631026661179442),(1106,230),(1107,1116976274834137143),(1108,981870484633411611),(1109,10552519480646496935950),(1110,5030636810578981467270430677647407),(1111,1441218405574565936),(1112,2398346976349900914710),(1113,11585073225236054728730),(1114,1103514963975757970),(1116,132506722107501),(1117,132506722107441),(1118,1085491220020134095),(1119,123709823844559),(1120,9187564043226314096808),(1122,1085494518957662409),(1123,5030636810576841419777899001208910),(1124,1121502422705299632),(1125,1013428127551529110),(1126,8486326530505945825414),(1127,1040449725315760270),(1128,114363102093451),(1129,8412728729038447247554),(1130,7084252354570109820987),(1132,1035908187906162735),(1133,711654509138894875),(1134,8412728726839155589314),(1135,968389382498336903),(1136,7895918079570966880271),(1137,119860592730202),(1138,75264635363109006095352008),(1139,1035928531555762310),(1140,6862891406993494630427),(1141,3394610777814538117142),(1142,76171513983567890065268905),(1143,127007620407462),(1144,1292566082363932698),(1145,10551947470166701629457),(1146,1693488158186733656),(1147,16241279023),(1148,3579064714900986707990),(1149,16643981359),(1150,132505110650929),(1151,113647919311233919278841905),(1152,931027632500442595834974445593),(1153,122408351372412926619615298),(1154,1288061931101593622),(1155,1040449725517127830),(1156,7674777888648898789520),(1157,3579082731499056414746),(1159,963876432860856348),(1160,12618469225971206258775),(1161,68009973379528992255787142),(1162,8301746486032659988614),(1163,8080624277619236724887),(1165,986402681496125579),(1166,3579082725447916797966),(1167,986402681496150155),(1168,7158165463545855164550),(1169,1121530462734844057),(1170,1035929081647349928),(1171,1288077325875011610),(1173,869295345343209638),(1174,950360688727310483),(1175,1121523315976634537),(1176,1121523315976364201),(1177,9298140877039728304144),(1178,10588723865274370351130),(1179,1121530463808970968),(1180,869262905857409130),(1181,132506990485680),(1182,73148535320217816925634729),(1183,1121528813870317752),(1184,15571148995),(1185,26296534905579585715617823),(1186,73148609107194111763841193),(1187,4464580488581832179760),(1188,86446239720618525130047535),(1190,193528073035864),(1191,1040450275608510671),(1192,1121528814205984976),(1193,1121530462130938039),(1194,72846488431799447537066040),(1195,8892353066758370107560),(1197,127000640020519),(1198,131953543487632),(1202,1085473625686343853),(1203,9298122867041077305433),(1204,9298275989428407902297),(1207,9187505488733838868674),(1210,623997044361412295409798979800),(1211,76171514204260216671240372),(1212,1441220604597854264),(1214,1441220604597854256),(1215,1139547610493149365),(1217,842273746773524627),(1218,1121529912375042229),(1224,616566985867709923647262564411),(1225,1135039612752437449),(1228,1288059732078313497),(1229,1121530462130856089),(1232,1044962122311327951)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577738,get4 s2577738 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577738 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19fc33a84970d05 0x76c40d412580ba 0xc9c0ff88c90576 0x249410f86610a56) (w 0x90a09ac87d0aba 0xb8c29387e9015a 0xadc16885111342 0x144441c89a0815b)) (q (w 0xe4336424383fe 0xb4415d86cb0e06 0x2b61b880ad0486 0xdbc33f85af0ce9) (w 0x197409d805700ba 0x165a121c47b0d5e 0x1c5c44589a10fca 0x24242c98243015a))) (q (q (w 0x249412c84a5060a 0x15c404580e908f6 0x1efa056c02d01fe 0xb1e12b85310a42) (w 0x3fc0458135015a 0x2cc0748571005a 0x1d5c1a68516815b 0xe3410281358df2)) (q (w 0xb6615b87f885a7 0xb1c49282d31101 0x15c4016808b015a 0x14cc48340ad81fe) (w 0x67c29988de858f 0xb8e12d825d058e 0xb8a180c09107ed 0x15c407f808b015a)))) (q (q (q (w 0x18c3cb408b805a 0x1e3c3ce87930e8a 0x1ff407c8130815b 0xf4c1b882bb00a6) (w 0x10dc432824307ae 0xfec0db84f105a6 0x14bc0be8839129e 0x11ec1828521096e)) (q (w 0x95413f827501d2 0x2b406c80e10116 0x146c2b8802d0166 0x6343f441b781fe) (w 0xb841ce83ab08da 0x14e02981308487 0x243a0dbc1b70f7d 0x16c4240867d009a))) (q (q (w 0x1da43a2869b089e 0x11ec3c7879d0dda 0x242412f404d81d2 0xb1c18282d30486) (w 0x90c48442c7920e 0x97c47388df060e 0x166c09281388487 0x74c31780f90b82)) (q (w 0xd941b1887b090a 0x19843b781ff06e2 0x216421b82f505e6 0xfe41fa88df07f6) (w 0x90c10582250a66 0x32416384cf0b72 0x6dc01680e908f6 0x22c13a827f009a))))) (q (q (q (q (w 0xfda026c0ff0ae2 0x8601a8021065a 0x84032804f00f9 0x134440402190b2) (w 0x1360ee8880806b 0x1b8c3be80630de5 0x1a22027c4930c02 0x17433f86750072)) (q (w 0x121431785c10276 0xdc41b183f107f6 0xfec4a640638a46 0x1d1a03ec3f110ca) (w 0xdf41ca8755089e 0x12042c089688117 0xd9428b84e10116 0x178442a862500fa))) (q (q (w 0x15c09d85bb0f82 0x82c29980630092 0x4b40d784c31256 0xb441a9829b025e) (w 0x8040c482030192 0x71423d827b04a2 0x42433a4049830a 0x4ec09b805d0cfe)) (q (w 0x13c024888080c7 0x2b407080d9009a 0x15c428d80ff0166 0xb60748035005a) (w 0x6bc0d583531101 0x9ec0c2802d04ba 0x1d32016c573006a 0x62c1048169056e)))) (q (q (q (w 0x2a41f6841e806b 0xfac0214049897e 0xbac2a8817712a6 0x219401a839b1116) (w 0x3ec25540438052 0x179c30085fb08b6 0x233a026c6e30efa 0x56c026833900ca)) (q (w 0x218402483050086 0x15dc2ea802f06a2 0x158449280290922 0xb407f80e908f6) (w 0x1efa021c27f10fa 0xd441f680498972 0x89c11c89530922 0x3fc021809304ae))) (q (q (w 0x140431f4043805a 0xaec16c404d81d2 0x144428682d11036 0xc144d0859310ca) (w 0x3fc074835101b2 0x1294014802d0922 0x225c19a8368809f 0x145c16884af03b6)) (q (w 0x13c1c682050b72 0x220401685770baa 0xd4203ec259124a 0x1efc248808b8a42) (w 0xb407f85d5015b 0x1f3203ec07d04aa 0xdd424d40f989e6 0x18940fb804d090a)))))) (q (q (q (q (q (w 0x2cc02f813b0f82 0x49608b8446809b 0x3fc10280ad0099 0x89c12b85df0e9a) (w 0x1f4440802d0126 0xf642a840438086 0x26c0eb83f90ff6 0x89c2578097011a)) (q (w 0xd40b480eb0a9e 0x96c43e84ed0aaa 0x3aa01ac27f04ba 0xd62026c27f102a) (w 0x8d427788c900f6 0x89c35380510316 0x26c222844312de 0x96c42e83f907ee))) (q (q (w 0x12bc1a8857704fe 0x1a8427680350336 0x21f412d825d009a 0x268201ac47b04fe) (w 0x1a9c19c87570a22 0x15341c740518336 0x1d341a88051033e 0x12440c78235043a)) (q (w 0xed4483819e80a3 0x14411382d5000a 0x96c105825d0aee 0x3fc01680430baa) (w 0xfdc1e587e880f7 0x241c18285931212 0xcea03ec85d094a 0x111a046c4910a42)))) (q (q (q (w 0x14642bb809386c6 0x7fc04684df099e 0xf4c17a82f30cc2 0xfe41fa8321086e) (w 0x1400580970136 0x1752046c23304be 0xed401040ad80fa 0x1754441838d120e)) (q (w 0x15dc056820509fa 0x3a413a808d0336 0x1ec1a887bf08f6 0x3fc0168043006a) (w 0x164c180402181d2 0x844404035860a 0x188448b87568043 0x2444008717129e))) (q (q (w 0x129418285931342 0x129401a404389a2 0x1ee0c3893c806b 0x61c38e81af06a5) (w 0x9ec101802d030a 0xb403d84f50042 0x13a010c02104f6 0x25942df404f84aa)) (q (w 0x97410d829700fa 0x13c03e409184b6 0x17543cb852105a6 0x3fc248857509fa) (w 0x20ea027c021005a 0x2b613f887d0562 0x13e440804f0f7d 0x1334177832b12ed))))) (q (q (q (q (w 0x9fc492821b01d6 0x61c0cc82c081d7 0x4b613d820305a2 0x4be13d818710d5) (w 0x5a42ea88350f89 0x11ec10182d10566 0xca20b4c27b030e 0x6260c388ed0e1a)) (q (w 0x8402781691101 0xfda010c0e9005a 0xaf44b2402d860a 0x112447a8586809f) (w 0x1f043f086250902 0x56c28780630b7a 0x15b423d84bd05a2 0x20fa0b4c5850976))) (q (q (w 0x62e0068191000e 0x23ec0b482b90582 0x127c0968287009e 0x22c2ea41698b0a) (w 0x1244059816904aa 0xb4c03e408b8ad6 0x17541a8807d8a42 0x15ac248856d0116)) (q (w 0x161c28785848117 0x5a615c874d0472 0x3fc010808b0f7d 0x22e010856f01d2) (w 0x1034074c28711f5 0x10da010c0210116 0x22e1fa83f90642 0x233c07fc2df100d)))) (q (q (q (w 0x84440418f860a 0x6ac2c188c88043 0x71613f855c836f 0x61410184c306a5) (w 0x8601084c0830b 0x2b20e9c9090a41 0x13f435140ad825e 0x16c40b08682825f)) (q (w 0x1a8c3a787cf0f4e 0x75e01084fd0ae2 0xdba0edc6370d99 0x3cc02640ff81fe) (w 0x1b02079c4bf083e 0x1d3c3e587cd0456 0x55c0eec4fd0d4a 0x75c010812f01e6))) (q (q (w 0x12fc20f41d79102 0x20bc29983f483ef 0x100447d41ff81a6 0x8409781ff06a2) (w 0x7fe0eb83fb03ee 0x2c2100c021025d 0x23141fa80330752 0x2242019c0d30616)) (q (w 0x18dc3a285bb0bc2 0x76c3cb86bb0f3a 0x55c01988fb0802 0x12442bb820102c2) (w 0xfec0fb81ff00f6 0x1c72019c88103ae 0x1efa03dc9250f36 0x4ba019c4c10066))))))) (q (q (q (q (q (q (w 0x86010803304fa 0x55c10040338ad6 0x24143d786bc8163 0x84074888083af) (w 0x1e5c069807c81d3 0x140427e85d5118e 0x155410080b10ada 0x8424884a501d2)) (q (w 0x863df88810066 0x22042b980f311f5 0x82019c0210402 0x624075407d8ae6) (w 0x8413e887d015a 0xcc100807d0f6a 0x4b406980908067 0x1754463879702c2))) (q (q (w 0x15d428084fd1102 0x155401081570ae6 0x1294100827d0066 0x6640d984b48067) (w 0x15bc01987be80fb 0x151421740218042 0x7dc40281c51326 0x198417a808a8067)) (q (w 0x37c12d821f0a66 0x17cc29987128123 0x37c048825b04ba 0x2c60a380208123) (w 0x77c018837900e9 0x7241a3863b03ce 0x4ac2c0839f0526 0x2154154823f0202)))) (q (q (q (w 0x16842db859b0c2e 0x1edc36086830f4e 0x1a8c3a787cf0eea 0xd4431786250c4e) (w 0x2c4357848109fa 0x24434d85710a06 0x11ec0198021030a 0xfb421740318f7e)) (q (w 0x2a44c9804d07aa 0x12440fb84bf100a 0x13634d81dc8067 0xc40198021028e) (w 0xed4113407588f6 0xf74096890700a2 0x37c12d825d0baa 0xc4010857700ea))) (q (q (w 0x1c643cb40318f7e 0x1a4c201874480a3 0xc6018888080eb 0x246490819b0c9d) (w 0x52c010814f0061 0x35444e40318042 0x23bc1ed82f681d3 0x12d440c85190a5e)) (q (w 0x156c2ac84bb0a6e 0x18a42cd87e10d86 0x1abc23a84810c5e 0x2c413085710942) (w 0x11ec218869b059e 0x3ae018827d04fe 0x3a4440800f0f7e 0x37c06a8255015e))))) (q (q (q (q (w 0x9f405882750042 0x209c36040e98062 0x138427e874f0f9e 0x12ec28c851506e2) (w 0x166c3f086c30ab6 0x3ce240862f0c52 0x58623d86af0d36 0xfe404584b10cbd)) (q (w 0x8941db84dd04be 0x11ec2b8816110b2 0x2c413f827d04c2 0x5860748031059e) (w 0x67c12f82251139 0x3a4018827b02c2 0x1abc07941619102 0x2c416782610ae2))) (q (q (w 0x9f413f847b0d36 0x140435c40f38062 0x6241b3857a8313 0x106a0c4c62710aa) (w 0x14541cc84ad05e6 0x62427085171276 0x1ac26c419f8d5e 0xe64179808a8367)) (q (w 0x97c28b893b0a66 0x9f40c4819f09c2 0x15c435782cf04fe 0x3c24088730313) (w 0x2c423d85710d5e 0x6cc13a827b001a 0x3cc01882cf0942 0x67e01080e902c2)))) (q (q (q (w 0x67c30881890d15 0x15c4250800d0366 0x9fc13a802108f6 0xb3c13e80b104f6) (w 0x58400780e90062 0x3a644087bf01e6 0x2407585330745 0x9f40588005015e)) (q (w 0x66c12f803104ea 0x220401080e901b6 0x2be010814f0f7e 0x840a3847b0099) (w 0xc413e827f015e 0x111c0228070809b 0xbcc1d48857120e 0x106c1da871a8163))) (q (q (w 0x46c0a080b10116 0x217438f8491011a 0x1284026857701be 0x9fc13e827508f6) (w 0x2bc01882cf04f6 0x53c3df88810042 0xcc05640318042 0x1404456403384fe)) (q (w 0x2360358140809b 0x12940a580330099 0x11ec01885750ae6 0x22a056c021028e) (w 0x21a411082f5077a 0x22e2ba860b04b6 0x1f343e5888d0f9d 0x120431487e109fa)))))) (q (q (q (q (q (w 0xfdc18285d4815f 0x22c13080af07f6 0x15d435780ad01be 0x15cc0a58033028e) (w 0xc623d80310042 0x1a32019c56b0191 0xbc4174408b819a 0x2be0078632815b)) (q (w 0x1e42058c2791029 0x12642e140c98476 0x3ae0b9819481d3 0x1efa057c013015d) (w 0x242018c8810062 0x13fc0264091801a 0xc401081470ada 0x6443b98090809b))) (q (q (w 0x13414388808123 0x25743a6404d8062 0x15ac02640f38572 0x241c383404d8062) (w 0x89c00580970136 0x61c13d8944812f 0x15ac2b78585099e 0x13401080df1102)) (q (w 0x11cc1fb41618062 0x2440b483bf0b3e 0x96c027825d0ee6 0x15b40a5814701be) (w 0x161424f856b025a 0xfdc36c83f8809f 0x9d404b825f077e 0x161438f8623009e)))) (q (q (q (w 0x22042b781610ad6 0x2bc06f803108f6 0x52c0a7804d07ba 0x6dc03d404f8042) (w 0x89c00280970e16 0x96c1ee80af0ade 0x3cc06f827f04ba 0x13c2b5814f050e)) (q (w 0x86010804d0062 0x1360a98031910a 0x1754351838b011d 0x13e27e84910f7e) (w 0x1ee44084fd0da6 0xd4403d8407025d 0xc40b3816511f6 0x10d4367407b809a))) (q (q (w 0x23e2b985710d92 0x24634384070cd1 0x115423c826b0279 0x1d3c20380bb00ba) (w 0x1f243cb86d30f4e 0x1b0434187cf0f0a 0x15c42b987cd0d46 0x13428084fd09ee)) (q (w 0x5940b3815f00f6 0x15ac03d404d8062 0x11541e1404d809a 0x13c1fd81f680f7) (w 0x59444086d30f2e 0x1340b387bf09fa 0x1ea027c03102a6 0x1a0c3a787a701f6))))) (q (q (q (q (w 0x15c43e786d30d82 0x57c2aa824509fa 0x54c027857302ce 0x13c2b5804d0062) (w 0x1d1c22a86b2809b 0x1ee1e58446809f 0x1a8a04bc05d0911 0x2057c797080e)) (q (w 0x10043a440f3809a 0x10043ce412d8e8a 0x113c240414f8f66 0x5a602e868282c3) (w 0x148401a81af0085 0x3ec14840359342 0x843d940438552 0x23cc34041738e4a))) (q (q (w 0xe5c431805e830f 0xc1441e405f80ae 0x20c8c32f0313 0x6560a980318062) (w 0x1754182838b03a5 0x65401881670922 0x220445280f30063 0x2b417b41958002)) (q (w 0x19d20cdc45f08c2 0x25e3a386b3012e 0x1874483839d047d 0x10d412085e30f06) (w 0x1abc0df82a90202 0x5cc35f87ad0f3e 0x37c0a981470e92 0x61a0cfc0010042)))) (q (q (q (w 0x178c3c1859905a6 0x6fc15484350482 0x1eb43cf86af046e 0x1d240b986d10d7e) (w 0x5ce0cf80010042 0xcbc19881890cf5 0x11542f182410b32 0x6fc154808f11b6)) (q (w 0x1aac36b86d30d9e 0x6443a1408f8d92 0x16ec42f8811087e 0x1acc3a7809701fa) (w 0x13e3aa8747009e 0x85c27385f70ba1 0x15fc0dc83470462 0x4ac09480a10b02))) (q (q (w 0xaa402184550526 0x13f43e786c10d46 0x1e9c44886bc812f 0x215445480970f56) (w 0x22ac2dd85b30bc2 0x59c02f808f009e 0x140c122817302ca 0x13e0cf80010a36)) (q (w 0x84027815f1109 0x22942b985710002 0x8644080f3032a 0xdba027c3b7057d) (w 0xb7400782df00de 0x4b43a940098012 0x1342b5803080bf 0x8445288810002)))))))) (q (q (q (q (q (q (q (w 0xc611088608043 0x239a026c22510c1 0x260a037c22101b2 0x1f84284408f919a) (w 0x25e31786290be2 0x12142858507128d 0x15ac2a94097812e 0x88404740a18a6a)) (q (w 0x3ce0a186a2811f 0x1712094c27103a1 0x26c496412d8a72 0x5ce3f483688137) (w 0xdb2050c0a110c1 0xe3448f4187871a 0x64608f808c8313 0xcca0cac04506d9))) (q (q (w 0x4e4658013075a 0x67e16e82df06d1 0x6de17082dd07e1 0x248412f80cd0515) (w 0x60c0c0817702f6 0x148c24f84e482f7 0x131c0be85208303 0x66a0c1c30504ee)) (q (w 0x14bc483419b88c6 0x14e444a41b9827e 0x6ac1c341bf855e 0x71646084bf096a) (w 0x5020e8c33d06dd 0x1754000414180da 0x76e3c3800083a7 0x1d3a0eec6910e51)))) (q (q (q (w 0xfda0f3c74309f6 0x1e32013c0270046 0x10f20fbc7cf09f6 0x7fe3d786190212) (w 0x8a2100c8e30f4d 0x158c47242038b36 0x8264238136840b 0xb32105c26d0b1d)) (q (w 0x11fc12d4217869e 0x1e2c27d87cc843b 0xd841ae891c844f 0x4e41af84828453) (w 0x187c30b85c10c4a 0x14d2114c229087e 0x212c1f4421d843a 0x4dc3d788e88463))) (q (q (w 0x8de470867c846b 0x1d5a11cc05d0275 0x9c0c1423f866a 0x24fc11e88428483) (w 0x20a4242423d926e 0xd543ed81388487 0x38417d425181f6 0x159c264860284af)) (q (w 0x3ec09c425f8ad2 0xc00580e284d7 0xf1c04085f484eb 0x9f61da890684f7) (w 0x6d213fc549126d 0x224a0ecc95103b2 0x20409b42438486 0xf9a040c0b501da))))) (q (q (q (q (w 0x122c2ad40b585f2 0xaaa148c5ed0fc2 0x196c47341a38346 0x26604c836e852f) (w 0x1102155c38b03b1 0x19c438042b18c32 0xac437a42b3833e 0x12fc4a042b781fa)) (q (w 0x73c0e582928573 0x73e1a781dc8397 0x132c2a18491125d 0x424158880e83bb) (w 0xaf62ea870e8577 0x1c274802f0ded 0x254441c8011001a 0x152c15e87e903b2))) (q (q (w 0x12fc4a081dd0946 0x246a003c93704fe 0x1c452401180d6 0x75c11a8746800f) (w 0x65e251819683af 0x12ca13fc00303a1 0x42a15ec30d063e 0xa141e0410b8476)) (q (w 0x201405e893e8477 0x11e023836c817b 0x17fa142c34b06d1 0x240215fc3fd07fe) (w 0x22f2160c5e90c9a 0x8bc44d42c791ba 0x3b40d38017039a 0x4ec07782cd0102)))) (q (q (q (w 0x7e40fd820a834f 0x1bba0e6c2cb0592 0xb220fcc37706f2 0x3842f341a7834e) (w 0xe840dd40e181b2 0x1f3c22a86c08377 0x1d4c132873e83f7 0x215423b828e8417)) (q (w 0x20dc021422f8bc2 0xf9c3028876851f 0x5fe14e817e859f 0xa7606282310429) (w 0xb4620b892301c5 0x229216ac4030cd1 0x86c111856f017a 0xb442b340bd84a6))) (q (q (w 0x88e24885208437 0x76205ec0bd1101 0x20120c6c18d09c6 0x2612129c2790a8e) (w 0x9e410f8547043a 0x87e15c8778843b 0xf5443f8393085d 0x1284402893f036a)) (q (w 0xb6605f83e685a3 0xb8e1b7834906d9 0xdaa147c28f1209 0x24411b42e989ca) (w 0x2f412e409180ba 0x8de0788920817b 0x120212ec39d0539 0x2f412c429d8802)))))) (q (q (q (q (q (w 0x1be002806e817b 0x131a0c6c2b90319 0x1404741b7836e 0x11ac0cf8310800b) (w 0xaf64a082bc811f 0x24212fc2e104bd 0xae421240918266 0x7cc3ee813885d7)) (q (w 0x63c0db42f180ba 0x148401283050006 0x140400040258a7e 0x259c227869c836f) (w 0xf7424284830806 0x82e105872685eb 0x1ce43b082650fa1 0xc06132897885f7))) (q (q (w 0x21c435982af0ea9 0xc1e15183a48607 0x21a185c4fd0ebd 0x216a043c3d303fa) (w 0x65617e87e9032a 0x217ec2a909b5 0x157c29a430d89fa 0x28426e8225009a)) (q (w 0x8941db804f05b6 0x21c4ba404d89ba 0x13cc3a7404f897e 0x22bc3e640a18ea2) (w 0x1d3a187c75f0e6e 0x13ec36043118ade 0x3f446d86b2863f 0x4da190c8a90e8e)))) (q (q (q (w 0xc7c35c43238b3a 0xc9e20382c0863f 0x1d5c1b680450305 0x6a41f2404584de) (w 0x255a137c60d0bae 0x13e43684329830a 0xc6c13d432b8e66 0xcc6468808c865b)) (q (w 0x194441181ab1181 0xcee0ae86b48667 0xcfe00080210615 0x44a1a3c30d0ebd) (w 0x43df8881097e 0xd2601188a08227 0xd2e2da84030cdd 0x1c421a7c4fb0d71))) (q (q (w 0xd4630a860d0be2 0xd4e06a80db0bf5 0x14fa1aac82912f1 0x20e4328435981ba) (w 0x1444023435d8316 0x11e18289a10a42 0x14fc1528029071d 0xb8c17b42a58a42)) (q (w 0x12740dc818e86bf 0xc142c9835e831f 0xd7e4a783ab0373 0x14821b0c4031065) (w 0x9a430943638326 0x1c821b9c0b91332 0x1034121437591ee 0x9a4126424384e6))))) (q (q (q (q (w 0x10c41b826a86ef 0x139c2e5863c8087 0xec02584d702e2 0xee09585810392) (w 0x250a025c40705b1 0xd94259412b84ca 0x12120b8c1b5097e 0x1ef4315845703f2)) (q (w 0x7264be82a30bde 0x12fc0da820f0579 0xaf6010870884d7 0x1a8a162c1d50589) (w 0x15c41ba42d9861a 0x165408086ac86cb 0xdd21bdc2a308aa 0xbbc0ca43878ae6))) (q (q (w 0xe3e1828044832b 0x1a9c038827700dd 0xdd2013c3dd004e 0x118c15940718ad6) (w 0x10ec02b880a84ef 0xe4605c82d88567 0x12fc0e2823b0921 0x2e434943938042)) (q (w 0xe661c5836a872b 0xb7416f883d0ecd 0xe6e41284b485bf 0xada1cfc1ed0ca5) (w 0x144438b43a38742 0x9da1d2c4b306da 0x119c092427788de 0x146c24841258672)))) (q (q (q (w 0xeb62978374874f 0xdd21dac52706e9 0xebc1ba43ab8756 0xece1d98374875f) (w 0xeea0e3c51b038d 0x146c2bb43b78a36 0xef62a283748777 0x22d2112c22506e9)) (q (w 0x146c43743bf8a36 0xf0e3bd83748783 0xdd20e0c1c106e9 0x146c11940338066) (w 0xf1e2e483748467 0x8f201ac51b0069 0x8ec1ba423d8a36 0x94e12983748477))) (q (q (w 0xdd21eac51b10d9 0x146c123418d831a 0x88e28d8222848f 0xdd210ec21d06e9) (w 0x146c027404d809a 0x63e0c78374809f 0xdd21afc35f06e9 0x146c42943758fd6)) (q (w 0x6fe13281be87b3 0xbf21edc6fd0dbd 0x4c217ec10108aa 0xd3c0fd40a5814a) (w 0xb6c10e413188aa 0x5941c8421d84a6 0x6ee0dd8898869f 0xc7e1008451063d))))))) (q (q (q (q (q (q (w 0xb221eec2611125 0xc343e643ed84ca 0x19e4150807e87e3 0x1b043af874f0202) (w 0xb54340407f8f4e 0xb562e987b08203 0x1d92098c13103ed 0x1ee21fac30311aa)) (q (w 0x15d41db43f7861a 0x213c2ad43fd870e 0x95411143ff87ca 0x5ca102c2050ace) (w 0x6561fb81951012 0x194033818311b1 0x95c04a82e106de 0xe140b6440787d6))) (q (q (w 0x34c01082e106d2 0x5b21c2c3f7080e 0x86c3e844098042 0x1d843ef826104e6) (w 0x13dc20482d9107a 0x406980210166 0x101c1f58257012a 0xe141e780570d8e)) (q (w 0x7d441e816c8437 0x34c01080010436 0xac20fac36f080e 0x23bc1af421b8212) (w 0x5b2111c4a50446 0x1a0a0b6c8810716 0x840b642b1861a 0x1eba069c0d306da)))) (q (q (q (w 0x2084069416d8436 0x34e0fa83eb04ae 0x382033c7bf00cd 0xdb41c6800109ee) (w 0x254170818300ce 0x19e06983eb04ae 0xb841b682231149 0x34c032825507d6)) (q (w 0x81401a406780ce 0xe9c1e783eb09ea 0xe0c1c683890756 0x34c03282e106da) (w 0x95c033892107ee 0x19e04a82e107d6 0x34e1dc82f303a1 0xe9c47783af05ed))) (q (q (w 0x12e4170834905c6 0x8c06983f70046 0x25445284b902fa 0x1e9a069c2e500ce) (w 0x1c43e740e1861a 0x4186875f0c5a 0x18c15887c10bd2 0x55443a80010042)) (q (w 0x1b0415089348307 0x7d6186875f0e9e 0x40c181d70642 0x8405983b707fa) (w 0x1b1c03380d304ea 0x8161b28183812a 0x15c44384010fcd 0x22041b787cd117a))))) (q (q (q (q (w 0xf2c1e6899b061a 0x2cc10281c7077e 0xce43638275073a 0x25406981830b6a) (w 0xc340b4406780ce 0x2cc09d80d38002 0x60e0c4888082d3 0xfa430a85c102d2)) (q (w 0x1b1c1ce80b30b6a 0x5a603383ef05f2 0x17040aa838703ad 0xe7417c83e90c2a) (w 0x18a0aac3b70b6a 0xe742da80010462 0xedc0aa838705f2 0x38c36380b302d2))) (q (q (w 0x19c1f780950056 0xfbc11b80e280c7 0x19c01582e100c6 0x11141b74063812a) (w 0x25407380230056 0x8e4341406780c6 0x53c3ea40e38da6 0xfd4181873e829f)) (q (w 0x5a619283e482ab 0x75e3e687ad0802 0x39c011802b04fd 0x19c1dc82f300c6) (w 0x10044194067812a 0x1a04499848281cf 0xb840b98880840b 0xfdc03383a907de)))) (q (q (q (w 0x8c04c4173888a 0x90447781b88437 0xfac02284a505ca 0x682022c2e107de) (w 0xe9c03180290a7e 0x1484452402980ce 0xa61d380670052 0xa41d581951101)) (q (w 0x18e170806707de 0xfbc04a821b0929 0xeac031804502e6 0x2202014c0670052) (w 0x25448940458716 0xfbc09f836c80c7 0x18a033c0450052 0x11401480670692))) (q (q (w 0x1234221868e80c7 0xa403180df012a 0x5ce0e3836480cf 0x25403384650796) (w 0x18e014806301be 0x19e01480df0b69 0xee2022c04500c5 0x1cbc1f1406382e6)) (q (w 0x98412c4173890a 0x49c0a283528343 0xb2444980ed002a 0x17c42d686250902) (w 0xbe41f186150c1a 0x100c000839d0166 0xb8426a81a100ce 0x36c172808b067e)))))) (q (q (q (q (q (w 0x1e5402480950052 0x5601482e50002 0xf3c34d89370695 0xdc43f484850796) (w 0x2642024c3f705c2 0x23c34d807508fa 0xbbc1f182f512ce 0xedc1dc82f900e2)) (q (w 0x18ac024801106da 0xe742f485ef0c1a 0x1c12045c3fd00d6 0xee4347804107a2) (w 0x1ac00888d106d6 0x97c34f83e48083 0x18341fb8261073a 0xe0402483cb0c4a))) (q (q (w 0xb2c14d80410fd2 0x1cc0f9808b059a 0x1061fb802105c2 0xdc41c6810102d1) (w 0x5144994049873a 0x183431284810d5e 0x23c49b869f07c6 0xbe403882ef079e)) (q (w 0xdb423f83b70772 0xe7405980490022 0x37c0668045012a 0x54035888100ce) (w 0x10400040118052 0x19c06680450166 0xa406f80151102 0xd82008c011012a)))) (q (q (q (w 0xedc3ad80710ed6 0x841ce832f0672 0xdc417c81728083 0x100c020836b06de) (w 0x5403580110d2a 0x8404a839d0166 0x19c01480df019a 0xcf2008c045110e)) (q (w 0xcd41dc4015888a 0x254325801505e6 0x14fc27a40158022 0xb8409f836d0fd2) (w 0xfbc01480dd0022 0xfbc1e083ad07ee 0x10600a844507d6 0x2294014801106b1))) (q (q (w 0x5402083ab074e 0x1f3422880e6802b 0xc341e187a70d82 0x50c4528881110e) (w 0x16d41978045073a 0x33c1dc83b708fe 0x10604a8029002a 0x32c02083390db5)) (q (w 0x560148015012a 0x441b780230339 0x1f3c10888a28047 0x8f439b87cd0e9e) (w 0x183c440830d0c86 0x2cc01182f907d2 0x442da83a7073a 0x5404a81c70796))))) (q (q (q (q (w 0xd642ba83650ada 0xd941d380110052 0x1ac3eb4011914a 0xc341e1860103ae) (w 0x1c41be40239102 0xe7405980228083 0x11fc00a80450052 0xbbc43383b70b6a)) (q (w 0xfbc04a80110772 0x4fc1b740118056 0x4601480150022 0x107200ac3f705ed) (w 0xfdc07f402387ee 0x1161fb84268053 0x32024c3f708a5 0xfdc4b7400d87ee))) (q (q (w 0x1ce1fb81fc80cf 0x10aa045c3f708cd 0xfdc26c408f87ee 0x32e1fb87e8812b) (w 0x66a066c3f70365 0xfdc00940db87ee 0x3761fb88d28027 0x92073c3f70315)) (q (w 0xfdc043402587ee 0x13e1fb804e810f 0xd7207fc3f70549 0xfdc092410187ee) (w 0x49e1fb8276824b 0xdda09fc3f7058d 0xcb40774173817e 0xca20c5c34301da)))) (q (q (q (w 0x66e0e288230726 0x1d5c28b834d0045 0x4401641a1871e 0x6e603381b3929e) (w 0xc343ba41c78a3e 0x7f6093848c83af 0xc140d9840f0051 0x86e47881368053)) (q (w 0x1502111c3bd085d 0x8c60eb844d0896 0x1f7a06cc0d904f9 0x121211bc13b105a) (w 0xbe41ec42398806 0x95613188928483 0x90212bc2630cf1 0x101400042418326))) (q (q (w 0x8b418c823084b3 0x15642ad848102c2 0x16f43e087e10c4a 0x8c609b87fd108a) (w 0x1dc212fc1d70b21 0x75c22e427583ae 0x9f60eb82e684ef 0x1bba13fc1d70bf1)) (q (w 0x75c2c4429b83ae 0xfe0eb803e8543 0xab2152c1d71205 0x75c00d42ad83ae) (w 0x40e0eb81028037 0x432075c1d701d5 0x75c044410d83ae 0x9ee0eb827a8113))))))))) (q (q (q (q (q (q (q (q (w 0xafa0d3c1d7034d 0x75c0fc42bf83ae 0x7260eb81c883f3 0xb6a0c5c1d70315) (w 0xa1c1c941d78652 0x5ee010817a858f 0x91e0d98247120d 0xb2e3e68283127d)) (q (w 0x12141fd840100a2 0x16d431685ef0c56 0xdac46787ad06e2 0xb6e010875f0732) (w 0x72414683df0a49 0x5d40c987ad03d6 0x1a8c318823302b2 0x30c05d82750206))) (q (q (w 0xbc43db86fb0b6a 0x2cc0f982510d82 0x17343e082a30b1a 0x1d7c31685e90c82) (w 0xea40ca41758042 0x2cc0ba8305120e 0x15c03586d30b1a 0x1f3c3af82a305b6)) (q (w 0xdc005800f061a 0xd9400084a50042 0x62415888750672 0x162a01bc8a50aea) (w 0x22020bac3390006 0x111a01bc56d006e 0x2c445831700c6 0x228c36a419586d6)))) (q (q (q (w 0x17c0a780c50422 0x19141f083e90e56 0x1ea0a7c5b50c2a 0xe64440407380e6) (w 0xce40ca407b8672 0x1f340df86c0832b 0xc343e787370ebe 0x33c0788175127e)) (q (w 0x1ec01b819102de 0xdac065807306ca 0x15b43ec808b0892 0x33e00783391102) (w 0x5aa078c8cf0f7d 0x1f6403d808b019e 0x1f32045c00f0672 0x1cdc3af874f0602))) (q (q (w 0x17c418680cf8f9e 0x6440ba823d029e 0x111c1ce80110752 0x15d41b280730116) (w 0xdac17c80cb0ada 0xdc19c888106de 0x2008c07b001e 0x852045c33901e2)) (q (w 0xc3439b86d301a6 0x1cc11e814f0b82 0x16d40ca806302ea 0x15b4005839d0116) (w 0xdbc17c836b0aea 0x3c01b83650672 0x34c021406380f6 0x1d3c36986c10422))))) (q (q (q (q (w 0x10e18687cf0e6e 0x15d42b68063024a 0xdc1b283390fb2 0x3c40724063801e) (w 0x4403181910296 0xdc19c800b0006 0x1efa008c1830002 0xc031c3a70a7e)) (q (w 0x1ce1b28001006e 0x1cdc369825d0249 0xbfc17c830d0086 0xd941d388a5033a) (w 0x3c001856d0aea 0x44035806500ae 0x3e01b80730b6a 0x15b444081890085))) (q (q (w 0xd9408f8123022e 0xa6a007c037001e 0x92c29d82130542 0x9940d485588023) (w 0x10e05987e6806f 0x16ec0b685e10529 0xa9c0e5858080cb 0x20400b810c80e7)) (q (w 0x9ea03dc03d01de 0x121418d8017089a 0x18ac07780ed0902 0x211401e85db0b56) (w 0xf605c805b0496 0x121400b81070315 0x3bc09b881d0902 0x2e42d585990c56)))) (q (q (q (w 0x113428e890a802f 0xa8413e8219020e 0x28c2d185a50b9e 0xc7400c80830792) (w 0x16e11680ef01da 0x113418c80110111 0x12042428107003a 0x1f043178137103a)) (q (w 0x8b402d85a70b5a 0x176c2f2855b049a 0x2e401e80170caa 0xb7c3bc4011881a) (w 0xfb200bc4f309f6 0x1e9a00ec8b3103e 0x6cc0e9405b86ca 0x942ea4081914a))) (q (q (w 0x104c1d380210002 0x6c30340818102 0x20604088a48037 0x1c400085b10f9d) (w 0x6cc16983fb0d06 0x2043d3814b0da6 0x55c18f4083914a 0x220404187850452)) (q (w 0x1b4c1b287a70212 0xe1c3a780810296 0x1a5c30340818102 0x2043cb80c50f4e) (w 0x52c36980210e6e 0x16ec28288308107 0xe6062880d0072 0x1f3c01c83870e9d)))))) (q (q (q (q (q (w 0x24fc1e385370f92 0x1f3414485670082 0x1cdc04183fb0802 0x1e5c0a586d30042) (w 0xe645287a70102 0xdf419180fd0c0d 0x8439b80c50ade 0xe41d0814b0da6)) (q (w 0x20e04087970f4e 0x1d3c0ff84510c0d 0x1e9c01c83a10106 0x1cdc0408797018a) (w 0xe60a586d30042 0xbe416740818ada 0x20e1b8847d06da 0x1bec0a5801b0da5))) (q (q (w 0x1cdc3a782110f6e 0x6e04087cf0042 0xafc1f383130909 0xe2040c459055a) (w 0xe41b2801b0aea 0xdc411f80408037 0x1f043128481090a 0x63c36980b90276)) (q (w 0xb8c0128057074e 0xc140dc83fb0822 0x8439b87770366 0x43df801b0d46) (w 0xe62b687ce804b 0xbac0a385c11291 0x23e4360862f05f2 0x1d3c1b888270472)))) (q (q (q (w 0x16e42708387036a 0x66c49c83a703ae 0xa1c0e282c7097e 0x444087bf09ee) (w 0x2fc23d80510aaa 0x6c35180250f2e 0x42ea80210e6e 0x4241088230804b)) (q (w 0x1b4c05c8011007a 0x9a43db86fb028e 0x1f3420680210e6e 0x1b0400d86a3004a) (w 0xd0c2bc82768023 0x156c24083c50632 0x86c3f086250bca 0x4dc07585bd0f82))) (q (q (w 0x9a43fe88450412 0x38a01ec0b9081a 0x640c5404182b6 0x3bc12684850902) (w 0x1f042d4882b0c4a 0x10420682690b7a 0x1edc37d803d020a 0x1b0401287cd0002)) (q (w 0x1cdc36980b90022 0x6600d86a30042 0x1e9c00c85750e9d 0x4636081470022) (w 0xb4483853d0db1 0x423d87bf0baa 0x2fc3cb80b3004a 0x8439b801b0d46))))) (q (q (q (q (w 0xf2c4c984368033 0x175401689070ada 0x6400088810f7e 0x1e5c059802508f6) (w 0x1a8c0108737017e 0x114402d40198036 0xbe4025402d8022 0x12ec30d84b70f2e)) (q (w 0x1f84126855b0326 0x189431485dd0c1a 0x12043df85d50c5e 0x10341348001005a) (w 0x1a8c01287cd0032 0xb601087370036 0x9bc12683630f2d 0x175431786250bba))) (q (q (w 0x424080d10f7e 0x1f3400c840d04d2 0x1cdc00d86a3004a 0x6601683a70042) (w 0x114422d80390f4d 0x156a008c0110032 0x1934242830f073e 0x176c2eb862b0bd2)) (q (w 0x1f242aa824510ee 0x66008875f012e 0x17a432688ff061d 0x70a00dc5550022) (w 0x1d3c12481a5094e 0x1f3c13f86350ade 0x121429c83190686 0x18ac2ac855b0a76)))) (q (q (q (w 0x17b42f785d70fc2 0x1d7c04b87b70bd2 0x784000402d8022 0x18ac4a6801a807b) (w 0x92200dc5db0bae 0x25c3e4801b007a 0xc4412280110ebe 0xdf42ba80ce8037)) (q (w 0x914016830f0036 0x93a00dc0110aaa 0xa8c053402d8422 0x1063068326807b) (w 0x1ee493807b0429 0x27a044c35502c1 0xe8429c803f0952 0x1894320860d089e))) (q (q (w 0xdc1f2408b82c2 0xde3f0882b1092 0x98c44c8107034d 0x1d2c2f885c10b5a) (w 0x1854393873f0dc2 0x1de05d80770f86 0x16ac2cc85e9034d 0x21142ed85d7020a)) (q (w 0x1d1c131821110ee 0x1bc43d0875b0e62 0x1eb203bc0bb00ee 0x3140164025804a) (w 0x25e06287c2805b 0x28e3e984f30f9d 0xc1409a80790749 0x1e448440bb871a))))))) (q (q (q (q (q (q (w 0xa42908305026a 0x2ec43240298716 0x42409987f706e2 0x2ee0d983fb060a) (w 0x38e02b818701a5 0x214418288870176 0x24441b440bb81ae 0x16f419783711092)) (q (w 0x42440782bb0fee 0xbe424340e58742 0x39403080e305ae 0x242c06080c3089a) (w 0x1f3437d84010f86 0xe840008887061a 0x21d408480bb0b6a 0x1860e981b7074e))) (q (q (w 0x58c0ac81f51291 0x16d408481bb0d46 0xc34014874f0f9a 0x74c03083a70002) (w 0x56411a40298266 0xe04011869280c3 0xfec26981350172 0x1d040d98305008e)) (q (w 0xb32023c7270ea6 0x17b41b884bb1176 0x17c01b816907fe 0x16d406287530e92) (w 0x16f403086928173 0x7f41fd803700ee 0xe8406280b90716 0x1c9c10580470b6a)))) (q (q (q (w 0xa40e9873f0ea6 0x130c07f4047874e 0x192030c3a71342 0x1f344068211018a) (w 0x1961d081090e76 0x100410882650655 0x1ffc1b640778e56 0x4a414f817e8173)) (q (w 0x17c4150825f039a 0x214339862f00b2 0x15c05c8371071a 0x1b7406080c301ca) (w 0x25c3e187330e6a 0xe84084813300ee 0x1d74200809680b3 0x16603280590e52))) (q (q (w 0x7f41fd80970829 0x1842da80590716 0xeec01481d3008e 0x1d7c12c87ce8053) (w 0x1661428700808f 0x260cf838d0011 0x11a014c02900e1 0xa60148875061a)) (q (w 0x22f41a683fb12a9 0xe2c02c883d0e02 0xa601480e080b3 0x12ec4be87e30aad) (w 0x14e428b851303da 0x25f447e855680c3 0x199433185f10fc2 0xa8c03084e10afa))))) (q (q (q (q (w 0xfec1a240618a72 0x1960d985211342 0x17e1fd81b300bd 0xfec20081b30b69) (w 0xa6014888080ef 0x1ecc04bc0c50361 0x2ee06280368173 0x1ac405b80970d89)) (q (w 0x2de2b68028812f 0x3c29080d902ed 0x99403240c181ae 0x30c0814065882a) (w 0xfcc0f181390276 0xa9431a848e8187 0x195c04285570632 0x25f206cc4010c5e))) (q (q (w 0x3642f885c10186 0x1f3c1518539025a 0x9b4000830d0ada 0x3042da840104e2) (w 0x30e1d381330012 0x30c01e830d0071 0x3042da840110ea 0xfc41d381330012)) (q (w 0x30e18687b68073 0x30c01c830d0df5 0x134a01cc881110e 0x6cc1828023072a) (w 0x202011c23f0e82 0x16d406288030346 0x177431582cd0046 0x19541b883510be2)))) (q (q (q (w 0x15643f680d10cae 0x15b43aa8539014e 0x1d2402f87270416 0xe41d3874b0dc2) (w 0x17e1f8802903a6 0x15c14e80830109 0x31405d85d90c52 0x99420a40818422)) (q (w 0x74c1f880290072 0xf4040873c8107 0x2e439940818802 0x16d405b80830102) (w 0xe9c1f8805f00ca 0xe601481d30072 0x17e3af84fd0579 0xa41b28039068d))) (q (q (w 0x2060ae86c08073 0xcd421989150731 0xf2041c00f05e6 0x1d3c3e687cf04e6) (w 0x20c02284fd025e 0xe9c06080d70002 0x2b406e88bd07f6 0x4cc0048029016e)) (q (w 0x220402f81d30072 0x1b0202fc02906ca 0x14e42f580fb045e 0x7dc10883ed003a) (w 0x55411381e7062a 0x7da00ec05f016e 0xe442b681e70362 0x7420a8159039e)))))) (q (q (q (q (q (w 0xd9402f80390052 0x1ea00ec8790052 0x195c2de86930b5a 0x156405d80c502b2) (w 0x14e42da8155055e 0x82c3aa8023014e 0xe9c21c86e10ea6 0x22f420a83fb0716)) (q (w 0xa405b80ad01ba 0xe400e835b05be 0xe44458402380be 0x3ec426407b839e) (w 0x16d41b4809705f2 0x1ec0228419066a 0x8441fd838b02aa 0x37445e84150046))) (q (q (w 0xb7c01480b7015a 0x17c01c801d06b6 0x1f5416086a8808b 0xe4412581b10bae) (w 0x8440228159039e 0x22f41fd84150046 0xe2c16f80ad01ba 0x741ad80390052)) (q (w 0x10b2011c05f016e 0x28201cc02300be 0x99407c40458046 0x6c4051407b85f6) (w 0xe4062804500f6 0xe9c01180350b6a 0xd9405b801d00be 0x7645283470052)))) (q (q (q (w 0x182011c6470591 0x9841644029837a 0xbb40c083988073 0x152400a40458716) (w 0x1e1417e86b8802b 0x59c0b2809080bf 0x1ee010841480c3 0x22fa041c30d0021)) (q (w 0xbfc1f380dd07f6 0x64c1ec82f905ba 0x16f44158849005a 0x16d403d80c5042a) (w 0x34a042c083110e 0x314482830d0102 0xf9a040c88700f6 0x20ac424802d0482))) (q (q (w 0x1ec06280810b7a 0xb604280830b6a 0x21401680610001 0x21d41b28083110e) (w 0x26840d780fe805b 0xb41d380618a42 0xb60e983650042 0xf2c06581a1086d)) (q (w 0x6cc43f890710ba 0xdcc0b2812e8103 0x1f343d382110212 0xc3400088870e9e) (w 0x1ee041802d00f6 0x7941a0826701d1 0xd9c4758073041a 0x1f3c0fd828f0552))))) (q (q (q (q (w 0x21542f081090df6 0x31440686c10b76 0x1f343a785b502be 0xcbc09e40738f4e) (w 0x1d5c07181fb069e 0x1c4039830502be 0x221c3a787a70716 0x1cdc440800109ee)) (q (w 0xb4041830d00f6 0x20c44340738042 0x217c2f0805e810b 0xec341405f90aa) (w 0x1b0415481670526 0x178442a805f09f6 0xd3c3d785bb0b66 0x1c40fb815f0262))) (q (q (w 0x79c18a85d50212 0x76c28188870402 0xb4041807300f6 0xe9c0e2402d8042) (w 0x71a01dc2870042 0xec440405f8572 0x634441403b805a 0xa1c1868025030a)) (q (w 0x220401d84bf0476 0x443d64025805a 0x9601288a48023 0x1b1a016c4010115) (w 0x12c3514025804a 0x542b3403b8f9a 0x256c0b94015898a 0x2140a980248097)))) (q (q (q (w 0x4ec15983e8804b 0x18942e0860d0c2e 0x542b440738c5e 0x113c4c84015811e) (w 0x1a8c0a186c080f7 0x1a8c12b86c08107 0xec025855a8117 0xee2da80af0d46)) (q (w 0xd1a00bc0170eed 0x74260404b804a 0x3ca047c001004a 0x6403285b5017e) (w 0x227c0388245074e 0x6c02d40198f9a 0x17bc315848108a2 0x1dc00c86c10cf2))) (q (q (w 0x22143a7889f0f9a 0x943df84fd0baa 0x6604780010096 0x1f84274813f0075) (w 0x17b414885d70c1a 0x7f404583fb0bd2 0xe2c0a68149024e 0x13f42ea80170e9e)) (q (w 0x402582650f7e 0x23ec4408019011e 0x19c16840198002 0x13a40ee81ad002a) (w 0x12d419988c10736 0x9141d38015897e 0x220400c8503043e 0xf200cc8a500e2)))))))) (q (q (q (q (q (q (w 0x1f3c3e6889f00ee 0x427e85d5110a 0x64012804b10ea 0x22402d4065914a) (w 0x1f3c3e6889f00ee 0x1754442875f0e9e 0x9400c800109fa 0xa2032c8a500ca)) (q (w 0x2b400b807f01ba 0x943af8881114a 0x5e00c87cf0e9e 0x19e1b2830500b1) (w 0x5c033814d0075 0x5242eb860d0fc2 0x227c1c585e90bda 0x1d7c06786d30f9a))) (q (q (w 0x91400084fd0baa 0x22940328025003a 0x24a00bc8810032 0xf0a00ec0cb0762) (w 0xdc406582f50846 0x194201dc503043e 0x16a032c17d02ee 0x1d3c3e7807b074e)) (q (w 0x13f444281c50ebe 0x6412280250002 0x16e4528881002e 0xa8c13185370045) (w 0x1d7c3a786a3100a 0x427e86670d4a 0x13841cc842900f2 0x254402484e5091a)))) (q (q (q (w 0x94155838b041e 0x229400b84bf0032 0x5e0e9805b1102 0x662e3860d003d) (w 0x20a00fc0170829 0x1f3c01e822b04e6 0x15b402584fd0e9e 0x23c452800100ee)) (q (w 0x2552011c00111f6 0x143c04d851104c2 0x26841fc82470102 0xb0201ec30501be) (w 0xdc40fc83790032 0x50c34186a30486 0x114422586c1028a 0xf42da803f0742))) (q (q (w 0xe9c252800106b6 0x12c4408077011e 0x1bec3db88a5003e 0x427e80230f4e) (w 0x4442800111f6 0x80a011c3650033 0x18bc0f781f103be 0x120415182c30112)) (q (w 0x1d3c3d3837d0f9e 0x1dc18580170f6e 0x2d200bc0250002 0x1ac198836d0166) (w 0x1c427e8016807b 0x8c00c88a50002 0x5e000888511f6 0x33404a806d10b1))))) (q (q (q (q (w 0x1a9200cc0df009a 0x42b680db0052 0x22941ad82df0716 0x5c44088750096) (w 0xb6413980588047 0x10404f4029860a 0xbe427e87a70d46 0x16d421982f30e02)) (q (w 0x7f41fd80f70052 0x12c01183bb029a 0x23c00088810716 0x22e2011c8a5002e) (w 0x7cc1ba8307095e 0x544035868302f6 0xdec1978399107a 0x1e9c0fd86c10f9e))) (q (q (w 0x524439830b09fa 0xe2c16f83650cb2 0x7c01180711102 0x2294000835b004a) (w 0x447d8017011e 0x7540cb8586802f 0x8e07384eb03b2 0x21c1d386511262)) (q (w 0x1c4bf856d01ee 0x292020c4bf06b6 0x7641ab81010216 0x116c3608115003a) (w 0x22143af87cf1322 0x5dc027887509fa 0x1944498802f0966 0x12fc089800f074e)))) (q (q (q (w 0x400488a50082 0x9400b801f1102 0x13f402387a68093 0x104024804790ea) (w 0x7c00b8025114a 0x12644080010012 0xd940128071008d 0x426080010092)) (q (w 0xe6403c8206808f 0x10427283a700fa 0x229425f82ab036a 0x5c004801f004a) (w 0x2644080470716 0x40442883b500a9 0x2445282ab04a6 0x22040238017003e))) (q (q (w 0x10606f89068013 0x1041d386ff0135 0x21c01140198032 0xae4328893112fe) (w 0x3dc1d388a5097e 0xd6c00380710ada 0x1e00b801f1102 0x1a40b881d9040d)) (q (w 0x5dc02787bb003a 0x24c4054802f0236 0x3c45282b90ca2 0x44c01283a70776) (w 0x5c0048881003e 0x444029400f800e 0x166c00684350d6a 0xf5c317805507a6)))))) (q (q (q (q (q (w 0x32c01d83bd0786 0xd943ad87650572 0x1d7c373875905d2 0x44c000835b0e7e) (w 0x1c01282c5097e 0x3c0048365043a 0x229402f85b5003e 0x2012006c0171102)) (q (w 0x224c130893f0446 0x1d4240862f0be2 0x5540a281430cea 0x1d543a3844f08d2) (w 0xd940038001004a 0x17c004800f0066 0x3400b8881114a 0x8e15c8064803b))) (q (q (w 0x18bc40285f107b9 0x32c01d8689077a 0xe2017c2b9071a 0x18bc15188050be2) (w 0x32c01d802f077a 0x74011806b05d2 0x1c0898001001a 0x7c004800f06ca)) (q (w 0x17c2da82b9097e 0x3600b8881114a 0x1d943ad84350d69 0x554164873f0ebe) (w 0x2742f8859b021e 0xecc1e183d70c5e 0x39c0ec80cb0076 0xdd411282610502)))) (q (q (q (w 0x16d400680d50382 0x87445282b900be 0x94003800f06ca 0x7c00488810002) (w 0x1e0008885002e 0x20140d583b50ca1 0x3c0a88667040e 0x22041c582ab036a)) (q (w 0x5c0128007114a 0x15bc003c1d30012 0x362ba80068013 0x1a007c121000d) (w 0x4640034017823a 0x7e14c8006803b 0x1a011c387000d 0x260c00340258442))) (q (q (w 0xce15a8006805f 0x1a01cc06f000d 0x1400340318062 0xee05e8006800b) (w 0x812003c027000d 0x9e1b88397071a 0x78c1268841042d 0x1f52020c8a703d2)) (q (w 0x1d8a023c7650256 0x1b943ad875d005a 0x12e09587a88093 0xdb419782f90155) (w 0x15c039802706d6 0x4ac16a402780ba 0x12402583a1004e 0x9e062835b008e))))) (q (q (w 0x19dc1d082b70675 0x227c11b40478eb6 0x9a024c4fd0ebe 0x16d427e81e903c6) (w 0x1040b180d2804f 0x9c1cc832f008e 0x12402b805d001a 0x3140048881038a)) (w 0x74c1d380610b6a 0x13c001114a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,46),(2,126456119345299),(3,65289927183382875387060362),(4,253),(6,219),(7,14698143899),(8,15033966698),(9,8302003220902327795859),(10,76473745654668521614360758),(11,10671579275),(12,75264155635160451558662291),(13,299616250035522591037837475895),(14,10671579283),(15,103366039781530),(16,1581239),(17,114),(18,12282388627),(19,7084369466305785815071),(20,4888632710788323519985048936718401),(22,2535600816706494325583344669671458),(23,100616455241875),(24,118209849516179),(25,824258249020907674),(26,74962256293718162583183475),(27,1042382087327481035551121268758),(28,126458267099283),(29,136901547188390),(30,103370832354918000979804247),(31,19109802627395240610011181250073182242),(33,5571313074861752180750),(34,76171477306276167078764686),(40,1008923974476578905),(47,1121528813870309583),(48,1040455773166624950),(49,7933032296882524545071),(66,1835201),(70,932332544376094859),(76,981898531508961418),(87,963853891262038105),(88,1121523862846480534),(96,69823804997472681343860919),(99,34759975017706601956188174),(100,103916131229846),(105,9663930383),(113,1085481322937573391),(128,9187564043223227007144),(137,136903090692231),(154,72846304009446391815987376),(160,932332544376094855),(176,1585335794821455960),(188,11544125578),(217,127008090284239),(226,9298280541963484414134),(232,8043712773423704948874),(233,206),(266,1288077325875011598),(298,11806208971389616201745),(309,75264524642109967967109296),(331,1035928531555762319),(341,9187564043226247192749),(357,72846304000421596683501674),(372,9298244508217119465614),(403,124528251687765581784162329),(411,1013428126947156118),(446,1135026959979126877),(460,1085491219147604110),(465,34759975013195857113899037),(467,1859699),(490,9298280537012527595635),(493,7932816104309470052406),(568,12214255663),(608,10603585566),(730,1753174),(736,3547423),(746,1687599),(768,80273610948714),(774,3383639),(789,3514721),(804,37783211917454912755327005),(812,1040445877024710791),(819,864792845160382608),(834,104576695600647841765384221),(894,7932924197847889428614),(908,1008889886528970839),(989,824246153319178382),(991,1884207),(1033,968374535870169230),(1035,1116998273120706712),(1064,1085494518957400233),(1068,7932924192900087103622),(1071,3416411),(1088,240),(1090,15033172015),(1095,1040445877024571527),(1102,80273610948655),(1103,1116998267818156087),(1106,230),(1183,1121528813870317752),(1232,1044962122311327951)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577738 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x1b02008c4fd0021 0x217c3e787a70d0a 0x10610a85bb09fa 0x19ac19783a30cfd) (w 0x15c02e839902ce 0x34008815f0082 0xe9c03085b5004e 0x74c00480011102)) (q (w 0x11c400084c1114a 0x66401d40118002 0xe3417440278502 0xaac02880c68077) (w 0x9e414181010d46 0x9e02f8797004e 0xf541fd80430161 0xe8425f8027127e))) (q (q (w 0x34a013c05f0f2e 0x1e9c01380570076 0x74c44084bf001a 0x44004800109fa) (w 0xa2013c0010f7e 0x5840598885066e 0x19542e0862b0276 0x38c1fd85570cae)) (q (w 0x6cc29c87a70976 0x1f3c06089a1060a 0xe9c3df87cd0ebe 0x74c00880210012) (w 0x220400084fd004e 0x57406980c68053 0x1b040ac86a3015e 0xe840168649110a)))) (q (q (q (w 0x1f3c29c800d0f4e 0x1bec3af87970012 0x9c27e80290f9a 0x74c1ad80210002) (w 0x4600084c10022 0x1b4015800d0131 0x9e00180218282 0x23437e80190071)) (q (w 0x71200cc11301be 0x32400f4015802a 0xc241c081d0803f 0x18c0004029911e) (w 0x343d3402b83a6 0x1f34200801b007e 0x1cdc37d8015113e 0x16d41d387bf110a))) (q (q (w 0x13f427f88810056 0xca00dc0010a02 0x205c145816f02f2 0xc401c819901ea) (w 0x1a41ed8007005e 0x6406f8813011a 0xb2c38c4007848a 0x1f3c01f802d07f6)) (q (w 0x1e5c3d3800906fa 0x1efc442800d0df6 0x2204008801b000e 0x428084fd09fe) (w 0x74c008802703a6 0x7400b8600800f 0xa43df401b8022 0x5c007801b00da))))) (q (q (q (q (w 0x427e81d3000e 0x1e04288810022 0xe9c00080610f7d 0x2bc01b400f83a6) (w 0x2fc12a87cd0bda 0x1a8c3418737038a 0x13f444087bf0ebe 0x400785b50012)) (q (w 0x440038151074e 0x205c3338134801f 0x14018837f006a 0x6404688590026) (w 0x1c0a883a701be 0x81a002c00d0022 0x1efc13582ab10a2 0x5441d380011102))) (q (q (w 0x7a006c011000e 0x66440b828b02f2 0x354017825b052e 0x2e00580250f76) (w 0x2bc193860d0079 0x1e5c3e686010716 0x13f4440875f0d46 0x3c002800d0016)) (q (w 0x1c008800103a6 0x401085d4800b 0x53400880050006 0x42001c0070022) (w 0xe001800702a6 0x220400080150f7d 0x44c44e4005874e 0x7400b8001000a)))) (q (q (w 0x16008800303a6 0xe2c03686590089 0x1c0008881113a 0x44001801d002e) (w 0x8c002800903a6 0xc27e87768007 0x2 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h80 h87 h117 h125
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577738 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1225,Z2229,Z3642⟩,⟨(R u1 Z411 1),Z1429,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3909⟩,⟨Z628,Z1780,(R u63 (R u55 Z2826 55) 63),Z4014⟩,⟨(R u82 Z901 82),Z2040,(R (R Z3201 u61 61) u64 64),Z4104⟩⟩,⟨⟨(R u65 Z118 65),Z1273,Z2262,Z3745⟩,⟨Z460,Z1503,(R u98 (R u82 Z2586 82) 98),Z3934⟩,⟨Z660,(R u98 Z1827 98),(R (R Z2934 u59 59) u61 61),(R Z4031 u87 87)⟩,⟨(R Z969 u87 87),Z2076,Z3399,Z4125⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1334 82),(R (R Z2302 u47 47) u61 61),Z3833⟩,⟨Z525,Z1545,Z2679,(R Z3956 u117 117)⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1911 34),Z2990,Z4052⟩,⟨Z1043,(R u34 Z2122 34),Z3467,Z4154⟩⟩,⟨⟨Z314,Z1394,Z2357,Z3875⟩,⟨Z558,(R u98 (R u65 Z1694 65) 98),Z2753,Z3985⟩,⟨(R u80 Z820 80),(R u55 Z1974 55),Z3117,Z4075⟩,⟨(R u55 Z1136 55),(R (R Z2191 u47 47) u59 59),Z3591,(R u55 Z1136 55)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1231 u87 87),Z2236,Z3697⟩,⟨(R u1 Z423 1),Z1439,(R u80 Z2476 80),Z3917⟩,⟨Z634,Z1791,(R u55 Z2866 55),(R Z4019 u87 87)⟩,⟨(R u82 Z909 82),Z2044,Z3317,Z4111⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1290 18),Z2268,Z3760⟩,⟨Z497,Z1510,(R u55 Z2606 55),Z3939⟩,⟨(R Z694 u16 16),(R u98 Z1837 98),(R u125 Z2944 125),Z4035⟩,⟨(R u18 Z985 18),Z2091,Z3434,Z4131⟩⟩,⟨⟨Z244,(R (R Z1363 u31 31) u59 59),Z2329,Z3849⟩,⟨Z542,(R (R (R Z1629 u16 16) u31 31) u64 64),Z2690,Z3965⟩,⟨(R u80 Z807 80),(R u98 Z1932 98),Z3003,Z4056⟩,⟨(R u18 Z1082 18),(R u34 Z2137 34),Z3496,(R Z4158 u117 117)⟩⟩,⟨⟨Z335,Z1404,Z2364,Z3895⟩,⟨Z565,(R u98 Z1730 98),Z2793,Z3992⟩,⟨(R u80 Z825 80),(R (R Z2005 u111 111) u119 119),(R (R Z3122 u123 123) u128 128),Z4081⟩,⟨(R u55 Z1148 55),(R (R Z2196 u47 47) u59 59),Z3614,(R u55 Z1148 55)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1248,Z2252,Z3719⟩,⟨(R u65 Z443 65),(R (R Z1470 u31 31) u61 61),(R Z2537 u117 117),Z3923⟩,⟨Z646,Z1796,Z2904,(R Z4023 u87 87)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2053,Z3325,Z4115⟩⟩,⟨⟨Z159,(R u18 Z1308 18),Z2272,Z3774⟩,⟨(R Z510 u66 66),Z1528,Z2636,Z3944⟩,⟨Z722,Z1866,(R u125 Z2956 125),Z4040⟩,⟨(R u82 Z1007 82),Z2097,Z3451,Z4139⟩⟩,⟨⟨Z277,Z1369,Z2333,Z3860⟩,⟨Z547,(R (R Z1654 u95 95) u128 128),Z2699,Z3972⟩,⟨(R u80 Z812 80),(R u98 Z1942 98),Z3016,Z4061⟩,⟨(R u18 Z1095 18),(R u98 Z2152 98),Z3559,Z4163⟩⟩,⟨⟨(R Z349 u87 87),Z1412,Z2370,(R Z3900 u87 87)⟩,⟨(R u80 Z597 80),(R u98 Z1737 98),(R Z2804 u117 117),Z3997⟩,⟨(R u18 (R u1 Z836 1) 18),Z2011,(R u127 (R u125 Z3162 125) 127),Z4090⟩,⟨Z1187,(R (R Z2217 u111 111) u123 123),Z3619,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1260,Z2256,Z3735⟩,⟨(R u65 Z450 65),(R Z1494 u95 95),(R u34 (R u18 Z2560 18) 34),Z3928⟩,⟨Z656,(R u34 Z1811 34),(R (R Z2910 u119 119) u128 128),(R Z4027 u87 87)⟩,⟨Z952,Z2059,Z3337,Z4120⟩⟩,⟨⟨(R u1 Z195 1),(R u82 Z1323 82),Z2276,Z3814⟩,⟨Z518,Z1539,(R (R Z2646 u119 119) u123 123),Z3949⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z1893,Z2966,Z4046⟩,⟨Z1025,Z2112,Z3460,(R Z4144 u117 117)⟩⟩,⟨⟨Z302,(R (R Z1389 u95 95) u123 123),Z2343,Z3866⟩,⟨Z554,(R u34 (R u1 Z1668 1) 34),Z2706,(R Z3981 u87 87)⟩,⟨(R u80 Z816 80),Z1955,(R (R Z3094 u59 59) u64 64),Z4067⟩,⟨(R u82 Z1115 82),(R u98 Z2160 98),Z3575,(R u82 Z1115 82)⟩⟩,⟨⟨(R u80 Z387 80),Z1424,Z2380,Z3905⟩,⟨Z618,Z1746,(R u63 (R u55 Z2817 55) 63),Z4006⟩,⟨(R u82 (R u65 Z862 65) 82),Z2029,Z3196,Z4096⟩,⟨Z1196,(R (R Z2222 u111 111) u123 123),Z3635,Z1196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1226,Z2230,Z3651⟩,⟨(R u1 Z414 1),Z1430,(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z3913 u117 117)⟩,⟨Z630,Z1781,Z2859,Z4016⟩,⟨(R u82 Z903 82),Z2041,(R u125 Z3210 125),Z4105⟩⟩,⟨⟨(R u65 Z125 65),Z1274,Z2265,Z3756⟩,⟨(R Z484 u2 2),Z1504,(R u98 (R u82 Z2587 82) 98),(R Z3935 u117 117)⟩,⟨Z664,(R u98 Z1828 98),(R (R Z2935 u59 59) u61 61),(R Z4032 u87 87)⟩,⟨(R u18 Z971 18),Z2077,Z3412,Z4126⟩⟩,⟨⟨(R u65 Z231 65),Z1337,(R u125 Z2308 125),Z3835⟩,⟨Z530,Z1546,Z2680,Z3959⟩,⟨(R u80 Z804 80),(R u34 Z1916 34),Z2992,Z4053⟩,⟨Z1046,(R u34 Z2126 34),Z3488,Z4155⟩⟩,⟨⟨Z320,Z1400,Z2358,Z3876⟩,⟨Z560,(R u98 (R u65 Z1695 65) 98),Z2755,Z3986⟩,⟨(R u80 Z821 80),Z1985,(R (R Z3118 u123 123) u128 128),Z4077⟩,⟨(R u55 Z1139 55),(R Z2192 u47 47),Z3595,(R u55 Z1139 55)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1235,Z2241,Z3703⟩,⟨(R u1 Z426 1),Z1446,(R u80 Z2479 80),Z3919⟩,⟨Z637,Z1792,(R u55 Z2869 55),(R Z4020 u87 87)⟩,⟨(R u82 Z910 82),Z2045,Z3318,Z4112⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1293 18),Z2269,Z3762⟩,⟨Z498,Z1513,Z2623,Z3940⟩,⟨(R Z695 u16 16),(R u98 Z1839 98),(R u125 Z2945 125),Z4037⟩,⟨(R u82 Z997 82),Z2093,Z3437,Z4132⟩⟩,⟨⟨Z262,(R (R Z1364 u31 31) u59 59),Z2330,Z3854⟩,⟨Z543,(R (R (R Z1630 u16 16) u31 31) u64 64),Z2691,Z3969⟩,⟨(R u80 Z809 80),(R u98 Z1936 98),Z3004,Z4057⟩,⟨(R u18 Z1083 18),(R u98 Z2145 98),Z3525,(R Z4159 u117 117)⟩⟩,⟨⟨Z341,Z1406,Z2367,Z3896⟩,⟨(R Z587 u16 16),(R u98 Z1731 98),Z2794,Z3993⟩,⟨(R u80 Z827 80),(R (R Z2008 u111 111) u119 119),(R u127 (R u125 Z3151 125) 127),Z4082⟩,⟨(R Z1150 u31 31),Z2200,Z3615,(R Z1150 u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1251,Z2253,Z3722⟩,⟨(R u65 Z446 65),(R (R Z1471 u31 31) u61 61),(R Z2539 u117 117),Z3924⟩,⟨Z648,(R u34 Z1800 34),(R (R Z2906 u119 119) u128 128),(R Z4024 u87 87)⟩,⟨Z917,Z2054,Z3327,Z4116⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1316 82),Z2273,Z3794⟩,⟨Z512,Z1529,(R (R Z2641 u119 119) u123 123),Z3945⟩,⟨Z724,Z1875,(R u125 Z2957 125),Z4041⟩,⟨(R u82 Z1009 82),Z2100,Z3452,Z4140⟩⟩,⟨⟨Z281,Z1370,Z2335,Z3861⟩,⟨Z548,Z1659,(R u55 Z2701 55),(R Z3976 u117 117)⟩,⟨(R u80 Z813 80),(R u98 Z1943 98),Z3017,Z4063⟩,⟨(R u82 Z1109 82),(R u98 Z2154 98),Z3560,Z4164⟩⟩,⟨⟨Z353,Z1413,Z2377,Z3901⟩,⟨(R u80 Z598 80),(R u98 Z1739 98),(R u63 (R u55 Z2808 55) 63),Z3998⟩,⟨(R u18 (R u1 Z838 1) 18),Z2019,(R u127 (R u125 Z3163 125) 127),Z4092⟩,⟨Z1190,(R Z2218 u111 111),Z3620,Z1190⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1262,Z2257,Z3737⟩,⟨(R u65 Z452 65),Z1500,(R u34 (R u18 Z2561 18) 34),Z3929⟩,⟨Z657,(R u34 Z1812 34),Z2912,(R Z4028 u87 87)⟩,⟨Z963,Z2063,Z3339,Z4122⟩⟩,⟨⟨(R u1 Z200 1),(R u82 Z1325 82),(R (R Z2297 u47 47) u61 61),Z3816⟩,⟨Z519,Z1540,Z2647,Z3950⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R Z1901 u117 117),Z2968,Z4048⟩,⟨Z1032,Z2114,Z3462,Z4150⟩⟩,⟨⟨Z305,(R (R Z1390 u95 95) u123 123),Z2345,Z3868⟩,⟨Z555,(R u34 (R u1 Z1669 1) 34),Z2710,(R Z3982 u87 87)⟩,⟨(R u80 Z817 80),Z1958,(R (R Z3096 u59 59) u64 64),Z4069⟩,⟨(R u82 Z1120 82),Z2166,Z3578,(R u82 Z1120 82)⟩⟩,⟨⟨(R u80 Z399 80),Z1425,Z2435,Z3906⟩,⟨Z621,Z1769,(R u63 (R u55 Z2820 55) 63),(R Z4007 u117 117)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2031,(R (R Z3198 u61 61) u64 64),Z4100⟩,⟨Z1199,Z2223,Z3637,Z1199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1228,Z2231,Z3670⟩,⟨(R u1 Z417 1),Z1433,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3914⟩,⟨Z632,Z1789,(R u55 Z2862 55),(R Z4017 u87 87)⟩,⟨(R u82 Z906 82),Z2042,(R u125 Z3212 125),(R Z4109 u117 117)⟩⟩,⟨⟨(R u65 Z126 65),Z1277,Z2266,Z3758⟩,⟨Z491,Z1507,Z2594,Z3936⟩,⟨Z670,(R u98 Z1829 98),(R (R Z2938 u59 59) u61 61),(R Z4033 u87 87)⟩,⟨(R u18 Z974 18),Z2080,Z3417,Z4127⟩⟩,⟨⟨(R u65 Z233 65),Z1341,(R u125 Z2319 125),Z3841⟩,⟨Z531,Z1548,Z2681,Z3960⟩,⟨(R u80 Z805 80),(R u34 Z1918 34),Z2994,Z4054⟩,⟨(R (R Z1071 u87 87) u117 117),(R u34 Z2134 34),Z3491,Z4156⟩⟩,⟨⟨Z330,Z1401,Z2359,Z3879⟩,⟨Z562,(R u34 Z1719 34),Z2762,Z3987⟩,⟨(R u80 Z822 80),Z1991,(R (R Z3119 u123 123) u128 128),Z4078⟩,⟨(R u55 Z1142 55),(R (R Z2193 u47 47) u59 59),Z3596,(R u55 Z1142 55)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1236,Z2242,Z3716⟩,⟨(R u65 Z440 65),Z1464,(R (R Z2482 u111 111) u128 128),Z3921⟩,⟨Z643,Z1794,Z2897,(R Z4021 u87 87)⟩,⟨(R u82 Z912 82),Z2047,Z3321,Z4113⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1297 18),Z2270,Z3763⟩,⟨Z504,Z1515,Z2624,Z3942⟩,⟨(R u80 Z700 80),(R u98 Z1840 98),Z2948,Z4038⟩,⟨(R u82 Z998 82),Z2094,Z3439,(R Z4136 u117 117)⟩⟩,⟨⟨(R Z270 u2 2),(R (R Z1366 u31 31) u59 59),Z2331,Z3858⟩,⟨Z544,(R (R (R Z1631 u16 16) u31 31) u64 64),Z2696,Z3970⟩,⟨(R u80 Z810 80),(R u98 Z1937 98),Z3013,Z4058⟩,⟨(R u18 Z1087 18),(R u98 Z2148 98),Z3536,(R Z4160 u117 117)⟩⟩,⟨⟨Z344,Z1407,Z2368,Z3897⟩,⟨(R Z588 u16 16),(R u98 Z1735 98),Z2795,Z3995⟩,⟨(R u80 Z828 80),(R (R Z2009 u111 111) u119 119),(R u127 (R u125 Z3153 125) 127),Z4084⟩,⟨Z1182,Z2205,Z3616,Z1182⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1256,Z2254,Z3724⟩,⟨(R u65 Z447 65),(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3925⟩,⟨Z651,(R u34 Z1802 34),(R (R Z2907 u119 119) u128 128),(R Z4025 u87 87)⟩,⟨Z922,Z2056,Z3328,Z4117⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1319 82),Z2274,Z3799⟩,⟨Z513,Z1532,(R (R Z2642 u119 119) u123 123),Z3946⟩,⟨Z735,Z1880,(R Z2962 u123 123),Z4042⟩,⟨(R u82 Z1010 82),Z2103,Z3456,Z4142⟩⟩,⟨⟨(R Z296 u66 66),Z1375,Z2339,Z3863⟩,⟨Z550,(R u34 (R u1 Z1663 1) 34),(R u55 Z2703 55),Z3979⟩,⟨(R u80 Z814 80),(R u98 Z1948 98),Z3071,Z4064⟩,⟨(R u82 Z1113 82),(R u98 Z2157 98),Z3561,Z4167⟩⟩,⟨⟨(R Z378 u16 16),Z1421,Z2378,Z3902⟩,⟨(R u80 Z610 80),(R u98 Z1742 98),(R u63 (R u55 Z2811 55) 63),Z4003⟩,⟨(R u18 (R u1 Z840 1) 18),Z2020,(R u127 (R u125 Z3166 125) 127),(R Z4093 u117 117)⟩,⟨Z1191,(R (R Z2219 u111 111) u123 123),Z3632,Z1191⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1264,Z2258,Z3739⟩,⟨Z455,Z1501,(R u98 (R u82 Z2577 82) 98),Z3930⟩,⟨Z658,(R u34 Z1815 34),Z2922,(R (R Z4029 u87 87) u117 117)⟩,⟨(R Z964 u87 87),Z2064,Z3341,Z4123⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1329 82),(R (R Z2299 u47 47) u61 61),Z3817⟩,⟨Z521,Z1541,Z2670,Z3951⟩,⟨(R (R Z750 u31 31) u47 47),(R Z1903 u117 117),Z2978,Z4049⟩,⟨Z1037,Z2115,Z3463,Z4152⟩⟩,⟨⟨Z308,(R (R Z1392 u95 95) u123 123),Z2354,Z3873⟩,⟨Z556,(R u98 (R u65 Z1689 65) 98),(R u55 Z2712 55),Z3983⟩,⟨(R u80 Z818 80),(R u55 Z1961 55),Z3111,Z4070⟩,⟨(R u82 Z1121 82),Z2170,Z3579,(R u82 Z1121 82)⟩⟩,⟨⟨Z402,Z1426,Z2446,Z3907⟩,⟨Z622,Z1777,(R u63 (R u55 Z2821 55) 63),(R Z4008 u117 117)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2034,(R (R Z3199 u61 61) u64 64),Z4102⟩,⟨Z1202,Z2224,Z3639,Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1229 u87 87),Z2233,Z3691⟩,⟨(R u1 Z421 1),Z1438,(R u80 Z2474 80),Z3916⟩,⟨Z633,Z1790,(R u55 Z2865 55),(R Z4018 u87 87)⟩,⟨(R u82 Z907 82),Z2043,(R Z3229 u128 128),Z4110⟩⟩,⟨⟨(R u65 Z127 65),Z1286,Z2267,Z3759⟩,⟨Z492,Z1509,(R u55 Z2601 55),Z3938⟩,⟨Z690,(R u98 Z1836 98),(R u125 Z2943 125),Z4034⟩,⟨(R u18 Z982 18),Z2088,Z3432,(R Z4128 u117 117)⟩⟩,⟨⟨(R u65 Z238 65),Z1344,(R Z2324 u111 111),Z3848⟩,⟨Z539,Z1551,Z2682,(R Z3963 u87 87)⟩,⟨(R u80 Z806 80),(R u34 Z1924 34),Z2995,Z4055⟩,⟨(R (R Z1072 u87 87) u117 117),(R u34 Z2135 34),Z3495,Z4157⟩⟩,⟨⟨Z333,Z1403,Z2362,Z3881⟩,⟨Z564,(R u34 (R Z1729 u2 2) 34),Z2776,Z3988⟩,⟨(R u80 Z823 80),Z1997,(R (R Z3120 u123 123) u128 128),Z4080⟩,⟨(R u55 Z1145 55),(R (R Z2195 u47 47) u59 59),Z3613,(R u55 Z1145 55)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1247,Z2250,Z3718⟩,⟨(R u65 Z441 65),(R (R Z1469 u31 31) u61 61),Z2511,(R Z3922 u87 87)⟩,⟨Z645,Z1795,Z2898,(R Z4022 u87 87)⟩,⟨(R u82 Z914 82),Z2051,Z3323,Z4114⟩⟩,⟨⟨Z146,(R u18 Z1305 18),Z2271,Z3764⟩,⟨(R Z506 u66 66),Z1516,Z2630,(R Z3943 u87 87)⟩,⟨(R u80 Z711 80),Z1852,(R u125 Z2955 125),Z4039⟩,⟨(R u82 Z1000 82),Z2096,Z3445,Z4137⟩⟩,⟨⟨Z276,(R (R Z1367 u31 31) u59 59),Z2332,Z3859⟩,⟨Z545,(R u80 Z1649 80),Z2697,Z3971⟩,⟨(R u80 Z811 80),(R u98 Z1938 98),Z3015,(R Z4060 u117 117)⟩,⟨(R u18 Z1094 18),(R u98 Z2151 98),Z3553,(R Z4161 u117 117)⟩⟩,⟨⟨(R Z347 u87 87),Z1411,Z2369,Z3899⟩,⟨(R Z590 u16 16),(R u98 Z1736 98),(R Z2801 u117 117),Z3996⟩,⟨(R u80 Z829 80),(R (R Z2010 u111 111) u119 119),(R u127 (R u125 Z3154 125) 127),Z4089⟩,⟨Z1184,Z2211,Z3618,Z1184⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1259,Z2255,Z3733⟩,⟨(R u65 Z449 65),(R u125 Z1480 125),(R u34 (R u18 Z2557 18) 34),Z3927⟩,⟨Z653,(R u34 Z1810 34),(R (R Z2909 u119 119) u128 128),(R Z4026 u87 87)⟩,⟨Z934,Z2057,Z3333,(R Z4119 u117 117)⟩⟩,⟨⟨Z194,(R u82 Z1322 82),Z2275,Z3813⟩,⟨Z517,Z1538,(R (R Z2645 u119 119) u123 123),Z3948⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1882,Z2965,(R Z4045 u117 117)⟩,⟨(R u82 Z1011 82),Z2106,Z3458,(R Z4143 u117 117)⟩⟩,⟨⟨Z300,Z1381,Z2341,Z3864⟩,⟨Z551,(R u34 (R u1 Z1666 1) 34),(R u55 Z2704 55),Z3980⟩,⟨(R u80 Z815 80),(R u98 Z1950 98),(R (R Z3092 u59 59) u64 64),Z4066⟩,⟨(R u82 Z1114 82),(R u98 Z2158 98),Z3572,(R u82 Z1114 82)⟩⟩,⟨⟨Z385,Z1423,Z2379,Z3903⟩,⟨Z615,(R u98 (R Z1745 u66 66) 98),(R u63 (R u55 Z2815 55) 63),Z4004⟩,⟨(R u82 (R u65 Z859 65) 82),Z2026,(R u125 (R Z3175 u117 117) 125),(R Z4094 u117 117)⟩,⟨Z1192,(R (R Z2221 u111 111) u123 123),Z3633,Z1192⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1265,Z2261,Z3741⟩,⟨Z459,Z1502,(R u98 (R u82 Z2583 82) 98),Z3931⟩,⟨Z659,(R u98 Z1826 98),(R (R Z2933 u59 59) u61 61),(R Z4030 u87 87)⟩,⟨(R Z966 u87 87),Z2065,Z3375,Z4124⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1332 82),(R (R Z2300 u47 47) u61 61),Z3823⟩,⟨Z522,Z1542,Z2678,Z3952⟩,⟨(R u80 Z755 80),(R u34 Z1906 34),Z2989,Z4050⟩,⟨Z1038,Z2116,Z3465,(R Z4153 u117 117)⟩⟩,⟨⟨Z310,(R (R Z1393 u95 95) u123 123),Z2356,Z3874⟩,⟨Z557,(R u98 (R u65 Z1692 65) 98),(R u55 Z2716 55),Z3984⟩,⟨(R u80 Z819 80),(R u55 Z1968 55),Z3113,(R Z4074 u117 117)⟩,⟨(R u55 Z1133 55),Z2174,Z3589,(R u55 Z1133 55)⟩⟩,⟨⟨(R u1 Z408 1),Z1427,(R (R Z2456 u47 47) u64 64),Z3908⟩,⟨Z625,Z1778,(R u63 (R u55 Z2824 55) 63),Z4010⟩,⟨(R u18 (R Z900 u2 2) 18),Z2039,(R (R Z3200 u61 61) u64 64),Z4103⟩,⟨Z1223,Z2228,Z3641,Z1223⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
