import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 90119) (lf 15906349229) (lf 119311441764505) (lf 3424599)) (node (lf 9731956873) (lf 12685107355) (lf 133606435250403) (lf 105563719991326)) (node (lf 50031738740763) (lf 127007083520135) (lf 202317723697256) (lf 138553498501216)) (node (lf 123705863954585) (lf 16174932113) (lf 139104597410012) (lf 123705863954585))) (node (node (lf 11208417415) (lf 62126769446929) (lf 9150562459341049888920) (lf 3482023)) (node (lf 14161436819) (lf 68723839311901) (lf 66528037642281) (lf 1687630)) (node (lf 33537051025429) (lf 1908937) (lf 1099011914909499570) (lf 33537051025429)) (node (lf 1482921) (lf 12470512453668838203410) (lf 3547567) (lf 1482921))) (node (node (lf 11476787339) (lf 1482805) (lf 53332555816989) (lf 102264245534736)) (node (lf 118207768879239) (lf 9298023808194401697964) (lf 1925227) (lf 131953878499386)) (node (lf 1288047087694594070) (lf 129206509461643) (lf 1135043461982617780) (lf 1288047087694594070)) (node (lf 7046832169) (lf 14564368595) (lf 3178789) (lf 7046832169))) (node (node (lf 25840603750411) (lf 106115288703129) (lf 123709890863261) (lf 119856968712216)) (node (lf 101715094446217) (lf 12953526449) (lf 62129722712109) (lf 136353267253326)) (node (lf 35736342749201) (lf 1695823) (lf 1024091) (lf 35736342749201)) (node (lf 129204361732267) (lf 1540279456911376406) (lf 3375425) (lf 129204361732267)))) (node (node (node (lf 1204363) (lf 1360113478899384334) (lf 136903762043081) (lf 3440993)) (node (lf 11879456905) (lf 12550824107) (lf 1892455) (lf 126454441230366)) (node (lf 120407194837147) (lf 127008023044231) (lf 16175177961) (lf 136355146301546)) (node (lf 106113677893785) (lf 16175079625) (lf 1139544861982818492) (lf 106113677893785))) (node (node (lf 84122371432583) (lf 106114751733905) (lf 6107586635) (lf 3375481)) (node (lf 954862087250813074) (lf 139100906021045) (lf 132506789404873) (lf 1884262)) (node (lf 86322065875085) (lf 15638012041) (lf 139104933028083) (lf 86322065875085)) (node (lf 56628003266567) (lf 120410819158163) (lf 3326221) (lf 56628003266567))) (node (node (lf 13624500363) (lf 12685058227) (lf 123709890978005) (lf 123154966773776)) (node (lf 963857191877664914) (lf 1532079) (lf 130307900334251) (lf 113262583201856)) (node (lf 10805829783) (lf 1053962173263995018) (lf 1693419988130267192) (lf 10805829783)) (node (lf 11342766217) (lf 14832836821) (lf 3309861) (lf 11342766217))) (node (node (lf 87420906365063) (lf 136902151184553) (lf 8265136760400524181660) (lf 131951596797976)) (node (lf 7969822190145161576596) (lf 696397) (lf 139104396091627) (lf 138552827412566)) (node (lf 35736342732825) (lf 1504245711217672206) (lf 942139) (lf 35736342732825)) (node (lf 837765199746654346) (lf 118211661586583) (lf 3522881) (lf 837765199746654346)))) (node (node (node (lf 1543626759) (lf 1450033) (lf 123709622493337) (lf 3539297)) (node (lf 1812127763) (lf 1548349) (lf 127008828350631) (lf 138549069316126)) (node (lf 120407060603019) (lf 1646665) (lf 1990771) (lf 138554706460786)) (node (lf 106113677861009) (lf 1080987069697327304) (lf 3195139) (lf 106113677861009))) (node (node (lf 1138699) (lf 8855234388183685070992) (lf 121510733439131) (lf 3187075)) (node (lf 47830836387863) (lf 106115557138589) (lf 136905372803273) (lf 2031736)) (node (lf 121508719730837) (lf 12175328519691929477130) (lf 139104664576181) (lf 121508719730837)) (node (lf 127005338427527) (lf 133605092909203) (lf 3211543) (lf 127005338427527))) (node (node (lf 86321394720907) (lf 12685058197) (lf 139103053766869) (lf 136349106503696)) (node (lf 1253401) (lf 1581121) (lf 129758144512170) (lf 126456722931776)) (node (lf 1318945) (lf 7315496973) (lf 136905641238713) (lf 1318945)) (node (lf 15637815465) (lf 14832803989) (lf 3162411) (lf 15637815465))) (node (node (lf 113810124955783) (lf 1116998273120764072) (lf 193520556802136) (lf 1277980)) (node (lf 1269787) (lf 1745101) (lf 139104127639725) (lf 131956025983066)) (node (lf 35736342700049) (lf 15101190349) (lf 2072701) (lf 35736342700049)) (node (lf 4094042157) (lf 118211594469526) (lf 3342661) (lf 4094042157)))) (node (node (node (lf 10134560903) (lf 62126769446959) (lf 136904298930329) (lf 3342697)) (node (lf 12013723795) (lf 68723839311931) (lf 127008761233574) (lf 123156980039726)) (node (lf 120409073868947) (lf 1646791) (lf 133605898215603) (lf 120409073868947)) (node (lf 7084274890716363292816) (lf 1080987069697294480) (lf 3326211) (lf 7084274890716363292816))) (node (node (lf 5033287691) (lf 133603213615283) (lf 990912328639266970) (lf 85771570872336)) (node (lf 87421443301523) (lf 139101174472861) (lf 1117024664621465800) (lf 119859250413626)) (node (lf 8117414157133615939724) (lf 120410282221707) (lf 136905641074869) (lf 8117414157133615939724)) (node (lf 1384489) (lf 1089990970819895442) (lf 3440927) (lf 1384489))) (node (node (lf 17043571204107) (lf 66524816023605) (lf 139103053766813) (lf 102264782405656)) (node (lf 84122774184073) (lf 1441187618913386528) (lf 129207784521898) (lf 138551351017536)) (node (lf 53328528793629) (lf 1810637) (lf 136904768684216) (lf 53328528793629)) (node (lf 1400875) (lf 48934106488855) (lf 3506479) (lf 1400875))) (node (node (lf 10035244966473436872716) (lf 4094124075) (lf 1585320401323098144) (lf 123155772080156)) (node (lf 32437673615379) (lf 118211393167559) (lf 1080994218401956012) (lf 126458870415456)) (node (lf 88521357631641) (lf 16174932169) (lf 139104664527069) (lf 88521357631641)) (node (lf 15906218155) (lf 66526426882073) (lf 3490127) (lf 15906218155))))) (node (node (node (node (lf 141838208024582) (lf 1433647) (lf 123709622509769) (lf 3539287)) (node (lf 11879456911) (lf 103916399648939) (lf 15705358563) (lf 113260301500446)) (node (lf 85232590957988797898440714) (lf 127008023109831) (lf 1657386792527921200) (lf 136354877866086)) (node (lf 106113677910161) (lf 16175079629) (lf 139104597409980) (lf 106113677910161))) (node (node (lf 13355901063) (lf 132503030849709) (lf 1794139) (lf 3506545)) (node (lf 86321931657363) (lf 95509714816837451367415836) (lf 13282160193960348811304) (lf 1753174)) (node (lf 33537051025421) (lf 1646729) (lf 133605831098546) (lf 33537051025421)) (node (lf 1482925) (lf 120410953392339) (lf 3211529) (lf 1482925))) (node (node (lf 13624270987) (lf 4094107701) (lf 53332555767837) (lf 105562780467216)) (node (lf 118208171532435) (lf 1581243) (lf 7315742763) (lf 133053390143546)) (node (lf 1288047087694594062) (lf 129207314768011) (lf 2039929) (lf 1288047087694594062)) (node (lf 7046897705) (lf 14832804051) (lf 3195173) (lf 7046897705))) (node (node (lf 43433863667727) (lf 136902151184565) (lf 139103322218653) (lf 123155503644696)) (node (lf 119309428007061) (lf 12953460897) (lf 68727060930637) (lf 138552290541646)) (node (lf 53328528793617) (lf 183623744045126) (lf 1024059) (lf 53328528793617)) (node (lf 129205167038635) (lf 1540278906820018198) (lf 3440961) (lf 129205167038635)))) (node (node (node (lf 9799024774) (lf 11879702699) (lf 119311441666201) (lf 3473761)) (node (lf 11879587985) (lf 12550824091) (lf 1612345848116297798) (lf 128653464518686)) (node (lf 102814874558611) (lf 963883583378350214) (lf 16175177905) (lf 138554169589866)) (node (lf 123705863938201) (lf 15101141137) (lf 1139544861982818492) (lf 123705863938201))) (node (node (lf 92919001391241) (lf 132504104607913) (lf 6107586587) (lf 3424633)) (node (lf 954862087519248530) (lf 103916399599773) (lf 132506789404841) (lf 1917034)) (node (lf 103914386186389) (lf 1663051) (lf 136905641320661) (lf 103914386186389)) (node (lf 1324114368224616454) (lf 133604958691475) (lf 3457297) (lf 1324114368224616454))) (node (node (lf 1155085) (lf 16443154611) (lf 123709890977997) (lf 126453501706256)) (node (lf 963853893275631750) (lf 1532063) (lf 130307900137643) (lf 117660629778496)) (node (lf 87421577519247) (lf 1679437) (lf 1693419988130136120) (lf 87421577519247)) (node (lf 15637749927) (lf 16443449557) (lf 3326245) (lf 15637749927))) (node (node (lf 113809185431687) (lf 136902151184537) (lf 9298154428528259072156) (lf 136349643374616)) (node (lf 7969822186296669536392) (lf 178126521466952) (lf 132507057873101) (lf 123159932829786)) (node (lf 35736342732817) (lf 13893198023) (lf 876635) (lf 35736342732817)) (node (lf 1053937981860438154) (lf 118761685926086) (lf 3547567) (lf 1053937981860438154)))) (node (node (node (lf 2617368583) (lf 35737416622125) (lf 136903762026649) (lf 3359079)) (node (lf 5570224147) (lf 35738222026805) (lf 127558852821190) (lf 1425454)) (node (lf 120409073885339) (lf 4899528713) (lf 134706483716307) (lf 138555109113976)) (node (lf 123705863905425) (lf 1008919579920498832) (lf 3227907) (lf 123705863905425))) (node (node (lf 1812045835) (lf 8855301943827497320592) (lf 120960977617098) (lf 3219847)) (node (lf 47830836371475) (lf 139101174472885) (lf 136905372803241) (lf 2064508)) (node (lf 6936696433977169445004) (lf 120410416455883) (lf 134706483601589) (lf 6936696433977169445004)) (node (lf 95668787273862) (lf 133605361344659) (lf 3522841) (lf 95668787273862))) (node (node (lf 95118293082253) (lf 16443220149) (lf 121510733455517) (lf 85772107743256)) (node (lf 48929945346057) (lf 35738222010417) (lf 1062978719843958954) (lf 128655746220096)) (node (lf 18144022470681) (lf 1679563) (lf 136905574121688) (lf 18144022470681)) (node (lf 15637881001) (lf 16443416725) (lf 3359023) (lf 15637881001))) (node (node (lf 113811198697607) (lf 1116998273120764056) (lf 1585320401323098144) (lf 102265050841116)) (node (lf 17044376608779) (lf 14228750536) (lf 139104396091597) (lf 133055537627226)) (node (lf 53328528744465) (lf 16174932173) (lf 8389566573) (lf 53328528744465)) (node (lf 7315365933) (lf 1777753) (lf 3342667) (lf 7315365933)))) (node (node (node (lf 10134610055) (lf 62125695688721) (lf 136903761928345) (lf 3244397)) (node (lf 14161207443) (lf 35738221977629) (lf 1908841) (lf 131953073193006)) (node (lf 120409073868939) (lf 14564270279) (lf 134156727894226) (lf 120409073868939)) (node (lf 8265006124671624773776) (lf 1080987069563076752) (lf 3350935) (lf 8265006124671624773776))) (node (node (lf 2885902347) (lf 133602810945683) (lf 120410617757850) (lf 86871082516496)) (node (lf 118207768879251) (lf 139100905971869) (lf 1080992019110232232) (lf 123157785346106)) (node (lf 8117414157133615890572) (lf 129206375243915) (lf 139104664330421) (lf 8117414157133615890572)) (node (lf 3825541159) (lf 1089990970954113170) (lf 3473695) (lf 3825541159))) (node (node (lf 25840603766799) (lf 35737953443865) (lf 139103322218709) (lf 105563317338136)) (node (lf 101715094462613) (lf 1441187618644951072) (lf 1941613) (lf 119860592590926)) (node (lf 18144022437905) (lf 1941709) (lf 1121530463204868280) (lf 18144022437905)) (node (lf 58827831894059) (lf 1540279456911474758) (lf 3522863) (lf 58827831894059))) (node (node (lf 10035244966473436872712) (lf 4094124059) (lf 15101304993) (lf 128653330300956)) (node (lf 50029859659795) (lf 127007486189767) (lf 1135037413930401964) (lf 128657893703776)) (node (lf 88521357631633) (lf 13893181585) (lf 139104664527037) (lf 88521357631633)) (node (lf 12685025453) (lf 66526963769369) (lf 3539279) (lf 12685025453))))) (node (node (node (node (lf 1138823) (lf 1360113478899417126) (lf 136904298930391) (lf 3318163)) (node (lf 97316510998665) (lf 103916399648923) (lf 16242229475) (lf 119857371365406)) (node (lf 87421711769747) (lf 118211393151111) (lf 202317723697200) (lf 138553901154406)) (node (lf 123708011454623) (lf 15101173905) (lf 139104597278908) (lf 123708011454623))) (node (node (lf 13356032135) (lf 106114751766673) (lf 6241869907) (lf 3539313)) (node (lf 99516339658901) (lf 139101174472891) (lf 13282196222757367775272) (lf 1785946)) (node (lf 51129237069837) (lf 15638143177) (lf 2007157) (lf 51129237069837)) (node (lf 12081004712) (lf 133605092925651) (lf 3293449) (lf 12081004712))) (node (node (lf 11476885643) (lf 4094074901) (lf 53332555702301) (lf 113259361976336)) (node (lf 118208171532423) (lf 1581231) (lf 7181262891) (lf 136351925076026)) (node (lf 1288047087694561294) (lf 981897982156300426) (lf 66527500640313) (lf 1288047087694561294)) (node (lf 11879653543) (lf 16443416787) (lf 3227941) (lf 11879653543))) (node (node (lf 87420906365067) (lf 136901614280857) (lf 139103053717661) (lf 126454038577176)) (node (lf 6789122479188201341064) (lf 106115557171361) (lf 68727060930605) (lf 123159664394326)) (node (lf 53330676293663) (lf 183623744045070) (lf 942187) (lf 53330676293663)) (node (lf 129204361715851) (lf 119311441748167) (lf 3473729) (lf 129204361715851)))) (node (node (node (lf 1006706695) (lf 11745452199) (lf 136903762043033) (lf 3490145)) (node (lf 6493974569610265067656) (lf 12550758555) (lf 1612345848116297766) (lf 131951999451166)) (node (lf 120407060603027) (lf 1035941177416278150) (lf 16175145137) (lf 133057014022256)) (node (lf 123705863938193) (lf 16174882961) (lf 3162371) (lf 123705863938193))) (node (node (lf 110511187435657) (lf 132504104607889) (lf 6107521051) (lf 3449251)) (node (lf 1237015) (lf 139100906021037) (lf 136904835915977) (lf 1966192)) (node (lf 103914386186381) (lf 58829979639883) (lf 136905641320629) (lf 103914386186381)) (node (lf 127005338443943) (lf 133605361377491) (lf 3490065) (lf 127005338443943))) (node (node (lf 42333143965709) (lf 12685090997) (lf 139103322218715) (lf 128652524994576)) (node (lf 963857191877664902) (lf 1433759) (lf 129207851638955) (lf 119859653066816)) (node (lf 10671579287) (lf 6241755211) (lf 1693419987324829752) (lf 10671579287)) (node (lf 12416589993) (lf 14564368533) (lf 3162407) (lf 12416589993))) (node (node (lf 113810124955787) (lf 136901614182553) (lf 9298167940976408625308) (lf 138548666662936)) (node (lf 7969822190145161576584) (lf 1679561) (lf 132507057873069) (lf 126458467762266)) (node (lf 53328528777233) (lf 13893197967) (lf 876603) (lf 53328528777233)) (node (lf 1053944578930204810) (lf 118761685926038) (lf 3195205) (lf 1053944578930204810)))) (node (node (node (lf 2617434119) (lf 35737416622121) (lf 136904298930377) (lf 3539303)) (node (lf 14161191059) (lf 35738222026797) (lf 127558852821158) (lf 105564793733166)) (node (lf 120407194820747) (lf 7047159881) (lf 134706483716275) (lf 120407194820747)) (node (lf 123708011454617) (lf 1080977173958426768) (lf 3285391) (lf 123708011454617))) (node (node (lf 2885787659) (lf 8855301943827497287824) (lf 120960977617050) (lf 3383707)) (node (lf 47830836371463) (lf 106115557073053) (lf 132506789159081) (lf 105565599039546)) (node (lf 8117288054694580748428) (lf 129206509478091) (lf 139104933028053) (lf 8117288054694580748428)) (node (lf 126455112851590) (lf 981902380739747986) (lf 3244315) (lf 126455112851590))) (node (node (lf 112710479126669) (lf 1515577) (lf 139103053766861) (lf 86871619387416)) (node (lf 84628054252200188107210772) (lf 1441187618913452080) (lf 129758144315562) (lf 131954281152576)) (node (lf 18144022470673) (lf 14832738507) (lf 136905574121656) (lf 18144022470673)) (node (lf 15637749897) (lf 9003002018649834406036) (lf 3440943) (lf 15637749897))) (node (node (lf 6420178585566483398790) (lf 1116998273120665752) (lf 193520556802080) (lf 105563585773596)) (node (lf 32437673631771) (lf 1630279) (lf 139104396091565) (lf 136354072559706)) (node (lf 53330676293657) (lf 13893214353) (lf 8389501021) (lf 53330676293657)) (node (lf 11879686315) (lf 66526963769431) (lf 3359055) (lf 11879686315)))) (node (node (node (lf 11208351879) (lf 35737416605713) (lf 9150593986187843240136) (lf 3375473)) (node (lf 12013756563) (lf 68723839311925) (lf 66528037642343) (lf 1523770)) (node (lf 6862900449933387776138) (lf 15638012103) (lf 134156727894194) (lf 6862900449933387776138)) (node (lf 160532187676712) (lf 1728595) (lf 3482023) (lf 160532187676712))) (node (node (lf 5033385995) (lf 133603213598867) (lf 1810525) (lf 95667175669776)) (node (lf 87421443301511) (lf 139100905906333) (lf 1117020816129196200) (lf 126456320278586)) (node (lf 1302559) (lf 129207314800843) (lf 1135043461982863540) (lf 1302559)) (node (lf 2751782921) (lf 1744981) (lf 3490079) (lf 2751782921))) (node (node (lf 43432789811215) (lf 66524816023593) (lf 123709890928797) (lf 113259898847256)) (node (lf 101715094462601) (lf 12953559217) (lf 68727060930667) (lf 123159127523406)) (node (lf 35736342749209) (lf 1679501) (lf 1024115) (lf 35736342749209)) (node (lf 58827026554891) (lf 12617969311018801217558) (lf 3277117) (lf 58827026554891))) (node (node (lf 9731956877) (lf 12685107379) (lf 123709823844512) (lf 138548935098396)) (node (lf 32437673615371) (lf 127008023060679) (lf 1135039063399170220) (lf 131956428636256)) (node (lf 123705863954589) (lf 16175079631) (lf 139104664395965) (lf 123705863954589)) (node (lf 11879686285) (lf 123709622509781) (lf 3342675) (lf 11879686285))))) (node (node (node (node (lf 1204359) (lf 1360113478899417102) (lf 123709622509721) (lf 3375457)) (node (lf 11879456909) (lf 103916399583387) (lf 16242262243) (lf 123155906297886)) (node (lf 87421711769739) (lf 127007486173319) (lf 202317723664432) (lf 133056611369066)) (node (lf 88521223381137) (lf 16174915729) (lf 139104060407996) (lf 88521223381137))) (node (node (lf 9740205152083657170950) (lf 132504104607917) (lf 6241869851) (lf 3252619)) (node (lf 117108525703317) (lf 103916399665309) (lf 136905372803303) (lf 1835104)) (node (lf 103914654638235) (lf 14564270217) (lf 68727597867123) (lf 103914654638235)) (node (lf 1368103) (lf 133605361361107) (lf 3326217) (lf 1368103))) (node (node (lf 13624369291) (lf 12416622771) (lf 68725987057693) (lf 119856431841296)) (node (lf 711652314142883974) (lf 1581215) (lf 130307900334283) (lf 138550948364346)) (node (lf 1288046537603203086) (lf 1053955576194228362) (lf 1693419988130267224) (lf 1288046537603203086)) (node (lf 12416524455) (lf 14295916693) (lf 3260709) (lf 12416524455))) (node (node (lf 113809185431691) (lf 106115288604825) (lf 139103053652125) (lf 128653061865496)) (node (lf 7969714099905612644488) (lf 869298094524989600) (lf 13429788191944845393964) (lf 136353804124246)) (node (lf 18143888220177) (lf 183623744012302) (lf 942171) (lf 18143888220177)) (node (lf 129205167022219) (lf 119311441748119) (lf 3506497) (lf 129205167022219)))) (node (node (node (lf 2617319431) (lf 792729753094504590) (lf 136904298930389) (lf 3514795)) (node (lf 1812111379) (lf 846779546229620890) (lf 128108608643271) (lf 136350046027806)) (node (lf 102814874558603) (lf 1035945575462789254) (lf 132506990739632) (lf 138554572243056)) (node (lf 123708011454621) (lf 16175079569) (lf 3187075) (lf 123708011454621))) (node (node (lf 900812294115631238) (lf 8855301943827497320616) (lf 121510733439179) (lf 3539321)) (node (lf 17044108140563) (lf 139100906021021) (lf 136904835915945) (lf 1982578)) (node (lf 103914386137229) (lf 58829174300683) (lf 139104664576213) (lf 103914386137229)) (node (lf 127004935774343) (lf 120410953375891) (lf 3522833) (lf 127004935774343))) (node (node (lf 9887797121271134789642) (lf 12416622741) (lf 123709890977949) (lf 131951059927056)) (node (lf 963857191810515078) (lf 105565599940766) (lf 129758144512202) (lf 123158187999296)) (node (lf 720663361889681550) (lf 6241755149) (lf 136905641238745) (lf 720663361889681550)) (node (lf 11879653513) (lf 16443482325) (lf 3211559) (lf 11879653513))) (node (node (lf 113811198697611) (lf 864792845361676440) (lf 1843297) (lf 86871887822876)) (node (lf 7969822190145161560200) (lf 1745097) (lf 139104127639757) (lf 128657491050586)) (node (lf 53330676293661) (lf 113813011087502) (lf 745531) (lf 53330676293661)) (node (lf 4094009387) (lf 118761685827734) (lf 3293509) (lf 4094009387)))) (node (node (node (lf 4764917767) (lf 35737416622097) (lf 123709622395033) (lf 3211625)) (node (lf 10403111059) (lf 35738222026781) (lf 127558852591782) (lf 113261375242286)) (node (lf 120409073901723) (lf 5973286921) (lf 134706483585203) (lf 120409073901723)) (node (lf 123708011454609) (lf 1080987069697327248) (lf 3293443) (lf 123708011454609))) (node (node (lf 1812062219) (lf 8855301943827363070096) (lf 120960977551514) (lf 83572547584016)) (node (lf 10256777027746147745798) (lf 139101174472877) (lf 136904835670185) (lf 113262180548666)) (node (lf 8117414157133615939732) (lf 129207314784459) (lf 139104933028021) (lf 8117414157133615939732)) (node (lf 126455515504774) (lf 1089988771796639890) (lf 3359007) (lf 126455515504774))) (node (node (lf 1171471) (lf 35737953542169) (lf 121510733389981) (lf 1245208)) (node (lf 84628054252200188107210760) (lf 1441187618913452064) (lf 1062978719843958954) (lf 136352327729216)) (node (lf 35736342749213) (lf 15906480331) (lf 136905573990584) (lf 35736342749213)) (node (lf 8560118009301034123400) (lf 1761367) (lf 3457327) (lf 8560118009301034123400))) (node (node (lf 82208726765350394861289480) (lf 1531963) (lf 193520556769312) (lf 119857237147676)) (node (lf 50029859676187) (lf 56630687948871) (lf 139104127393965) (lf 138553095848026)) (node (lf 53330676293649) (lf 15101190345) (lf 8389369917) (lf 53330676293649)) (node (lf 12684992683) (lf 53332287348761) (lf 3457359) (lf 12684992683)))) (node (node (node (lf 13355835527) (lf 35737416572945) (lf 8265118743802991411352) (lf 3457393)) (node (lf 14161240211) (lf 35738221912093) (lf 66528037642313) (lf 1572928)) (node (lf 1286173) (lf 1777865) (lf 134156727763122) (lf 1286173)) (node (lf 1417385) (lf 47834460741651) (lf 3514795) (lf 1417385))) (node (node (lf 10403045515) (lf 102266662445202) (lf 68725987057755) (lf 1179664)) (node (lf 118208171548823) (lf 7084401006900703232156) (lf 1117024664621220008) (lf 128655343566906)) (node (lf 17044242358287) (lf 120410416439435) (lf 1117027414004367540) (lf 17044242358287)) (node (lf 3288670217) (lf 6241853525) (lf 3522847) (lf 3288670217))) (node (node (lf 43433863553039) (lf 66524816023577) (lf 139103322218701) (lf 117657945423896)) (node (lf 119309428007063) (lf 12953559201) (lf 62129722712141) (lf 131955220676686)) (node (lf 53328528793625) (lf 15906611405) (lf 1024107) (lf 53328528793625)) (node (lf 10994736881380184383498) (lf 1540279456911474710) (lf 3350935) (lf 10994736881380184383498))) (node (node (lf 88520417992841) (lf 12685107371) (lf 1859683) (lf 1294366)) (node (lf 50029859659787) (lf 118210990497927) (lf 1974385) (lf 136354475212896)) (node (lf 88521357598865) (lf 15101190289) (lf 139104127525053) (lf 88521357598865)) (node (lf 15906250925) (lf 136903762043093) (lf 3359063) (lf 15906250925))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a66324821b0d31 0x1a5610d82210d29 0x1a5431e82190c85 0x1a5618f82f28c7b) (w 0x81a38ac31906dd 0x18d4309471780b6 0x18d42db46138bc2 0x1aa238cc5e10b6f)) (q (w 0xfec332471b893a 0x178238ec49d0ccb 0x4040a0471f8c6a 0x1c8e02080748e43) (w 0x1be22f4c5a10bd1 0x179a332c7030cca 0x1be62de82db0b3e 0x178c381c62d0c55))) (q (q (w 0x124a393c5490e4b 0x102c17947298902 0x1cb631a85d28e57 0x18ae315862d0c11) (w 0x59423b472f88ee 0x1cce24e85468e63 0x181a39ac01b0015 0x1c7c2e947378b6e)) (q (w 0x1c7e19e84328ba7 0x1a5239cc1cb097d 0x18d430e473b86a6 0xdd41bd82f28e7b) (w 0x16fe2d085be8e7f 0x139c2e286270c35 0x183c2d644e7833a 0x18722e2c6230b5b)))) (q (q (q (w 0x86416d461b8e5a 0x175c31085ba8e83 0x1d1606083ee8e87 0x1d1e2b5856d0d71) (w 0xdba3a4c1010285 0x584324474b8e76 0x1514283474d82ca 0x181c30e82db08ee)) (q (w 0x8f4005474f8bc2 0xc6418f83ee8ea3 0x1d563a181428ea7 0x160a3abc247047d) (w 0x6723acc1f703f2 0x1cea2cac5950b8e 0x10dc21a847d0782 0x1d6e294851e8b8f))) (q (q (w 0x5123aec4e9099d 0x6923afc2d90e32 0x12c42a9476184c2 0x1d9612a80ee8ec7) (w 0x179c3b3c60f0c19 0x17da3b5c4750ed3 0x183c2fc45f78c42 0xacc0d245f98bb2)) (q (w 0x1db639b84748567 0x42e085810f0015 0x1dbe35c85610d8d 0xb623b8c4750d4d) (w 0x41c00547738ed6 0x166c2f84775820a 0xbca3bbc5cb05d6 0x117c22d877986ee))))) (q (q (q (q (w 0x1de23bec47d0ef7 0xdc417947798896 0x1e0620b84110eff 0x1e0e22f845b05e5) (w 0x10da3b0c2670ec1 0x1caa199c4550666 0xeb41f5472b8802 0x1e1e22685c68f0b)) (q (w 0x8242ebc59d0bad 0x1b400547898bca 0x1e063c0847c8f17 0x18023c6c7250a95) (w 0x18b62dc86018c5a 0x18d42ff478f87c2 0x18923c8c6290bff 0x176a3c9c5070b42))) (q (q (w 0x115417945a18b42 0x1a8c1fa86b08f2b 0x17fc30347978d4e 0x167e2cf85bc8f33) (w 0x172a2dec1cb0349 0x10da2cdc19d0b36 0x14a42ab45cb867e 0x170e2e1819c8f37)) (q (w 0x14723cec76905b1 0x1204268479f8a52 0x1e263c482d88f43 0x181c31ac6350be9) (w 0x1e961c487828f47 0x154a3d3c6b30d5a 0x17dc2dd47a98a52 0x5123d6c3670f57)))) (q (q (q (w 0x15bc37747af8f1e 0x10ca3a3c7470d7e 0x1be40a247b1867e 0x8243a181448f67) (w 0x143c19084bc8f6b 0x1ede2ce861e897b 0x80426a47b98a0e 0xd6c27e47bb83ee)) (q (w 0x1efe011800a8f7b 0x9ce13a81a104e5 0xd2213ac21705b5 0xd6c27d47c186a6) (w 0x68c13844fb8a1e 0xc141b747c3833e 0x1e2e038878a8f8b 0x30e06280c30015))) (q (q (w 0x16323e3c1f50349 0x67400185c10c62 0x2ae1e680aa8f93 0xb623e5c327005d) (w 0xa3e6c2070ba6 0xc3a2c6c58f0b1a 0x24065458f8632 0xfec23c47cf800a)) (q (w 0x163e2c7836e88f3 0xbca3e8c1170869 0x25c00547d386f2 0x1f5e19e836e8fab) (w 0x1f66020804309b1 0x13423edc49d0a99 0x1cf42fa47dd89d2 0x187c2ce85e48beb)))))) (q (q (q (q (q (w 0x149414885848b3b 0x1cf627485808c3f 0x10cc3cac4510f29 0x4641d7843a8fbf) (w 0x10d23f1c00b0fc3 0x94c2c047e58232 0x94c29f47e78b0e 0x16023f4c5870b02)) (q (w 0x92411f47eb89b6 0x1fbe1e283b68fdb 0x1fc605e80b90015 0x1fce14884db0b0d) (w 0x161a30dc61b040d 0x11243bc47f5879e 0x16123fbc47d0ef3 0x85c32747f98a6a))) (q (q (w 0x80c10c864f8d36 0x193e31e864e8d37 0x14123fdc3ad0875 0xc0c1b747fd89ba) (w 0x200617c82f28fff 0xbca401c44b05e5 0x1d4c1f688058792 0x8da404c359100f)) (q (w 0xf2c17942378346 0xff420182f29017 0x203e0fd82be901b 0xbca408c30507e1) (w 0x105417948138632 0x200e2248802882b 0x8ca40ac3f90a95 0x11f2119c235033e)))) (q (q (q (w 0x74c25d41498292 0x13e211ac5530aae 0x160440bc5850402 0x1dfe1bb877e9033) (w 0x176a30dc61b0a09 0x94c2a045db8f26 0xe2417947938afa 0x207619082f29037)) (q (w 0xbca40fc35908f9 0x1ddc0ce48218716 0x208e18f847c8eef 0x11ca412c3cb0b01) (w 0x183c311479d8f3a 0x209e1d683ec8c1f 0x20a622a8337086d 0x146a3a2c72b0e89))) (q (q (w 0xe9c21a882b879e 0x20be2268584905b 0x74e2a981d30aad 0x20c61f8831b07d9) (w 0x1a4c419c05b0c7d 0x1c341d686f0906b 0xf7a386c5690ade 0x11ca41bc1410c5a)) (q (w 0x10d241cc1410e6e 0x47241dc43b06aa 0x50241ec09d050a 0x1244242483f8162) (w 0xc8418c84968923 0x210e240851a9083 0xd1a422c2010b01 0x211e21a8433008e))))) (q (q (q (q (w 0xb5a424c2010349 0x1e3416b484b8542 0x11f40c68394909b 0x18fa427c2f105de) (w 0x1e6423b4851871e 0x51242ac3e110a7 0x10441794857906a 0x103c20a4859882e)) (q (w 0x216e1c1881a882b 0x1cec179835b09a5 0x1cdc23b44d3863e 0x50242fc14310bb) (w 0x1cbc2a6486181ea 0xd12397c49d07f6 0x133a431c2f30746 0x219e19a886589de))) (q (q (w 0x6ca306c60f0c19 0x183e24984990396 0x21a623b87a306c5 0x21ae1ef862d0289) (w 0x502436c85d0281 0x12ac24a478f8f1e 0x21c60fc81e890df 0x21ba2f8c5f105d5)) (q (w 0x21be0d284fd035e 0x7a2439c5090aa5 0x2a43ac23f0012 0x8c1f648778682) (w 0x6c1b7487987d6 0x8fa182c811060a 0x1834238487b8516 0xc341f5487d8a02)))) (q (q (q (w 0x101411a487f90f2 0x182430083de9103 0x12540e385589107 0x941854885895e) (w 0x22262498887892a 0x1262445c3070931 0x8fa39cc4930e72 0x129c2a942838506)) (q (w 0x223e2948580911b 0x224619b844b0865 0x15022f7c5ef05d5 0x224e28d85230496) (w 0x22561b287a308e9 0x104c2ab489780ba 0x226e08d843a9133 0xf52245c49b0915))) (q (q (w 0x11442c043d5814e 0x133c0248344913b 0x116c2c0489f89a2 0x1c7a451c52f1143) (w 0x1e0c2c048a58892 0x22a617b8362914f 0x2a455c1f703d1 0xc0c1f548ad8132)) (q (w 0x22c645683ec915f 0x50a459c05d0285 0x193a3d6c05d0f5a 0xf3c3c9464f85a2) (w 0x213e22e884e8f27 0xa2cbc5970005 0x164400145998b32 0xe2c980028b23))))))) (q (q (q (q (q (q (w 0x6722c9c5c10339 0x17b4175419d8b92 0x16ae31085aa85d7 0x16ca2d7c5eb0b5d) (w 0x18c42e645b38bd6 0x172631885d08b83 0x170a2c8c6330b21 0x18cc17545c38c66)) (q (w 0xe313800285d7 0x165a2d2c6050b49 0x18142f745978c0a 0x169e2ef85a68b9b) (w 0x16622d4c5df0b51 0xb4c2a445998bbe 0x177e2ce85048ba3 0x17ae113822b0349))) (q (q (w 0x148a2f6c3c31055 0x50a2f7c51d078a 0x18861b486058f56 0x2232313c8171141) (w 0x26c1da46318a56 0x205e05083b48c67 0x4e22efc5df05b1 0x1c942a6482b81e2)) (q (w 0xd9245ac2db1143 0xc2400546058c0a 0x22e60588836916f 0x692318c40f0c61) (w 0x1612131c26304d2 0xabc2c248bb878a 0x22fe0fc84fc917b 0x230e26788c189b2)))) (q (q (q (w 0x2a462c0ad07dd 0x21aa463c06900ca 0x23261fc80b102b6 0x152a465c4e9113d) (w 0x18a4466c2d70c3e 0x180c2ff85e9119f 0x170c30b84a291a3 0xac615881a48947)) (q (w 0x1dda2e1c22903f6 0x692271c4e509c6 0x14d440c44e5849a 0x1dde29a85808c2f) (w 0x141a461c33d1185 0x31a469c2db0b3a 0x94c2c348d5812e 0x236600f83f091af))) (q (q (w 0x236e232846705e5 0xf5629783a507a9 0x1fa4412c3c91049 0x237e0ba82d691bb) (w 0xfbc1f5809b0771 0x238e254849291c3 0x840d948e585fa 0x239624088e491cf)) (q (w 0xfba474c3210a1d 0x120444948eb817e 0x23be24084ce91db 0x23c629783a50a35) (w 0x1662479c5310a39 0xd9c1b180390022 0x24c1d085fd0023 0xd1a049c3db07c2))))) (q (q (q (q (w 0x26c005434786ae 0x13ac19b84ce91eb 0xc2406083f091ef 0xd8c01c833091f3) (w 0x166c30c48fb86ce 0x18661a184368b37 0x92c0d248fd8236 0x2406125823e91ff)) (q (w 0x240e24c831d0929 0x11ca482c2810b0d 0x1240f548839106 0xd5444f490783f2) (w 0xfba484c48111de 0xc641f5490b8612 0x243e3b68140921b 0x160a488c31f1219))) (q (q (w 0x2ec00549138a26 0x244c44f49158182 0x10dc04f83b69227 0x112c19b8891122f) (w 0x940d9491985e2 0x216c1fe847c9237 0xbbc17e88e0923b 0x248615681a4923f)) (q (w 0x248230fc61f05ad 0x114c17949238552 0xd7c45f492588ae 0x124a45fc4cf09b2) (w 0x221448dc4951236 0x24a619b82f2924f 0xbca495c4eb099d 0x2222496c40907fe)))) (q (q (q (w 0xbca497c4930636 0x1a52209c41b0826 0x10ca498c3c906b2 0x9ac2ac4917922e) (w 0x1ec06981449267 0x436086843481a7 0x161a49ac29905b1 0xcdc43249378572)) (q (w 0x13c4156858690cb 0x20a427789049273 0x13c415e85869277 0x143c0e68558927b) (w 0x148a49fc4e90966 0x1e5444749418766 0x251630684749287 0x21ee123809d10f5))) (q (q (w 0x251e1af83570865 0xac24a4c455111d 0x251c49642b1856a 0xd6417942b5875a) (w 0x14b411c851e9297 0x253e0d0823e929b 0xad649682b51291 0x223c2c182af08d1)) (q (w 0x13d42c149498a52 0xbcc279888e92a3 0x14724a9c3a70f2a 0x249a40bc51b102e) (w 0xf0438f49278902 0x255e19a82f292ab 0x256617785350469 0xbca4adc3c505e5)))))) (q (q (q (q (q (w 0xf1438f495d8a6a 0x185c179495f879e 0x1e543bb82f28c2f 0x258630685048eef) (w 0x249421b496388ea 0xbcc27787e892cb 0xbbc17c88e092cf 0x25561e4895491c3)) (q (w 0x6ca495c3351255 0x18ac2394969800a 0xace15b82b292d7 0x2a4b6c2ef08d1) (w 0x5024b7c1190236 0x146a4b8c3df0856 0x46421d49738a56 0xdcc3e949758766))) (q (q (w 0x1f4e253892686e7 0xbca493c0990ead 0x2096274831f104a 0x25de17682f10839) (w 0x147a4bcc3250839 0xa1421a497b8a4a 0x14bc1d385850a42 0x25fe4ae855692fb)) (q (w 0x4324c0c4a71235 0xf041dc410d8766 0xfbc04d88ae9307 0x72c47349858606) (w 0x1fa2473c49307de 0xbca4c3c2f109e6 0x1834283498986b6 0x1cac475460d88ee)))) (q (q (q (w 0x262e24e850691d7 0xfaa4c6c33f0015 0x259a4c7c3ad05f2 0x14dc2ab49678f06) (w 0xacc1af85829323 0xc94259854f05e6 0x13cc4ae49938792 0x12cc15985870b0a)) (q (w 0x24c42a9495d8962 0x14c42c149958b02 0x266627a8262932f 0x25724cdc3710829) (w 0x258423b495d9326 0x8a411281a49327 0x1ce62408738933b 0x1aaa4cfc02111e9))) (q (q (w 0x157c35289a1867a 0x146c35749a38ac2 0x269e1d686ae934b 0x1aba4d4c4d50d55) (w 0x111c3ce49ab8a3e 0x137435549ad8542 0x26be12f86b089bb 0x24d621f876b1269)) (q (w 0x1d2a4d8c48109b1 0x128427149b38782 0x16743fe44e3893e 0x174e2e98206936b) (w 0xa9e15582a70349 0x3e607c80fd0b31 0x3f612c829d05ad 0xbca14ec80107dd))))) (q (q (q (q (w 0x6722ccc46108ba 0x146a10ac213042a 0x19fa400c3cb0782 0xb3434949b7859a) (w 0x26ee24088009373 0x26f603780730015 0xed24dfc06f06dd 0xd6c26a49c18782)) (q (w 0x1aba4e2c2f31387 0x9242c249c79002 0x19fc163869e9393 0x27363cc87309397) (w 0x18fa248c5110921 0xdf435649cf8442 0x10dc04f843293a3 0x8ee11d86ae93a7))) (q (q (w 0x1eba4eac2c70cfd 0x6b424a47af8162 0x18ce1e08632835b 0x21624ebc7a306c9) (w 0x127445a49d9870a 0x1c0c39948b58432 0x11c443e86090ae6 0x12044604573893a)) (q (w 0xc94179473391de 0x12044dd892f10fb 0x2c3a889409183 0x276e07b81429283) (w 0x2a4eec2fb05e5 0x5b433749df807e 0x278e3ca843493c3 0x83a4f2c57f051d)))) (q (q (q (w 0xafc0cf81fb036a 0xfac4cf83ee93cf 0x176e2ed820893d3 0xe4a4efc01b13bd) (w 0xf2421a49eb86a6 0x260c1f749ed85e6 0x10dc1e1894a9307 0x240428d49ef8876)) (q (w 0xc6c18649f18a46 0x148a186c3f107da 0x92c29149f3875a 0x1f224fac3ad0a36) (w 0x8fc29149f783de 0x27b24fac3ad13ea 0x21c426749ed9076 0xc9424b487189b2))) (q (q (w 0xfb441889ec93f3 0x27ee181849893db 0x27f61b7831913dd 0x183a4ffc2fd05e5) (w 0xcf426c4a018606 0x160c1af84689407 0xc741f74a058b0a 0xb941374a07864a)) (q (w 0xb962ab81d3049a 0x282600e801f0931 0x10da505c2fd07dd 0xeda506c10908b2) (w 0xe9c4f14a0f8786 0x22ec4f14a1185e6 0x125245dc2ef08a2 0x11743bf4a13894e)))))))) (q (q (q (q (q (q (q (w 0x27e250bc47d142b 0x13dc2c349f985f6 0x122e245855289ef 0xa2426884f10349) (w 0x155c0e98757048e 0x10bc49688169433 0xa2413e84d90b0a 0x286e294851b0a3a)) (q (w 0x21f63ab887d0aa9 0x146c0508a191436 0x135a50cc5290a3a 0x160c1aa82490506) (w 0x160a141c4ef0b02 0x91c0d284f1055a 0x135e2ab81d30eae 0xa0c26b88011431))) (q (q (w 0x14a428e851b0142 0x21f414484d28507 0x200428e851b0142 0x13441ab84d889a7) (w 0xd6c1a984ce89af 0x18c31d44d389a6 0x16c322487d80be 0x11da341c87d0d06)) (q (w 0x1d3433f487d93ae 0x13b4268474d8d3e 0x28662b086b293af 0xbcc1d38a1b8d4a) (w 0x1d5c0f184d70506 0x74c2ab8247034a 0x147428d80a109a6 0x287610c86ac848f)))) (q (q (q (w 0x134c2a98321048d 0x1b240318680848f 0x10c41e183b889a7 0x160c1e7853e8773) (w 0x9c60e38270943f 0x12624b5c96b0a95 0x120424a4a218902 0x13c450f89389447)) (q (w 0xf0c1da4939855a 0x1fd63fa853e943f 0x784512c4f109a1 0x14f63fa853c944f) (w 0x143a3fac1730e5d 0xd7409d4a2989d2 0xec41864a2b88c2 0x11f440f846a945b))) (q (q (w 0x148629086ae88d7 0x1a8240fc5290b05 0x2ac0724a2f85ee 0xd7c27c40ab81da) (w 0x28ce29186ae9463 0x161251ac23d0d5d 0x264a518c5831462 0x31a4c9c3fb02e6)) (q (w 0x208251bc3ed10f2 0x14241c84821870a 0x69251cc35b0642 0x1e542344a3b83f2) (w 0xf3c46d83590f06 0x7860f089d6947b 0x28fe18b800f004d 0xe5e1cb82ed0731))))) (q (q (q (q (w 0x140a1ccc1cd0a1d 0xc642494a41893a 0x216a25ac4b50927 0x235c39e4a4385de) (w 0x28f42c348d789d2 0x129c2874a3d8b06 0x291e023811c948b 0x292629b82a90b05)) (q (w 0x10d2525c38d05e5 0xc6c3944a4d8226 0x12041414a4f864a 0x294e25682f294a3) (w 0x162e46d82bd0b15 0x295635883f90cad 0x198a52bc321097d 0x1bfa52cc3f507f2))) (q (q (w 0x19ae52c866b07ee 0x197e37283fb0cbd 0x1b9617782f10729 0x197e335865f0dcd) (w 0xc761f5831d10fd 0x138e28384e30a09 0x1b9e1be838f0d05 0xfb428d80991201)) (q (w 0x24062f78801074a 0x3ba27dc4b309f5 0x21c09d89310112 0x8a40d280a505ce) (w 0xb7417082e3044a 0x1acc277858694b3 0x76c21e84470d56 0x175c303820708e6)))) (q (q (q (w 0xfcc0a185bb0b6e 0x1aba52dc15901ea 0x76426a4a5d8f42 0x1ff41038a5f8d56) (w 0x1acc2dd87b70bae 0x1ab42c3815b10ae 0xd4c1ad863f0162 0xe1432b86830706)) (q (w 0x1a4c20c899b082a 0x24c4163867f058a 0x18fc0b1885e8ffb 0x19c409c8a5901e2) (w 0xbc41ae841f14b6 0x1a4c16e82e30422 0x1a74163867f058a 0xc7c49883f30586))) (q (q (w 0x1ee4356499b8d4e 0x51424d850d0b76 0xf2c058815f0aaa 0x266c20982f30cae) (w 0x1ff4353831f05c2 0xb74163867f0d46 0x3d433847b98422 0x2c40af813b10da)) (q (w 0x104c1798657079a 0x20d4350808706ea 0x1ff435387b900c6 0xb7417182110d46) (w 0xb0c34e82c50d26 0x19fc18f893107e6 0xdd435047b9858e 0x1ff63498063106a)))))) (q (q (q (q (q (w 0x296c0a1882b0ce1 0x11dc30885bf0ffa 0x195c1ae86a702be 0x1ee4206892d080a) (w 0xb8c10883f31262 0x19fc162869305ba 0x1ee6161869d058e 0x81c0ec81db1351)) (q (w 0xd6c28386250b42 0x20ae34987fd06a6 0x11f40d282250735 0x20ac17983cf0a72) (w 0x844190850d0d5a 0xb1c33f82c505c6 0x126c2ab82c30d3a 0xb843dc855903a2))) (q (q (w 0x143609c867083a3 0x50c29cc0f101ea 0x7f428386250b7e 0x20d431f823102c6) (w 0x141a0fec6ad0422 0x20ae21e87b9928a 0x1a943388925026d 0x50c3a480f101ea)) (q (w 0x89441581fc9337 0x17ac3568211034a 0xc5c1df85f083fb 0x11d400a80f9069e) (w 0x50c03c807b08ee 0x16bc3b3820910ae 0x189431185a10b7e 0x8a441a863f0a0e)))) (q (q (q (w 0x17ac356821103fa 0x10f428640f98d26 0x11d402580f101ea 0x167c3b380790286) (w 0x15a4357404b8b5a 0x76c26d86ab0f42 0x188c103850503b2 0x20d431f804b0bb2)) (q (w 0x84407c871b0d26 0x12e4ce85eb0d5a 0x19c407cc44f0b8d 0x1d2407880f50d4a) (w 0x158c35941fd8286 0x1a92114c44d044b 0xbaa114c2290ade 0x13542e7873b077a))) (q (q (w 0xd4400784db0356 0x141424f84a1093a 0x11f4283807900f6 0x7640ed86ab0452) (w 0x16ac2eb82070412 0x1a9c0fe85bb0f6e 0xb7417182110096 0x1ab434982c30d3a)) (q (w 0x20d40e886b10bd6 0x18fc16282c70cfe 0xd4c4e1400f933a 0x1aac114847d10b2) (w 0x176410381d903b6 0xc8c05680ec8097 0x21641798101028e 0x113c230845d0d4a))))) (q (q (q (q (w 0x8a62c3822483fb 0x7f423e885906b6 0x195c338804b0b3e 0x58c0ad81550d4e) (w 0xb841718211001e 0x1a4c161869d05ba 0xb14163867f106a 0x1dfa007c99d0c7e)) (q (w 0x64017404b87fa 0x22607780e90112 0x7f642d88210461 0xb140fe845b0449) (w 0x68c0d082c30d3a 0x138c35641fd801e 0x1edc4cd8835045a 0x11e4308860b0b7e))) (q (q (w 0x195a175c21102be 0xef41e882eb0112 0x226498843d05de 0x1a8a175c0a501dd) (w 0xd3e05680b10ea6 0xdec1a8c0630d41 0x16fc1a78857028a 0x195c0af84790c22)) (q (w 0xbcc236832305d6 0xb7417086b30112 0xb0c34e82c50d26 0x3c12081a10d62) (w 0x10f417182c70cfe 0x24c40e881fd0d4e 0x1164338408986b2 0x74608080f50d4a)))) (q (q (q (w 0x2b41a780ed0cad 0xbac33842418646 0x243c0af81590cae 0x258a1a7c3230482) (w 0x142c33886ad02b2 0xd3c51e88db09b6 0x844498808903a2 0xb0c34e82dd05c2)) (q (w 0xb8c163867f001e 0x2260fe86a7087a 0x136c0ed832b14bd 0x17dc282820706ca) (w 0x9020e8c7b70bae 0x14ec17941db863e 0x68c3de835b0b0a 0x76c120c22903fb))) (q (q (w 0x14e40e885bb028e 0x84411680870d5a 0xb0c34e82dd05c2 0x18c04482e3001e) (w 0xb1c33f82c50d26 0x76e39486ae83a3 0x8a6118850b0451 0x1a7416282dd03a2)) (q (w 0x3c0d181a10586 0xb7411441d18112 0x684161869d058a 0x8a6044800f0346) (w 0x902170c7390d5d 0xb74114822d06f6 0x22400782c30d3a 0x202a007c1d10d42))))))) (q (q (q (q (q (q (w 0x24c451e858506b6 0x5bc3b94089863e 0x53409941d1852e 0x29417580e7049a) (w 0xbb4178841e829b 0x8b61f386328453 0x28fa120c09f0771 0x14bc44e41bd837a)) (q (w 0xb8e20083d485bb 0x26b2175c1a31271 0x67c27d434f82de 0x5360bc814c8773) (w 0x3320bcc45112f9 0xb8a064c0c9000e 0x102447040cd88ca 0xef622a893a85c7))) (q (q (w 0x3221eac1f909f1 0x14720c1c1830322 0x2362204c5ef0a82 0x1c08e44798036) (w 0xcbc2c644a1800a 0x1ca42408886865f 0x13e619e89fc89c7 0x132c02481f903d9)) (q (w 0x7e61a9834483db 0x13ee24a8903097d 0x1436382849d0e25 0x1344267804903d1) (w 0x12962cd84a483d3 0x13f2129c2530aa9 0x163a29cc4d109ae 0x10d229dc0050682)))) (q (q (q (w 0x171403d45419262 0x16562ca85dc8b37 0x12ea293c5270d61 0x295435145c58642) (w 0x1776504800a8b9f 0x146a2a4c49d0a91 0xeb443c45eb875a 0x18ce08984368c47)) (q (w 0x160a38dc3431135 0x86c31d453d8a7a 0x24e17b80928e53 0x155a39cc9850015) (w 0x21142c2477384de 0x15542bd850e8f43 0x202e04485588af7 0x14d417984f31479))) (q (q (w 0x20ac4ae85569057 0xacc405c80b0962 0x211629485549057 0x20ac11584b30af5) (w 0x202e4cc857b9016 0x15ea415c2a50b05 0x15444a8426384c6 0xadc113857b0a1e)) (q (w 0x1afa131c80b04c6 0x19ca15bc5690aca 0x2c4351455181ee 0x19ce33f857b8cae) (w 0x202e0ad815f0c91 0x17e610385f906c9 0x1e1242bc3ad13d9 0xda2443c319063e))))) (q (q (q (q (w 0x227617b889b80c6 0x23ca46cc7d507d9 0x78c51248e18472 0x24ee10c82d89273) (w 0x1ed24a8c0630db9 0x16c3d9495d80c6 0x18f436a4963842e 0x734117463d8d36)) (q (w 0x11862308858845f 0x108234dc09907d9 0xbdc1b3497d8796 0x237e2f488de930b) (w 0x12920d8c1b11115 0x4c0d544a58386 0xb62009c205040e 0x144099488b936a))) (q (q (w 0x164c2e080129333 0x266e1d987e48027 0x13524d4c4a70aa9 0xcdc26a49ad866a) (w 0x20824e1c4eb136b 0x2164512c47d08ba 0x8842834a3f870a 0x148c2f783b494b3)) (q (w 0x297e318885a94b7 0x1e52514c4ab1451 0x22423e4a6191d2 0x29961e5858494c7) (w 0x16124ecc9d908f9 0x13cc1794a678a52 0x29ae29a837294d3 0x8fa536c52f0b09)))) (q (q (q (w 0x81a537c51b0766 0x1144fe47438e86 0x1352538c4d90fb2 0x222a0fac1f503fe) (w 0x292a445c2990432 0x17445204387870e 0x105423e45d1893a 0x292e1c587829483)) (q (w 0x1bba4ecc19313b1 0x1bca377c55f0ac2 0xbd424b46f38aba 0x29d63a886ae94e7) (w 0xe00185b50205 0x40e0d284b30d59 0xb6a2dac2170c7d 0x15843524a77843e))) (q (q (w 0xa8e2ca82a294f3 0x1d7a212c425106d 0x1584379459580b6 0x157c2ae87068de7) (w 0x145c28c824694f7 0xbcc25b855894fb 0x8040fd8a4494ff 0x165610b85949503)) (q (w 0x1bcc37b85670e21 0x20e607b88388de7 0x1aca541c2390d5d 0xc9420f4a858abe) (w 0x2a1e2ab85550792 0x195a1a8c3510cfd 0x69c53949af935e 0x2a26031814494e7)))))) (q (q (q (q (q (w 0x29443554a8b8162 0x13bc4d64a8d8d5e 0x14a40e981a4935b 0x255e4ab84ce951f) (w 0x2de05b85910b61 0x97412c829f0339 0x16c610c874105b2 0x1bea41cc4411071)) (q (w 0x16d416c4a918ad6 0x12426583468b6b 0x2a4e10c8504868f 0x1da43a04945928a) (w 0x110c2f84a9588ea 0x158c37b4a97888a 0x2a6e25385589533 0x1aca212c4270849))) (q (q (w 0x15842b58567151a 0x16fc2ff8970884f 0x11ca4b8c6110c0e 0x4e2212c971084a) (w 0x40434e497180a6 0x2a7629a8556951b 0x15624b8c2bd12e1 0x4da54fc2f30962)) (q (w 0x2a62550c0a50576 0x15bc34e4a998ade 0x131626283649547 0x2a96132852d0aad) (w 0x24e31a85ff0125 0x1bbc37b856b0e15 0x1bde49881348ddf 0x1552553c0a701dd)))) (q (q (q (w 0x255a2aac26d095e 0x29fa4abc2f309de 0xe7421c495992b2 0x29fe0ac86748873) (w 0xadc361856d0e0d 0x1c1e2b2870a8d87 0x2aa6355856d0d39 0x1db6220876d13b5)) (q (w 0x1c26362856d0e11 0x2aae0ac81630c71 0x2ab6355856b0d49 0x168431a84c5040d) (w 0x13ea262c6110c0e 0x1ca43464aaf8366 0x1afe2b186be8e53 0x1b1e2b6855f0d8d))) (q (q (w 0x1a42558c56d0d55 0x18ea348c68b0abe 0x1dba4f0caab13c2 0x89434e476f9532) (w 0x76426d861a844b 0x2a660aa86788c37 0x2aae0b2815f0cb5 0x2ace0b281750ca9)) (q (w 0x1966330856f0cb1 0x109255acaa30d49 0x34a212c0b107ee 0x1ba2069c5bf0b5e) (w 0x1952336c66d07ee 0x18da55bc16302e6 0x2ade55b863b02be 0x107a35fc6c70d7d))))) (q (q (q (q (w 0x21143cd8801096e 0x2ae617b87ae896f 0x2ae255dc4e903d1 0x1c1c3884ab980c6) (w 0x1afc385470794f6 0xc0c1f746bf8d8e 0x1c2e0f384d88d8f 0x1d2a360c70d0d81)) (q (w 0x7fc118470d8606 0x62415882e683ff 0x8c610d860c8313 0x1c4643087210ced) (w 0xa3aac755040d 0x18f2430c03b0122 0x116c313463d8406 0x28fe0c38a3e8c4f))) (q (q (w 0x258a2cac1610b29 0x56c069496382c2 0x277e04b89de81a7 0x20e2313c52f0c4d) (w 0x5643b6483982b2 0x11e400f89828edb 0x260e17a87d688f3 0x1906320856f0c8d)) (q (w 0x216a53dc15513b5 0x1a1a55ec47d0822 0x27864f086491532 0x1ba638083f50dd1) (w 0x21fa462c2f51189 0x2a661d68891101a 0x1eb255fc3ad0865 0x112c40d4ac181ea)))) (q (q (q (w 0x15bc376481b8892 0x15b437d4ac38d7a 0x97c45a46bb8d76 0x2aac5598680958b) (w 0x5ce0b986429557 0x274a559c3cf0a3d 0x15ac3664ac7867a 0x26660c389989593)) (q (w 0x220a2c4c4db0b11 0x10ec21b839d087a 0x5ce0b9865a9107 0x1a02565c33d10e1) (w 0xe9428f4a7f94fe 0x2b3e0c38132959b 0x29fc0b781650cdd 0x2b4622c843494ff))) (q (q (w 0x1f2e07487cb01c9 0x2aea53bc25d14ed 0x298255dc7dd03ee 0x92c4e44a618afe) (w 0x27404f85229393 0x1b8e2b186e295a7 0x2b560bb81750c6d 0x1e863d082bf0b09)) (q (w 0x11e2093c127105d 0x13bc4534479800e 0x14bc5664ad785da 0x22062958880959b) (w 0x245a56cc3390865 0x10da56dc2f106ae 0x1f9256ec3390236 0x2b6442347e5875e))))))))) (q (q (q (q (q (q (q (q (w 0x2b7e1d1877e95b3 0x1dfa46cc8d90869 0x2b861be83710c4e 0x259c40683ad1121) (w 0xe9c4234ae387fa 0x45430c4ae585e2 0x2b9e4ff87848c33 0x296631f8a590d59)) (q (w 0xee2574c4a7125d 0x26042538495038a 0x2bae0c0847c8773 0xb9629482e514cd) (w 0xb52576c34906dd 0xc1c3eb42d58b3a 0x2bc61ad84ce95df 0x2bce00f801b07dd))) (q (q (w 0x2bd6350805d0c7d 0x18e60b081570c71 0x2adc331880b0d0d 0x1bec0b286d29017) (w 0x2ade0b286cc8df7 0x1b7436481770c89 0x2ade55b868495ef 0x19da57cc6fb0d15)) (q (w 0x1a02342c68502ae 0x2bee33a865b02a6 0x822329c15d0ca5 0x5c43244a7394e6) (w 0x1a9a56acad50cc6 0x146a57ec67f02ca 0x2bfe1f58553091e 0x23aa329c1570ca5)))) (q (q (q (w 0xbfc3a248eb8632 0x29fe53f86a68e8b 0xfb44f880990a45 0x23a627488e89603) (w 0x12041af88f108d1 0xbb44b649099212 0x11a61ac846892db 0x1e0a581c2590b25)) (q (w 0x2c1629485530642 0x5ce56a81730d9d 0x240a555caab0d4d 0x239e24082fd11ce) (w 0x13a4489891105e5 0x2b564d782da9227 0x194c33881690ca9 0x55c33f465395f6))) (q (q (w 0x1b6257dc69f0ce2 0x1a4a583c67d02ae 0x1a6c51b4b098592 0x2c2e164869c8d37) (w 0x2aca586c0c11215 0x8643dc4ab38786 0x225e0b18896961f 0x2c461e183c910fd)) (q (w 0xf3c4a681d30ee5 0x293c47347738786 0x1e963d28a1a91cf 0x2c4e02e82210f65) (w 0x2c563db838b14b1 0xbca58bc2191611 0x23c422f82c911ce 0x2ad450d84811212))))) (q (q (q (q (w 0x23ac4d788d29213 0x276c58a85ba91d7 0x864475867f00c6 0x1a7c3568783093a) (w 0x1a9435886710d52 0xb2434986a108be 0x2ab44848ab50f4a 0x5ac31d47a59436)) (q (w 0x18e416588eb8cde 0x1a7c50d845b1042 0x2c3a3d2cab50f4a 0x1a9c35486ad093a) (w 0x2c4423449db8d62 0x1e944b68aad1212 0x24261658a7e8f4b 0xb2434988e713b5))) (q (q (w 0x119c21e8aad1226 0xabc46d846308ca 0x239e50d87a5156a 0x2ad447382cb15f9) (w 0x1a7c50d87a508c6 0x199c2b586608f4b 0x2ad416187a491cf 0x244e2748a3c8f4b)) (q (w 0x1dca4edc4051609 0x276c55a84690792 0x2812234ca1b0f4a 0x2ad458887739242) (w 0x25b450d87a50a52 0x2bfc1e187729243 0x1e6c0e982651242 0x2ad44ed8469081a)))) (q (q (q (w 0xb0c50d87a50a52 0x118c51c4469956a 0x14a4233892d0aa6 0x119c23284631292) (w 0x286c55a87a508d2 0x11a638c893a88cf 0x19fa3b9c63911d5 0x18b41f147a58282)) (q (w 0xe0c284889e8c5b 0x504390855091d7 0x1c8602e81448aa3 0xdd4033892d0e71) (w 0x6c23c49218ffe 0x25262df872088f3 0x11da462c8c506cd 0x18d41b347698ed2))) (q (q (w 0x1c640a149db8bc2 0x2bfe1ab82f28e33 0x15642ab84b112b5 0x2c16031836692b7) (w 0x12ea587c3530721 0x1d0c0a24a07940e 0x2a22588c05b0e87 0x6ec1024b1590ba)) (q (w 0x540dd89f69633 0x82410380910076 0x16fc2d081450286 0x14d4446403b8486) (w 0x4e58c801293ef 0x17a416d803b05b1 0x35404781408077 0x1d84173408f815e)))))) (q (q (q (q (q (w 0x4d449880ee815f 0x2c6e49880e69633 0x298a58ec0870275 0x24643794a6388c6) (w 0x41c09a46f38e0e 0x187c40a470780a2 0x16e42db87030bc2 0x1784466461f84be)) (q (w 0x20562dc85b70e06 0x1d02466c5e1119d 0x246612f88cf8ed2 0x1e8e23b87a306cd) (w 0x1c5a58fc2a11275 0x45c21b47178436 0x2c8e2fa83649643 0x155a0a3c62d028d))) (q (q (w 0x272411f462d89ca 0x2c9e4d7869e964b 0x2ca6231818d08f9 0x11f24a4c9490bf5) (w 0x154a595c46302fa 0x21cc2c0431d863a 0x2cbe1e2873c965b 0x278c19580f10c09)) (q (w 0x24fc2434b318866 0x2cce25987a9110a 0x181259ac9f710b5 0x10f42c34b37865a) (w 0x9d42f3876708ea 0x1b7457b82230d2e 0x2a0459a8a450c8a 0x1b240d284f5070e)))) (q (q (q (w 0x223429b8b3313ee 0x27dc1b98a9b04aa 0x1a5e02d81428447 0x1dc2540c7950b09) (w 0x1a7c16b85e70ece 0xa441c0837d0e9a 0x95454e837295ef 0x13d451e4a9d95ee)) (q (w 0x1fe257bc1a506f2 0x1fe61bc837311b6 0x74a54eca9d15ed 0x2a7654e83730a6a) (w 0x155a35cc5510d71 0x1ae257bc537049a 0x21cc52446b98e22 0x18442df85370d72))) (q (q (w 0x202433946b988ea 0x1ae43534711815a 0x155c1e182650e22 0x2bdc3fc8a810b0a) (w 0x2a7429b867f06e6 0xe041be874d06f2 0x69427a85808d73 0x155c12681d3087a)) (q (w 0x1c4621e8a6b0b0a 0xe642ad46b98d72 0x15fc2be862d0966 0x1ad42b786cc8733) (w 0x11d430885e905ae 0x13541b6814f02a2 0x120c11f809d124e 0xdcc1e185ed0a3e))))) (q (q (q (q (w 0x15fc3cd894304aa 0xab40fb86a70346 0xde4148857d0732 0x1f74361436d86fa) (w 0xab40fb836d090a 0x21cc51e41f78732 0x7de0fb837914d6 0x1c440fb8a6b1659)) (q (w 0x227a0fbc2230d72 0x1a82111c4cf06a6 0x10f423a41f783ee 0xe6610c88d286db) (w 0x1412249c4931111 0x57441f455b8442 0x6ec02684e68aff 0x1e42828243053e))) (q (q (w 0x2c7c3a082d90412 0x17a42d085af0c3a 0x1360b585fb0c6a 0x2af2273c33d0875) (w 0x1bda30ec3890b32 0x28c09a462d80fa 0x93412946b58016 0x130e261871684a7)) (q (w 0x1edc2eb86b98a0a 0x174a361c21b0b76 0x1bde10c874100c6 0x1e1a388c4130f35) (w 0x292c4ec474d822e 0x161429a877e8f0f 0x68c29b8a308ff3 0x149426d85d08a6f)))) (q (q (q (w 0x7060e084a28ba3 0x18721e4c3c9083d 0xcc00144a38316 0x169e2d38a968c3b) (w 0x20fe28b828b0869 0xf0c218809f0769 0x143c18f8a68813f 0x1ea428f81cd0782)) (q (w 0x12ce29484b3108a 0x1a7a287c32b06c9 0x200c23e487394b2 0x1ac43ed86a89113) (w 0x15962b286aa8fb7 0xe7c47d80110be5 0x17fc04983db05d2 0x181c2b7856d0c6a))) (q (q (w 0x1f22049c2f708ee 0x6fc00681f1048a 0x35c16d808f01aa 0x19cc3d941bf828a) (w 0x87c58141f1964e 0x87616c82d7043a 0x10d210fc40315c5 0xb5a122c433148e)) (q (w 0x1a1436641bf837e 0x19ec0ab86d2873f 0x67c27a84bc82af 0x81610c82048807) (w 0x2a4a0fbc82503ed 0xa4c0ce44bd8b3a 0xb3e10182ce8527 0xdcc3ca895f0e79))))))) (q (q (q (q (q (q (w 0x9ec3e644f586f2 0x1c6416c459d8eaa 0x1a1619e8a708cf7 0x16740a1827908d1) (w 0x2c8c28244698432 0x12f625e893a8b3b 0x1a7238cc84f0721 0x23ee35787c98ad2)) (q (w 0x1842493c33d0e29 0x86423a8a318076 0x159c3524a3d80c6 0x3a419388048acf) (w 0x1fc074432781ca 0x169c0de407f81d6 0x1ec23a84770626 0x16ac3b3820906ce))) (q (q (w 0x17942f3872d0c6a 0x105c4b343138bc2 0x22c58e44178822 0x2adc53186ea8b4f) (w 0x18da1cfc151073e 0x634520480587ee 0x13da4b3c599070a 0x2c3a156c45f055a)) (q (w 0x158c38244f78642 0xb2441a46bd8d7a 0x29063bf86a08e0b 0xf2c18f885b083d) (w 0xdba4d4c9a91536 0x1ed43434a4786a6 0xf6a34cc6fd0d32 0x22e436547b5873a)))) (q (q (q (w 0x1d02365c6810cb6 0x14d454047278e4e 0xfd423948b985de 0x2966031803a9497) (w 0x24405a81230c39 0x22cc02e872100f2 0x18762b286ae8247 0x29a617783a313c5)) (q (w 0x241e14782c9120d 0x29ae0c0844d08f9 0xdc00681210005 0x23c06b80d504f6) (w 0x16fc2d982d7028a 0x20dc1ef86030bd2 0x1e52001c0b102ba 0xe9c28f400d895a))) (q (q (w 0x241c21b40378a5e 0xabc08984590b0e 0x2c61528908811f 0x35e16582c314fd) (w 0x19d434081550c85 0x194c4ec827b8ee6 0xa94058844d0e9a 0x2622058c08f02a2)) (q (w 0x208c41785870a5e 0x23c05880d7089a 0x2c655481510c3a 0x2be206bca910dd5) (w 0x11bc1658ab70ad6 0x193233ac0b11552 0x5740b086670f0e 0x1b4c55482cb0d16))))) (q (q (q (q (w 0x1936058867501ae 0x5ac47387870c8d 0x199e366867702d2 0x199c15782cb073d) (w 0x19d406b864d0ad6 0x2aa416180b11552 0x35e1618aa88163 0x1c021cfc55f0da5)) (q (w 0x1bec2af86d902ca 0x199e294851a8c9b 0x189a33ac1e313ad 0x11544c3462785e2) (w 0x5ee0bd87068cef 0x2b62345c35f15b5 0xbb43a246fb8f62 0x1d1617788808e0f))) (q (q (w 0x105a0fbc26303ed 0x57c21242638832 0x10961778718882f 0xc4a38cc1651479) (w 0xfec48c431380be 0x1d363ca8b3087f7 0x87a3b9c1611625 0xdf4475421f880a)) (q (w 0x109617884248f63 0x1b620b6c16d0625 0x200c1c58639073e 0x19340a885c701f2) (w 0x35c55482cb0d22 0x55a189c0b10dde 0xc4c0898b070abe 0x35c37782cb0d22)))) (q (q (q (w 0x188a058caa90162 0x85c33d4157880e 0x2a14355431380b6 0x18e610b8b10873f) (w 0x120a326cac90da5 0x23441ef467b895e 0x1b4e1658aa88d23 0xa36cc3f512d5)) (q (w 0xf54147400387f2 0x161440f809f06be 0x74c24184a71246 0x18743cf85290f52) (w 0x220655483d7073e 0x19fa468c3f30d62 0xd7c40f48e78da6 0x248c17988eb8b0a))) (q (q (w 0x241e29484af095a 0x7ac2598969092d 0xb243ac83d50636 0x27c1af828f05e6) (w 0x14a41eb8585103e 0x120c44083c1120e 0x18741cf8aa90f3e 0xb5c21b864c83d7)) (q (w 0x117c45385e906ae 0xbcc20f80f10c06 0x19cc18d883707be 0x248c0e3826d092e) (w 0x211412a81eb0522 0x120c1e088e7120e 0x1ac43cf85291102 0x2c430e839d11a2)))))) (q (q (q (q (q (w 0x35c36983d7073e 0x743a541eb9552 0x1bec4cd88470016 0x120c24b831b05da) (w 0xc6c192861d0a46 0x7ac3ad86b08637 0x24120f5c39f0c3a 0x14bc179883b128e)) (q (w 0x18741cf8aa90a3e 0xd7c176884686bf 0x84c0e0435f86c2 0x1a7c52c871904b2) (w 0x184430487030a8e 0x1a9c33f83f51496 0xf5636c86a68427 0xc4416486930426))) (q (q (w 0xd7c21e8795089a 0x149429184830912 0xe7c058861d0a3e 0x7ac55480d70da6) (w 0x9d41c6863e8427 0x292c35686110bd2 0x10f434f86a70e32 0xa7c0e0435f889a)) (q (w 0xb5c16d854d0536 0x184430485e90e06 0x19bc1fa8a4b152a 0x10f41af86810d0e) (w 0x12241888459089a 0x14941ea41c19612 0x18740e084830a3a 0x2aa406b86d30162)))) (q (q (q (w 0xe7c226843d03d6 0xb4c52c8b088383 0x16d41c686ac86bf 0xd7c16486930e32) (w 0x292c30885e90d3e 0x2c40e086a70cfe 0x7ac55480d70da6 0xbcc1cf844d087a)) (q (w 0x84c1d3839f08aa 0x143c21b41c18c3a 0x18c0a1838d81e2 0x18d405882c90d26) (w 0xe7c05888cd102a 0x1a7c0e081eb1552 0xf644ed43d581ae 0x8843b9805d05b6))) (q (q (w 0x1e1c42d863f0d5a 0x1a7c1ea879714aa 0x35c1eb839f0162 0x84c1d381eb0a86) (w 0xf56369867f0c3a 0x16fc2d7812305b1 0x1ab431282210bd2 0x1e5c2a2885b10e6)) (q (w 0x150c31f842307ae 0x22cc2fd838c8247 0xb2434986c314b2 0xcba1c6c22100ba) (w 0x8741b280b50166 0x16fc1af86350e42 0x1cc430886070bd2 0x216c356432f80ba))))) (q (q (q (q (w 0x48c19786a7071a 0xe1a091c2770c7e 0x864262432f874e 0x11dc164869300c6) (w 0x1e1c353832f0d5a 0x1b4c33f86ab0246 0x2c455483a70382 0x35c2a18b270c3a)) (q (w 0x7ac1ea839f0426 0x1aac09187870f2e 0x2aa41eb839f0162 0x70430e8213074e) (w 0xf5433f8543164e 0x1a7c36980d703d6 0x35c34f412381ae 0xe7c57087968383))) (q (q (w 0x18740f5854307ae 0x1a820f5c1230d42 0x1cfc41a41238246 0x1cc410c86110076) (w 0x1ab416480370d26 0x2aa409181eb0162 0x7060e0839f0c3a 0x7ae1cf80370c39)) (q (w 0x48c0f583730381 0x70457086a68383 0x19fc1cf861d0246 0x25ea091caad0da6) (w 0xa5c3a3884d075a 0x48c35180b104ee 0x46445b41c18c3a 0x2b442b83f10236)))) (q (q (q (w 0x152c31785bf0282 0x27cc28f84830a4a 0x70434e8aad075a 0x187409186a30162) (w 0x1f7c19c87d48383 0x120c17e8ae713c6 0x27cc311878507da 0x1a8c1cf8acd075a)) (q (w 0x2ab40f5c61d0246 0x2a0e0c1c107e6 0x1e5456e87e511f2 0x7ac241840b0e56) (w 0x2aa455683ad13e6 0x48c351839f164e 0x84e16885430c3a 0x239a197c2cb0cfd))) (q (q (w 0x19c20e0c2130382 0x7041cf8aa9011e 0x119c38a88da811f 0x23e0478aac8383) (w 0x23c109c2c30d3d 0xa042be8434811f 0xc6c57f85868673 0xeb40f58acd157e)) (q (w 0xe7c30e81230d46 0x23e0478aa88637 0x7ac18f87950635 0x1a8c1d6875b0e12) (w 0xce430e839f0246 0xeb43ad851f0e12 0x187409186a3073e 0x23e0478aad0637)))))))) (q (q (q (q (q (q (q (w 0xc0c002870d13d1 0xce650089fb1412 0xb5a1afc7151311 0xb0c06a86cf0242) (w 0x19e433185e90b66 0x152c4b5862f0d76 0xfcc568831b0162 0x113421e8857015a)) (q (w 0x20ec395839f086a 0x14940f5808f01e2 0x1a8c55683ad0a3e 0x2c9a058c61d0246) (w 0x1d6c39580b101ae 0x2ab41d681eb1076 0x48c351808f01e2 0x11f2047c61d073e))) (q (q (w 0x10c4f740b1831e 0x10fc33040d5807e 0x11dc23a83f70cda 0x13ac11140d787ae) (w 0x3a40c8802e8243 0x8f4291419181d6 0x212444741eb8762 0x484465423d94ce)) (q (w 0x196c39786d48637 0xe3636786d10dae 0x1a1c36e86f70df9 0xf663a086ac87ab) (w 0x8065338201111d 0x179c2ba876708e9 0x102e11082d90bbe 0x2aa21fc9510d0d)))) (q (q (q (w 0x18c36f40ab8336 0x283c21d44978d1a 0x28ec26c44b3886e 0x22ac26a450f899e) (w 0x15161ac846c8a47 0x12ea2bac7951569 0x12ee0d0825314a2 0x15f647d83210f51)) (q (w 0x15f22dac09d0ead 0x29ba2bac575063e 0x15f647d808f0906 0x8922efc3250f35) (w 0x1b8c35b45758aea 0x193639b81428c5f 0x198624088850a1d 0x2ae2296c52d048d))) (q (q (w 0xd0c46c466382be 0x19b655f83ad10f2 0x5fe014817f01cd 0x15f2337c52d0a1d) (w 0x27240d28845095e 0x15d43a38201011e 0x15f647d82250a52 0x9a43ab810d057d)) (q (w 0x23c4e481a50afa 0x23ec53382010e8e 0x1a1a086c2250aea 0x1b2c301865511be) (w 0x3c41ce83df106e 0x10dc2198aab0ce6 0xa0c2638ab5141a 0x80412a8269057e))))) (q (q (q (q (w 0xfcc0d08a670522 0x24b435184150826 0x223c08684ef03a6 0x8942ba88fb0a52) (w 0xf042198ab484d3 0x131c422832505e6 0x24b420a8269096e 0x43427781d30826)) (q (w 0x15d447d8529111e 0x177c25d4269844a 0x9a40d2824d04a6 0x223c533810d09d2) (w 0x23ec2ba82250402 0x18442f4893a821b 0xf6c51786a884a7 0x1b142b786f484d3))) (q (q (w 0xabc3294325821a 0x44c07c42a5854a 0x15d61c589668977 0x2034410838f0849) (w 0x141a212c37f070a 0x12744c2857d8bea 0x17d62e787da8bbf 0x117e22f845b14a5)) (q (w 0xd92329c81f0d5d 0x93c0734679865a 0x14a40e9424f81da 0x1aee17a8b048d6f) (w 0x1b0e27488a310b5 0x1b2e36681610c8d 0x192e328849d0c95 0x1412328ca8d0d49)))) (q (q (q (w 0x1fec23342d585aa 0x1b4e0038a2c8da3 0x23a36ac85914d5 0xdca11cc61d0472) (w 0x21ec2ab46d985e2 0x14ac1d389550a3e 0xcf41bc837313de 0xc5c2cd85068dbf)) (q (w 0x1adc2724317862a 0x2b4a272ca670f36 0x10041f6459b8902 0x27a448146e3874a) (w 0x1bee24082fd149e 0xe942f788011161 0x11962328a6c8dfb 0x1a52384c6771049))) (q (q (w 0xe2c401469592aa 0x80610084e48e5f 0x284c52281c51301 0x1e6c20a8a86838b) (w 0x1e72272c5290e22 0x186c26c471182de 0x58433f461b899e 0x26fa3a5c69f0c7e)) (q (w 0x1ce418187578682 0x26ec52782f28e73 0x27ac1ac84328eb3 0xe4e44383ad0726) (w 0xeb603480bd029d 0x14405482510271 0x249438f40a98012 0xbbc27c83a70942)))))) (q (q (q (q (q (w 0x85c02d803a8273 0x128629488ea84a3 0x1d023b9c2190c19 0x97e12f83f91142) (w 0x139a1fcc5ff07b5 0x22223cec09b012e 0x68411b47d58716 0xca40ea84be846f)) (q (w 0xca6448880c83ab 0x9ee13d837f14fd 0x20063f687930a3d 0x207e0838065029d) (w 0x21fa41bca4705e5 0xe2642d8389074a 0x20da424c90d10fd 0x123c58048378606))) (q (q (w 0x2641f8484d87d6 0x146e28d851f091e 0xfac426848f03d5 0x168a28dc51b0a9e) (w 0x1a14565451f8b22 0x168e22c86328b23 0x216420382630de5 0x9c03b42638c3a)) (q (w 0xbdc1fa83e0804f 0xcac21e889480ef 0x10ca379c43b086a 0x16dc195860706da) (w 0x1bcc07881430c0a 0x1f3400a88608de7 0x15dc3c4875f0626 0x9443088475088e)))) (q (q (q (w 0x161a02dc05b042e 0x298439e4347868e 0x6560ca8780909b 0x124a430c8e91225) (w 0x56c3904873894e 0x19e63d5867890f3 0xe223d5c2850b0d 0xabc2c3438986fa)) (q (w 0x80422f87a890f7 0x21fe1e2881888bf 0x220602e88c50e41 0x222624088f71181) (w 0x2a244aca210d5d 0x2a6083817b079a 0x1aba1e6c4a10d5d 0x27cc35742838506))) (q (q (w 0x22863ac866c8943 0x8fc04e80a10869 0x1d1c047844d1392 0x22c622684349157) (w 0x298a459ca7b0ce1 0x1d6c35748b78572 0x230649689588eb7 0x1c04787510c39)) (q (w 0x63c25d461d8012 0x1b4e36986ae8ea3 0x19e2465c3f307bd 0x18da33cc87900ba) (w 0x195231dc63b02ba 0x58631d817102c2 0x18ee24087b109c5 0x210a01ec03d0b2d))))) (q (q (q (q (w 0x1aba299c8ed0a66 0x147435745318a62 0x120624086ae8a3b 0x121a29fc5110a7d) (w 0x145435744878a22 0x146628c86ae8a2b 0x1aba289c5130d5d 0x14bc35745298a52)) (q (w 0xe961d286ae8a5f 0x1aba1d3c3a70d5d 0x14441db43ab8756 0xeee28883ba876f) (w 0x1aba1d9c3b30d5d 0x145c35743b18762 0x14ae29586ae8a2f 0x1fba32ac7fb0d5d))) (q (q (w 0x144424247ef8a22 0x1fee41686ae890b 0x1aba416c8930d5d 0x228c3574879911e) (w 0x189e31386ae911f 0x1fa2449c8ed0d5d 0x18c435747e98a22 0x228e47886ae8c63)) (q (w 0x1aba466c8e50d5d 0x17b435740cd819a 0x17be2f786ae8bdb 0x1aba16ec2dd0d5d) (w 0x23bc35747d38fa6 0x2366288891e91a3 0x1aba3c2c7850d5d 0x144448b42b5856a)))) (q (q (q (w 0x23964a986ae91bf 0x1aba40bc8170d5d 0x144446e48e792ea 0x23ae288898691bb) (w 0xb8a476c98f0d5d 0x26ec35742e38a22 0x5e60bc86ae91df 0x1aba478c9f50d5d)) (q (w 0x1ccc3574247848e 0x23e650886ae8e67 0x90247dc9410d5d 0x144417542418a22) (w 0x1e7e3cf86ae85d7 0x1aba204c4090d5d 0x188c35744e389c6 0x17ae2f586ae8c47))) (q (q (w 0x1aba480c9010d5d 0x144429e48f391e6 0x211642286ae8a7b 0x1aba483c94d0d5d) (w 0x250c357490993e2 0x221e44386ae922f 0x1aba42bc8570d5d 0x299c35748e191c2)) (q (w 0x1e6e3cd86ae9233 0x1aba48fca5b0d5d 0x26c4357494194a2 0x25364cd86ae9287) (w 0x1aba421c8430d5d 0x12dc35749519532 0x1d163a286ae896f 0x1a2a4a9cacd0d5d))))))) (q (q (q (q (q (q (w 0x144433b468b8a22 0x11e628884788cef 0x1aba4aacad30d5d 0x2b94357446788ce) (w 0x259e55f86ae92b3 0x1aba4b4cae70d5d 0x29f435742e585ca 0x199e33386ae92d7)) (q (w 0x1aba3d4c7a90d5d 0x20fc35749759446 0x25ee57086ae907f 0x1aba4c3ca5f0d5d) (w 0x7043574037806e 0x25ce4b986ae8383 0x1aba259c5110965 0x19b4357498f951e))) (q (q (w 0x1b0e36186ae8cdb 0x1aba368c6d10d5d 0x14b435746618cc2 0x8f611e86ae8a5b) (w 0x1aba35bc6b70d5d 0x7ac35746df8dbe 0x19be33786ae83d7 0x1aba232c4650d5d)) (q (w 0x139435746fb8df6 0x166e2cd86ae89cb 0x1aba3acc7590d5d 0x55c35748019002) (w 0x98e288826282af 0x1aba100c2010d5d 0x209c35746fd8dfa 0x1b8e37186ae904f)))) (q (q (q (w 0x1aba1c9c3930d5d 0x144438441398272 0x146e28d86ae8a23 0x1aba1c4c3890d5d) (w 0x117c35747099566 0x222644486ae88bf 0x1aba450c8a10d5d 0x2a943574997932e)) (q (w 0x18ee31d86ae9337 0x2762299c5330d5d 0x141434646af8e5e 0x26c63db85048e5f) (w 0x26ee0ac816f1395 0x1592197c159065d 0x161a4edc567077a 0x276c49649e986b6))) (q (q (w 0x27ce2ae86b293e3 0x13bc4da49f193e2 0x4c39581d9136b 0x1d0414d829f15aa) (w 0x1ab434f893b0432 0x168435985110586 0x159c2ae85650bd2 0x19c41f984730c22)) (q (w 0x12244f882c90d26 0x127e24f860c8027 0x127c2e687690b61 0xb0c356869f0432) (w 0x1ac41f985650a22 0x111422186a50d66 0x19c400984470882 0xcbc4f882c90d26))))) (q (q (q (q (w 0xe1431f40138ce2 0x276c359416782ce 0x4c353880d0aba 0x2b141c186ac8027) (w 0x1ac4164869307e6 0x59c00986a913e2 0x19c440684070cae 0x20942b241678426)) (q (w 0x1cac32b8ac50d5a 0xcbe34f86b107e6 0x110e10c849d0c19 0x1acc19788eb0d5a) (w 0xb0c34f816f0aba 0x4c35481670d4e 0xb2434989f10d62 0x4e33883f31262))) (q (q (w 0x1f220b3c15913a9 0xfcc23b40138026 0x11164c286a8865f 0x2c5c16c87f30a09) (w 0xbc419b88de893f 0x1a7c24f86ad104a 0x1edc34e85650586 0x184430585e90ad2)) (q (w 0x1a9421e8013065e 0x19c44dd86710882 0x127e16187c8865f 0xbc419b845511bd) (w 0x173610c8a588b63 0xb2416586930cfe 0x209434a86ad0d42 0x4c3e485650b62)))) (q (q (q (w 0x1a7c0b784730c22 0xcbc1f98671093e 0x1e1c31f432f8ace 0x98c1658672893f) (w 0x4c19786a70f92 0x1f4407887a484c7 0x187c348839d086a 0xb0c34f8b2702d2)) (q (w 0x1ac422686a30f92 0x237434588590cae 0x159c226867107e6 0x98c009832f0d4e) (w 0x10542d8856484c7 0xcbc353856704c6 0x60459340138026 0x4c4f94181830a))) (q (q (w 0x3e00782e68027 0x1f242b3868b10f5 0x4c2318405082a 0xa3a0c2c55d0d66) (w 0x132c45d83b70142 0x44c319821f149a 0x159c2b288dd055e 0x1acc0c284630f92)) (q (w 0x3e2050c0130aba 0x195a07cc17d0212 0x21f41db815f0e56 0x18cc03180950656) (w 0x1a8433f83c1026e 0x2b4415784590d26 0xb2441486950596 0x15742b281130d66)))))) (q (q (q (q (q (w 0x4c1f987c90ace 0x84a09bc0a10d4e 0x9ac007418582ca 0x57c0b286570d3e) (w 0x98e161810c82cb 0x5bc14b825308ed 0x28344b386710f2e 0x12742be425388de)) (q (w 0x76c35186a91152 0x1a8427b8319110e 0xcac1a9833d0722 0x742135c46f0d5a) (w 0x28341298671087a 0x1f2410c86b104d6 0x4345548225156a 0xb1c165869f0d3a))) (q (q (w 0x249c1a841d18d5a 0x3d43cb885f00ae 0x1e54338888702b2 0x2aa411287c908b2) (w 0x94e33f846f0d3a 0x944350873f0c7d 0x11dc34f86110e32 0x221c0ac82c30f2e)) (q (w 0x114422c87950ce2 0x1952135c43d08de 0x15cc3cb862312de 0x1acc1cf87330d52) (w 0x10f423786ad04d6 0x9ae35883591262 0x18fc197c2510425 0x1c641094573870e)))) (q (q (q (w 0x18fc39f86a10afb 0x18442b986ad065e 0x1164338815908ea 0x94c21e867f08a2) (w 0x1a2e16182528c1b 0x85404880170079 0x29645448b0506ca 0x17a42df863501fa)) (q (w 0x1a2c30886070d3e 0x1acc358843d08ea 0x193433f80630c1a 0x19fc031843d08ea) (w 0x5e129867f030a 0x18fc345805b0d3d 0x268c1358381030a 0x1acc2ae80170d42))) (q (q (w 0x108c12982770c1a 0x20d445940178cfe 0xde41c088db0c7e 0x136c415869e807b) (w 0x12743dc85010432 0x14bc1e188430d52 0x1ab4197863f0e7e 0x182c2df87b7007a)) (q (w 0x10f410184750c22 0xd9201ec5610d66 0x16fc31a8143085a 0x184430386a106a2) (w 0x2ab40c28475007a 0x5c3528ab50ace 0x5e21e867f0d62 0xc840818a390b15))))) (q (q (q (q (w 0x14a4338865704ca 0x105c38c84e50f52 0x19fc23780170eda 0x1a841ac8931087a) (w 0xb0c34f86a306a2 0x1584359856708ce 0x111201ecab50d4a 0xc6431f804d03b6)) (q (w 0x86441086710642 0x1e9c22d84630f06 0xb0c34f803d0d4e 0x1a841a884670d46) (w 0x15ac5568567156a 0xf635285610d66 0x1ea40fb86b70b89 0x1dec3538017084e))) (q (q (w 0x1584359803d06c2 0x24c43528567155a 0xcbc308403d86b2 0x61439f84750c7e) (w 0x1de4353843d08a2 0x2c7c33840fd821a 0x1cfc1c084530d5a 0x16c308863f0bd2)) (q (w 0xb0c34f8afd08ea 0x43413b80fd0d66 0x19fc3bc86a7002e 0x3f601e8423087a) (w 0x18fc1c383c30de5 0x2bf438c805b0d5a 0xf4211843d0cfe 0x11bc07e83510d42)))) (q (q (q (w 0x84c00b810d04ee 0x16e00b810d0d66 0x18442b9857d0d59 0x16c228818508ea) (w 0x10f433f8017021a 0x5e07e86a1007a 0x1a7c54489330ce5 0x17ec02686b10b7e)) (q (w 0x1a8c35489850bbe 0x55410d888703b6 0x19c431f855d0abe 0xc6435686b3073e) (w 0x1134227838b0642 0x5c35388031036 0xf407e86a106a2 0x217200bc67f1262))) (q (q (w 0xe4201eca8b07ee 0xbcc33683fd104a 0x221c4d38353108e 0x5d44e5404d92ce) (w 0x54c4e5405b82be 0x118c07ec67102d2 0x40e32b805b0d4e 0x5ac10ac49f0d4d)) (q (w 0x55410a425382de 0x94c34f89d502b2 0x2a081c103042b 0xb2c55a42538e0e) (w 0x2ad2135c45904cb 0x1a9c135867f030a 0x40c338845908c6 0x1d8449e8aa88207)))))))))) (q (q (q (q (q (w 0x61434f82b9001e 0x40c0a8867f15fa 0x1ad20c2c7870d4e 0x1f403280690eea) (w 0xb340e8869280d3 0x29c1c387870d4e 0x6940e680e480fb 0x5ec15d82bd0fe2)) (q (w 0x1a4046807d0276 0x4b4044817e80fb 0x1fc40a787750252 0x1a6034807d00a2) (w 0x1dd44b88aa10349 0x61403480290056 0x19c2034c10302a2 0x195a034c069042a))) (q (q (w 0x2ad203ec06901fa 0x1a9c07ec2cb01f2 0x195c163869f02ea 0x1a7a0bac07d00d2) (w 0x57c0ae86a7116e 0x195c03e81750cfe 0x28aa034c15100d2 0x11f4007885901c6)) (q (w 0x58c15c86570d4e 0x54433f874b02b6 0x1f6034863f0206 0x283455a4103858e) (w 0x2cac20882cb0e76 0x5dc0b886a70cae 0x18fc03e81030d3e 0x5ac4e5407d80d2)))) (q (q (q (w 0x18fc03e867102aa 0x2c84352406980d2 0x1f635982250ac2 0x18fa081c1670d4d) (w 0x55432b86a713b2 0xb1c33f815302b2 0x40c33841538ce2 0x24c43ea8a788207)) (q (w 0x18fc03486b302a2 0xb1c33f815302aa 0x286a081c1030ce2 0x1a40b486570d5e) (w 0x5bc353816b0c7e 0x40e33881030d3e 0x54e17883d1064d 0x2c34f83ad15f9))) (q (q (w 0x4bc09480a305ce 0x4be081805102a2 0x1a94173812d0a81 0x2bf42b083c10d3e) (w 0x39418f87f105e6 0x1acc0a8812f01de 0x40c028835d00d2 0x2a9c4104087810e)) (q (w 0x5441ae808710b2 0x5ec3f840878206 0x169c2e1869f15fa 0x54407780e51262) (w 0xb2c112412d8206 0x267434f812f95fa 0x23451f812d014a 0x40c0348151010e))))) (q (q (q (q (w 0x259c1708aac825b 0x13dc4bc81370972 0x6c0eb80ed0642 0x40c158801d003e) (w 0x54457e869f05ce 0x10c21b8a78803f 0x4c4095801f0016 0x2bf434f82e704c6)) (q (w 0x28c39f8387118e 0x20c03486b3014e 0x5440818a3f025a 0x2c644ef80e4803f) (w 0x40c0a88087003e 0x28fc57e401f825a 0xac458d813a8107 0x37c081815104ce))) (q (q (w 0xe1c117408781c6 0x18b40a740e5811a 0x20c07180df020a 0x1a7c00f810302a2) (w 0x416178882081bf 0x39449881fb0b4d 0x2bf416688c7011a 0x54417880df020a)) (q (w 0x1a7c00f80e30206 0x38e42c812e81bf 0x37e34f806901be 0x1a7c06f805501c5) (w 0x21a06fc10300d2 0x40c06f876100a6 0xeb40054087803e 0x1fc407380a30252)))) (q (q (q (w 0x40c028808702a2 0x14c3b0869f0106 0x232028c01f0206 0xb040e6810f0e6a) (w 0x4ec04b824d034a 0x15d422e87c3026a 0x20e081806902a2 0x53456781fb0581)) (q (w 0x194083808d0596 0xb440418afd0fe2 0x21c081806902a2 0x20e00f80db00a2) (w 0xac404689df0265 0x5441308267133a 0x2bf206fc0db0206 0x20c3f880e39042))) (q (w 0x7c02880df0d3e 0x4d42ae86d0820b 0x19c021803f019e 0x6c082800900ca) (w 0x40c03486b302a2 0x10e00f805101b6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,299608693548106155414811566105),(6,9335174025712856965339),(7,106115490054304),(8,15090940898005362073618),(9,14563901555),(11,14832353327),(15,828746453807595553),(19,370271081194294296269087961412092477669382),(27,1139531116543623282),(29,130868618266211813188427790),(30,29319661214933794181865497),(33,5645383809823046434849),(37,123709622509775),(38,9335043413626007961714),(40,689130467044163617),(45,6509830169),(52,2072609),(59,103367622153040725921095702),(62,138553230704799),(63,65288783350142316842197135),(65,64380945278288826129195041),(67,977365241510821921),(68,16980320444),(71,1917106),(73,2312449739784081361134948484120599),(79,121510397894811),(80,15101272179),(84,544759207414955676838015410315),(85,304924905965468774488509382595634906923144),(87,7121289985950399856793),(88,1013430876934512797),(91,3172948079714691530758),(97,118208171532426),(100,117658348617879),(102,9335020892325443477618),(105,130869503709918554684006414),(106,120409946185867),(107,106394770266968805148909600),(111,477900773628697772533237219361),(113,954849992152457249),(114,35228436569034580907816840072040382600),(124,123709756268701),(126,15100797085),(129,1277985),(133,102814874558598),(134,2039994),(144,8892389113699881304269),(145,15704932439),(147,76473561115163589048770715),(156,4766908538978287230469930816168050),(163,26297162157915291007500302),(164,1013430876934234263),(169,8154420248466060157078),(171,8302021239695461113970),(176,711652313672458273),(178,9187325313404742410271),(182,794786824587141553511416922129),(185,1008911879848984609),(188,9335070435223637811314),(189,8117283551094550700171),(192,1117016413451837497),(193,963876433935130769),(196,7121271971551621914777),(200,4381495708741934918596408827347078),(202,1013430876330533017),(206,222104838832168),(214,1044962122311000233),(216,1040455772629491847),(222,1188999232510689289),(223,435608955238943130092068502454892681674762),(224,626464461073684928479320195186),(226,9187564045975429071022),(233,136905573990569),(234,136355549880457),(237,1058473471284658290),(240,1085496717980590253),(244,8707921672960638042284),(245,1017931725836279922),(246,130305752514731),(248,41210408780404306781052505768040062990),(250,129206173704365),(251,9335174030111171772494),(252,119860593516682),(254,8855504629451973951669),(255,8855504605810728960144),(256,1139547609688113266),(258,11142342363015744405542),(265,1531968),(270,117277610963797497126060049),(271,9335110970919221928151),(273,1062978719844090062),(274,2064570),(276,1008925627905581208),(278,119861331779735),(280,34155991763778151293124625),(281,1080969475564880016),(282,9187577558973267247304),(283,1080969475833340048),(284,15705006261),(285,99517816004722),(286,9335174018562608398450),(288,121510196109427),(290,66499000698567076326113426),(291,1121530463406276722),(295,7969808679346279465096),(296,15975173127648921772049),(297,968384431072100490),(303,299615645498780756036223762457),(306,1786015),(308,12618608887587232473170),(312,1116998273120764071),(313,136352328261784),(314,11806208971939372072977),(317,932350686586437665),(321,1139547610694828146),(329,14905261979072161218600),(334,7969961830324536705174),(337,37478951172067865624117276),(338,9334903784441547784225),(339,103916399558813),(342,1139534414541709485),(344,106115557032093),(345,139101174472872),(346,9335174018015335997554),(347,15704998003),(359,105565599809583),(362,4169450585156269572144),(366,1139540462795399282),(368,74962256311735308865028210),(369,9187460451637516640371),(370,76473745560084678739951730),(373,9335169523209788039283),(386,968389382498762887),(390,8486470663288824971398),(393,19647258389713345988214801),(395,34155438253347557710372878),(397,9335137998015014060238),(398,75264635318065312367788238),(402,14631256184),(403,66800678634040638034854036),(404,8670983144970735247570),(409,1139531116141191322),(412,8523413693781327339694),(419,9335043406478376927403),(423,4612122915974116933661),(424,113260301246479),(431,1067469673812541582),(438,193528878342176),(441,16174973135),(451,16174973073),(452,8892366595151854493810),(454,5030631862445970881631764957560864),(457,8265127751551598854258),(459,131956429406352),(460,4169432570757491580960),(463,2064618),(466,118211795902578),(467,120410819158130),(469,117112149532786),(472,118211661160562),(473,120410684416114),(475,963886882650996851),(476,76171514199766513923932334),(477,981902380672106611),(478,1139539913039519931),(484,8265136759850902552728),(486,1139547608681250930),(490,39881383643377746458808254021031510048),(492,11806997106822568337440),(508,1860035030454779974),(509,36574175444388092030746649),(513,9335169526511208628397),(516,9298276030114096889970),(517,37783101264002722077868049),(521,136903761952921),(522,136904298930380),(523,436899197472727065),(530,123709487816849),(540,990912328102002771),(543,8265069173412978876431),(545,299615645461932316530670166048),(559,9335174024612942643314),(560,1013431426757140633),(562,1139527816330846322),(563,995415378846400626),(564,279794096099992167325771186190),(565,76170628652458287555674268),(572,981902925864427635),(576,129208120270962),(578,15436898419),(579,15705333875),(581,108208048433055081740124230),(584,124807925784691),(585,1044962122311319758),(587,8855364983772758269967),(592,1017933926738837618),(593,132506251927705),(594,36271648864101102483046444),(601,8080637785666051260531),(602,1085494518957547689),(603,5132066192176010650078611258933362),(605,1013430325232271517),(606,4169450585156269498400),(609,91278068836016347458822161),(610,13023883244633002991630),(617,7600923336362504347663),(619,129207784546474),(622,128651249983597),(625,71032952232058840738758770),(626,76473745564587181741637746),(627,1058466323049865370),(634,1139543212648259791),(636,1058466322848104590),(637,9150666051479267508390),(646,9298276032309361516649),(647,1058470170803470504),(648,76473708761182572748939379),(649,134705409843314),(650,134705409581170),(651,134704335839346),(652,124808731189362),(653,75264229494198740293148786),(654,134155586650226),(655,145686498721798),(656,1099002567986659442),(657,71335294236808805858263178),(659,136347831410803),(660,139104933027954),(661,136905641074802),(662,1121525514999603314),(663,139104664330354),(664,139104664068210),(665,76171477279255118063509618),(667,9335174029561348718773),(668,9298240006267967209642),(669,8671005660219421343883),(670,9335169523759611019379),(671,1117027411990839411),(674,1135030266232471708),(676,13872496542763753201720),(680,86445058993852977741291542),(682,1121530463137374361),(685,1657386792527601681),(690,1917043),(691,1785971),(698,136904298438801),(701,117657944973335),(703,10551929459065653248025),(708,1139544860908814445),(710,213856219643910),(711,8486466158039661658246),(712,8670987648569691291822),(713,213308745809960),(714,2398346971400487747601),(715,222652312666118),(716,123709890822301),(717,1058472916428152946),(718,4169450592853790425102),(719,3514655),(720,3547439),(721,1139531115805499549),(722,3318025),(724,3350797),(725,3481873),(726,3514641),(727,3547409),(728,9335110967620351402099),(729,3547417),(730,102266997989531),(731,3383583),(734,128105185640615),(735,3547423),(736,3186983),(739,1013430877135569050),(740,3186987),(741,990912328437547147),(742,130870389293264374365159455),(743,136353804386393),(744,7627097208897392872371151748735037),(745,1445681871819456526),(747,3481903),(749,4169432561411038691342),(750,1040455768535589002),(751,36574175471421786570489870),(756,3547457),(757,1099002568590942322),(758,124259646742642),(759,124259109585010),(760,224306009833544),(762,113648177664781274600841272),(763,3481935),(764,2914918856409968099342),(767,3383639),(768,3449175),(770,2914918847612801204238),(775,1040455772025503878),(777,2941249),(779,76473745650166570851860680),(780,1058466873409265803),(781,71032730740470031088738318),(782,15705006227),(783,710654055225011278907630157849),(784,23879015370781403396653070),(785,986407080079450226),(787,9335133493865563725938),(789,3088737),(791,138552291049550),(792,9187564043226247241842),(793,990912328102273181),(794,3383631),(796,19646778751849431402987537),(797,4888642616122284800380874622828658),(798,1080969473349263407),(800,119859250855952),(805,9150620967646654177296),(807,1080959577744744497),(808,119859249930267),(809,1139547610761625714),(810,986406529451376754),(812,119859250921496),(815,1117015867252736089),(816,75264303281175584350568562),(817,255044967790932804961032200217),(818,9150621011629736509529),(819,1139547610090717298),(821,1117015863091470423),(822,8670960626972531286130),(823,9187537018878160076914),(825,117658348617751),(826,1085496717980688557),(827,9335169526510470668403),(828,32342123337914160232185873),(829,1121524965713928361),(833,927828394320977935),(834,1058470171944542347),(840,42041297796418856933272514776873041942),(842,1058466323519627468),(843,10551749296938616569873),(844,326708294157513406181957256344753058005006),(845,7969961829223145652376),(855,123709756219537),(859,1139547609419292786),(860,911215146982866859038366490641),(861,1504311682250694687),(862,138553901662310),(863,16913350842),(864,1080982122230399088),(865,1139543212648308850),(867,1040450275608486038),(869,8043645186436696907807),(873,8486470661086043594866),(874,9335065931623406231705),(876,16174932173),(879,9187564045424867795058),(881,968391028141899890),(882,131955691208848),(883,1085491215857999887),(884,9298167937122211668057),(887,16913350874),(889,66196436693304502038814734),(891,279798327561762288056119066655),(892,1292568830941724704),(893,8671010164368401842290),(894,8338896712343852466290),(897,3449209),(898,102814001127439),(900,121510330515570),(901,1058470170803527819),(902,8523373161384681005198),(904,29319845722916825407553565),(906,113813011112078),(907,11142342353119804121105),(909,1058466323049701515),(910,69518842983037269615321177),(911,1058466873409683663),(912,10551893412126692392977),(913,6420237140058287759494),(914,3088705),(915,299616552525263421529146122272),(916,8855148803289835233310),(917,119311441690777),(918,3383599),(919,13577884589029465653278),(920,1585320401054474271),(921,76171182131349938308202610),(922,83022926962826),(923,2892063),(924,71032915271017248731816070),(925,14564360395),(926,1139544862318485724),(927,14228775057),(928,11806425149669892284448),(929,14508844018487257410486286),(930,75264487744117670493724786),(931,15705260218),(932,10551947470165694996494),(933,105563720646689),(934,626463856315559594362614833166),(935,124523824041332731275509792),(936,1013430325635145885),(937,14430052502),(938,14508844018487257410519054),(939,1058459725174530187),(940,1058472920589369458),(941,1139547609016713330),(942,1139543212648317130),(943,19647258394216945615552526),(944,106115288629401),(945,1121530463808848073),(946,7969714099905478328377),(947,3514721),(949,176478126571552),(950,436899193714614286),(951,16913219770),(952,193529079627808),(953,34155991763778152501207072),(954,87421711769734),(955,9335174027361318961352),(956,123709890977999),(958,1139534415280070816),(959,15101231311),(960,1013430876330262681),(961,139103322218696),(962,986407080079966322),(963,139103321661585),(964,19647258394225192422604814),(965,113810124980367),(966,1445722008624758840),(967,26599578080260235488083990),(968,3088727),(969,136355885326525),(970,139103053766856),(971,136354475982937),(972,2892119),(973,1139547609419415666),(974,1058466322848080019),(975,1139547610090455154),(976,76473561092630749182853276),(977,3579064710502268796942),(980,1139547610493419634),(981,9335115471767922434203),(982,2914900833214291722257),(983,26599578080260235488075790),(984,8892389117548709028058),(985,19647110820264355939139598),(986,1540347076943732806),(987,3481969),(989,129206173802669),(990,138554573168812),(991,109411541598346),(992,128657491845258),(993,136352328261805),(994,968387732895285383),(995,98967926169768),(996,1523827),(997,455612715245090992391564951686),(998,19647258394225192691040270),(999,117657945956491),(1000,990912328639144095),(1001,75264524660127114651353202),(1002,1013430327178428561),(1003,1058466322848465038),(1004,129207784038539),(1005,13873068562588591915064),(1006,1139543212648317098),(1007,1139531116342493384),(1008,986406529451647123),(1009,8080642289267893158022),(1010,990912328974688403),(1011,139104060407989),(1012,9335169523761758765171),(1013,139104597278829),(1014,103916332540050),(1015,1103499570611110003),(1016,87421443301514),(1018,36574175471427282584936465),(1019,1013430327178813600),(1020,9335174021314072142012),(1021,1017933926604423282),(1022,112711619043343),(1023,1040449725315760270),(1024,74961555222847426533671026),(1025,123709890977992),(1026,5608458770086332391440),(1027,995413729243398294),(1028,121510464995478),(1029,1008893188151312417),(1030,123709622509772),(1031,7084401006900703273116),(1032,968389382498336903),(1033,14228750535),(1034,710654055225011279457386168352),(1035,9003029041347177382002),(1036,9335151511563212128460),(1038,15638102220),(1039,5903674262249538723979),(1040,15101231249),(1041,123709823721632),(1042,1139543212648243404),(1043,986407080079573106),(1044,1139539913039519898),(1046,9298276030116244635762),(1047,1139544861244612796),(1048,118211594494102),(1049,79167991570447),(1050,95667175546895),(1051,8523364152535823220878),(1052,3579078226246335963158),(1053,120410617782426),(1054,6973675491067398676618),(1055,9039895508444775866482),(1056,15503794342),(1057,1099007517198532722),(1058,1139547610493157490),(1059,8634067138824709456076),(1060,1035946675981140174),(1061,11806479192865420607517),(1062,76473561187229983072297136),(1063,8855450584058294812829),(1064,16175079440),(1065,188572754444320),(1066,3579064714900315308054),(1067,986406526230118514),(1068,123709622419609),(1069,16175079636),(1071,3579064684661128249358),(1072,1139543212648005808),(1073,64987548258139110620332170),(1074,1139539913509396685),(1075,1139539913509298381),(1076,3579064710502537543712),(1077,26599578134303431016497166),(1078,3579064684661128249366),(1079,623993417178057513059625566343),(1080,8670987639222433071242),(1081,9187564043226314358990),(1082,6862999541770848927915),(1083,1058459725509836934),(1084,1139547610761887858),(1087,76473413581743949264609484),(1088,827030392408698226813874462737),(1089,542278793642921171429886263318),(1090,1121523315976634537),(1091,120410953293938),(1092,596758131850837821648973447282),(1093,37783101309038718284587040),(1094,1121530463808970968),(1095,1139540463198052466),(1096,1058469622188753101),(1097,76171477279255118197964914),(1098,1058472919313989746),(1099,3579082724901046706193),(1100,1121530461929537689),(1101,12322780866295170981919),(1102,100949106358957323512569887),(1103,8707921672962785788108),(1104,71032915289033846801662066),(1105,1139534964968824946),(1106,8670983144970466771151),(1107,1139544861982859464),(1109,139103926231226),(1110,98416425255046),(1111,1040450275608510671),(1112,1139534415481421978),(1114,299615645461891771489036132384),(1115,1139534413736181917),(1116,1139547609620979900),(1117,1139531116543705242),(1118,1139544860908806301),(1119,9298240006267967611082),(1120,626472924366146531271154008233),(1121,76171182131347190535807180),(1122,12323397936960294281230),(1123,87420973490319),(1124,36573216146123571549315086),(1125,1540350375411466262),(1126,8892389116448459006066),(1127,34155733468816078933450784),(1128,1062978720179503218),(1129,4169432570757491589152),(1130,711653963477475462),(1131,1139543212648267957),(1132,8523377665534265466995),(1136,1139534963089514610),(1137,1085494518957547718),(1138,76473745654661923538010226),(1139,986399381619105906),(1140,1139543212648112304),(1142,8080646800015688802418),(1143,1058472920589443186),(1144,8338914727845094899826),(1145,1139534962686836850),(1146,116008611299462),(1147,1085496717980950733),(1148,9335038901779036323954),(1149,8338914712448710787186),(1150,1058466873409495179),(1151,134702188298408),(1152,1017931727581429874),(1153,127008761258150),(1154,1139540462862295195),(1155,1121511768487010418),(1156,1017928976990093426),(1157,1040450275608019079),(1158,118761685926089),(1159,3579082699059637731350),(1160,14430126281),(1161,1139543212648104124),(1162,118207768879242),(1163,9335174027361318928498),(1164,1139547609687883890),(1165,1044962122310992040),(1166,1085491220020125856),(1167,8338910223695174844530),(1168,75264155635160452833616006),(1169,139100906021032),(1170,121510733349021),(1171,1058466322848489614),(1172,1058466323184050376),(1173,1085496717980852429),(1174,136903762043084),(1175,8560329705974532849870),(1176,1810649),(1178,37782510941170765541015584),(1179,1139540462862344349),(1180,1139539913509134509),(1181,11806425149670160719904),(1183,9335174030111171870889),(1184,1139547610694869106),(1185,1058472919582457970),(1186,34156139337732941200875552),(1187,130306826453197),(1188,12359674331350228451345),(1189,14832795848),(1190,990912327095312498),(1191,102266595254418),(1192,581901340000777810079152406642),(1193,1139528917520367730),(1194,124255217016946),(1195,9335110971468507898056),(1196,8634067138824910782578),(1197,9187564034978970435768),(1198,23878056036510077672480790),(1199,1103511116020621519),(1200,194071386488880),(1201,2398328957001978265617),(1202,986399382491603098),(1203,990912328974811250),(1204,69823546729544850863652978),(1205,1121525513992953970),(1206,1008927827197239452),(1209,1121520566325100658),(1210,1058473471284396146),(1211,1117015867454570701),(1213,1139539363686375538),(1214,9150688561780017922200),(1215,9335174016365196017848),(1216,9187564043226314031272),(1217,1058466322848006215),(1218,1504258906229694478),(1219,1121528813870391410),(1220,15906537672),(1221,1657391190909968432),(1222,986402131471908998),(1223,9335174016363585175666),(1224,1139547609419415733),(1225,36574175493945280184918033),(1226,1139547611298889960),(1227,1139540460714762354),(1228,56825306493165181198278795),(1229,1121515066619011186),(1230,106114953126033),(1231,116009685147786),(1232,120410416439402),(1233,13893197949),(1234,134155586912370),(1235,120410953375858),(1236,9187564043225508806808),(1237,134154512908402),(1238,1139539912234213546),(1239,136349642924089),(1240,233653805088816),(1241,977397131509285006),(1242,1139539913039519914),(1243,1433630),(1244,1302574),(1246,113811198722191),(1247,932356186829086859),(1248,981904030141407378),(1249,1085496717511073962),(1250,1058462474222239914),(1251,124259378307186),(1252,139102986346675),(1253,524318),(1254,1544788004408139807),(1255,79172421034033),(1256,15101190256),(1257,120960977551507),(1258,1581086),(1259,1085496717980573866),(1260,123709823328401),(1262,1040448076048335047),(1264,1008893188419747873),(1265,1139531116342476954),(1266,76473302842714567560478874),(1267,38219199569457789008807764962986541190),(1268,139102986543292),(1269,1008919579853389968),(1270,986406529988247702),(1271,120410080870554),(1273,2064499),(1275,9335174030110903435477),(1276,1040450824827379878),(1278,986402131404865678),(1279,1040449725651321031),(1281,1058470171944542378),(1282,76473561110659443088392348),(1283,8855486620552029077654),(1284,127008760782983),(1285,1040450275608436886),(1286,1139531115805270173),(1290,123709890879645),(1291,1013428677307007133),(1292,2064475),(1293,2064602),(1294,131945757810735),(1295,995415378779332754),(1298,1013428674152865937),(1299,1139539913509036205),(1300,9335137998015349260457),(1304,106690101873919229694304270),(1305,124258908258418),(1306,102816350888050),(1307,7969961829221736317074),(1311,123705595469969),(1312,15101231182),(1313,16175079625),(1314,1121528814205984944),(1315,113813212414094),(1316,1139547610761617589),(1317,12987052816778924843040),(1318,990912328639144093),(1321,1121524415823773900),(1322,136349643120727),(1323,136355549880488),(1324,130869134851607621483626527),(1326,1062978720179241074),(1330,1139531666568159420),(1332,1139531116678127770),(1337,91282459710525253729247246),(1338,842271545871089778),(1339,11806461178465904492561),(1340,1785981),(1341,10551947454772330766350),(1345,102816485367922),(1347,75264635291046463315312792),(1348,10551893420373096783894),(1353,1657386792527601711),(1359,9187564034979037544632),(1361,1523803),(1364,1917114),(1365,1008911880251703329),(1366,1917146),(1367,74962256293718159831400582),(1368,1916987),(1370,1786042),(1373,76473450479738993235148974),(1376,23878867747289217819189265),(1377,126458468450406),(1378,299615645461891771488432029721),(1379,1058466873409659027),(1383,56825306493165181198278796),(1384,1139531116342124698),(1386,11807033183448947097632),(1387,1139544861915750605),(1391,1013430327111737551),(1396,75264524642109967430238414),(1397,1013430876934234265),(1398,70730204160229230425260170),(1399,8671010166567827783815),(1400,129207784546506),(1401,118761685377159),(1402,113259361591311),(1405,105563720744993),(1406,123155906043937),(1412,1531950),(1413,1433658),(1414,1040450275608043655),(1418,29319698108421941600968726),(1426,1139531664487506066),(1427,136352327991353),(1428,1139534415279661201),(1431,9335137998014611366099),(1433,9335174030110903435433),(1434,9335174030110903509208),(1435,32342123337914710390685710)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb3456781fb01c9 0x208457e80bd0eea 0x1a7c0418043011a 0x40c0a880db01be) (w 0x1372021c051003e 0xa640fc82d503ea 0x207c0a7869d0212 0x6943568afd0596)) (q (w 0x73439f83871042 0x1a4359808d0422 0x93c028801f04aa 0x54402180e7014e) (w 0x38a00fc103010e 0x28c053801f118e 0x21c0a8804301ce 0x1a4112401f8206))) (q (q (w 0x7c34f80438586 0x40a028c081003f 0x14ac4a54065947e 0x15743f689ab1002) (w 0x2e40bd8925143e 0x53c06c80bf0fe2 0xa9c34f8afd0eea 0x1a435981510562)) (q (w 0xac014802d0206 0x2060328051003e 0x53c06c89990fe1 0xa408181510eea) (w 0x1460408051003e 0x2bf434f80dd001d 0x2040a8806500a2 0x18ac2a5400f803e)))) (q (q (q (w 0x9541f6879708e2 0x24c4120852701d2 0x59435880690d66 0x19435380510cfe) (w 0x40c099800f087a 0x16d2041c1510102 0xbcc1e789ab0216 0x1072043c10306b2)) (q (w 0x27c043819102a6 0x21e0a881030266 0x21c23386e30e7d 0x59401580290106) (w 0x2040a886a70cfe 0x1940288afd0d3e 0x7c0168103124a 0x1d841934029801e))) (q (q (w 0x544014805500a6 0x14457e869f0206 0xb9a007c00f00ca 0x54405280e1133a) (w 0x21405740298206 0xa4007813b00a6 0x2040288afd0d3e 0x40c0a8801f00ca)) (q (w 0x104439d807c801f 0x1d2c0bb86a715d6 0x18fc03480430d3e 0x113c53c401f801e) (w 0x1a7c0bb86a70053 0x18fc08180690d66 0xe5a015c01f001e 0x40c03486b30052))))) (q (q (q (q (w 0x2752016c01f001e 0x128c021c6a702c6 0x3c31f8103005a 0x10c31f402d8056) (w 0x3c081802d142a 0x1f2007c02b003e 0x19fc05480f9068a 0x195c034869f02ba)) (q (w 0x5441bf8385001e 0x1d44352401f8206 0x1acc00f82250ac2 0x7e498810300d2) (w 0x18fc0ad81711395 0x3c32b801f0057 0x16641c5802a803f 0x195c081815108fa))) (q (q (w 0x1a9a00fc01f001e 0x3c32b801f00b6 0xae0c68a24803f 0x24c452688bd1435) (w 0x15d451f831f12fa 0xac41083c1084a 0xb5c39287da805b 0xae4477869f164e)) (q (w 0x89423286270522 0xe3c41086ad005a 0x15d451f85cf003e 0xae01580a1084a) (w 0xb63be882312f9 0x20542bf842b0d21 0x118c161869f164e 0x15bc34e85610d66)))) (q (q (q (w 0x1ac400f867f0ce6 0x9942e786a30cae 0xb42c240438846 0x19fa016c18f0572) (w 0x1c7c506839d0006 0x1a7c59388ab067a 0x1a8c32b86b1005a 0x89402186a5089e)) (q (w 0x19cc348839e8007 0x1a7c59384bb02fa 0x18cc3a8839d067a 0x1a942278003149a) (w 0x7c35185cf0086 0x2b7c52640038d62 0x87c336402d889e 0x10e11287c91156))) (q (q (w 0x10a028c04b0161 0xb6001844f005a 0x1aa2021ca1500a1 0x159c24e83a5115e) (w 0x1dfc356822111a6 0x18fc00f804b06fa 0xb4021869f164e 0xe358802b0006)) (q (w 0xb633989631611 0x2a8a021c56f1615 0x1ebc33f404b8586 0x1a4a028c6a3003e) (w 0x14e02f805d136e 0x118c45e85250a95 0x2ad42f186b30e06 0x2c9c34982750ac2)))))) (q (q (q (q (q (w 0x1a9402580430d3e 0x18fc1f986b1003e 0x22443ac40438056 0x232417b839d0d52) (w 0x2841f986a300a2 0xcdc4b3404b8cfe 0x12e050804b101a 0x113c4d38a4d1551)) (q (w 0xe7442340518142 0x1a8c21088c905da 0x195c025895900a2 0x28422786a10d62) (w 0x18fc02180f90cfe 0x18fc02980030056 0x10e00186a10056 0x1a82014c0290d65))) (q (q (w 0xcac19e88350b3a 0x161c31982c909b6 0x1f242b38565055e 0x2c431f869f0442) (w 0x1ab44f984631652 0x12e05080fd0cfe 0x216c5268b2f0d65 0x159c2b2855d089e)) (q (w 0x234a025c04b0f92 0x154c11082550936 0x1dfc1e286ad0aae 0x14600f88af06fa) (w 0x14e2db86351101 0x1dfa02ac29110c1 0x261c354405b8e8a 0xe2202fc6a305ee)))) (q (q (q (w 0x196202885b0c62 0x62c3c08461142d 0x1f608680038006 0x1a72040c40708f9) (w 0x63c45b40838ac6 0x144c4328aa8810b 0xd6c35285810e9a 0x11f402188590ade)) (q (w 0x1a8434e801f1046 0xac57a804b08c6 0x19fc03e80830d66 0x1c82043c10d01fa) (w 0x62c32b86730c3e 0x1ac400f83d7010e 0x1f4015863f0d42 0x21434f80fd0cfe))) (q (q (w 0x43404186b308c6 0x88443086ac810f 0xb5c56a82910422 0x2cdc2db86ab0bc2) (w 0x13435281010e92 0x1a8434e801f164e 0x1f40158af50c7e 0x21434f80fd0cfe)) (q (w 0x20c359804b08c6 0x13604386a3021a 0x1a8c026818b0101 0x20c3598463010e) (w 0x286415789e8809b 0x13425d86a510b2 0x118c50c407d88fa 0x12ec352807d0103))))) (q (q (q (q (w 0x20423e407d809a 0x13425d86a50086 0xb2448d408580fa 0x1204257866e810f) (w 0xbd4354832b03b6 0x1aac1b3898506ca 0x1742dd86790bee 0x1a8c3398a410e42)) (q (w 0x20423e8405081e 0x3f433f801f010a 0x12ec352802b0c7e 0x1f432b804b009a) (w 0xb6016867e80bb 0x9d4029c0530bc1 0xb400f82c90d26 0xc0218b270d42))) (q (q (w 0x18fc02680fd0cfe 0x62c0c7869f0056 0x113c319402d80ba 0xf8c19584290d4a) (w 0x18042fb804d06d2 0x19cc39085b90b76 0x2bd4032805f0d46 0x3f433f801f0d42)) (q (w 0x1740c5802b0c7e 0xb61be804b005a 0x146202805100b5 0x1a92014c4630051) (w 0xa8c2b089a30c66 0x165412d825703de 0x14433989630c72 0xc16486930052)))) (q (q (q (w 0x3f433f811f003e 0x18fc025804d04ee 0x195c0c7869f0056 0xe016805d0316) (w 0x269c1b286731291 0xa63198a4d0656 0x10c56a805303e1 0x13400f88bd0a52)) (q (w 0x1a7c110818b0096 0x19fc57a805d031e 0x1ab400186a101fa 0x2864015863f005a) (w 0x12c00f80290d4a 0x1a8433f8af5009a 0x3f4015863f0006 0x17423d805d0316))) (q (q (w 0xa619b86328007 0x27242c2827d047d 0xb607884388057 0xb6a021c31911c5) (w 0x13636b86ff0ed6 0x1cc10781ed06dd 0x14e443879480a3 0x12844aa809910ad)) (q (w 0x221c179405b91e2 0x120c4d387fb1076 0x251c3d5883a80bb 0x1014406882d0896) (w 0x17e4e384a1134e 0x16c250883f0bd5 0x2c38d805c80cb 0x20ec496862312d2))))))) (q (q (q (q (q (q (w 0x16c2508a35134e 0x174089854480bb 0x11bc02d89a7105a 0x2b40a0407d8bda) (w 0x115430888070b7e 0x17c353807d08e6 0x23ec33f862307e6 0x269c00f811b022e)) (q (w 0x20b202fc43d00b6 0x269c2f6805d00a6 0x14c078805e80a7 0xd4c4b3405380ca) (w 0x10d4078886c80bb 0x19fc1f9801f015a 0x203435389a70fa2 0x188202ec62300ba))) (q (q (w 0x1a84164869306a2 0x1741f8881105ea 0xcac00f87d10cfe 0x269c21a80f112ce) (w 0x254443486a680bb 0xbfc18486a10906 0x7c1f8881105ea 0x259c1958053134e)) (q (w 0x1a9a02fc62307e6 0x19fc122800310da 0x17402f80ad018a 0x7c003862307e6) (w 0x1764d3843501e2 0x209c4d583cb0e75 0x1740058097013a 0x269c4b38435008e)))) (q (q (q (w 0x1761a88b08808f 0x19fa02fc931008d 0x3c40058115121e 0x120c35384e70f3a) (w 0x7c47688af1006 0x11c21e8053134e 0x17c41380ad0c46 0x14c240884880cb)) (q (w 0x1964d3805f00ca 0x120c17e8795073d 0x11c02f878500a6 0x2b0431f404780ca) (w 0x7c00186af0ce2 0x17e086879680a7 0x11c351801f0126 0xfe2032c46f0d3a))) (q (q (w 0x11d414186070f2e 0xba41a687330742 0x17cc2fe83310696 0xd9c008832b0072) (w 0x1a8c211801f06c6 0x13fc23784c1008e 0x17c23b40118902 0x1aa400886350c0e)) (q (w 0x11bc023801f00ca 0xe600f84768023 0x13a416e804305e5 0x138a021c48111ee) (w 0x151c416849b05de 0xe7442185250086 0x18242ff870307b6 0x1ac43cb80390c0e))))) (q (q (q (q (w 0x11c351848110e6 0x122a01cc46f06c2 0xc7c3b1405f88fe 0x19627489170a52) (w 0x89403287970125 0x4435680390d52 0x2cc34e801f08de 0x1a9a008c0470d46)) (q (w 0x19cc34e801100a6 0xb82008c047027a 0x76c11289410642 0x11c35182f70d52) (w 0x183a01cc01105ea 0x242447f800703c2 0xbcc1d385ef1086 0x72c01c88f70952))) (q (q (w 0x1aa4240889503b6 0x1a8c00882f505ee 0x1a542b34011808e 0x90c15140398aca) (w 0x24ec3b981f30386 0x18442f48a930e82 0x14e23b860b0f6e 0xb2435686930426)) (q (w 0x15942ae86b3104a 0x7c1f987c90ad2 0x2843538013023e 0x44c19b896480cb) (w 0x4c3e485650ace 0xd9a009c06505da 0x1922032c63514e6 0x1b439a407d900a)))) (q (q (q (w 0xf7c3c8854c8103 0x21041d382f2810b 0x12643eb8a47090e 0x8041cf408d8036) (w 0x2663748712812f 0xe7c04785171031 0x10bc52383a706e6 0x6c01187d706de)) (q (w 0x1f5c2b2809b019e 0x26c067801b0046 0x28642983de813b 0x62c2a887050289) (w 0x16fc056847d02a2 0x9445848ab48147 0x28c36686cb0c8e 0x286a051c5050c4a))) (q (q (w 0x1ab405184db114e 0x144453876e8147 0x84431e86930592 0x65401180210146) (w 0xbbc1e280cf0cfe 0x26c4e08a1f076a 0xbbc1cd80c9013a 0x26c04e83b505e2)) (q (w 0xf1439e8a1a80a3 0x27450f8051076a 0x1457640518136 0x33c028801b0046) (w 0x26c04e83b505e2 0x28e4e683de80a3 0x29634f86a30f2e 0x292053c3f50145)))))) (q (q (q (q (q (w 0xe7455a80ad0586 0xeec100805106fe 0x26c04e89c1143e 0x29c36640a58cfe) (w 0x1a9a053c6f50dd6 0x296028837f014a 0x2a637585610e01 0x95433e818701dd)) (q (w 0x1c4c04c80851072 0x21204cc5610a1a 0xfd424e81830eca 0x26437686f5014e) (w 0x1c3a042c6a3015a 0x2a404286f10ac2 0x225433f80a5046a 0x141ce836f0692))) (q (q (w 0x6c00c80230042 0xf1c17882ef0776 0xdfc1c083b5078a 0x32404e80511382) (w 0x1cfa028c09b019e 0x1dba042c051074a 0x13543dd84f1051e 0x16ec4d886ac8133)) (q (w 0x19fc02b800f028a 0x18f43b081d6801f 0x2640d2800f0422 0x136c1ad82f30642) (w 0x135428c8693036e 0xdcc037803f0082 0xe9400583410fb2 0x1ce4240860e8133)))) (q (q (q (w 0xd0419189c4813b 0x26f2052c0750e46 0x29404c40a78136 0xe9404d80ad014e) (w 0xfa4060809d010a 0x281204cc05107ce 0x27615987610312 0x136c04e863d001d)) (q (w 0x144c0ff86930f7a 0xdcc037804109aa 0x68c00583410fb2 0x26c05680990342) (w 0x1440608085074a 0x3c43b836e801f 0x1441f4809b0182 0x75c49c81a4801f))) (q (q (w 0xb0c470823304e6 0x160a04cc283156a 0x8cc13981d71246 0x2ad428984c70586) (w 0x21450d87a90132 0xdcc1b780210032 0x6c52382f30642 0x3c06383a507d2)) (q (w 0x26602883e70136 0x190436087f51585 0x160421e804d0cb2 0x144c263820f0422) (w 0x264c360404d899a 0x84432c8641064a 0x276268820f09b6 0x6944798249132d))))) (q (q (q (q (w 0x2740f6820b03ae 0x2c9c139804d144e 0xe941b987a9058a 0x21440586a71436) (w 0xdbc01088950032 0x6c52382f30642 0x1441f383a507d2 0x3c06380990592)) (q (w 0x1cba007c5670136 0x16fc3db81450e52 0x1a6423a86110c16 0x67c3de845913c2) (w 0x10f426d81a70366 0x1a4c21b84d51082 0xfc02080d5090a 0x15c19e86850eae))) (q (q (w 0xdcc39f800b0fae 0x269c1d187d70036 0xfa404d80ad001e 0x15944d3400f80a2) (w 0x3c556800f00a2 0x660018198801f 0x1dfc1d185670749 0x522007c051001e)) (q (w 0x3c3bf83c30782 0x11dc3cc83dc8037 0x5cc03e80a0809b 0x287a028c39d0702) (w 0x6c353407d885e 0x1a8c32f80a0810b 0x26600d839d015a 0x314005833f1559)))) (q (q (q (w 0x28204ec00f0136 0x195c04e86a307ee 0x276042839d015a 0x28612a895b164d) (w 0x1a4c1fb82750cb5 0x17fc05082cd07be 0x35c30886070bd2 0xed41e280510e7a)) (q (w 0xe7405686a300fa 0x21400d800f0136 0x27419e822d066a 0x3c04e83410186) (w 0x3c06288f48037 0xcfc1a08aac80a3 0x2343e0405180a2 0x32c3e780230042))) (q (q (w 0x8d2046c0510136 0x25c1db87ef05de 0x1f404280991366 0x32c011800f00e2) (w 0x14400d808d0136 0xf1411a8098811b 0xeec1da889505de 0x8c046833d1366)) (q (w 0x144065802100e2 0x3c04d80850036 0x1fc200dc00f058e 0x146007801b0682) (w 0x14400782cb0e8d 0x26c00d80bd131a 0x1e2c4fe801b801e 0xdba028c00f0136)))))))) (q (q (q (q (q (q (q (w 0x2c9435f40718102 0x6c1b74081811e 0x1efc028800f0296 0x3c04d8051022a) (w 0x7f2042caad00a3 0x1fb40d0891b0a12 0x7942f7870b047e 0x250c24088d10016)) (q (w 0xc3c042808d85de 0x287c1dd83b505de 0x6c04d83e90046 0x26c038405180a2) (w 0x7c007801b00a2 0x159a00dc3eb001f 0x13a028c56511ee 0x167c03c8143024a))) (q (q (w 0x1764261404f8b5a 0x137c2f885a9009e 0xc5c1df850509c2 0x147c0de404f8436) (w 0x50c03d80150122 0x16bc0698209028a 0x13c31285a10b7e 0x5610d847708ea)) (q (w 0x182c2d087b70d71 0x5610d80150c22 0xcc2ec85ad00f1 0x86c0ee87550e2e) (w 0x1b1a00ac057002a 0x24b4019c8af001e 0x1c63c989aa809f 0x1d6202ac21100a9)))) (q (q (q (w 0x228203cc4811256 0x23dc2f582f3079e 0x243a03dc481119a 0x2252042c809015a) (w 0x12042c84097835e 0xcc4e383388133 0xc7c476409d8902 0x2864d3833d0fbe)) (q (w 0x2222042c43d0109 0x295a03cc7d300f2 0x13b41a2877f0a56 0x6942878a5d09ae) (w 0x28cc484824b0512 0x140ed81cb134a 0x29644a8481000e 0x17bc4b587b105c1))) (q (q (w 0x29e0ed848105de 0x1bec179838305c1 0x1c05280a7076a 0xd4c17940a5800a) (w 0x91c256866f0a56 0x76c0e58481014a 0x135c40e40a5912a 0x2254164820d1202)) (q (w 0x294240860f03b6 0x295c1d589728153 0x2c1a2877f0f62 0x29c1da40af8396) (w 0x135c05780091212 0x2254164820d1286 0x294240860f03b6 0x135c40940a58152))))) (q (q (q (q (w 0x25ca053c0a50902 0x120405385ef12d6 0x2c1a084e28153 0x67c27d84bf004a) (w 0xc2a012c48109fa 0x941be8345000a 0x250c52e83ab074a 0x29c17780a509ae)) (q (w 0x1a82012c0a90902 0x5142dd85f71136 0x2b40a8867f0dce 0x1a4c1f6891d0596) (w 0x12ac0d6830b1212 0x275c1be88ff10de 0x250c1958a5d05ea 0xbbc05284d70eb2))) (q (q (w 0x269405385ef0bda 0x2a401285330902 0x12fc0438908815f 0x297405784fd033e) (w 0x120405382ef09ae 0xd12012c0250152 0x250c012800906d6 0x9624080a509ae)) (q (w 0x9f41b5884f057d 0x16144e4847d05be 0x943ee84f10a5e 0x1d6405385ef0bda) (w 0x120452e894309ae 0x14bc3d04025814a 0xe541798b29032e 0x21e23e89c90632)))) (q (q (q (w 0x17b42bc8467102d 0xeac0464087810e 0xbcc3c1852f1086 0xa24043830705f6) (w 0x13a401284cb0902 0x21e05284ef0eb2 0x13bc04385ef1025 0x88a043c0a50902)) (q (w 0x21c447808d8efe 0x120404640878902 0xbc41b5889e811b 0x29424088d1011a) (w 0x18ec1448900811b 0xbc42f7873306fa 0x132c043848105de 0x246a052c025011a))) (q (q (w 0x29e11f84810342 0x29e053894f097d 0x2a605289890119 0x21c176885b0e65) (w 0x294012808d0996 0x1be40a140258152 0x230c19e8af0810f 0x29616587c8811b)) (q (w 0x2a621b89d30239 0xbca057c42f100d 0x27b4418828114ca 0x1d4c43140b187da) (w 0x1f244f980af0162 0x15942b3833d066e 0x2943e28350815f 0x1f2405782c90d26)))))) (q (q (q (q (q (w 0x2bc3f0800b00ae 0x1342052c5670f92 0x22448640af93ca 0x4641d780af04fe) (w 0xfaa057c7e50f2a 0x2bc24282fd0e76 0x1f941d78a690f2a 0x22b43f1800b0232)) (q (w 0x2944f985650ace 0x31402e40af8f92 0x2bc02b80230fae 0x8e2b28567014a) (w 0x1762b289b50acd 0x125a011c0230f91 0x1a4c269843f128a 0x13a416582c900d2))) (q (q (w 0x13e421e844d09b6 0x46c47e84d50586 0x8c1a187c903ce 0x27cc2b2856700ae) (w 0x190c0ad86808047 0x1d7a052c1610cb6 0x19ec42240af8432 0xca433640b1896e)) (q (w 0x1d6450540b9934e 0x48417040bd85e6 0x153c12340bf8902 0x76c1f889a7017e) (w 0x1bec47787590e1a 0x1448583091412 0xd4c46840bf8902 0x120445180bd09de)))) (q (q (q (w 0xec437e88928187 0x2aba062c4810012 0x79405384090342 0xe9405e82ed09ae) (w 0x31400584811212 0xe941f640a7817e 0x29a05ec759017a 0x13ac00583570e16)) (q (w 0x2fc06280bd0902 0x314005804911a2 0x120405e84d7017e 0xf9429686608093) (w 0x7940f3860f1212 0x135c05f80090676 0x30c0248481017a 0x6cc0cf8874814f))) (q (q (w 0x28cc4ba823b041a 0x2c1d881eb0a36 0x135c05f8049014e 0x1260618481017a) (w 0x29e29985311085 0x225205ec3f508ed 0x8605f80210612 0xfb205fc2110f99)) (q (w 0x57c01e40c38176 0x3161fb8662807b 0xd7c3f389e70b0d 0x1c543ef87950746) (w 0x11416281110592 0x1bc002833f0ffe 0x121434282b68193 0x1bc19f87ff0592))))) (q (q (q (q (w 0x13f4285820e8197 0x8fc0d081a3036a 0x120c23684d50e12 0x259c02d880306b2) (w 0x11408880c90196 0xb2438a8009000a 0x27f4037833f0ffe 0x1e3a064c06f067e)) (q (w 0x2ae055857b0cd6 0x1c5400488030101 0x20608d833f00de 0x2aa065c11b0219) (w 0xafc0cf87c3005e 0x1cfc3f385870cfe 0x1a8c067871506be 0xbc178887e805f))) (q (q (w 0x2ae3c78686805f 0x1f2c339866b009a 0x16143d0824d0342 0xdcc0cd83c5078e) (w 0x1e541ce802f0702 0x26fc17a87150fbe 0x46c078833f00de 0x9ec0028009019e)) (q (w 0x2040888115058a 0xbe06486a30196 0x892026c8550155 0x132017c11b005e) (w 0x22c07486730cd6 0xf1c126823706fe 0x1f7c3ca85850f42 0x142c0fa855309fa)))) (q (q (q (w 0xd7c107869512be 0x250c247849106b6 0x9ec017868509aa 0x26fc17a8715058a) (w 0xcfc037858f0d46 0x46c088804501e2 0x140048115019e 0xcfc03789fd0192)) (q (w 0xbe19f89fc8013 0x1aaa026c7790b95 0x19fc31f86ad002a 0x2434983730d4e) (w 0x7c017806d00ce 0x10ec21b83c3009a 0xf0c1b94015867e 0x1b619f843b086e))) (q (q (w 0x1ab43b8821b12c1 0x136c349806d0c7e 0x10f400a804109aa 0x19c00f804d086e) (w 0x2619f8009005e 0x1a1429d8485008d 0x18fa00ac009007e 0xadc02d402f8d2e)) (q (w 0xfc19f80050b1e 0x5424180090236 0x1144a18aa8800b 0x2419f80050236) (w 0x16004811b0f92 0x260028ac70015 0x235a00ac9a70869 0x1adc503403f889a))))))) (q (q (q (q (q (q (w 0x120448440418f52 0x90c18a84a4808b 0x181c16c82db08ee 0x1894283404d8bc2) (w 0x1b6240891a80cf 0xbca037c3cd1259 0x2ec36940819062 0x2ae27788788117)) (q (w 0x3aa05dc2910111 0x343d440c987a6 0x24c42a400d8402 0x32e240831a8127) (w 0x25ca067c8cf0d59 0xb405140d3874e 0x44350402d90da 0x35e4e782d881ab))) (q (q (w 0x106c20984ef122d 0x2fe14880be81b3 0x87453b82950525 0x141a06dc58d0b2e) (w 0x181c05e404d809a 0x21341e289e281bb 0x19dc43088e905e6 0x3d4568867081bf)) (q (w 0x28c436839d01e2 0x16c35186b107ea 0x3541128ab50902 0x1a9c34e87c9156a) (w 0xecc2cd84e68147 0x12042c881b10016 0x2ad405180050f92 0x166c02240a38d3e)))) (q (q (q (w 0x11624087fb074e 0x219417983210925 0x11411280e18902 0x2ad43e4848100b6) (w 0x2a44af812680b7 0x11343be877f086e 0xb82071c005067a 0xddc183837d0096)) (q (w 0x143bc80090152 0x2ad4051805b067a 0x1a9a025c01f027a 0x12c554405b9496) (w 0x193c3c386688097 0x141a051c6930432 0x1402072c49d05a6 0x1a5407140e789b6))) (q (q (w 0x203c20182be81c7 0x3a6521803f1226 0x152429280e70b01 0x178c2f287030f6e) (w 0x1612073c49d05ae 0x1a9a075c5870ba2 0x4fc42a40ef8006 0x2aea07ec3f50f46)) (q (w 0x13a439e85870a26 0x9a42ff80dc8203 0x1ac407789a107ea 0x10dc00a839d0d46) (w 0x19c4112845915a2 0x194434e856d01ea 0x563e4804b01e2 0x36a06ec29101d5))))) (q (q (q (q (w 0xe0431f405980b2 0x2e622680b881b7 0x216c4f581010865 0xb7447483870f2a) (w 0xc07440eb89d2 0x35435480770d4e 0x1a8c2dc860106c2 0x2aa402587c9008e)) (q (w 0x2aa43e4801081df 0x5435880ef0282 0x13d435040ef956a 0x3be55a80ef1552) (w 0x195c06e89d901ad 0x113430f86a90d5a 0x181c35880bd0d4e 0x16dc38187b70bc2))) (q (q (w 0x3540a085b90b76 0x12c1b080470d46 0x3bc3e48ab5002a 0x1cc4c1814681af) (w 0xe7400484690d26 0x15c4c140738e3e 0x1c7c1ce807307c6 0x10f4226805a80e7)) (q (w 0x16e430086ad00e6 0x1a740a085b70c0e 0x1ce1b880e280b7 0x163c31f81390e7d) (w 0x16fc0a1805700b2 0x1a9c05e86110bd2 0x2d4059869d00e6 0x1a8c350833d00b6)))) (q (q (q (w 0x12c06b86b1008e 0x4f43e48ab5002a 0x20c55486b301de 0x12e395829c802b) (w 0x1660a080f11105 0x5600f80150d3d 0x16e56b851310c9 0x1ce36285630e25)) (q (w 0xe1a02dc05b1121 0x20e27489950a6a 0xe1c24983ff13ed 0x24b410040b3894e) (w 0x22fc21b40d78156 0x14a415a831c81bb 0x121c05940e3934e 0x18fa041c4a70106))) (q (q (w 0x11c55a40b3870e 0x159c0128aac81df 0x40e45586be8203 0x382082c1970fa9) (w 0x11c1128aa9008a 0x27fa080c1010f92 0x41e1f683ef0746 0x2aa2084c1af0349)) (q (w 0x2ad43e486a10022 0xb1458a86928023 0x40435387970022 0x2ad43e480470d42) (w 0x1cdc02c4011821a 0xcc1ff883680b3 0x2aa416280988203 0x463e48011156a)))))) (q (q (q (q (q (w 0x162085c52b1131 0x16619e80bd07ea 0x43e25484b500d9 0x43a088c9770eb1) (w 0x7c008410f8902 0x19c422c89368023 0x216042871e822f 0x1cc03b80590c5d)) (q (w 0x1f7a03bc10d0d7a 0xcf439f837b074e 0x1a8406a8b14823b 0x1e5c118863f023a) (w 0x8943588047093a 0x1aa435386ad156a 0xb143498569021a 0x48600f8ab10022))) (q (q (w 0x1a92042c9a70109 0x13d4112412581aa 0x45a094c6a5024f 0x45e55a822509d2) (w 0x43402c84f500e5 0x45a039c6a3156a 0x15a4092411781ea 0x4962b781290ade)) (q (w 0x692094c569008d 0x8ac11382b3132e 0x1a8c03b84e901d6 0x15a40088ab50252) (w 0x4940a085b90c02 0x48455882c5022e 0x1cc04286a480ef 0x15a408b812500ee)))) (q (q (q (w 0x7c0908ab10ade 0x12a039c69d0d4e 0xbcc17c872b0036 0x12e43388a30037) (w 0x1400187790151 0x1de19e813d00e6 0x18fa042cab501aa 0x1e3c3d683f3020a)) (q (w 0x19c435180f505ee 0x1aa400186a1008e 0x214039801100ee 0x7c55a869d0ad2) (w 0x4408180728023 0xebc061401193aa 0xfcc019866480e7 0x216171810080ef))) (q (q (w 0x1d2049c2f70125 0x80c39140758406 0x30e10187d28153 0x21c206ac2031235) (w 0x80c30740eb8406 0x40610187fc81eb 0x7a2081c2031301 0x80c1dc41058406)) (q (w 0x48610181c4822f 0x1e204ec2030139 0x80c03640798406 0x496101852280db) (w 0x28a04cc2030131 0x80c08740a38406 0x4a6256897e821f 0x1ed2095c3a70efd))))) (q (q (q (q (w 0x181c3ef82f50bfe 0xcf405e89270fae 0xe1c1c9412d87ea 0x6a097c4e905ba) (w 0x4ac38f41318dc6 0x92426385208257 0x223c2c287a10866 0x1b54179897d0782)) (q (w 0x3e423e882300b6 0x119a02dc011089a 0x2aa071c0d701c6 0x17c12340ab86b2) (w 0xdc420a87f680bf 0x104c0858a9e81f3 0x4d630884748267 0x35209bc33d0965))) (q (q (w 0x12040ea89750392 0x3b4127827081ab 0x104c094855881db 0x161c30c81248253) (w 0x4962778455066e 0x4e6257892f1109 0x12ca09dc2190a05 0x136c282413d800e)) (q (w 0x506008869e827f 0x372082c4fd0209 0x41208ac343022a 0xbcc256806d033e) (w 0x11408a80eb066e 0x13a075c4811282 0x21e2082c303148e 0x179c26d876706da)))) (q (q (q (w 0x251208ac93b097a 0x2464329843d09b6 0x26a208ac1150522 0x2ccc0e38129125a) (w 0x1254090810309e6 0xe9c21a4103894e 0x4400a867e8243 0x18fa0a3c10d1372)) (q (w 0x1a9c08e87970462 0x1ac424e801f028e 0x1b5432b411d808e 0x494351825f023a) (w 0x1acc3e48ab5008e 0x19fc3548563093a 0x1a7400f86ad0d62 0x51c00880150d3e))) (q (q (w 0x49c55440159552 0x2ad200ac015156a 0x540a387c90132 0x4416740159552) (w 0x43400a4099828e 0x249c1bd8074802b 0x2600280090f2a 0xcd44d689210151)) (q (w 0x216004804f010a 0x2a64e08a1f0401 0x4761b086d903ed 0x3ba06dc21701b5) (w 0x4543cb40ef8f92 0x1a843548093044a 0x54008869f0d3a 0x3bc35181470f92))))))))) (q (q (q (q (q (q (q (q (w 0x69c13c8204824b 0x1cb42f489751276 0x1d3c308849b1552 0x1e5c35884770ee6) (w 0x3bc09287c90d3a 0x3be0a381410432 0x24d435580eb0d49 0x1a7408a86b31116)) (q (w 0x86409287c90132 0x1ab407781470282 0x60407340eb8d4e 0x434226805b0d62) (w 0x26402382251552 0x19c414b86a90ad2 0x4434f869d0006 0x16e55a80eb0d5a))) (q (q (w 0x11404cc04701c1 0x15b43558ab50f92 0x5402d869d044a 0x1e5c0494045803e) (w 0x5435080470d46 0x2ad43e4869d0d4e 0x8940748aa8802b 0x1aa400a8003008a)) (q (w 0x2aa2008cab50022 0x443e482250086 0x43400f8ab5008a 0x4200ac2770023) (w 0x11634f80438586 0x4202dcb090021 0xaa400840939506 0x39e0f1801081c3)))) (q (q (q (w 0x42074c1e70021 0x46c00840eb94ea 0x43608c801081df 0x42089c1130021) (w 0xa3c0084119850a 0x49615780108237 0x42093c01503bd 0xa2400841418596)) (q (w 0x5261458010828f 0x420a5c28d0021 0x9fc008414d84fa 0x5461408010829f) (w 0x420a9ca350021 0xa1c00841558556 0x56e1de801082b3 0x420aec8e70021))) (q (q (w 0x5e4008415f920a 0x58e175801082c3 0x420b2ca490021 0x241c00841678e36) (w 0x5ae470801082d3 0x420b7c94d0021 0x18cc00841719246 0x5d6385801082e7)) (q (w 0x420bbc83f0021 0x24e40084179855a 0x5f633a801082f7 0x420bfc2390021) (w 0x7ac0084181854a 0x61630e80108307 0x4200ac01500a5 0x1f8400840298052))))) (q (q (q (q (w 0x462d1801080a7 0x4940088459068d 0x46421889188023 0x1a8c3cb82688233) (w 0x62e07081a48313 0x4820c6c0930349 0xa8416c41218892 0x1a7c00186710d66)) (q (w 0x145c4a38846831f 0x44c41e882f0b0e 0x199a077c44d01de 0x209a08cc79f0232) (w 0x6460568673080a 0x19c20cac52b0469 0x17d435641979096 0x22c41d487e88337))) (q (q (w 0x1c40b741a1889a 0x43400540718766 0x5be44186a6821b 0x14c351865f0ce6) (w 0x6b612984b28347 0xf520d8c6010311 0x1cfc593869f128a 0x76402d8053035a)) (q (w 0x174c3a041ad81d2 0x1fc12a869f0432 0x16c27c869500ae 0x81c0d885d480ff) (w 0x1e640c441b18432 0x1a7c0d8843f08ea 0x25404d81a300fe 0x1a41ce81ad0966)))) (q (q (q (w 0x1614417843b087a 0x14fc17984db0996 0x76402d88bb0a7a 0x1ab4021814f1052) (w 0x4f2034c5650ace 0x13e401c807515e6 0x1a0c30d403980b6 0x121429e84cb0072)) (q (w 0x3a402d80690c7a 0x1ab4021814f1052 0xe64f985670aca 0x19a034c62501c9) (w 0x1ac41a8803b093a 0xe42b38a030d52 0x16c0228219090a 0x7c2b286ad0cfe))) (q (q (w 0x10dc2bc81d28073 0x15942b3833d099e 0x1a8c05a859680eb 0x24414f88c1033a) (w 0x19c412a824301e6 0x1bdc3e687550e86 0x1d435083510022 0x76407381a50372)) (q (w 0x159c4148039090a 0x16c02282190aca 0x5ec0d240118026 0x86446287b280eb) (w 0x16c35188c104aa 0x17ec03a898500ff 0x280c350835114b2 0x121435480130022)))))) (q (q (q (q (q (w 0x15942b388290072 0x19fc02d80450432 0x4600f89f30d5a 0x76429e80bf0d3d) (w 0x16c3ee84e901be 0x8442fc4039890a 0x1ddc0ec832b11d2 0x1f7427481f70eba)) (q (w 0x13d41a8803900b6 0x159c02d86b30086 0x15942ae848500a2 0x235a008c01f0022) (w 0x2a4a01cc05b002e 0x1ac2028c16509b6 0x189435680511316 0x13e41a840518076))) (q (q (w 0x1a7a03ac05b00ae 0x1acc02d804300a2 0x86402240918aba 0xe435680750122) (w 0x1574354867f0d66 0x16c00885670aca 0x52c3ee4011803e 0x227403f4039890a)) (q (w 0x136435881a50656 0x24ec35080e502f6 0x7642f0805d1406 0x21c2db85fb0c4a) (w 0x50c01d875500a2 0x159c3548013090a 0x11602d86ad0432 0x22e4353812d0d61)))) (q (q (q (w 0x280c39f837f02b2 0x8c1a888330d46 0x10c34f804500ae 0x27cc33f80390ace) (w 0x44078848500b6 0x1cb403240118aca 0x1d041cc85e10936 0x2bbc00440238432)) (q (w 0x19dc28881068073 0x28a40c58860808b 0x1ecc02a82d680a3 0x1760ad856680ab) (w 0x13c042815b08f1 0x1fe2027c05b020a 0x21041cd81510f2a 0x1c035801d026e))) (q (q (w 0x159c00480390b62 0x26027811d00b6 0x294a00ec95f0fd5 0x95414885591172) (w 0x2b4027c7b30ebe 0x692032c15b020e 0x12bc35382f302f2 0x26442ac804d0a6a)) (q (w 0x16dc12a81ef0aae 0x2a243d9875f0e86 0x18942a180130912 0x13602d82190076) (w 0x13405686bb07dd 0x17ec009806511b2 0x10c34f82190076 0x954011404d80b6))))) (q (q (q (q (w 0x174027857b0252 0x4c10c804d0ace 0x16c35080430d3e 0x10f419588968047) (w 0x18fc353858709aa 0x24fc0b281710f8e 0x13a45228083166a 0x1a841a880230d5a)) (q (w 0x19fc009856500b6 0x442b280090022 0x172401881268013 0x2c3403985930016) (w 0x6ec4d7825903de 0x25743d9875f0e86 0x130402e8107015a 0x8e02d85670432))) (q (q (w 0x17240d58001024d 0x9640f785930b82 0x1ecc3af87430376 0x1b943f4400192ba) (w 0x1e1c31f855b09b6 0x15ec05e86a7089a 0x189401186a30002 0x86401d85670c22)) (q (w 0x4c26084890d5a 0x1a8435880430d3e 0x544430402380b6 0x42b3821101be) (w 0x159a000c4c100b6 0x122400080ad008a 0x624480008063 0x68422687ef0e79)))) (q (q (q (w 0x2f407886a71162 0x1a8c27486b1010e 0x1cf40e780c8808b 0xfc226885b034a) (w 0x844009804504aa 0x58c35180bd0d4e 0xec30885670d62 0x2b42bd80510422)) (q (w 0x8c0b180310002 0x19fc02d86a106a2 0x442b280430d3e 0x2a4a000c0090d62) (w 0x1a9c3bf8017003a 0x159c3088625017a 0x19fc02d82190076 0x1ac42b280430d3e))) (q (q (w 0x401986a30012 0x159a004c0130022 0x159400486ad09ea 0xe42b340098002) (w 0x1594000800900ae 0x432000c01100b6 0x143eb84f9060e 0x10f40b986708013)) (q (w 0xd9423a84470656 0x27ca008c6110bf6 0x38429b40018002 0x763c682da8027) (w 0x2011c34102e9 0x133408d4001803e 0x39c0aa811a8063 0x60a080008067))))))) (q (q (q (q (q (q (w 0xe602d8103022d 0x1ab201fc33d00a5 0x1a7c02d86a7022a 0x195a022c0011556) (w 0x13635486a7018a 0x5a4264809f0235 0x5c413785830126 0x14a43cd86b70402)) (q (w 0x8a4412404f8506 0x2504071804f008a 0x2b5c20a40458002 0x38c027804500a3) (w 0x11600085291282 0x22b40c180710061 0x195442b8167018e 0x3d2018c001134e))) (q (q (w 0x402d848105fa 0x1240c180c680a7 0x1c7400e40498902 0x160429286a70e4e) (w 0x763588a9309b6 0x17943db821908ce 0x1ab4024838d0e82 0x2aac0228b270002)) (q (w 0x114018805d80b6 0x19600080468063 0x17943db82190039 0x2aac593838d0e82) (w 0x84032846700b6 0x1ab40228031003b 0x269c02e40318002 0x402488d5061a)))) (q (q (q (w 0x4356801d0062 0xd440a2401d808a 0xbd41f086030b7e 0x16c240867f01ea) (w 0x1a9a018c6a30002 0x2aac593838d019e 0x2a242a686e080bb 0x180c2ff85bf0c52)) (q (w 0x225424d82f507c2 0x5ec0d281af12ea 0x120433f803102d6 0x1a8c339865f00ba) (w 0x2c9c000805b003a 0x27aa00ecaab008a 0x53c48884d5070e 0x1cf42c3852f0a26))) (q (q (w 0x13a4097831b08ce 0x8402440318002 0x16dc2f080548093 0x1b7202aca8900c6) (w 0x15432e86db082e 0x191416e838680bb 0x19fc4b1805500ba 0xc435186730d3e)) (q (w 0x16c555801d09d2 0x760228b270002 0x120401281610131 0xfcc3ed40558002) (w 0x1d042f1870300aa 0x66202ec05b003e 0x136c4108587024a 0x11f44248a93074a))))) (q (q (q (q (w 0x1d042f287b700ba 0x1a7c00080b908ce 0x2c9c00e8055003e 0x1ab202ec05b008a) (w 0x74000805d0d86 0x8641a887b280bb 0x1a3a035c6ad00cb 0x1ac3468689116a)) (q (w 0x1ae593869f14aa 0x2940c084651041 0x1aa038c00115f6 0x1a8c33980710d86) (w 0x16c00e805500ba 0x196a00ec0450002 0xf636786c9007a 0x116356867300c9))) (q (q (w 0x7643db813f14b9 0x18c54487430b76 0x1ab402d82190002 0x19fc02d803d0d42) (w 0x402486730d46 0x2ba4061405d9556 0x124240805b00ba 0x11401e405d8002)) (q (w 0x138a01ecaab0d46 0x29c17781a50956 0x116240817d105a 0x16fc2d981bf0cb9) (w 0x180c03080630bd2 0x1141ce83df10d6 0x2c9c32f803d0d3e 0x7402d8aab00ba)))) (q (q (q (w 0x12433986a30cfe 0x12b4494403d8002 0x11609c806d0cde 0x94240805b01a6) (w 0x28743d9405d8002 0x1a7c350805b00c6 0x1fec41040618cfe 0x120457d80a50226)) (q (w 0x17ba032c001004a 0x138c17984ab031a 0x1840be88f7021e 0x9402e8b2700ca) (w 0x12040248673007a 0x1a9a01ec00100b6 0x450d89a70de6 0x19fc350805b00c6))) (q (q (w 0x29e2024caab003a 0x402ec6b3008e 0x16c10b80b280c3 0x2040a589c280cb) (w 0x16a035c9a710ae 0x1a8433f804d809a 0xf601e80490d46 0x17843598003032d)) (q (w 0x15ea024ca890b6e 0x402d804900ba 0xf434f801d0d42 0x214435640498cfe) (w 0x17840c78219042e 0x17602d8a890b6e 0x402e81911435 0x124350801d135e)))))) (q (q (q (q (q (w 0x7c33f803d0d3e 0xae0bb802a803b 0xf600080471559 0x14a40588a870479) (w 0xf6405d8b328093 0x12412a826f05ae 0x1a9a02ec00100b6 0x181c02e865f0e62)) (q (w 0x2a240bf85b70bc2 0xf433986a100b6 0x17634f8aab003a 0x17602e801d073d) (w 0x1a8a036c01d0079 0x17403686a1009a 0x3dc302404d8cfe 0xc3528671065a))) (q (q (w 0x403186ab008e 0x13400e86a100b6 0xe7446582e480bb 0x187c21a85c70d62) (w 0x195c556844d01de 0x2a2409185b90c02 0x1a841cf800100b6 0x1a8c026801d0d3e)) (q (w 0x19fc00f805d0ce6 0x144027401d8282 0x102026c0010a52 0x16c04e800f1262) (w 0x1a6a020c00101ae 0x1043ad814d00de 0x152403b40418002 0x1d4c17940518a96)))) (q (q (q (w 0x2814007814f135a 0x1ac402885251356 0x3e00089530142 0x81c2c380570381) (w 0x46c0ec84c9099a 0x28402d800f024a 0x144358400f8002 0x146000851d0a4a)) (q (w 0x3c439f802f0cfd 0x1ab44a98051001e 0x3e020805b0002 0x14642c28931146d) (w 0xbe00081530a2a 0x1cfc2ad864b0275 0xbc45184d109b6 0x16dc007814d028e))) (q (q (w 0x178c38185e10e5a 0x2b542f287b7013a 0x435682190082 0x104593869f00b6) (w 0xff434d400f803a 0x3c3bf83a512a6 0x107a007c001003a 0x222017c3c1063e)) (q (w 0x13c017875b029a 0x3d2017c00f0002 0x255c17d89030212 0x120447985ef02f6) (w 0x66a020c00100b6 0xf64027c5e30e06 0x694183809680a3 0x5ac011817b01d6))))) (q (q (q (q (w 0x10600084810082 0x1a7c0178b2700a1 0x3c00e804100b6 0x1a7c0278740805f) (w 0x134027c6ad164e 0x10402d800f005e 0x5344a9400f803a 0x41bc83731226)) (q (w 0x1b3c20b86cc805f 0x191a026c6810cb6 0x1461c08649082e 0x258c02883810c6d) (w 0x19cc351804d0cfe 0xbc08e837d164e 0x7402d800f09ea 0x185a01ec03d001f))) (q (q (w 0x1adc4fc82290792 0x74024826f038e 0x1ab2024c0010026 0x15c34f867f015e) (w 0xf341ab829106be 0xddc22f8415114e 0x19cc29480490c4e 0x3c02d8001007a)) (q (w 0xfec3584049803a 0x16c32b86ad0d4e 0x25ec024869f009b 0x126007801d0002) (w 0x9bc35b83f302dd 0x206422684e500fa 0x54c05481190666 0x4c294879f0cce)))) (q (q (q (w 0x3c24186730d46 0xf4000801d0092 0xf402d8049009e 0x23e40a480368093) (w 0xcca01bc00105e6 0x1e5401b84f302be 0x1a9420b86a6809f 0xde4027867f0cae)) (q (w 0x7401e80490d46 0x74007800112f6 0x3c0388aaa801f 0xf6240808c801f) (w 0xb2024c9a70609 0xb602d83f7002e 0x1a9c07c837f0031 0x1a7c3518657005a))) (q (q (w 0x57400580490ce6 0x74000833d000a 0x66007839f0cfe 0x286a016c0010dbd) (w 0x177200cc019001e 0x120419e800902ba 0x3c1cf80050002 0x2743774009803a)) (q (w 0x132027c00100b6 0x2772026c001004a 0x16c07580f50bde 0x24c2de40518002) (w 0xc1c48f81db112a 0x5f44958051000e 0x742408023009a 0x2402786ef0002)))))))) (q (q (q (q (q (w 0x1a7c00e8019001e 0x26024800a800f 0x1a9a011c00f00c1 0x173c02c8ac513a2) (w 0x1a8c32b86a90d62 0x3c50d805b003a 0x640118673000e 0x19fc007839f0d3e)) (q (w 0x22003c141003e 0x4002833d007e 0x1e0218006800b 0x1ec4b48355117d) (w 0x34c003840d0cda 0x112004c0010902 0x34c0048079007a 0x4240805b1282))) (q (q (w 0x840b380ea8013 0x424089a70942 0x1fec0a485ee801f 0x1a8407e885e8033) (w 0x1a9c358879706a2 0x6940e581db05ea 0x21940b580371206 0x19fc02d804102f6)) (q (w 0x3c35180010902 0x1ab410c834e803b 0x19c435386b30f2e 0x3c02d801d0d3e) (w 0x23dc08782f28047 0x4240801900b6 0x18f42ed86ac806f 0x126c07681870d06)))) (q (q (q (w 0x240c0ed81a7133e 0xcdc00582f30602 0x44c1d980dd0686 0x74011803d1126) (w 0x44400c803701aa 0x16c2408009001e 0x194a007c0070002 0x1adc4c7817109e2)) (q (w 0x6600380011336 0x76003800101b2 0x269c41381671229 0x8e0008007081a) (w 0xa201fc2ef0329 0x1734008402988ae 0x1acc35683510d42 0x16c33f869f0d4e))) (q (q (w 0x52c26a4011803a 0x104c20d835b13de 0x15dc09a4045800e 0x1acc356840b04a2) (w 0x1a9c31f867f0d3e 0xcf4022803f0e7e 0x16c000801d0022 0x59c0054011801e)) (q (w 0x104c19b80448093 0x184c4254045800e 0x42c295825500be 0x18fa026c001000e) (w 0x19416c838702da 0x34402d82a1009a 0x25ac379404d800e 0x4cc13681a50066))))) (q (q (q (q (w 0x13433881130052 0x1aa4359835105ee 0x19fc34f86a70d42 0x8c35180451336) (w 0x16c00e8011005a 0x4600780070002 0xd4410c85df0d45 0x1ac435686a10d52)) (q (w 0x402d869f008e 0x1aa2014c011001e 0x1ac43cb86ad0886 0xa4002869f0d4e) (w 0xa6008800f00b6 0x188c060840100d5 0x269c04581670016 0x2612016c0070002))) (q (q (w 0xd4423b86070c6a 0x1a9c3cb86a10d52 0x3c02d802d0d46 0x18fa007c0290022) (w 0x2f4308838104a2 0x19fc34f86a70d62 0xa400780050d46 0x104a002c01100b6)) (q (w 0x1c00080190156 0x3c0028a1a801f 0xbcc07484d6801f 0x60c45180530016) (w 0x2e00084810042 0xd443cb876d0029 0x1402d86a70d4a 0x1042b8869f0cfe)))) (q (q (q (w 0x286c356800f0016 0x2964033400b800a 0x1d7a008c2190d42 0x86401d87b300d2) (w 0x3dc220890e802b 0x400d80cd0ce2 0x1e5c3b9401b800e 0x20cc1ba801b0043)) (q (w 0x1274353805b002a 0x6a405b40158d62 0x185407f80fb091a 0x34402d803b0eaa) (w 0x26b40ec8101000e 0xf5c025813108fe 0x1aa4003800100b6 0x4400a8021015a))) (q (q (w 0x1a9435486b1093a 0x1434f82190d4e 0x19fc007800b00b6 0x2e00286ad1436) (w 0x443c89310031 0x104065400f89d2 0x5c39e40118002 0x402d80650a5e)) (q (w 0x22742148188802b 0x5401d85fb0c06 0x1aa400780310d46 0x1a9402d83510d42) (w 0x118022 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,115),(1,1843357),(2,8670978641369429688352),(3,152),(4,136904970133723),(5,8855495624451205349408),(6,9335174024612539990130),(7,139104932995307),(8,42041724009311970886890462531681517599),(9,1139547611030438069),(11,14832353327),(12,139104932946136),(14,139104932946139),(15,33),(17,136904970035415),(18,1058472921126355058),(19,370271081194294296269087961412092477669382),(21,9335043413623591551090),(23,1139543212648227023),(27,132506923622619),(28,1121528814071767266),(29,130868618266211813188427790),(30,76171182131349939314876530),(31,9187559539076260077682),(32,139103993389263),(33,193),(35,14698602610),(36,1058466323049365638),(42,1139539913844990158),(45,46),(57,986407080079597715),(67,19647110820264355939172366),(71,1917106),(81,76473413541126329459925016),(92,9335110970919221911666),(94,1585333595798167584),(109,1085481314012241967),(114,111225640025575108888731705),(138,626472919717040038659429359648),(144,1013430326977052786),(146,16980091037),(147,1342130966025822218),(149,8670983145520625213554),(160,159),(164,1466523),(166,1548467),(171,8302021239695461113970),(194,1917075),(206,222104838832168),(286,9335174018562608398450),(296,15975173127648921772049),(393,19647258389713345988214801),(424,113260301246479),(441,16174973135),(451,16174973073),(463,2064618),(467,120410819158130),(521,136903761952921),(562,1139527816330846322),(565,76170628652458287555674268),(576,129208120270962),(610,13023883244633002991630),(637,9150666051479267508390),(650,134705409581170),(652,124808731189362),(660,139104933027954),(663,139104664330354),(668,9298240006267967209642),(682,1121530463137374361),(708,1139544860908814445),(713,213308745809960),(722,3318025),(725,3481873),(740,3186987),(747,3481903),(751,36574175471421786570489870),(756,3547457),(819,1139547610090717298),(833,927828394320977935),(855,123709756219537),(865,1139543212648308850),(904,29319845722916825407553565),(927,14228775057),(938,14508844018487257410519054),(959,15101231311),(963,139103321661585),(964,19647258394225192422604814),(971,136354475982937),(980,1139547610493419634),(987,3481969),(998,19647258394225192691040270),(1049,79167991570447),(1053,120410617782426),(1094,1121530463808970968),(1106,8670983144970466771151),(1117,1139531116543705242),(1138,76473745654661923538010226),(1161,1139543212648104124),(1181,11806425149670160719904),(1206,1008927827197239452),(1218,1504258906229694478),(1235,120410953375858),(1293,2064602),(1304,106690101873919229694304270),(1312,15101231182),(1341,10551947454772330766350),(1353,1657386792527601711),(1366,1917146)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x19c4092846506e5 0x25b42c340158002 0x110438882911226 0x1a9c2748015023e) (w 0x3c01787970d4a 0x16c34f801101b6 0x286c33f800b000a 0x240124005800a)) (q (w 0x48452040098002 0x17ec18980f1130a 0x20cc33882510542 0x1acc00186a90c7e) (w 0x24000805b0d3e 0x1400e80070d5e 0xfa005c0230d46 0x18fc0c9846b071e))) (q (q (w 0x19c407b82a10626 0x1a7c35286b30006 0x1064004800b0032 0x14003800100b6) (w 0x2e02080548013 0x4aa007c0010d85 0x1a82008c44d0002 0x1ac435486ad0bbe)) (q (w 0x3c05180110d06 0x2e4351800b0d3e 0x344000805b0f0e 0x2e0048005000e) (w 0x76427d819f0a71 0xa843c487cd034e 0x1ab41a886710432 0xf434f86b30006)))) (q (q (q (w 0x402d8481006e 0x2e0058009000a 0x122007c3a71149 0x55c20389a700e6) (w 0x2612008c0070002 0x1abc31f82510bf6 0x16c35483510d42 0x3c3bf4015800e)) (q (w 0x1a7c00886a3002a 0x2e00280010016 0x49c1888035004d 0x16942e489130352) (w 0x6742c986ad0412 0x97407285ab0bae 0x16ec148829f0536 0xc4c04387550c4a))) (q (q (w 0x20cc10b825114f6 0x1c06887870c7e 0x16c35486b10982 0x286c001867101ee) (w 0x2c012869f0d4a 0x19fc00280010012 0x115411e4003803e 0x3429484130aaa)) (q (w 0x1600380010026 0x524446883b0825 0x400385150a32 0x16002839e8013) (w 0x1401c8009011d 0x157c08a86b2800b 0x1aac353869f00b6 0x2635680010006))))) (q (q (q (w 0x239420d84b10f51 0xe7c00380010cce 0xc00284830012 0x2f2002c003155a) (w 0x1ab410c83511462 0x14bc2c48a92800f 0x20cc148873f002e 0x17a401d87b71276)) (q (w 0x86405e86110c16 0x11c35180070d5a 0x1a7c02d86b10002 0xc55680050d4e) (w 0x2f2003c003073e 0xdcc1a886a1098a 0x22ec1c3863f042e 0x16c0478149029a))) (q (q (w 0x402386a30d56 0x1ac4353869f000e 0xc5568003000a 0x14001839e800b) (w 0xaa002c01f0cfe 0x6140478001089a 0xc55680050006 0x10c0a08003073e)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h55 h61 h91 h95 h104 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u40 := (R u104 Z2011 104)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u59 := (R u63 (R u61 Z3237 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u82 Z1120 82),Z2253,Z3719⟩,⟨(R u104 Z386 104),(R u95 Z1476 95),Z2525,Z3966⟩,⟨Z634,Z1782,(R (R (R Z2880 u40 40) u55 55) u64 64),Z4140⟩,⟨Z810,(R u104 Z2047 104),(R (R Z3224 u125 125) u128 128),Z810⟩⟩,⟨⟨(R u65 Z128 65),Z1202,Z2273,Z3830⟩,⟨(R u65 Z452 65),Z1516,Z2665,(R (R Z4038 u27 27) u91 91)⟩,⟨Z677,(R u104 (R u98 Z1837 98) 104),(R Z2963 u125 125),Z677⟩,⟨(R u82 Z907 82),(R Z2089 u33 33),Z3339,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1288,Z2333,Z3902⟩,⟨Z547,Z1548,Z2700,Z4061⟩,⟨(R (R Z747 u31 31) u47 47),Z1894,(R Z3017 u114 114),(R (R Z747 u31 31) u47 47)⟩,⟨(R u18 Z983 18),(R u98 Z2145 98),Z3488,(R u18 Z983 18)⟩⟩,⟨⟨Z314,Z1432,Z2370,Z3930⟩,⟨Z605,(R u95 Z1637 95),Z2757,Z4112⟩,⟨Z785,Z1958,(R u63 (R u61 Z3127 61) 63),Z785⟩,⟨Z1053,(R (R Z2195 u47 47) u59 59),Z3614,Z1053⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1154 u31 31) u55 55),Z2257,Z3760⟩,⟨(R u104 Z398 104),(R u95 Z1484 95),Z2594,Z3975⟩,⟨Z648,Z1792,(R u104 Z2897 104),Z4160⟩,⟨Z815,(R u104 Z2054 104),(R Z3228 u125 125),Z815⟩⟩,⟨⟨Z172,Z1225,(R u61 Z2293 61),Z3858⟩,⟨(R Z509 u66 66),Z1533,Z2679,(R (R Z4044 u27 27) u91 91)⟩,⟨Z702,(R u98 Z1841 98),Z2992,Z702⟩,⟨Z936,Z2097,Z3380,Z936⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1319 82),Z2356,Z3909⟩,⟨(R Z561 u91 91),(R u127 (R u95 Z1594 95) 127),Z2733,Z4067⟩,⟨(R u95 Z756 95),(R Z1903 u97 97),(R (R Z3093 u59 59) u64 64),(R u95 Z756 95)⟩,⟨(R u82 Z999 82),(R u98 Z2154 98),Z3495,(R u82 Z999 82)⟩⟩,⟨⟨Z331,Z1438,Z2377,Z3936⟩,⟨Z614,(R u34 Z1723 34),Z2781,Z4123⟩,⟨Z789,(R (R Z1984 u47 47) u55 55),(R u63 (R u61 Z3137 61) 63),Z789⟩,⟨(R Z1070 u81 81),Z2211,Z3619,(R Z1070 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1182,Z2262,Z3764⟩,⟨(R u1 Z417 1),Z1500,Z2636,Z3980⟩,⟨Z653,Z1799,Z2912,Z4166⟩,⟨Z820,(R u104 Z2058 104),Z3319,Z820⟩⟩,⟨⟨Z194,Z1231,Z2309,Z3866⟩,⟨Z519,Z1538,Z2690,(R (R Z4048 u27 27) u91 91)⟩,⟨Z716,(R Z1877 u33 33),Z2998,Z716⟩,⟨Z962,Z2106,Z3424,Z962⟩⟩,⟨⟨Z275,(R u82 Z1331 82),Z2361,Z3916⟩,⟨Z565,Z1606,(R (R Z2748 u119 119) u125 125),Z4073⟩,⟨Z777,(R u34 Z1924 34),Z3112,Z777⟩,⟨(R u82 Z1009 82),(R u98 Z2161 98),Z3517,(R u82 Z1009 82)⟩⟩,⟨⟨Z344,(R Z1442 u91 91),(R (R (R Z2456 u40 40) u47 47) u64 64),(R (R Z3944 u27 27) u91 91)⟩,⟨Z618,(R u98 Z1739 98),Z2788,Z4129⟩,⟨Z794,(R u104 Z2039 104),Z3177,Z794⟩,⟨(R u18 Z1087 18),(R (R Z2222 u111 111) u123 123),Z3641,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1191,Z2268,Z3800⟩,⟨(R u65 Z446 65),Z1504,(R (R Z2646 u119 119) u123 123),Z4025⟩,⟨Z663,(R u104 (R u98 Z1826 98) 104),Z2958,Z663⟩,⟨Z824,(R u104 Z2062 104),Z3327,Z824⟩⟩,⟨⟨(R u1 Z207 1),Z1268,(R Z2327 u125 125),Z3896⟩,⟨Z539,Z1542,(R Z2694 u114 114),Z4055⟩,⟨Z721,Z1887,Z3007,Z721⟩,⟨Z970,(R Z2115 u97 97),Z3463,Z970⟩⟩,⟨⟨Z302,Z1407,Z2365,Z3924⟩,⟨Z593,(R (R Z1630 u31 31) u64 64),(R (R Z2752 u119 119) u125 125),Z4078⟩,⟨Z781,(R u104 (R u98 Z1942 98) 104),(R (R Z3122 u123 123) u128 128),Z781⟩,⟨Z1023,Z2179,Z3542,Z1023⟩⟩,⟨⟨(R Z377 u40 40),(R u61 Z1456 61),(R (R Z2461 u40 40) u64 64),Z3952⟩,⟨Z630,Z1777,(R Z2802 u114 114),Z4135⟩,⟨Z804,(R u104 Z2043 104),Z3220,Z804⟩,⟨(R u82 Z1109 82),Z2233,Z3686,(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1129,Z2254,Z3724⟩,⟨(R u104 Z389 104),Z1478,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3969⟩,⟨Z643,Z1789,(R (R Z2881 u55 55) u64 64),Z4156⟩,⟨Z811,(R u104 Z2051 104),(R (R Z3225 u125 125) u128 128),Z811⟩⟩,⟨⟨(R u65 Z129 65),Z1212,Z2276,Z3831⟩,⟨Z486,Z1525,(R Z2670 u50 50),(R (R Z4039 u27 27) u91 91)⟩,⟨Z679,(R u104 (R u98 Z1838 98) 104),(R (R Z2964 u123 123) u125 125),Z679⟩,⟨(R u82 Z910 82),Z2091,Z3352,(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1299 18),Z2342,Z3903⟩,⟨Z551,(R u127 (R u95 Z1583 95) 127),(R u61 Z2709 61),Z4062⟩,⟨(R (R Z748 u31 31) u47 47),Z1898,Z3071,(R (R Z748 u31 31) u47 47)⟩,⟨(R u18 Z985 18),(R u98 Z2148 98),Z3489,(R u18 Z985 18)⟩⟩,⟨⟨Z320,Z1433,Z2371,Z3931⟩,⟨Z607,(R u95 Z1640 95),Z2767,Z4113⟩,⟨Z786,(R (R (R Z1979 u40 40) u47 47) u55 55),(R u63 (R u61 Z3128 61) 63),Z786⟩,⟨Z1058,(R (R Z2196 u47 47) u59 59),Z3616,Z1058⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u95 Z1157 95),Z2258,Z3761⟩,⟨(R u104 Z399 104),(R u95 Z1485 95),(R (R Z2615 u55 55) u59 59),Z3976⟩,⟨Z650,(R Z1794 u97 97),(R u104 Z2901 104),Z4161⟩,⟨Z816,(R u104 Z2055 104),(R Z3229 u128 128),Z816⟩⟩,⟨⟨Z184,Z1226,(R u61 Z2295 61),Z3860⟩,⟨(R Z510 u66 66),Z1534,Z2680,(R (R Z4045 u27 27) u91 91)⟩,⟨Z703,Z1852,Z2994,Z703⟩,⟨(R (R Z941 u17 17) u27 27),Z2100,Z3395,(R (R Z941 u17 17) u27 27)⟩⟩,⟨⟨Z247,(R u82 Z1323 82),Z2357,Z3912⟩,⟨(R Z562 u91 91),(R u127 (R u95 Z1595 95) 127),Z2736,Z4068⟩,⟨Z761,Z1905,(R (R Z3094 u59 59) u64 64),Z761⟩,⟨(R u82 Z1000 82),(R u98 Z2157 98),Z3496,(R u82 Z1000 82)⟩⟩,⟨⟨Z333,Z1439,Z2380,Z3938⟩,⟨Z615,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2782,Z4124⟩,⟨Z791,(R u104 Z1985 104),(R u63 (R u61 Z3138 61) 63),Z791⟩,⟨(R Z1072 u81 81),(R (R Z2217 u111 111) u123 123),Z3620,(R Z1072 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1184,Z2265,Z3784⟩,⟨(R u1 Z421 1),Z1501,(R (R Z2641 u119 119) u123 123),(R (R Z4017 u27 27) u91 91)⟩,⟨Z654,(R u34 Z1803 34),Z2946,Z4167⟩,⟨Z821,(R u104 Z2059 104),Z3321,Z821⟩⟩,⟨⟨(R u1 Z199 1),Z1232,(R (R Z2323 u111 111) u125 125),Z3868⟩,⟨Z525,Z1539,Z2691,(R (R Z4049 u27 27) u91 91)⟩,⟨Z718,Z1880,Z3001,Z718⟩,⟨(R (R Z964 u81 81) u91 91),Z2109,Z3439,(R (R Z964 u81 81) u91 91)⟩⟩,⟨⟨Z287,(R u82 Z1332 82),Z2362,Z3918⟩,⟨Z574,Z1617,(R Z2749 u119 119),Z4074⟩,⟨Z778,(R u104 (R u98 Z1932 98) 104),(R (R Z3118 u123 123) u128 128),Z778⟩,⟨(R u82 Z1011 82),(R u98 Z2163 98),Z3536,(R u82 Z1011 82)⟩⟩,⟨⟨Z345,(R Z1443 u91 91),(R (R Z2458 u47 47) u64 64),Z3945⟩,⟨Z620,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2793,Z4130⟩,⟨Z795,(R u104 Z2040 104),(R u61 Z3182 61),Z795⟩,⟨(R u18 Z1094 18),Z2223,Z3670,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1192,Z2269,Z3813⟩,⟨(R u65 Z447 65),Z1512,Z2647,Z4030⟩,⟨Z664,(R u98 Z1827 98),(R (R Z2959 u123 123) u125 125),Z664⟩,⟨Z827,(R u104 Z2063 104),Z3328,Z827⟩⟩,⟨⟨(R u1 Z211 1),Z1271,(R (R Z2328 u111 111) u125 125),Z3897⟩,⟨Z542,Z1545,(R Z2696 u114 114),Z4056⟩,⟨Z723,Z1888,Z3010,Z723⟩,⟨(R u18 Z972 18),(R Z2116 u97 97),Z3464,(R u18 Z972 18)⟩⟩,⟨⟨Z308,Z1411,Z2367,Z3925⟩,⟨Z594,(R (R Z1631 u31 31) u64 64),Z2753,Z4104⟩,⟨Z782,(R u104 (R u98 Z1943 98) 104),(R Z3123 u128 128),Z782⟩,⟨Z1038,(R (R Z2191 u47 47) u59 59),Z3543,Z1038⟩⟩,⟨⟨(R Z378 u40 40),(R u61 Z1457 61),(R u104 Z2476 104),Z3956⟩,⟨Z631,Z1778,(R Z2804 u114 114),Z4136⟩,⟨Z805,(R u104 Z2044 104),Z3221,Z805⟩,⟨(R u82 Z1113 82),Z2242,Z3688,(R u82 Z1113 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1151 u31 31) u55 55),Z2255,Z3756⟩,⟨Z391,Z1479,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3971⟩,⟨Z645,Z1790,(R (R (R Z2883 u40 40) u55 55) u64 64),Z4157⟩,⟨Z813,(R u104 Z2052 104),(R (R Z3226 u125 125) u128 128),Z813⟩⟩,⟨⟨(R u65 Z130 65),Z1222,(R u61 Z2282 61),Z3832⟩,⟨Z497,Z1530,(R Z2671 u50 50),(R (R Z4040 u27 27) u91 91)⟩,⟨Z680,(R u98 Z1839 98),Z2965,Z680⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2093,Z3357,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1305 18),Z2344,Z3906⟩,⟨Z556,(R u127 (R u95 Z1588 95) 127),(R u61 Z2720 61),Z4063⟩,⟨(R (R Z749 u31 31) u47 47),(R Z1900 u97 97),Z3091,(R (R Z749 u31 31) u47 47)⟩,⟨(R u82 Z997 82),(R u98 Z2151 98),Z3491,(R u82 Z997 82)⟩⟩,⟨⟨Z328,Z1436,Z2374,Z3934⟩,⟨Z612,Z1644,Z2768,Z4115⟩,⟨Z787,(R (R (R Z1982 u40 40) u47 47) u55 55),(R u63 (R u61 Z3135 61) 63),Z787⟩,⟨Z1065,Z2198,Z3617,Z1065⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u95 Z1166 95),Z2259,Z3762⟩,⟨Z400,(R u95 Z1487 95),(R (R Z2616 u55 55) u59 59),Z3977⟩,⟨Z651,(R Z1795 u97 97),(R u104 Z2904 104),Z4162⟩,⟨Z818,(R u104 Z2056 104),Z3317,Z818⟩⟩,⟨⟨Z185,Z1228,(R u61 Z2296 61),Z3861⟩,⟨Z512,Z1535,Z2681,(R (R Z4046 u27 27) u91 91)⟩,⟨Z705,Z1866,Z2995,Z705⟩,⟨Z950,Z2102,Z3397,Z950⟩⟩,⟨⟨Z262,(R u82 Z1325 82),Z2358,Z3913⟩,⟨(R Z563 u91 91),(R u127 (R u95 Z1599 95) 127),Z2745,Z4069⟩,⟨(R u95 Z762 95),(R u34 Z1910 34),(R (R Z3096 u59 59) u64 64),(R u95 Z762 95)⟩,⟨(R u82 Z1007 82),(R u98 Z2158 98),Z3498,(R u82 Z1007 82)⟩⟩,⟨⟨Z341,Z1440,Z2381,Z3939⟩,⟨Z616,(R u98 Z1735 98),Z2783,Z4127⟩,⟨Z792,(R u104 Z1988 104),(R u63 (R u61 Z3139 61) 63),Z792⟩,⟨(R Z1074 u81 81),(R (R Z2219 u111 111) u123 123),Z3633,(R Z1074 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1187,Z2266,Z3792⟩,⟨(R u65 Z441 65),Z1502,(R (R Z2642 u119 119) u123 123),Z4019⟩,⟨Z659,(R u34 Z1813 34),Z2947,Z659⟩,⟨Z822,(R u104 Z2060 104),Z3324,Z822⟩⟩,⟨⟨(R u1 Z200 1),Z1233,(R (R Z2325 u111 111) u125 125),Z3881⟩,⟨Z530,Z1540,Z2692,Z4050⟩,⟨Z719,Z1881,Z3003,Z719⟩,⟨(R (R Z967 u81 81) u91 91),(R Z2112 u97 97),Z3445,(R (R Z967 u81 81) u91 91)⟩⟩,⟨⟨Z288,Z1394,Z2363,Z3919⟩,⟨Z588,(R (R Z1628 u31 31) u64 64),(R (R Z2750 u119 119) u125 125),Z4075⟩,⟨Z779,(R u98 Z1936 98),(R (R Z3119 u123 123) u128 128),Z779⟩,⟨(R u82 Z1012 82),Z2166,Z3539,(R u82 Z1012 82)⟩⟩,⟨⟨Z347,(R Z1445 u91 91),(R (R (R Z2459 u40 40) u47 47) u64 64),Z3946⟩,⟨Z621,Z1746,Z2794,Z4131⟩,⟨Z796,(R u104 Z2041 104),(R u61 Z3185 61),Z796⟩,⟨(R u82 Z1103 82),Z2229,Z3680,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1196,Z2270,Z3826⟩,⟨(R u65 Z449 65),Z1513,Z2652,(R (R Z4034 u27 27) u91 91)⟩,⟨Z665,(R u98 Z1828 98),(R (R Z2960 u123 123) u125 125),Z665⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2064,Z3335,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨(R u1 Z212 1),Z1280,Z2329,Z3900⟩,⟨Z543,Z1546,(R Z2697 u114 114),Z4059⟩,⟨Z724,Z1892,(R Z3013 u114 114),Z724⟩,⟨(R u18 Z973 18),Z2117,Z3465,(R u18 Z973 18)⟩⟩,⟨⟨Z309,Z1412,Z2368,Z3928⟩,⟨Z599,(R u95 Z1634 95),Z2755,Z4105⟩,⟨Z783,(R u104 (R u98 Z1944 98) 104),(R u63 (R u61 Z3125 61) 63),Z783⟩,⟨Z1039,(R Z2192 u47 47),Z3602,Z1039⟩⟩,⟨⟨(R u104 Z383 104),(R u95 Z1474 95),(R (R Z2484 u111 111) u128 128),Z3960⟩,⟨Z632,Z1780,(R Z2805 u114 114),Z4137⟩,⟨Z807,(R u104 Z2045 104),Z3222,Z807⟩,⟨(R u82 Z1114 82),Z2250,Z3706,(R u82 Z1114 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1153 u31 31) u55 55),Z2256,Z3758⟩,⟨(R u104 Z395 104),Z1481,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3972⟩,⟨Z646,Z1791,(R (R (R Z2884 u40 40) u55 55) u64 64),Z4159⟩,⟨Z814,(R u104 Z2053 104),(R (R Z3227 u125 125) u128 128),Z814⟩⟩,⟨⟨(R Z165 u2 2),Z1223,(R u61 Z2286 61),Z3854⟩,⟨Z498,Z1532,Z2678,(R (R Z4041 u27 27) u91 91)⟩,⟨Z700,(R u98 Z1840 98),Z2966,Z700⟩,⟨Z917,Z2096,Z3359,Z917⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1316 82),Z2345,Z3908⟩,⟨(R Z559 u91 91),(R u127 (R u95 Z1589 95) 127),Z2732,Z4064⟩,⟨(R (R Z750 u31 31) u47 47),(R Z1901 u97 97),(R (R Z3092 u59 59) u64 64),(R (R Z750 u31 31) u47 47)⟩,⟨(R u82 Z998 82),(R u98 Z2152 98),Z3493,(R u82 Z998 82)⟩⟩,⟨⟨Z330,Z1437,Z2375,Z3935⟩,⟨Z613,(R Z1658 u128 128),(R Z2778 u50 50),Z4122⟩,⟨Z788,(R (R (R Z1983 u40 40) u47 47) u55 55),(R u63 (R u61 Z3136 61) 63),Z788⟩,⟨Z1069,Z2200,Z3618,Z1069⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z1178 u119 119),Z2261,Z3763⟩,⟨(R u1 Z411 1),(R Z1498 u125 125),Z2623,Z3979⟩,⟨Z652,(R Z1796 u97 97),(R (R Z2907 u119 119) u128 128),Z4164⟩,⟨Z819,(R u104 Z2057 104),Z3318,Z819⟩⟩,⟨⟨(R Z190 u66 66),Z1230,Z2307,Z3864⟩,⟨Z513,Z1536,Z2682,(R (R Z4047 u27 27) u91 91)⟩,⟨Z714,Z1868,Z2997,Z714⟩,⟨Z953,Z2103,Z3399,Z953⟩⟩,⟨⟨(R Z272 u2 2),(R u82 Z1328 82),Z2359,Z3914⟩,⟨(R Z564 u91 91),(R u95 (R Z1600 u91 91) 95),(R (R Z2747 u119 119) u125 125),Z4070⟩,⟨(R Z772 u111 111),(R u34 Z1923 34),Z3111,(R Z772 u111 111)⟩,⟨(R u82 Z1008 82),(R u98 Z2160 98),Z3500,(R u82 Z1008 82)⟩⟩,⟨⟨Z342,(R Z1441 u91 91),Z2435,Z3940⟩,⟨Z617,(R u98 Z1736 98),Z2787,Z4128⟩,⟨Z793,(R (R Z2010 u111 111) u119 119),(R u63 (R u61 Z3140 61) 63),Z793⟩,⟨(R u18 Z1081 18),(R (R Z2221 u111 111) u123 123),Z3639,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1190,Z2267,Z3794⟩,⟨(R u65 Z443 65),Z1503,(R (R Z2645 u119 119) u123 123),Z4022⟩,⟨Z660,(R u34 Z1814 34),Z2948,Z660⟩,⟨Z823,(R u104 Z2061 104),Z3325,Z823⟩⟩,⟨⟨(R u1 Z205 1),Z1234,(R (R Z2326 u111 111) u125 125),Z3895⟩,⟨(R Z536 u27 27),Z1541,Z2693,Z4053⟩,⟨Z720,Z1886,Z3004,Z720⟩,⟨(R (R Z969 u81 81) u91 91),(R Z2114 u97 97),Z3460,(R (R Z969 u81 81) u91 91)⟩⟩,⟨⟨Z300,Z1406,Z2364,(R (R Z3923 u27 27) u91 91)⟩,⟨Z590,(R (R Z1629 u31 31) u64 64),(R Z2751 u125 125),Z4077⟩,⟨Z780,(R u98 Z1937 98),(R (R Z3120 u123 123) u128 128),Z780⟩,⟨Z1021,Z2170,Z3540,Z1021⟩⟩,⟨⟨Z374,Z1447,(R (R (R Z2460 u40 40) u47 47) u64 64),Z3951⟩,⟨Z622,Z1763,Z2799,Z4132⟩,⟨Z797,(R u104 Z2042 104),(R u61 Z3187 61),Z797⟩,⟨(R u82 Z1107 82),Z2230,Z3684,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1199,Z2271,Z3829⟩,⟨(R u65 Z450 65),Z1514,Z2664,(R (R Z4035 u27 27) u91 91)⟩,⟨Z671,(R u104 (R u98 Z1836 98) 104),(R (R Z2961 u123 123) u125 125),Z671⟩,⟨(R u82 Z906 82),Z2068,Z3337,(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1282 u81 81) u91 91),Z2332,(R (R Z3901 u27 27) u91 91)⟩,⟨Z545,Z1547,(R Z2699 u114 114),Z4060⟩,⟨Z735,Z1893,(R Z3015 u114 114),Z735⟩,⟨(R u18 Z982 18),(R u34 Z2128 34),Z3467,(R u18 Z982 18)⟩⟩,⟨⟨Z310,Z1413,Z2369,Z3929⟩,⟨Z601,(R u95 Z1635 95),Z2756,Z4110⟩,⟨Z784,(R u98 Z1948 98),(R u63 (R u61 Z3126 61) 63),Z784⟩,⟨(R Z1048 u17 17),(R (R Z2193 u47 47) u59 59),Z3613,(R Z1048 u17 17)⟩⟩,⟨⟨Z384,(R u95 Z1475 95),Z2488,(R (R Z3964 u27 27) u91 91)⟩,⟨Z633,Z1781,Z2859,Z4139⟩,⟨Z808,(R u104 Z2046 104),Z3223,Z808⟩,⟨(R u82 Z1115 82),Z2252,Z3716,(R u82 Z1115 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
