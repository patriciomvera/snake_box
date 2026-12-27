import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 1171593) (lf 1630279) (lf 100065759117336) (lf 1171593)) (node (lf 120407194837147) (lf 133055538430163) (lf 120407194837147) (lf 120407194837147)) (node (lf 8560118009301034123400) (lf 16242229475) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 30239992635415) (lf 974951) (lf 30239992635415) (lf 30239992635415))) (node (node (lf 1171471) (lf 15638077641) (lf 128653464518686) (lf 1171471)) (node (lf 1302559) (lf 119311441748167) (lf 1302559) (lf 1302559)) (node (lf 15906218155) (lf 67627280851019) (lf 15906218155) (lf 15906218155)) (node (lf 3825655833) (lf 8255332411) (lf 3825655833) (lf 3825655833))) (node (node (lf 7674566190327676371080) (lf 14832738507) (lf 119859250413626) (lf 7674566190327676371080)) (node (lf 88521357631633) (lf 4501428942933745877018) (lf 88521357631633) (lf 88521357631633)) (node (lf 96218677297294) (lf 909391) (lf 96218677297294) (lf 96218677297294)) (node (lf 103916399648939) (lf 909407) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 12282224791) (lf 5436465229) (lf 1917034) (lf 12282224791)) (node (lf 12282306727) (lf 121510733389981) (lf 12282306727) (lf 12282306727)) (node (lf 133602945179827) (lf 134706483716307) (lf 133602945179827) (lf 133602945179827)) (node (lf 516155) (lf 3293511) (lf 516155) (lf 516155)))) (node (node (node (lf 1368207) (lf 127007486189767) (lf 1245208) (lf 1368207)) (node (lf 119857371906203) (lf 14832804051) (lf 119857371906203) (lf 119857371906203)) (node (lf 102816082665643) (lf 4353927054535982596166) (lf 102816082665643) (lf 102816082665643)) (node (lf 4353710854812276670486) (lf 7986896983) (lf 4353710854812276670486) (lf 4353710854812276670486))) (node (node (lf 10671497359) (lf 8560262142083443769480) (lf 126455514972206) (lf 10671497359)) (node (lf 87971601793166) (lf 118761685926038) (lf 87971601793166) (lf 87971601793166)) (node (lf 15906218125) (lf 130307900137643) (lf 15906218125) (lf 15906218125)) (node (lf 101717107974297) (lf 2007277) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 99516339658901) (lf 15906513101) (lf 117661569302606) (lf 99516339658901)) (node (lf 88521156264080) (lf 121510733439131) (lf 88521156264080) (lf 88521156264080)) (node (lf 3288719377) (lf 7449960495) (lf 3288719377) (lf 3288719377)) (node (lf 103366643826842) (lf 3350935) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 963870386419859607) (lf 114912858316945) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 127005875364007) (lf 995415378645057692) (lf 127005875364007) (lf 127005875364007)) (node (lf 133053122248883) (lf 134156727894226) (lf 133053122248883) (lf 133053122248883)) (node (lf 4228309039) (lf 3342709) (lf 4228309039) (lf 4228309039)))) (node (node (node (lf 1630375) (lf 15503794375) (lf 1277980) (lf 1630375)) (node (lf 121506840682651) (lf 16443449557) (lf 121506840682651) (lf 121506840682651)) (node (lf 102266259734699) (lf 127558852821190) (lf 102266259734699) (lf 102266259734699)) (node (lf 828762948696850582) (lf 7986667575) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 11745353871) (lf 120410416455883) (lf 117659958689846) (lf 11745353871)) (node (lf 2214846493) (lf 5973401685) (lf 2214846493) (lf 2214846493)) (node (lf 4058562945784431853582) (lf 129758144315562) (lf 4058562945784431853582) (lf 4058562945784431853582)) (node (lf 101717040758936) (lf 1941693) (lf 101717040758936) (lf 101717040758936))) (node (node (lf 47832447000599) (lf 4058707078566841499662) (lf 128656685744206) (lf 47832447000599)) (node (lf 1482925) (lf 120960977617050) (lf 1482925) (lf 1482925)) (node (lf 97318457409704) (lf 60480388137040) (lf 97318457409704) (lf 97318457409704)) (node (lf 4094124061) (lf 3309861) (lf 4094124061) (lf 4094124061))) (node (node (lf 7969714099905612644488) (lf 63228026216531) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3825541159) (lf 6376054863) (lf 3825541159) (lf 3825541159)) (node (lf 12416622771) (lf 2007157) (lf 12416622771) (lf 12416622771)) (node (lf 34088887451680) (lf 86871082516496) (lf 34088887451680) (lf 34088887451680)))) (node (node (node (lf 92919001391241) (lf 15503909063) (lf 113260301500446) (lf 92919001391241)) (node (lf 8117414157133615939732) (lf 4353854988144777773126) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4094042157) (lf 1908841) (lf 4094042157) (lf 4094042157)) (node (lf 100617260679318) (lf 64878166081592) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 114910844559503) (lf 119860593524939) (lf 128655075131446) (lf 114910844559503)) (node (lf 2214830105) (lf 119311441666201) (lf 2214830105) (lf 2214830105)) (node (lf 792729753094504590) (lf 15906726061) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 2287666513556575436826) (lf 1007711) (lf 2287666513556575436826) (lf 2287666513556575436826))) (node (node (lf 118208171548823) (lf 114363102478478) (lf 1785946) (lf 118208171548823)) (node (lf 1324114369164148775) (lf 51133398229021) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 1466419) (lf 1990771) (lf 1466419) (lf 1466419)) (node (lf 12685107381) (lf 3277107) (lf 12685107381) (lf 12685107381))) (node (node (lf 50029859676187) (lf 133605361361107) (lf 50029859676187) (lf 50029859676187)) (node (lf 12416589993) (lf 63229100089443) (lf 12416589993) (lf 12416589993)) (node (lf 12685090997) (lf 16443662549) (lf 12685090997) (lf 12685090997)) (node (lf 1679561) (lf 119856431841296) (lf 1679561) (lf 1679561))))) (node (node (node (node (lf 1237129) (lf 56630687948871) (lf 102264782405656) (lf 1237129)) (node (lf 120409073885339) (lf 133055538446547) (lf 120409073885339) (lf 120409073885339)) (node (lf 1400875) (lf 16242262243) (lf 1400875) (lf 1400875)) (node (lf 4353710855362368127014) (lf 974935) (lf 4353710855362368127014) (lf 4353710855362368127014))) (node (node (lf 25840603766799) (lf 15638143177) (lf 100067235512366) (lf 25840603766799)) (node (lf 88521357615255) (lf 119311441748119) (lf 88521357615255) (lf 88521357615255)) (node (lf 12685025453) (lf 59930564976683) (lf 12685025453) (lf 12685025453)) (node (lf 466997) (lf 8255266907) (lf 466997) (lf 466997))) (node (node (lf 7674638256168252850312) (lf 15906480331) (lf 1523770) (lf 7674638256168252850312)) (node (lf 88521357598865) (lf 4501428942933745811482) (lf 88521357598865) (lf 88521357598865)) (node (lf 1450033) (lf 909359) (lf 1450033) (lf 1450033)) (node (lf 103916399583387) (lf 778303) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 14429708439) (lf 5436465169) (lf 1982578) (lf 14429708439)) (node (lf 127005875314855) (lf 14832853149) (lf 127005875314855) (lf 127005875314855)) (node (lf 133603213615283) (lf 134706483716275) (lf 133603213615283) (lf 133603213615283)) (node (lf 516151) (lf 3318163) (lf 516151) (lf 516151)))) (node (node (node (lf 1630351) (lf 13893181639) (lf 128653061865496) (lf 1630351)) (node (lf 119859250954395) (lf 16443416787) (lf 119859250954395) (lf 119859250954395)) (node (lf 129204361732267) (lf 4353927054535982596134) (lf 129204361732267) (lf 129204361732267)) (node (lf 101717107957911) (lf 7986896951) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 11745239183) (lf 1663051) (lf 128654538260526) (lf 11745239183)) (node (lf 87971601760398) (lf 118761685827734) (lf 87971601760398) (lf 87971601760398)) (node (lf 8707709976289488486540) (lf 129207851638955) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 101717107875993) (lf 2007261) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 117108525703317) (lf 14027432077) (lf 119860592590926) (lf 117108525703317)) (node (lf 160532187676712) (lf 121510733373595) (lf 160532187676712) (lf 160532187676712)) (node (lf 401425) (lf 7449927759) (lf 401425) (lf 401425)) (node (lf 103366643761306) (lf 3178789) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 119309428007061) (lf 114912858284177) (lf 119309428007061) (lf 119309428007061)) (node (lf 15503581351) (lf 6376087639) (lf 15503581351) (lf 15503581351)) (node (lf 133053390684339) (lf 134156727894194) (lf 133053390684339) (lf 133053390684339)) (node (lf 4228309023) (lf 3187075) (lf 4228309023) (lf 4228309023)))) (node (node (node (lf 891803995751956616) (lf 127008023109831) (lf 95668115193886) (lf 891803995751956616)) (node (lf 103914386186389) (lf 16443482325) (lf 103914386186389) (lf 103914386186389)) (node (lf 128654538801323) (lf 127558852821158) (lf 128654538801323) (lf 128654538801323)) (node (lf 101167352135846) (lf 64878971519064) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 13892837519) (lf 129206509478091) (lf 119858981978166) (lf 13892837519)) (node (lf 18144022437905) (lf 5973401673) (lf 18144022437905) (lf 18144022437905)) (node (lf 4058562945784431820814) (lf 129207784521898) (lf 4058562945784431820814) (lf 4058562945784431820814)) (node (lf 101716906541208) (lf 134156258083004) (lf 101716906541208) (lf 101716906541208))) (node (node (lf 47832447049751) (lf 4058707078566841466894) (lf 1753174) (lf 47832447049751)) (node (lf 12081004712) (lf 120960977551514) (lf 12081004712) (lf 12081004712)) (node (lf 97318457409680) (lf 60480388137008) (lf 97318457409680) (lf 97318457409680)) (node (lf 4094074909) (lf 3326245) (lf 4094074909) (lf 4094074909))) (node (node (lf 7969822190145161576584) (lf 50033618214931) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11879653543) (lf 6376054815) (lf 11879653543) (lf 11879653543)) (node (lf 12685058227) (lf 7852679253) (lf 12685058227) (lf 12685058227)) (node (lf 34088887386144) (lf 100065222246416) (lf 34088887386144) (lf 34088887386144)))) (node (node (node (lf 95118293082253) (lf 14027399367) (lf 119857371365406) (lf 95118293082253)) (node (lf 8117414157133615939724) (lf 4353854988144777773078) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11879686315) (lf 860263) (lf 11879686315) (lf 11879686315)) (node (lf 1515577) (lf 63778654453816) (lf 1515577) (lf 1515577))) (node (node (lf 114910844559501) (lf 128656686547147) (lf 133053121708086) (lf 114910844559501)) (node (lf 2214830097) (lf 119311374647496) (lf 2214830097) (lf 2214830097)) (node (lf 96768768688294) (lf 130307833036972) (lf 96768768688294) (lf 96768768688294)) (node (lf 4501284810151336230938) (lf 1007679) (lf 4501284810151336230938) (lf 4501284810151336230938))) (node (node (lf 12282175639) (lf 114363102445710) (lf 126458467762266) (lf 12282175639)) (node (lf 100617059377319) (lf 14832853205) (lf 100617059377319) (lf 100617059377319)) (node (lf 63225878470707) (lf 67627817787491) (lf 63225878470707) (lf 63225878470707)) (node (lf 12685107373) (lf 3277117) (lf 12685107373) (lf 12685107373))) (node (node (lf 50031738724379) (lf 133605361377491) (lf 50031738724379) (lf 50031738724379)) (node (lf 15637815465) (lf 194621209395299) (lf 15637815465) (lf 15637815465)) (node (lf 12416622741) (lf 16443662517) (lf 12416622741) (lf 12416622741)) (node (lf 1745097) (lf 1179664) (lf 1745097) (lf 1745097))))) (node (node (node (node (lf 1368201) (lf 1468229558850879559) (lf 113259898847256) (lf 1368201)) (node (lf 120409073901723) (lf 7852466261) (lf 120409073901723) (lf 120409073901723)) (node (lf 58827026571307) (lf 1892455) (lf 58827026571307) (lf 58827026571307)) (node (lf 4353710855362368126998) (lf 974903) (lf 4353710855362368126998) (lf 4353710855362368126998))) (node (node (lf 43433863553039) (lf 14564270217) (lf 102266258800686) (lf 43433863553039)) (node (lf 88521357582479) (lf 118211661586583) (lf 88521357582479) (lf 88521357582479)) (node (lf 11879686285) (lf 4501501008774590709802) (lf 11879686285) (lf 11879686285)) (node (lf 466969) (lf 8255266875) (lf 466969) (lf 466969))) (node (node (lf 7674638256168252833928) (lf 13758980237) (lf 126456320278586) (lf 7674638256168252833928)) (node (lf 88521290514584) (lf 4501428942383386017818) (lf 88521290514584) (lf 88521290514584)) (node (lf 3288719377) (lf 7449960551) (lf 3288719377) (lf 3288719377)) (node (lf 102816351084699) (lf 549504033107984446) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 118209782210711) (lf 5436448785) (lf 128658296356966) (lf 118209782210711)) (node (lf 15503532199) (lf 14832803997) (lf 15503532199) (lf 15503532199)) (node (lf 133603213631667) (lf 134706483585203) (lf 133603213631667) (lf 133603213631667)) (node (lf 516143) (lf 3309923) (lf 516143) (lf 516143)))) (node (node (node (lf 1368215) (lf 127008023060679) (lf 86871887822876) (lf 1368215)) (node (lf 119859250970779) (lf 14295916693) (lf 119859250970779) (lf 119859250970779)) (node (lf 129205167038635) (lf 4353927054535982366758) (lf 129205167038635) (lf 129205167038635)) (node (lf 101717107859607) (lf 7986798679) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 13892722831) (lf 50033081294923) (lf 102266795671606) (lf 13892722831)) (node (lf 87421510402190) (lf 118211594469526) (lf 87421510402190) (lf 87421510402190)) (node (lf 1433647) (lf 129758144512202) (lf 1433647) (lf 1433647)) (node (lf 101717040857256) (lf 2007229) (lf 101717040857256) (lf 101717040857256))) (node (node (lf 116560313417877) (lf 15906611405) (lf 1687630) (lf 116560313417877)) (node (lf 1417385) (lf 120410684874907) (lf 1417385) (lf 1417385)) (node (lf 97318524526737) (lf 7449927727) (lf 97318524526737) (lf 97318524526737)) (node (lf 102816283967642) (lf 3195173) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 119309428072601) (lf 114912656949392) (lf 119309428072601) (lf 119309428072601)) (node (lf 15503646887) (lf 6376087631) (lf 15503646887) (lf 15503646887)) (node (lf 4094074931) (lf 134156727763122) (lf 4094074931) (lf 4094074931)) (node (lf 4228243487) (lf 3219847) (lf 4228243487) (lf 4228243487)))) (node (node (node (lf 10268844169) (lf 14430101703) (lf 100066161770526) (lf 10268844169)) (node (lf 121506572230805) (lf 14832803989) (lf 121506572230805) (lf 121506572230805)) (node (lf 128655344107691) (lf 127558852591782) (lf 128655344107691) (lf 128655344107691)) (node (lf 101167352135830) (lf 64878971519032) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 13892968591) (lf 129207314784459) (lf 1490998) (lf 13892968591)) (node (lf 2214846489) (lf 5973401625) (lf 2214846489) (lf 2214846489)) (node (lf 4058562945234340462606) (lf 1941613) (lf 4058562945234340462606) (lf 4058562945234340462606)) (node (lf 1531963) (lf 1007735) (lf 1531963) (lf 1531963))) (node (node (lf 10671562903) (lf 114363102478534) (lf 126458199326806) (lf 10671562903)) (node (lf 1368103) (lf 120410617757850) (lf 1368103) (lf 1368103)) (node (lf 97318457376912) (lf 60480387940400) (lf 97318457376912) (lf 97318457376912)) (node (lf 4094009373) (lf 3211559) (lf 4094009373) (lf 4094009373))) (node (node (lf 7969822190145161560200) (lf 120410953392339) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12416524455) (lf 6375989279) (lf 12416524455) (lf 12416524455)) (node (lf 12148170901) (lf 7852679221) (lf 12148170901) (lf 12148170901)) (node (lf 34088618950688) (lf 102264245534736) (lf 34088618950688) (lf 34088618950688)))) (node (node (node (lf 112710479126669) (lf 14564270279) (lf 1294366) (lf 112710479126669)) (node (lf 8117414155484147122316) (lf 4353854988144777674774) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12684992683) (lf 15638003880) (lf 12684992683) (lf 12684992683)) (node (lf 3825655833) (lf 8255332459) (lf 3825655833) (lf 3825655833))) (node (node (lf 114910844690577) (lf 128657491853515) (lf 113262180548666) (lf 114910844690577)) (node (lf 2214797329) (lf 119311240331416) (lf 2214797329) (lf 2214797329)) (node (lf 96768768688270) (lf 909419) (lf 96768768688270) (lf 96768768688270)) (node (lf 4501284810151336165402) (lf 974943) (lf 4501284810151336165402) (lf 4501284810151336165402))) (node (node (lf 14429659287) (lf 113813011087502) (lf 128657491050586) (lf 14429659287)) (node (lf 11745435815) (lf 121510733455517) (lf 11745435815) (lf 11745435815)) (node (lf 11289920815357093109778) (lf 67627817787443) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 12685107357) (lf 3293509) (lf 12685107357) (lf 12685107357))) (node (node (lf 50031738740763) (lf 119861130461395) (lf 50031738740763) (lf 50031738740763)) (node (lf 15637881001) (lf 133606435250403) (lf 15637881001) (lf 15637881001)) (node (lf 16443187381) (lf 134706416484532) (lf 16443187381) (lf 16443187381)) (node (lf 1745101) (lf 85772107743256) (lf 1745101) (lf 1745101))))) (node (node (node (node (lf 1237135) (lf 118211393167559) (lf 119856968712216) (lf 1237135)) (node (lf 102265185861787) (lf 14564368595) (lf 102265185861787) (lf 102265185861787)) (node (lf 58827831894059) (lf 57731273252903) (lf 58827831894059) (lf 58827831894059)) (node (lf 4353710855362368028694) (lf 7986896999) (lf 4353710855362368028694) (lf 4353710855362368028694))) (node (node (lf 43433863667727) (lf 15638012041) (lf 1425454) (lf 43433863667727)) (node (lf 87971601793174) (lf 118761685926086) (lf 87971601793174) (lf 87971601793174)) (node (lf 15906250925) (lf 130307900334283) (lf 15906250925) (lf 15906250925)) (node (lf 3825541145) (lf 8255135803) (lf 3825541145) (lf 3825541145))) (node (node (lf 5570453523) (lf 14832771277) (lf 128655343566906) (lf 5570453523)) (node (lf 88521290514576) (lf 121510733439179) (lf 88521290514576) (lf 88521290514576)) (node (lf 401455) (lf 7449960527) (lf 401455) (lf 401455)) (node (lf 103366643826858) (lf 3285391) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 14429905047) (lf 5436416017) (lf 133056342933606) (lf 14429905047)) (node (lf 12282355879) (lf 14832738461) (lf 12282355879) (lf 12282355879)) (node (lf 102266796671155) (lf 133605898215603) (lf 102266796671155) (lf 102266796671155)) (node (lf 516127) (lf 3285391) (lf 516127) (lf 516127)))) (node (node (node (lf 1630359) (lf 14430052551) (lf 119857237147676) (lf 1630359)) (node (lf 1286173) (lf 14832836821) (lf 1286173) (lf 1286173)) (node (lf 129205167055019) (lf 4353927053985891008550) (lf 129205167055019) (lf 129205167055019)) (node (lf 100617327796375) (lf 7986798647) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 113811198713999) (lf 58829979639883) (lf 113261912113206) (lf 113811198713999)) (node (lf 1318945) (lf 1777753) (lf 1318945) (lf 1318945)) (node (lf 4058562945784431853606) (lf 129758144512170) (lf 4058562945784431853606) (lf 4058562945784431853606)) (node (lf 101717040857240) (lf 1941725) (lf 101717040857240) (lf 101717040857240))) (node (node (lf 1237015) (lf 1695823) (lf 126457662455886) (lf 1237015)) (node (lf 1482921) (lf 120960977617098) (lf 1482921) (lf 1482921)) (node (lf 97318524493969) (lf 7449731119) (lf 97318524493969) (lf 97318524493969)) (node (lf 1548349) (lf 3260709) (lf 1548349) (lf 1548349))) (node (node (lf 6789122479188201341064) (lf 1728595) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3288670247) (lf 6376087583) (lf 3288670247) (lf 3288670247)) (node (lf 7852171315) (lf 133605831098546) (lf 7852171315) (lf 7852171315)) (node (lf 34088887451696) (lf 85771570872336) (lf 34088887451696) (lf 34088887451696)))) (node (node (node (lf 11342651529) (lf 15503843527) (lf 102265185058846) (lf 11342651529)) (node (lf 121506572230797) (lf 1761367) (lf 121506572230797) (lf 121506572230797)) (node (lf 4094009387) (lf 127008761233574) (lf 4094009387) (lf 4094009387)) (node (lf 101167352037526) (lf 64878971387960) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 113811198828687) (lf 129207314800843) (lf 126456051843126) (lf 113811198828687)) (node (lf 2214846481) (lf 119311441764505) (lf 2214846481) (lf 2214846481)) (node (lf 97318524510375) (lf 15906726093) (lf 97318524510375) (lf 97318524510375)) (node (lf 67624059232299) (lf 1007727) (lf 67624059232299) (lf 67624059232299))) (node (node (lf 100615985504407) (lf 936862535504150670) (lf 133055269191766) (lf 100615985504407)) (node (lf 56628540203047) (lf 1810525) (lf 56628540203047) (lf 56628540203047)) (node (lf 97318323159184) (lf 60480119504944) (lf 97318323159184) (lf 97318323159184)) (node (lf 11658617006051033448476) (lf 3162419) (lf 11658617006051033448476) (lf 11658617006051033448476))) (node (node (lf 1269787) (lf 133605092925651) (lf 1269787) (lf 1269787)) (node (lf 15637749927) (lf 1859683) (lf 15637749927) (lf 15637749927)) (node (lf 16443154611) (lf 1675403390463148084) (lf 16443154611) (lf 16443154611)) (node (lf 178126521466952) (lf 113259361976336) (lf 178126521466952) (lf 178126521466952)))) (node (node (node (lf 112161730035853) (lf 14564335817) (lf 126454441230366) (lf 112161730035853)) (node (lf 8117414157133615890572) (lf 4353854987594686316566) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11611234445) (lf 1925227) (lf 11611234445) (lf 11611234445)) (node (lf 466999) (lf 8255332443) (lf 466999) (lf 466999))) (node (node (lf 6493974569610265067656) (lf 14027432139) (lf 117660227125306) (lf 6493974569610265067656)) (node (lf 88521357631641) (lf 3468402267056396386330) (lf 88521357631641) (lf 88521357631641)) (node (lf 96768768655502) (lf 909415) (lf 96768768655502) (lf 96768768655502)) (node (lf 4501284809600976371738) (lf 974911) (lf 4501284809600976371738) (lf 4501284809600976371738))) (node (node (lf 118209782161559) (lf 1712209) (lf 1884262) (lf 118209782161559)) (node (lf 127005338443943) (lf 14832853197) (lf 127005338443943) (lf 127005338443943)) (node (lf 102816619602099) (lf 4501537041969656250418) (lf 102816619602099) (lf 102816619602099)) (node (lf 12684992669) (lf 3342661) (lf 12684992669) (lf 12684992669))) (node (node (lf 102815008792731) (lf 133055269994707) (lf 102815008792731) (lf 102815008792731)) (node (lf 15637749897) (lf 15705358563) (lf 15637749897) (lf 15637749897)) (node (lf 1499191) (lf 974963) (lf 1499191) (lf 1499191)) (node (lf 14228750536) (lf 86871619387416) (lf 14228750536) (lf 14228750536))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11a61fd8149084d 0x11ae19f8341089d 0x962236c21f03fd 0xaaa237c25d0436) (w 0x7fc103847180ba 0xe0418444738466 0x11de234835688eb 0x10a619f83430851)) (q (w 0x7ca23cc31b08bd 0x11d422f447b83a2 0x11fe0a581f488fb 0x11e41c0819f0729) (w 0x19c18b845f086a 0xa9c1558361001a 0x12061b882af042a 0xc42241c21f0579))) (q (q (w 0xc6423c848585fa 0x122600382aa890f 0x6941cd448b84b6 0x121c24083710812) (w 0x120602e82ac8737 0x11cc246c2b903fd 0x12041b0832d0466 0xe4a239c3790752)) (q (w 0x108a240c31b0702 0xe6a211c1e503c6 0xe9c1e2439b88e6 0xe6e10a839a88e7) (w 0xc44110800904b5 0x60a247c209062e 0x114a248c1e3033e 0x1c12e439b8736)))) (q (q (q (w 0x125611b82ce8927 0x11b224bc0f70639 0x126e12d8499847e 0x7fa1cdc39b08c1) (w 0x9a6134849d84d6 0x2aa24fc00b04b1 0xcfc23e44a1801e 0xcb417b845f08f2)) (q (w 0x85c10581ff0466 0xea61d483790402 0x97412d82330939 0x43c0a04233805a) (w 0xd5a24ec0e708fb 0x65c004825b04be 0x67c204843500b6 0x12041ca82b50336))) (q (q (w 0x121c22f833f0296 0xfec1c183a906e2 0x11841cd83a90466 0x123c18e423386f2) (w 0xbf4188831701ee 0x8ce23083a90466 0x11021cdc14703e9 0x11521d4c3a3074a)) (q (w 0x1162220c3810706 0x10c2175c45305d6 0x972243c383070a 0xe1421b448f8936) (w 0x3f40c9449b8702 0x11da251c0e3062a 0xbbc20e44778636 0x41c09844a588b2))))) (q (q (q (q (w 0x12a605b83fa894f 0x10960f281e10849 0xf5a255c0eb0629 0x19405643d787d6) (w 0x12b60a3812e87d7 0x12be1c0831b0731 0x1262258c17102cd 0x3a418944b3850e)) (q (w 0x12de0f381f2896b 0x7ca25cc1ab00dd 0xadc24644bb83c2 0x12f61788452891b) (w 0x66225fc385085d 0xb7c0ff44c181d2 0x13160cf84348987 0x4f2263c38308a5))) (q (q (w 0xf1c1ec44c9806e 0xf4a1e3c3cf02ba 0x10521e4c0cb0792 0xbcc20e43d383c6) (w 0x133604280ac8997 0xcc2267c10f0275 0x78c21a44d1821e 0x135601b80ac89a7)) (q (w 0x117226bc3850869 0xea61d48447074e 0x104a22ec0e90629 0x7d2209c1e703ca) (w 0x25402644d983ce 0x132c2294095852a 0x118c17c8460852b 0x136e0f681328997)))) (q (q (q (w 0x13761c6838708ad 0x10ae1a1833d0855 0x137e0fd81fd04d9 0x6ba270c21704b5) (w 0x29a0d7c1b1019e 0x138e02c81b1817e 0x139621980d708b5 0x8a2273c21504b9)) (q (w 0x5e40e4422981fa 0x21405444e982e2 0x1134176845889d7 0x13be007825a89db) (w 0x612278c11b0229 0x73c0f844f382b2 0x3540c344f58392 0x13e60a181f489ef))) (q (q (w 0xf0c1dc815b037d 0x13f601980aa89f7 0x113227fc23704b9 0x140625e82eb046e) (w 0x1072281c19f03e9 0x8dc282c44d05ea 0x56c0c14507894a 0x13ee08184fa8a13)) (q (w 0xb6e16782db0985 0x4ca25ec4bd0899 0x48c09e44c381ae 0x3cc09e450b823a) (w 0xf041dc83248a1b 0x60e0ac81828a1f 0xe5a288c03309d9 0xad41cc451386e2)))))) (q (q (q (q (q (w 0x145e1b883948a2b 0xd5228cc03304b9 0x34056451b88d2 0x84c12e451d8066) (w 0x148618d83948a3f 0x34291c0110559 0x149e14781fe8a4b 0xaaa294c03704b1)) (q (w 0x3440ab452b8022 0x12ce25982aa8a5b 0x6ca297c2150559 0x9041684531819a) (w 0x55406681528a67 0x55618d835282a7 0xdb21a9c03704b9 0xbdc1b545358a26))) (q (q (w 0x14e60b281988a6f 0x11c229dc1650399 0x74425d4471891a 0x14fe1dd81f08a7b) (w 0x32a2a0c23704a9 0x5be0b7835d078e 0xdba1aec53305a9 0x86c18a43c782ca)) (q (w 0xd941be45338442 0x2140e4454382ee 0x151e03e82c28a8b 0x8e22a4c22f0649) (w 0xab22a5c1ff04ea 0x14340a0454d8426 0x127e24f82548a1b 0xcb22a7c3810789)))) (q (q (q (w 0x5941b54551866e 0x15560ac836c8aa7 0x1552279c4f306d9 0x80c14e455586e2) (w 0x3840d581968aaf 0xf7e1ef81f68ab3 0x156e18880110625 0xc2223ac31b08e9)) (q (w 0x3c154455d8636 0x854249455f854e 0x3c0cb45618a5e 0x340ca45638022) (w 0x3e40cb45658326 0x15a600781988acf 0xc5a071c0e30625 0x125c18b456b842e))) (q (q (w 0x1f40df44978622 0x15b600a8040837f 0x2aa0fbc3dd03ed 0xe9c2a343dd8052) (w 0x29c00380a88a8f 0x2aa2b8c07f0adf 0x13f22b9c03300c2 0x8e419644fd80aa)) (q (w 0x15de147855e8aeb 0x12922bcc213054d 0x16c2ac45118a22 0x11de19f84768ab3) (w 0x32a2bdc1eb0309 0xf3406543cb8796 0xf3e1e780ca879b 0xf32065c3d10195))))) (q (q (q (q (w 0xf9c1e743cd87da 0xf461f183e0879f 0x150a0fbc3e303ed 0x92419d43e18516) (w 0xf9e1c2849087c7 0x7da177c2ef0a8d 0xf120fbc2b30562 0x47408942b18746)) (q (w 0xdba1f6c1cd0392 0x15ea145c36b0516 0xd1c158449180a6 0x150e10b825c8563) (w 0xf122a3c0fd0639 0x56429b457b870a 0x15f610c82ac8a6f 0xd42160c07b0581))) (q (q (w 0xcc054457f8682 0x160e1a083c48b03 0x2aa2c2c19b03e9 0x804156458780c6) (w 0x162e00582ac8b13 0xb9617282e703fd 0x6522c6c0590555 0x3b418b458f8352)) (q (w 0xbf419645918432 0xde413b83688b27 0x165e02f82aa8b2b 0x8ea2ccc37b06d5) (w 0x914020459b8486 0x1676033857c848b 0x157a2cfc27b0abd 0x21405345a1855e)))) (q (q (q (w 0x16960bb837c8b47 0x151a2d3c211062d 0xc5c18981970422 0x7340ed81128b53) (w 0x16b604181c88b57 0xbf42c982410ae9 0x164e10c82aa8aeb 0x7340e5817302d1)) (q (w 0xdec0b1836a8b5f 0x16ce0b281928b63 0x34a2dac04d00e9 0xb740ff45b783b6) (w 0x18c2c942dd85c2 0x16ee03182aa8b73 0x5aa2dec0210151 0x5ae0cc819702e2))) (q (q (w 0x11b22dfc06101da 0xb3a236c28f048e 0x8d42a845c184fe 0x5a60b481c68aa3) (w 0x7fa00cc01900e5 0x5940e445c3848e 0x171e00d803e8b8b 0xc422b2c1650ac9)) (q (w 0x48408845c98426 0x122e10a848a8b97 0x127a1f0c3e10765 0x88c24b45cd846e) (w 0x17460fd82e88b9f 0x2b22e9c02d04b5 0x85415545d58066 0x7e40fe82ba8baf))))))) (q (q (q (q (q (q (w 0x176e0b981668bb3 0xc522eec0ed0ad5 0xa022efc0ed042e 0x173c18845e1850e) (w 0x173e00682aa8623 0x2aa2c6c48d0b19 0xbdc18545e380ae 0x88c07d831c8bcb)) (q (w 0x17a618c83568bcf 0xbfa24bc2fd092d 0x17ae087813f01d6 0x10e22f6c0630159) (w 0x40c09845ef8746 0x17ce08781cc8be3 0xcca2fac00d027d 0xa1c24745f785fa))) (q (q (w 0x17e629782150556 0x7322fdc14703e5 0x72a2fec1cb02e6 0xa1c1b445ff8106) (w 0xac09f46018522 0x181617e86008c07 0x13c609f84f10281 0x96a303c0df0625)) (q (w 0x8fc11e4609806e 0xcbc12182388c17 0x7fa306c3330487 0xbf4302855b0446) (w 0x2ac00582aa8c0b 0x37e06f813a8c1f 0x184609e80090275 0xa52161c22f0585)))) (q (q (q (w 0x95a309c505042a 0x174a30ac215005a 0x35409945d3842a 0x185e03382948267) (w 0x158628285610529 0x12542a0846d054d 0xc9608183248c33 0x123a30dc1a50735)) (q (w 0x13dc18b461d800e 0x13dc279830289ef 0xadc14884090342 0x13c30c83bd0786) (w 0x84c2bc8617086a 0x141414a854d094a 0x153410985790c3a 0xeca279c505052a))) (q (q (w 0x50408481c30676 0x109c22182d1000e 0x61c0c280d702b6 0x13cc22f83bd0786) (w 0x10d40d0804f0c32 0x123420482ad0c2e 0x129428285610462 0xa541538291051e)) (q (w 0xef41e1818701aa 0x185c21a81a1009e 0x8c42468409055a 0x129423182a70ac2) (w 0xab430e82950a0a 0xa4614a82a70a0a 0xbfc14886010c39 0xa5430c82a7055a))))) (q (q (q (q (w 0x85427984a50a0a 0x11da148c2950a0a 0xb4166825504be 0x129413a848f006a) (w 0x141414882950542 0x117c2f48314854f 0x240168469054e 0x123c12a825f006a)) (q (w 0x9d428283c1059a 0xa4414a82a1094a 0x129428382d2854f 0x123c004831688ef) (w 0xa8425282750a0a 0x123a279c291052a 0x129413a8505006a 0x158614882950542))) (q (q (w 0x15e61e0847906ad 0xa4413d830309e6 0xa9c23b8295094a 0xe6a2f4c56108d2) (w 0xdd41ef83c9034e 0x1024059848106e6 0x8c4287848d020a 0x99413382550456)) (q (w 0xb41fd85e904be 0xabc23185050786 0x11842b084270542 0xc0c279845f0996) (w 0x1294148827b083a 0x123c1538477052a 0xa8425282750a0a 0xaaa059c291052a)))) (q (q (q (w 0x141405982950926 0x41614a8505042a 0x9bc1dc83bd06bd 0x14cc22f84cb08c6) (w 0x8c40ff82070b9e 0x9ec059850504ea 0x141c14a84a50522 0xc940e641a7820a)) (q (w 0x69c0ac815b0886 0xf04299845f0996 0x8ac13d84630772 0x173c2838461059a) (w 0x81c1558617086a 0xa4413a823103fe 0x129408280b3052a 0x1414059848b0a0a))) (q (q (w 0x184c12a40b3852a 0xa4405982c70a0a 0x97c2bc4105894a 0x7fc282826b08d2) (w 0x41413a80b3048e 0x56e14a84a50522 0xf0c0ad81330a65 0x109c01184690782)) (q (w 0x91c0ff826b07f6 0xa5414882750166 0x10742828105094a 0x4cc01a825c8267) (w 0x41412381ff040e 0xa4413a80b3058e 0x2ce14a8505094a 0xb3429241058062)))))) (q (q (q (q (q (w 0x18c056808509e2 0x2cc27684bd046a 0x56e16d84ec8267 0x4fc0d3c1430a79) (w 0x2bc0d34207815e 0x69c27d813c834f 0x81c0738435034f 0x2ac0ad827b08c6)) (q (w 0x204221841100c6 0x13b425e8077010a 0x7c20adc0b3020a 0x91e1e18231833a) (w 0x12f4099815b0bd9 0x17b2099c0b3020a 0x56e05984bd020a 0x18c29282070155))) (q (q (w 0x21404084430822 0x4cc0ff827502b6 0x2cc08284ed097a 0x10d40cf85088267) (w 0x118c00980d501ce 0xab4155827b044a 0x2142218063041e 0x13b425e83bd0786)) (q (w 0x4ce09980b3020a 0x6120adc1d1048d 0x4cc2f6419d833a 0x4ce08280b3097a) (w 0x15420480af048d 0x4142218085015a 0x18421a42258166 0x41404280ad044a)))) (q (q (q (w 0x1022112c0b30886 0x19402c8435048e 0xbac2fc80af0166 0x1660998105044a) (w 0x4cc08280630bf1 0x67421a42258166 0x1540ac840900c2 0x21405681c9009e)) (q (w 0x1640e7822505d6 0x41405983bd0786 0x178415540598886 0x21403182ea844b) (w 0x110c05980ab0152 0x99e03180b284cb 0x166082805904c9 0xb5416982890b85))) (q (q (w 0x13c210dc21b04cb 0x3c00683530a02 0x414148c0b300c6 0xa5602c81b50266) (w 0xdbc1b4817702cd 0xbfc0d3817788c6 0x10d41a98237059a 0x81c07580e70022)) (q (w 0x2ac03b80810822 0x4140598295015a 0x69e02c81b50266 0xd4c103c60b04b5) (w 0xa9e17c830e852b 0x14bc1a984b304b5 0x414059830f842a 0xa440d382eb0266))))) (q (q (q (q (w 0x4140998059036a 0x12f42c380b280b3 0x4ce13d836e820b 0x6761de83c30339) (w 0x69e0e581cf048d 0xc3a123c0e9032d 0x322148c03700c6 0x1444055430f80da)) (q (w 0xc9617580b300c6 0x10d20adc0b902b5 0x14f21a9c0d70332 0xaaa1b9c1450176) (w 0xdd610a852f050e 0x2ca1dcc5810165 0x56c20443bd8ae6 0xcc05580b300aa))) (q (q (w 0x21404084430822 0xef421a83250166 0xdcc1fd415b8772 0x20422184110052) (w 0x16421380b3010a 0xdcc03180a686e7 0x2cc0ad84bd020a 0x172c1964105864a)) (q (w 0x84c18b415b8666 0x97410d8258864b 0x1640a384268437 0x2cc05185f884b3) (w 0x5241fa40a3820a 0x2cc13380ac86e7 0x2bc0d340a38146 0x2bc1e1847a834f)))) (q (q (q (w 0x10440428443020a 0x96405984ed0102 0x18c05980a3015a 0x65c21a40a38166) (w 0xaf41cd806d033e 0x7e4004800b0556 0x16421380af0786 0x2cc052858b04ea)) (q (w 0x29627680a3020a 0x2c2c6861b0811 0x16421380af0786 0x29405181050166) (w 0x240058316814b 0xee610682aa84cf 0x2921dec1470261 0x28e05980a30066))) (q (q (w 0xc5a052c059084d 0x140410d43df801e 0x86e05182eb097a 0x2bc1e181a503e9) (w 0x2fc2048259020a 0x41405981d10822 0x2bc12c84ba817f 0x12f205fc0bf020a)) (q (w 0x11de05980a30066 0x147423dc061032d 0x110c0598085097a 0x124e05182eb017e) (w 0x1752252c28904fd 0x2cc04284bd0316 0x44a0c5c0a305d6 0x47409880210436)))))))) (q (q (q (q (q (q (q (w 0x62c0e481cd0206 0x1641e083c30926 0x2cc0428259014a 0x28c17580bf0886) (w 0x62e04285aa814b 0x70402a81a70811 0x10d408280590316 0x11dc056821b014a)) (q (w 0x2cc05f8443010a 0x102202cc0a305d6 0x7240ac8055033a 0x11dc056804f00b2) (w 0x110c04280a5086a 0x28c17580b3017e 0x28e06b845e80b3 0x7ca052c03309c1))) (q (q (w 0x7140cc40b3828a 0xfc2082c141017f 0xfda0c5c025004e 0x62e0c584190046) (w 0x10d20cec26306ad 0xe4414d40a38146 0xc405541a780a6 0x79c1e941f380aa)) (q (w 0x96608480d28437 0x4fa175c1e70839 0xc405643c18062 0xfde03680aa87a7) (w 0xc4a23bc2fd062d 0x5e40e3449385fa 0x3e407a813a8967 0x132e06183dc897b)))) (q (q (q (w 0x5a2276c0310281 0x3d40d6416983b6 0x13ee144827c89e7 0x14060a0810b09e1) (w 0x72a19cc339065d 0x109a282c1090a16 0x5c4259450783ca 0x134c07381408967)) (q (w 0x142628382eb0062 0x142406981090a0d 0x142e26981a90356 0x142c21280e70781) (w 0x6a40d580d30236 0x142628482eb09a6 0x4400483f70b9d 0xfde02b81c50332))) (q (q (w 0x142e29280110449 0x8ea287c0e70209 0xf4a11dc2d506ba 0x39c0cc451180c6) (w 0x158603f85108a3b 0x89600582250b15 0x18322bcc0850395 0x43c1994581821e)) (q (w 0xb2616484fa8b0f 0x180a27dc0eb027d 0xac09c458d81ba 0x17d206ec14f01ba) (w 0xd0c1ab4139800e 0x33408a84bc8b87 0x17860ee85fe8b97 0xb42160c3a70581))))) (q (q (q (q (w 0x88c18e45e98106 0x12122fac0fd0bdb 0xc722ffc223043a 0xad4201460183f2) (w 0x182e110831c8807 0x183622982b50811 0x184e07d80f7027d 0x107230bc14b06a9)) (q (w 0x12403a44a98952 0x129e1a484a68c33 0x69a1f1c12707c5 0x15426541a785e6) (w 0x132e033851c85e7 0x162a0cec3410339 0x794098458b800e 0xa9e1a282a68c37))) (q (q (w 0x13da30ec1e50735 0xd1c2a444f7870a 0xac617682b08a93 0xa9a14ac0370529) (w 0x48419d42a7870e 0x5ae073816a8243 0x4fa23ac33f08e9 0x169c18e461f81ce)) (q (w 0x1c0cb46218626 0xf0c1df85568c47 0xf0e088832e877f 0x11322abc0e708f5) (w 0x642312c3fb04c6 0x6520c8c0e700c2 0x57c069405f80be 0xbe617c835e8c4f)))) (q (q (q (w 0x4fa1afc3cf07b5 0x2240e543db806a 0x150e01a85428c53 0xb4a315c27b06d1) (w 0xac0a0462d8106 0x18c60b281c68c5f 0x3407086270329 0x18d601a81408c67)) (q (w 0xaa4156821d0a4d 0x188e00486228a4f 0x64a12bc20b04ad 0x19c0cb419381d2) (w 0x12cc25e80d28c6f 0x18e60ec81c8897b 0x18ee1a6834908c9 0x6f2253c1e1094d))) (q (q (w 0x8bc17741bd874a 0x8c06b84da85df 0x105e1fa8445082e 0xb4231ec0590789) (w 0xd7613d835d0a4e 0x161231fc053030d 0x50401586230952 0x161620e81e701ce)) (q (w 0x162c229819f0921 0x114c02981888c83 0x19040a080d50a4a 0x79c2c28435071e) (w 0x18440a18159083a 0x7840dd418986de 0x35402d81968377 0xc34306819b098a)))))) (q (q (q (q (q (w 0xed41db8481072a 0x80c1b8830508f2 0xe94119844d08a6 0xe4a0f3c3a108c6) (w 0xdc41828479076a 0x79c13d855f055e 0xe9c22c83a108c6 0x19c2c4847483cf)) (q (w 0xc9c1d9817302ce 0x21a165c2f70596 0xb7c171852700c6 0xe62043c2cb059e) (w 0x21c1ae8067098a 0xe9423081b5076a 0xdb4315830508f2 0x118c1d3845904f6))) (q (q (w 0x9ec2d081e70742 0xe9c22c83a108c6 0x1134101855c810f 0x11641da83b7046e) (w 0xbdc1d28461074e 0x79c1d0846306d2 0x6e2165c08708a6 0xcc4208810303a2)) (q (w 0xb541d782e300ee 0x11641dd82cb059e 0x5641d28461074e 0x79c1d0846306da) (w 0x65c02d840880ef 0x16414c41b9834a 0x9bc0438453076a 0x1564069429980ee)))) (q (q (q (w 0xcbc0b9811d02ce 0x9842bf83350766 0xbec1b583e503ee 0x1574230846305ee) (w 0x113410182990c1a 0xed41db82c7046e 0x11e41d28461036a 0x21c22981e7060a)) (q (w 0xe9c22c83a100ee 0x52c13483fa82e7 0x79e24f825f06ae 0xcd40fb826106a1) (w 0xbdc17d832d07ca 0xed41db82030612 0xc1423c83a508c2 0xe84043845302e6))) (q (q (w 0x7fc01a846e84c3 0x109a165c55102b6 0x97401a800706a6 0x1574185820101aa) (w 0x113416582f706ce 0x6d41da83b704c2 0xc1423c83a508c2 0x118c03b817304f2)) (q (w 0x9861d384590742 0xa6410181e70899 0x11e41db817304c2 0x9e40438453060a) (w 0x11641d0846300ee 0x13140f74077874e 0x7c2043c1470776 0x109c06e83fb0176))))) (q (q (q (q (w 0x13141dd81c1010e 0x7640ed80d3039e 0x1dc22181dd0822 0x3cc2768088810f) (w 0x17cc2688611059a 0x51c0f740dd821e 0xbfc06e8173884e 0xc14043836b06da)) (q (w 0xeb40e784c50776 0x76c06983b103ba 0x21e03b844303b2 0x1184197810f02e5) (w 0x21c2318301073a 0xeec18281cf0762 0x21e26280770886 0xedc1ca835b0615))) (q (q (w 0xc6c23180dd876a 0x40c0c181c682e7 0x1dc22183b50776 0x10d406b8087098a) (w 0x79e1b885368307 0x7be1ca83e70616 0x51c06b8183025d 0x60e21a83b70776)) (q (w 0xf9c18581e708c5 0xed41db80dd072a 0x37626284350636 0xac226819d07f5) (w 0x11f43088143006a 0x9ec229419d821e 0x56420e81890922 0x10d41da81c70af2)))) (q (q (q (w 0xe8c22c830505fe 0x674230839d08c6 0x60c21380dd01aa 0x110c18d84c5010e) (w 0x12a423f408780ee 0xeec015803107f6 0x53c27584a88313 0x4fc0a181f5015e)) (q (w 0x34c1d184590312 0x11841ce84630b62 0x37406a819d05fe 0xc141dd831b098a) (w 0x60c21380870212 0x672043c0770886 0x3e406940dd81ce 0x15940cec1090307))) (q (q (w 0x118c0a0813f0b62 0x118417f839d0312 0x6e206ec0e701ba 0x37607380dd0336) (w 0x6940c4c0b50c39 0x11ec02d841d0812 0x21c06e8427032e 0xc1403b84430636)) (q (w 0x10740c484088373 0x10720c4c06100b6 0x187405780b50b46 0x118c1cf84590812) (w 0x6e40cd81890a72 0xc1418d80dd084e 0x79e03b8443010e 0x34c130c10d0671))))))) (q (q (q (q (q (q (w 0x11840f385590533 0x57c2318301073a 0x66c0c481990a72 0x21c06e84270372) (w 0xc1403b84430636 0x18c4081812e8313 0x17942cc412f83b6 0x5cc0b2812f01a6)) (q (w 0x51c1da83b70776 0x110c18d80dd084e 0x38406a830500ee 0x118206ec0870312) (w 0x118c180839d04c2 0x3740cd85650c66 0x1dc22183050312 0x4343184077810e))) (q (q (w 0x3763198196810f 0x136a097c0270899 0x5420b9c34f004e 0x5941b6418981f2) (w 0x80c1a582528373 0xb2e068853083cf 0x91a16fc0eb0ad5 0x188407d80fd0272)) (q (w 0x188217dc4b501d2 0x7fa184c3130c26 0x3ac301430b8b4e 0xc4e01a84f0861b) (w 0x9f219cc0350c3d 0x11ca145c36f0516 0xde4185435183c2 0xdfc22b430b85fa)))) (q (q (q (w 0x38e07e80e286a7 0xdda185c3370615 0xa161ca8399050a 0x11921abc0250c35) (w 0x13ea1adc33d067e 0xd7c0eb435d806a 0xd7e087862e83af 0x10da1b4c3910921)) (q (w 0x4f21b7c391071a 0x10021bbc109029a 0x4fa1bcc19f034a 0x130a1c6c14f01b6) (w 0x67c1cd434d869a 0xe561d184608727 0x11421d8c5f1038d 0xd5a1f2c44b0746))) (q (q (w 0xac42304145828a 0xf9e0cf83f286af 0x5ba194c3290b35 0x124037416f808e) (w 0x21e0ed808687e7 0x17a00cc1ab0031 0x117a200c1a902c2 0xe0c1a944578a9e)) (q (w 0x11ce07682fe86a7 0xdbc22a838f0861 0x11541c4846686df 0xe0420f443189ba) (w 0x11560d68072883f 0x6fa17cc38905f1 0x46c06941bf820e 0xe2c1c3843688eb))))) (q (q (q (q (w 0xf1624d83c4886f 0x10ba23fc3850865 0xe8c161442f8af6 0x95e11e82568587) (w 0x56a248c3830891 0x1c29c44b5846e 0x137629181968987 0x14e2275c3110555)) (q (w 0xbfc276c06701da 0xdfc1c0846689e3 0x13ae10984ea88cf 0x188227dc60b04b5) (w 0x1841ee4523801a 0xa403280aa87bb 0x14de13d858a8a63 0x79a0dec1e10379))) (q (q (w 0xe8c2a441e785e2 0x15261c8863e85e3 0xe4a1a6c1e90699 0xe8c0df41e983d2) (w 0xe4e1a78130837f 0xbe2281c1e30a05 0xbd42c142f9873a 0x15260f5854885eb)) (q (w 0xb0a0aac33f02a9 0x7840df42c385da 0x46e08d8112837f 0x142a176c0850add) (w 0x117a285c065010a 0x52426d454f80ee 0x100c21f40238046 0x100e06d84ce8293)))) (q (q (q (w 0xc9427580f70a45 0x9ec167443f8b92 0xf341ea80d8899f 0x4640b680ef01b3) (w 0x129c0df81bd026a 0x4d603e8349020e 0x11120dec347089d 0xcfc22f41bf867e)) (q (w 0x110c1d08462868f 0xf361d284608693 0x1ec16143d58886 0x136e01283928587) (w 0x9c09ac1e10269 0x148e0d2861c89d7 0x272168c2e305a1 0x6f4232409d82ea))) (q (q (w 0xd141a5845082eb 0x594251417582ea 0xd160738312837b 0x5021a5c52307fd) (w 0x1c20cec13f033a 0x173c2d3455d851a 0x10c092801e8ad7 0xde40fa401f8082)) (q (w 0x8c60e78230824b 0x1322bcc23d04b9 0x136038807302f6 0x122221cc3850871) (w 0x2c41f744898016 0xe0422743ef816e 0x15fe24483ea8af7 0x103e20d80b1081d)))))) (q (q (q (q (q (w 0x13da1fec0b507f9 0x2f41fd44f78342 0x2bc2b740bd8812 0xbbe17784608b07) (w 0x11422c2c08b0afd 0x183a228c33d0682 0x15fe2bf80650122 0xff22b6c4890ad9)) (q (w 0xbbc20e43fd8162 0xfac04880aa85df 0x83c23843eb80ca 0xb0e16184108b13) (w 0x7842dc85850789 0x16422881b50752 0x18f42bf849a878b 0xf1422883a903c2))) (q (q (w 0x10721e2c1b50b72 0x1132058c4110162 0xf1416b845905de 0xf161d7857485df) (w 0x115a1a8c05906a1 0xbbc0f083c508d6 0xba2177c3a700b2 0x15d417e824d0b2a)) (q (w 0xbbe1778458878b 0x104222bc1f90ba1 0x1132160c0590582 0x12c430c42c38586) (w 0x78415844b182ce 0x1182158c461089a 0x6ea161c2d70586 0x74413784810aaa)))) (q (q (q (w 0x1044160845f00f6 0xb5c16183c5074e 0x1ee22c82ef055e 0x11341f580210725) (w 0x6ec275841c8377 0x11742138147020e 0x135c1c2838108be 0x11340f084610562)) (q (w 0x17fc257845e8377 0x87420481a50376 0xabc172848d0446 0x116403d82e705de) (w 0xffc05c840c80f7 0x14ac29c41a587fa 0x7460c583bc8377 0x962111c1e50bf5))) (q (q (w 0x9660e581c902c6 0x138a158c01b0225 0x86425542c180fe 0xb5e0cd861c8587) (w 0x18420ddc0670375 0x90426842e58286 0xa242bb4241849a 0x7be0cf81ee849b)) (q (w 0x6e614482930371 0x35e06b831b03dd 0x136203dc07b0885 0xf9421741ef8296) (w 0x1162144c05908a2 0xa2426b829386ae 0x2ec1f8428989a6 0x7a421a42ef881a))))) (q (q (q (q (w 0xb9617281f48637 0x2ec20482f307f5 0xc6c05884110172 0x9341748241084e) (w 0xa4a120c07b0512 0x117a126c44d070a 0x93206bc38501ae 0xa2621a83af0aea)) (q (w 0x8e426880d7084d 0x10d4144846b049a 0x90403d82e7075e 0xebc11c84d081af) (w 0x158410d423985ce 0x1ec12080d70846 0x102c1d1840681af 0x9062f784328437))) (q (q (w 0x1ec1d584f10aa5 0xaf40dd424d81ae 0x17c0d580d28377 0x59422b81bb0802) (w 0x1ec12680870372 0xfc0e8405f81ae 0x14e40c480050012 0x15940818413084e)) (q (w 0x1fc048809700ce 0x13b42e2863108d6 0x21c02f81dd0472 0x17e06b824d00f6) (w 0x10ea03dc3ef05dd 0xafa048c38506fe 0x16414e40d780b2 0x6ee02c829e8373)))) (q (q (q (w 0xb120e8c0590535 0x164128423980b2 0x16602c8252849b 0x63e0c780070281) (w 0x6e2128c4170859 0x4fc213425380a2 0xa4e01081e68513 0x88a112c0070449)) (q (w 0x19c2eb4223839e 0xee01d809e8537 0xeca14ec3410c79 0x79431e429f8b4a) (w 0xaf62a881fe83cb 0x150215fc34303c9 0x142a10ec21f043a 0x972162c47b0aca))) (q (q (w 0x8bc11c42e7840e 0x8e603e8238845f 0xb92174c63b0c79 0xbf423542e5821e) (w 0x16c25c42ef88a2 0x3440a84017802e 0x3ac31a4151819e 0xe4e00a801286af)) (q (w 0x58c12c82c906d9 0x44c0e342c9819e 0xef61ad863c8757 0xd321e2c3830c79) (w 0xad4129434d8042 0xfae1db813084a7 0x9c1f581b70975 0x9121f7c1e1028e))))))))) (q (q (q (q (q (q (q (q (w 0xb8c3164245847e 0xff611b846e87e3 0x43c09e80f308f9 0xe7e1cf8458827b) (w 0x7642db43ff88c6 0xedc1dd83b083b3 0x2aa111c1470446 0xf401d43b1815e)) (q (w 0x10060e083b28077 0xa260a181470511 0x1072203c4290c79 0x18f2205c409016a) (w 0xfc254440d87fe 0x43c1974413815e 0xe9e1d38458865f 0xa2a17cc27105f1))) (q (q (w 0x13a4069441782ca 0x18420e442381ea 0x5c4069442f89a6 0x4fc280819901f2) (w 0x10ee01b855701ce 0x18d428481c50321 0x10ec03f80c901ce 0x134c21784d50156)) (q (w 0x326283841d006e 0x22e08a82370115 0x50404581c50a39 0x14a401b84d501ce) (w 0x2ac060814d007a 0x32430f8061006e 0x134c283841d006e 0x784287843c8117)))) (q (q (q (w 0x2b4045850709a6 0x141c20e8031083a 0x22e20e84d300c2 0x22e04580a105d5) (w 0x8fc12d40c98c7a 0x15cc254411584ba 0x3c29c4191815e 0x14cc18e423f8022)) (q (w 0x1712217c4a3062a 0xf1c1b582cd075a 0xf1e0b2823d05fe 0x18c40e681dd0111) (w 0xf1c27f828b0656 0x96c08a825d085e 0x340338061000e 0x34a12dc23f02ca))) (q (q (w 0xcac259842f810e 0x5940cc80e10aca 0x10ec119836a8877 0x45412e83c7063e) (w 0x96c0cc800901da 0x130a119c23f02ca 0x6741d5425b8012 0xdac1bd83ad0596)) (q (w 0x124428a431f82ca 0xc7c17f83150632 0xc7e20284490336 0xc7c23e861d084d) (w 0x1842028419016a 0x8fc29c805b00ce 0x2d612d85650336 0x10bc25981030959))))) (q (q (q (q (w 0x38406a85650116 0x3b423580e7084e 0x148218fc233016a 0xbfc1b583710af6) (w 0x2d4076844f063e 0x5942b2819b0466 0xd0c04584ac816b 0x14ec08e84228467)) (q (w 0x5940ca81990b8a 0x5a60688168823b 0x118218fc0270445 0xeae231839d873a) (w 0x103c0f843c78aca 0x6940f8440f8776 0xf1c1dd81cf0336 0x18c402d806103ba))) (q (q (w 0x180419d44198756 0xbfc164845d0766 0x3441bd85990226 0x3461d5823f019e) (w 0xf1c0c6819d0225 0x70c06883ab04b6 0xf1c165841900ce 0x6741f640d180b6)) (q (w 0xeac12d80d109d2 0x6ca068c3c7031a 0x104c30e41138b62 0x76c318811b023e) (w 0x39c00280d3084e 0x66c23985b104b6 0xeac068853901ea 0x12cc2db411b878e)))) (q (q (q (w 0xfdc089411f8c62 0x21408f84730516 0x14e408e80f50236 0x3461d583c701a2) (w 0x744089c26f0a69 0xdb415785128237 0x34606883d4823f 0x2c20c6c1dd0b59)) (q (w 0xf54057818d05da 0x76e1ca84588387 0x7e42c441c38386 0xb2e1df808a8593) (w 0x61a098c1ed0261 0x7140c741eb83d6 0x7b60f083ea831f 0xe5a05bc0b703dd))) (q (q (w 0x5be1da81d102de 0x7420f7c05507a5 0xa5c1da833b8c1a 0xeac1d6836d04de) (w 0xc4056804f0392 0x4fc07d80d2852f 0xc4075831506f6 0xe561d5846506da)) (q (w 0x17ac07d837b01a5 0xc5c18a803106da 0xe541d1845b01d6 0x9bc14a83e50406) (w 0xad40dc81d10402 0x1441d583b50212 0x6e606880850482 0x9040dc8231038d)))))) (q (q (q (q (q (w 0xeec14b80850436 0x46a0dcc1c301a2 0xeac1da82b50342 0x86c068824100a2) (w 0x2142d585448237 0x46e0dc811b03a3 0x46c04281ef03a1 0x2040d8411b83b6)) (q (w 0x46e08d83d48103 0xd7407d803509f5 0x10720d8c2170956 0x34426241b9863e) (w 0x8060cf841483a3 0xc3210dc14709b1 0x109c05b83fb09f2 0xeec03b81b908be))) (q (q (w 0x10741ea811b0386 0x1de06884c50236 0xf540e183bb09e9 0x81205bc0d1098a) (w 0x11c0dd41b9860e 0xf5c142815d0372 0xf241e583d107d2 0x5b40ea80ef0196)) (q (w 0x1044023c1f103ea 0x2dc041836903d6 0xeec21a84c500a6 0x70c1ac80d1076a) (w 0xf541598077036a 0x44c0d340b78756 0x67c05b83ab076a 0xda205bc0d1086a)))) (q (q (q (w 0x67c0298549008e 0x46c05b841c808f 0x10841d1841a816f 0x69e077816e8227) (w 0x7c40fa82b303aa 0xeec1b481eb008e 0x6e6029819f076a 0x5b408c80ef03ad)) (q (w 0xda40f581f103ea 0xeec0dc811980a6 0x70c1d58359076a 0x9040cf83d5036a) (w 0x46c05b811301a2 0xed41dd811882db 0x67c1ea81b50386 0x2dc120811b0226))) (q (q (w 0x9cc06b411981a2 0x7dc0ae82d9045a 0xf3c065816f07b2 0x7d40e981d501de) (w 0x1e41b481eb03e2 0xed41dd816d0232 0x6d40e183ab06b2 0x44c029819f07aa)) (q (w 0x34405b82410236 0xacc0d381f480f3 0xda40f581d5008e 0x1dc08c808f081e) (w 0x67c089805300f2 0xf540da80b70482 0x3441da83bb0236 0x11e0e183ab06b2))))) (q (q (q (q (w 0xeac023859f08a5 0x1e613d857c80ef 0xed413d811f00ed 0x7441d5804708a6) (w 0x9a42e9404783b6 0x3440b283a880ef 0x2de1c2863c811f 0x32e30380fb01bd)) (q (w 0xd4203ec07d045d 0x117c21a8443071e 0x42c30840d188b2 0x3be079856681af) (w 0x42e057809b0161 0x10e2089c19f0859 0x46623f84bf05e2 0x7d208dc6250499))) (q (q (w 0x16ca08fc2eb0402 0x57606d840301f2 0x1012097c12f0839 0x51c08f416d8a46) (w 0xb4c25282d4823f 0x69e008847c82df 0x2ee20880bb07f5 0x5020dac03507f9)) (q (w 0xdfc31e41b981d6 0xcf422341c38756 0x1cc0bd807083a3 0x74e243863c82f7) (w 0x15aa0eac2630c2d 0x75e17e820d0bfe 0xb9a05cc0b90821 0xdc0a081eb8022)))) (q (q (q (w 0x7de10e82bc83e3 0x102a100c3590449 0x1272102c0af0ae6 0x22c1de420d806a) (w 0x83418185dd0756 0xba210ec24f016a 0x2d418183ab0bba 0x93c045821d084e)) (q (w 0xcb419a851a844b 0x151c311422d8602 0x85c2ef853309fe 0x8be11b849f01da) (w 0x8dc24f825f0459 0x874112822f0852 0xcca10ec24f016a 0xc04008800f017e))) (q (q (w 0x8dc11784ff02de 0x2fe016824f016a 0xa1c0384225844a 0x10c4112821c845b) (w 0x2d405f83030bba 0xd4c10e40bf849e 0x2fe12780b5017e 0x87612780b506a5)) (q (w 0x72c0958097053d 0xc740ec81fb0c52 0xcac0cc80fd0c4e 0x29424f80070c46) (w 0xc0c2ef80ed09c2 0x25e12780b50bba 0x9b407e86230229 0x85c07685330c16))))))) (q (q (q (q (q (q (w 0xc9c04b412b8bbe 0x8340a9812b093e 0x93c05a85dd0606 0x88412b4097817e) (w 0x22c203412b83f2 0x93c05a821d07fe 0x45411e820d044b 0x188c2b1825d017e)) (q (w 0x57c2b44231812e 0x39c106819d05ce 0x4b4203419d806a 0x674213824f0116) (w 0x93c05a83ff0462 0x25e04b821d017e 0x1022047c08f07fd 0x10a40f2419d8a46))) (q (q (w 0x87605f8224841b 0x8960a384790b85 0x6f41a983430819 0x22c21380bf0c16) (w 0x87410b85df049e 0x25c016821d09c2 0x4ae095831c843b 0x4ac2ef84410779)) (q (w 0x39c1af838d011e 0x2fc127808b043a 0x13ba04bc097005a 0x91430a40bf800e) (w 0xb410a847104d2 0x16c1ba80af002a 0x6a60d483f28257 0x12c038828f0075)))) (q (q (q (w 0x6c091804104d2 0x82c15d403b8b8e 0x5c00c80130096 0x6a401d80d301c2) (w 0x5409585730162 0x16c0578191005a 0x7b40db80b2802f 0xee146822c8033)) (q (w 0x77c04f81290765 0xfec00c84428167 0x11c0b283d48033 0xe9c22141298756) (w 0x5e00b82048257 0x7fc2a882fd0a9d 0x620c8c2db04f2 0x9ac010842708d2))) (q (q (w 0x22c0c883fd036a 0x5c0958237049e 0x4aa00bc3490252 0x5e09480170b9a) (w 0xa04117830103ed 0x19c2978375016a 0x93c00b80970536 0x33c29640178252)) (q (w 0x2d600683de8033 0x64613380eb0611 0xc720dac0ed0b51 0x2b207fc22701fe) (w 0x41601880e7020a 0x5fc24d41b780c2 0x59c2ed809c83db 0x3bc0b88474813b))))) (q (q (q (q (w 0x3be09b85570332 0x175209bc1dd0c61 0x1c23e41f780aa 0x5c42604205801a) (w 0x3ec07983148417 0x89e075835e843b 0x64c0e381230979 0x118a0c9c0e90276)) (q (w 0x19408241c38386 0x8be23b8462845b 0x136a099c13308c5 0x109c1fd844d08d2) (w 0x95e191824c8463 0x1d2128c37304a1 0x3f607f831d01fa 0x118a028c0510811))) (q (q (w 0x584231426d84f6 0x58e0b1846282c3 0x118a139c36b08c5 0xbf4231427b86da) (w 0xa1e1ac837c850b 0x118a147c3590605 0xd9c231429786c6 0xace1b08462853f)) (q (w 0x118a140c3590501 0x9e4231427784ee 0x9fe1ac827e84f3 0x118a141c3590505) (w 0x59423142b586ca 0xaee1ac830082cb 0x118a15ec53908c5 0x121423142d38b2a)))) (q (q (q (w 0xb661ac85be85ab 0x118a16dc3590b81 0x125c23142e98aca 0xc06302846285fb) (w 0x118a181c59f08c5 0x16cc23143078c62 0xc362cc84628613 0x118a191c5b108c5)) (q (w 0x17dc231428b8516 0xc2e1858462864f 0x10c2199c35906a5 0xd64233435386b2) (w 0xd261ac834886bb 0x118a048c3590121 0x133c231405f80be 0x96612c846286bf))) (q (q (w 0x118a043c08708c5 0x124c23143618a76 0x47608e846286c7 0x118a1b2c3590b5d) (w 0x8fc231425b84b6 0x5a61ac8168847f 0x118a0b7c35902dd 0x57423141bd837a)) (q (w 0x4de09b846282bb 0x118a0ebc1d708c5 0xd640b5407980f2 0xd9e20b846282d7) (w 0x118a1b4c3590819 0xd640e1436b8a6e 0xbbe17784628387 0x18f2148c29108d5)))))) (q (q (q (q (q (w 0x7640e343598a9e 0xa440f1835886db 0x3ac1168435070a 0x85610a82948523) (w 0x76c10a84510c79 0xe140f1829108fa 0xc42888085086a 0x9b411d4215845a)) (q (w 0xa46048863c845b 0x117a1b9c39d0c79 0x2e4204437585b2 0x6e601881b88173) (w 0xa3c0c8437b821e 0x5aa1bdc42706f6 0xa8c14d416b80ce 0xcee19d84528537))) (q (q (w 0xa6c137804f0882 0x8bc2bc437d80b6 0xe3613e828303fa 0xa3c299827903fd) (w 0xc5c27f80bf022a 0x1c1c68317800e 0xa6e006829b06fa 0xdf622c82390885)) (q (w 0x9e214dc00f0535 0xf8c200437386e6 0x3418981390c6a 0x72c09083b28627) (w 0x16d40cd853e8243 0x4840e781dd018e 0x1872090c4a90646 0xc4c21381210226)))) (q (q (q (w 0x18f402383a5056a 0x22c13c848f06b6 0x4540018069049e 0x97416382cd017e) (w 0x1c00784ff05fe 0x1a6254829b06de 0x2fc03484df04fd 0x1c00784ff08c2)) (q (w 0x44e1ea863c80d3 0x1a4134835b06e5 0x13fc127808b06de 0xa6c003800f017e) (w 0x1a6007800d062e 0x6fc11c833f08b5 0x117c19f8358817f 0x8f4006822f06de))) (q (q (w 0x3c12e827d03fa 0xa6c0348283000e 0x1da034c24f0116 0x8a03bc06904ee) (w 0x8e20d83f909ca 0x8a090c05d00d1 0x8e24d825106a2 0x54c0d781010531)) (q (w 0x6fe21480230646 0x54c0d7810106d9 0x6fc011832b053e 0xc03b84270852) (w 0x88412e800d045e 0xa94003811503fe 0xa6c090848b04ee 0x342001c0690546))))) (q (q (q (q (w 0x1a4152800d045e 0x8e14d8003040a 0x8c1db80bf0839 0x9741158003040a) (w 0x9bc0068007045e 0x109a001c069054a 0x102410281a10736 0x8ac21a841d06fa)) (q (w 0x22c090800704ba 0xe7c14d826f049e 0xe03482a50006 0x1a4001805d0815) (w 0xc00384fe8007 0xef2001c069054a 0x22c0068325086e 0xa3c1ce829b049e))) (q (q (w 0x8e034800304da 0x8c152800705cd 0x18c001c0690006 0x9bc027833a800f) (w 0xdbc18b82068047 0xc019800d0536 0x1a60038023001e 0xa0c117836f0045)) (q (w 0x340078069046e 0xc02a829b000e 0x1c28c8002800f 0xa0402f4003801e) (w 0x8e1a4863c800f 0x1e0fe82e1000d 0x784230833d0225 0xc6428b405f8886)))) (q (q (q (w 0x98406580d280d3 0x1de142810f0646 0x22e12780170191 0x2b205fc27503fd) (w 0x13341a440c98052 0x149a065c021073e 0xb341b240d1858e 0x5b4013834a8203)) (q (w 0xb2408ac40b0227 0x32c1ce839f046e 0x2c424681128243 0x4842a585e90552) (w 0x8dc1a4823501a2 0x346065839d073e 0x11f407381010a49 0xe7c0688427021e))) (q (q (w 0x3461a48021073a 0x11f42c380eb0575 0x44e23881148203 0x32c27382bb0aa2) (w 0x3441cf8101084e 0x441ce80210692 0x120c062801e822b 0x9c119401f88e2)) (q (w 0xcdc1988103023e 0x149413a80b1003e 0x1408a80ed0b26 0x62c1f880d50022) (w 0x40421380cb09ce 0x841a480d1073e 0x3fc0094005873a 0x9e10c8315003f)))))))) (q (q (q (q (q (q (q (w 0xebc10780bf059d 0xaec2a8832d0226 0x32c2738005004e 0x3441cf8101084e) (w 0x161ce80210692 0x13fc102812f084d 0x140318021001e 0x161a4839f073a)) (q (w 0xa42013c0330bf1 0x30429840bf873e 0xd8c03482728183 0x56406a8047050a) (w 0x1a61c28185030e 0xee203cc07903b5 0xbf2062c1ff0602 0xb4c06281f90432))) (q (q (w 0xbf203cc079050a 0xab2062c21903ae 0x164c10c8311053e 0x346096820c8197) (w 0x40622981490595 0x66428481710365 0x10b407384248227 0x65a08ac1e103c6)) (q (w 0xbac08a80610226 0x44e0f181e1085a 0x10b406d85cb08f5 0x44c21282eb03c6) (w 0xb64142411583c2 0xbac08a847b01c6 0x10b4212811301b6 0x402071c1e303c2)))) (q (q (q (w 0x65c027805700ca 0x10b408980db05d6 0x11140f0842503c6 0xf04175406583c2) (w 0x784216811301b6 0x19407c842503c6 0xbaa032c11301c6 0x41417540db80c2)) (q (w 0x10d428380db00ca 0x36e31e806583c6 0x1940c240e383b6 0x416103851e8203) (w 0x6ea089c0650789 0x36a08ac2a70302 0x1940fa411f86b6 0x52603281868243))) (q (q (w 0x4920a9c06505e9 0x19427b412580ca 0x61603282e48303 0xda205bc065016d) (w 0x19414e418780ca 0x68603282308317 0x8a0d7c0650385 0x1940e9402380ca)) (q (w 0x2fe03280be8367 0x36a032c06500d1 0x19406d406988a2 0x11ac03b84508377) (w 0x6fe1a081d480ef 0x46a0e1c38304a5 0xe2c08a411b849e 0x73e00a8244822b))))) (q (q (q (q (w 0x36a0e9c1f3084d 0x66c09041d58882 0x78603385f883af 0x5da0f1c0af09f9) (w 0x77c04f4177850a 0xdfc06d41f58036 0x7f61a0844a83f3 0x36a103c20b048d)) (q (w 0x540bd420b8122 0x12c0ff420d80ba 0x8c615f84268443 0x5c60be817104f5) (w 0x36a0bec1b1084d 0x11c06d423382ea 0x28e05181488473 0x136026855d0551))) (q (q (w 0x36a0a4c04f0291 0xad4059423d8a9e 0x792059c06b01a6 0x65a122c34f070a) (w 0x15640d481990166 0x40578245086a 0x80405d844d0012 0x1c04082c10256)) (q (w 0x16ec238858b0176 0x2bc0f9842700c6 0x206019800b0052 0xfe021824b007d) (w 0x18c05780810155 0xec401480bc8087 0x1232014c0630086 0xd7c20584a9039e)))) (q (q (q (w 0xdac1818029015e 0xb7415c840a8087 0xa405883030086 0x2c416482dc8087) (w 0x8a031c0290816 0xd3c021837f0106 0xb4226802b084e 0x2c4246801d0082)) (q (w 0x12a42058015015e 0x77405840818052 0x20404d80230052 0xb4213844d069e) (w 0x741bf80410056 0x18c02180af091a 0x102c25480150162 0x48c06940438052))) (q (q (w 0x18e022809b01f2 0x7fc069820f0451 0x10200dc01d0036 0x1cc025801b0912) (w 0x54021820d00e2 0x102c05884a900ba 0x15b2021c029015e 0x102c01484a9015e)) (q (w 0xa420540818052 0x1c4025801a8137 0x12a400a820d00e6 0x2bc040809b00ba) (w 0x54026401b8052 0x6c0d2807b00ba 0x188a00dc029015e 0x54412d808d00c6)))))) (q (q (q (q (q (w 0x2bc020802b008a 0x13625480b1003a 0xd3422f807901b5 0x1c0268435070a) (w 0x174021858b0402 0x109c1a780450286 0x104016844d0056 0x123400e80af002a)) (q (w 0xa400d84a90162 0x12a200dc0290816 0x54205401d8052 0x11d200ec029003a) (w 0xb609f814101f2 0xa1c15a81990359 0x3e40c481230766 0x44124803f005a))) (q (q (w 0x122415581ff000e 0x12c13482c90abe 0x2bc106807300e2 0x12a4058801d0036) (w 0x1e014840b00ba 0xc54008c225084d 0x34c07c80f50b1a 0x17d40fa809f02f2)) (q (w 0x2c412f80af00d6 0x12a4246824b08da 0xa420580070036 0xcc41d480da8083) (w 0xe14254858d0222 0x10e2058559086a 0x10c01c80f30025 0x156404e827305de)))) (q (q (q (w 0x77c13280d30502 0x9a404983ad03ba 0x12425482490496 0x102c05880af00de) (w 0xc44240845e8027 0xecc1b882870566 0x10403780490026 0x2c400e80af0542)) (q (w 0x87c23682af00ba 0xadc24682490932 0xa420580070036 0xecc1b884808027) (w 0x12342368249055e 0x4c156821908be 0xa4205800700ba 0x53c00840398036))) (q (q (w 0x2bc037804901a6 0x4625480b10816 0x77c00881790305 0xab401f82190072) (w 0x97c05780130b16 0x12a402e80b1003a 0xa42058007091a 0x126c06d40078036)) (q (w 0x4e01784268023 0x109a00dc0fb007d 0x1414213401d8212 0xbe09e84268053) (w 0x109a01cc33301b5 0x131c06d403f8322 0x10e0c284268083 0x91a022c1d101b5))))) (q (q (q (q (w 0x53406b404b805a 0x4840a583fa809b 0x3a4103804a80bb 0x14c06284528097) (w 0x1ae033854c80c7 0x54a038c2850bb9 0x62a03dc44d06fe 0x1ea040c44d06fe)) (q (w 0xd0c0be407b873e 0x1ee1bf807b030e 0x109a046c3510885 0x9bc2ce404b8096) (w 0xbec142846100fa 0x314230407d876a 0xc1403e842709d6 0x110c1c1845302fe))) (q (q (w 0xbea03ec4d7089a 0x1f422c4093850a 0x1f41a0808c80fb 0x11440498426811b) (w 0x23421e83510686 0x19204dc45900fa 0x23204ec3a900c6 0x36a046c44d00f6)) (q (w 0x7f4219819f013a 0x1ec03e809b011a 0xe0c21f845280fb 0x23603e807b050a) (w 0x118409a80210209 0x114c1098345084e 0xc14221808d0706 0x23622c807d02fe)))) (q (q (q (w 0x26e00b80930461 0x1ec04d83450461 0x135c046807d002e 0x26e16f8426811b) (w 0x110c04683510686 0x1ee03d828500fa 0x1ec1d4808d0089 0x118419e8350808b)) (q (w 0x1164022807b011a 0x1ee263818a808b 0xd8c2d3822101f9 0x20203ec301050a) (w 0x131a040c4430742 0x109c1f782bf018a 0x1940c5408d8126 0x135c21a84c500c6))) (q (q (w 0x11340408443011a 0xdfc0d8823080c7 0x109a032c063002e 0x19421a81e90a86) (w 0x1960228063046e 0x19414282df0969 0x5da031c04500c6 0x67c0dd406584f2)) (q (w 0xd24003807a8103 0x95203dc063089a 0xea046c20904d6 0x125416d8003002a) (w 0x1ec11b808d05ba 0x102c00380af008a 0x28403184a90162 0x3b42a8807c8007))))))) (q (q (q (q (q (q (w 0xc3422a403b850a 0x1f4258800d01ca 0xec14285510602 0x102c0578045002a) (w 0x18c05084a90162 0x164419940038006 0xc1ce80db051e 0x36001839d0416)) (q (w 0x10aa01dc00308a2 0xc147800d05be 0x9b42ce400d8076 0x18e136806a8077) (w 0x11441ea803b0081 0xee0068003008a 0x1e40ac804f0201 0x202020c0b7008e))) (q (q (w 0x67c020404f80a6 0x10d2020c435070a 0x1042298487009e 0xc228803b001a) (w 0x114c1c1808a8077 0x10aa020c04500c6 0xec0018041068a 0xc02f400d801a)) (q (w 0x109a001c00d09ae 0xd7408f400d82d6 0x106001854e8077 0x132c0cb81610059) (w 0x116213806701ce 0xc06d838108bd 0x18e0b0858e809f 0x109a020c041009d)))) (q (q (q (w 0xce4213402b8056 0x1040018346809f 0x10601a81e08007 0xc02033c3410899) (w 0x129c230406b8bb2 0x1ee0e1840880f3 0x109a040c16704e5 0x39c213408d821e)) (q (w 0xd601a84268127 0x109a04ec0eb084d 0x4ec21340318062 0x2860a08426813f) (w 0x10a2059c0e9084d 0xdc21340d7825a 0x39e0a78426806f 0x10aa074c14d084d))) (q (q (w 0x143421340eb825a 0x3e62f5842681e7 0x109a07dc12d02b5 0x37c21340fd852a) (w 0x406308842681bf 0x109a082c581084d 0x132c213410988fa 0x44626a8426821f)) (q (w 0x109a09ac557084d 0x182421341398272 0x4f630984268277 0x109a09fc4bd084d) (w 0x4b41e1414185f6 0x53631a84268297 0x109a0a7c377084d 0x4b4158415184b2))))) (q (q (q (q (w 0x566161842682a7 0x109a0adc5f3084d 0xcbc21341678992 0x5de0c7842682d7) (w 0x109a0bcc357084d 0x1634213418383de 0x6260d38426830b 0x109a0aec15d084d)) (q (w 0x3bc213418b83e2 0x63e0db842681df 0x109a0c8c3db084d 0x89c21341a5840a) (w 0x4b609681a0834f 0x109a0c9c193084d 0x85421341a18372 0x1de03b84268353))) (q (q (w 0x109a016c02d084d 0x104213404d809a 0x6c600384528083 0x8f20dbc0030839) (w 0x114a0dcc34703da 0xc4054407b80f6 0x6ee0be81b88153 0x6ec03383850045)) (q (w 0xe141a180228377 0xa1401f40238376 0x70e01181b90377 0x90c19341cf83d2) (w 0xa1407f855a83a3 0x3d607a80d281ff 0x524039817b09e5 0x73c057838501aa)))) (q (q (q (w 0x5fc0dc802301fe 0x52c185808080e7 0x1cc31080cf019a 0x6e401181c3050a) (w 0x8440ff407382fe 0x3ec095823500ca 0x1024028818101b6 0x6c41c2819f00e6)) (q (w 0x1ac0e182850686 0x5fc0dc81cf000e 0xa3c04d40238046 0x264146827e80a3) (w 0x36a032c2e305a2 0x98c12b406b81d6 0x1ce0a281bf004a 0xf34011835b016d))) (q (q (w 0x1142040c4430046 0x1ac01180b702fa 0xf3404083850046 0x492011c4430046) (w 0x3bc0a6406b8286 0x10d40308093009e 0x10d2027c023036e 0x107c15f40818046)) (q (w 0x35c0ea40038006 0x5c0018061004e 0x1c4001c04f0102 0x20416c81b6802f) (w 0x5e04080170006 0x177c10b8033003d 0x2042ee806108e6 0xe00181b7002e)))))) (q (q (q (q (q (w 0x36011800d0869 0x3422983490225 0x162006c00300ce 0xd0c31283fb004a) (w 0x14f42084017889a 0x36c1c38374803f 0x8c21a83490686 0x112006c00d036e)) (q (w 0xc402540278062 0x6640b0802c8067 0x24c0308031026a 0x1160068081036e) (w 0x12e13682d709b9 0x752027c2850369 0x9c00180670a9e 0x340118435036e))) (q (q (w 0x80c1798016804f 0x11340258453033a 0x8c21a81b70006 0x5e013845f001a) (w 0x9c00b812b01a1 0x67200bc45f0702 0x10d40db801700ae 0x7a00bc0270046)) (q (w 0x1184083812d0182 0x10d200fc147018a 0x17c0308023009e 0x5c022801f098e) (w 0x3401184350886 0x111a006c003036e 0xc21e83f500e6 0x6dc05783dc802f)))) (q (q (q (w 0x7e011800d086a 0x117c31282930bc5 0x2bc001844d017a 0x8c00684350362) (w 0x5a013c1b7003e 0x2c0a3822f00f2 0xcc01082d901da 0x2f41a080570bc6)) (q (w 0x10d40578003089a 0x9c0db8023001a 0xf7405e4003803e 0x1314021400d815e) (w 0x178405880178006 0x55200fc003011a 0xc15d816b066a 0x24c04f814308be))) (q (q (w 0x8e001801f011a 0x8c183815d03b1 0x7e001808d003e 0xb8c168832907c1) (w 0x20c0ee83f1031a 0xd9400140238006 0xce0af8002804f 0xa021c1630005)) (q (w 0x2340014045821a 0x13e04180028097 0xa02cc0850005 0x1fc001405f838a) (w 0x1c60e3800280cf 0xa039c1cb0005 0x77400140798392 0x2060e6800280ff))))) (q (q (q (q (w 0xa041c1650005 0x704001401d803a 0x23615e8002810b 0xa049c2e90005) (w 0x414001409981f2 0x2de08480028137 0xa014c0290005 0x13a400140bd8bc2)) (q (w 0x33625980028183 0xa067c6270005 0x37400140d18612 0x35e31c800281ab) (w 0xa06ec3230005 0x53c00140ef827e 0x3ee0a8800281f3 0xa082c5710005))) (q (q (w 0x56c001410786c2 0x43616280028213 0xa089c2ed0005 0xbc001412b82d6) (w 0x4b60bb8002805f 0xa09ac2610005 0x88c001411d823a 0x51618f8002827f)) (q (w 0xa0a4c25b0005 0x5a4001414b847e 0x53e0de8002829b 0xa0a8c1890005) (w 0xd9c0014155831e 0x25e04b800282b7 0xa0aec1a50005 0x64c001415f834e)))) (q (q (q (w 0x58e2fe800282c3 0xa043c0870005 0xdec00141658352 0x4de09b800282d3) (w 0xa0b5c4cd0005 0x3cc069400380ee 0x126c08f40298052 0x3ce073818480ef)) (q (w 0x7c1ad854f0021 0x1060208096823f 0x75201dc1290075 0xd6c01d80830266) (w 0x7c08f812905fe 0xd40f58190803f 0xee0ed8010806b 0x7c008801703b5))) (q (q (w 0x3340374011868e 0x5ea037c04b02ba 0xb9c257800f055e 0x3cc069804900de) (w 0x131400980f9002a 0x2bc20580b10952 0x4600f845f0022 0x4e00b83470075)) (q (w 0x1c415d804301a5 0x12c04d804d005e 0x12a403f802b01c6 0xd1c00880130162) (w 0x26a008c01f0936 0x10400840138576 0x7c15d809b002b 0x41c09b80888077)))))))))) (q (q (w 0x4400f804b0076 0xd7400a82328077 0x4400f803b011e 0x20c087815a802b) (w 0x7c01d82ff002a 0x12c01340118022 0xe7403b401580b2 0x2aa00ac011002a)) (q (w 0x4ec0ae8157007a 0xdc0938151005e 0x12c095801302ce 0x140c21a40138576) (w 0x5400980350286 0x1f8022 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,113257348980782),(2,118205755318287),(3,1761313),(6,100615985496097),(8,15436333102),(9,8671005662415223152686),(10,1035948323033210926),(11,129204830453792),(12,12148154512),(13,70427492918818678030581896),(14,11611234350),(15,8486434619092535459872),(17,120410349068445),(19,100066967896179),(20,810741401750978606),(21,9731956782),(22,833264898251276334),(24,10671480878),(25,12282405043),(27,113810124955694),(28,117655932395630),(31,15503999022),(33,12148170866),(34,15772000427),(35,15704932475),(37,15771983918),(39,14698127515),(40,1053969320290181166),(44,14698143899),(46,9664135200),(47,12013887643),(49,824258247879999602),(50,66196584677129196416483443),(51,10671595675),(52,128656685875318),(53,100067437641760),(56,12617924778),(57,12617859226),(60,12617924762),(61,117657945292855),(62,581901641457230741620535795826),(63,1548445),(64,11946770586),(65,12282388594),(66,12685041835),(67,129204898603122),(69,113811735363694),(70,100616455241842),(72,12214788211),(73,12349530226),(74,121508115734677),(76,1022413883913125934),(78,15503515694),(79,96768433111086),(80,93469629595694),(81,69519949774139553869062166),(82,127007553347743),(84,87971601793070),(88,10604478497),(89,127005875298350),(90,15503999127),(91,129203757498414),(92,10470228001),(93,10470162465),(94,14698234013),(95,119858982183022),(96,12416622746),(98,129208120172658),(100,87421510402193),(101,1040449723436286066),(103,100617327837352),(104,101167352037490),(106,101167352086678),(107,12148162714),(108,3763379014006881976359),(109,8188248174),(110,15168086130),(111,1040428282355720238),(113,128657491148910),(115,97318121644078),(116,97318390079534),(117,15704383535),(119,101716369686574),(122,101716906573991),(125,846769099258085422),(126,8634058125027579256878),(127,129208119533682),(128,11812552750),(130,10738720925),(132,129204562903086),(133,8117414156033902870561),(134,968375087236636827),(135,118209782366254),(136,932332544376094766),(137,14698152095),(138,284758551601733291993645637683),(140,70730204155713530868023338),(141,648578824783085582),(142,100615649935474),(144,3758489632),(146,100065759068192),(150,824257148502597678),(151,113260301246479),(152,4058499894839557218318),(154,15772434605),(155,100616723734642),(156,11812397102),(158,128104447197230),(159,801708356791435278),(160,127008761110574),(162,6567594876428630622239),(164,12282093682),(165,13356163186),(166,100067169353843),(167,1040440377856041074),(169,8633846428353745231919),(170,12282224686),(172,127558852730926),(173,1017933376915955826),(175,129208119599150),(176,1040432131183296558),(177,12148097178),(178,14429708334),(180,127004264259630),(181,120407194779790),(182,927825091356909600),(183,986405979695562867),(184,115461137539186),(185,355810761995763743),(186,128658297176175),(188,127007485935662),(190,15503843374),(193,87421510426670),(195,119854687215726),(197,8634058125025700208686),(206,10200932384),(208,127005002817582),(215,15704416366),(216,704545),(217,117659958984814),(221,129208119345198),(232,71032915316054894205812850),(233,87971601784878),(234,126458199490670),(235,12415533088),(237,15705260155),(241,113810125037601),(242,67078129041455),(243,463918595744325646),(244,3691372576),(251,113810125045913),(252,8188223598),(269,30789479956511),(270,127006882013353),(278,8634062633025789968498),(279,1058472919313989746),(284,128654806794350),(285,1053962723422486682),(288,1053962171786944566),(294,495439944778072078),(307,15503999119),(313,134155586650226),(322,129208120270962),(324,11141234737),(325,1017933376915914866),(327,15705333875),(331,134705409581170),(335,124808731189362),(349,15436898419),(351,8188248111),(362,1058473471284658290),(376,481939042305957930),(377,10671562897),(380,4243233078744281964594),(385,120411020517490),(391,977382834770772112),(397,12214198304),(425,126458199466099),(430,15436013683),(433,1058473471284396146),(437,120410952818802),(444,12215058489),(457,7305658334849832984718),(462,15704481907),(463,14630740083),(499,100065222270992),(517,10604445729),(540,128655075237994),(544,15436791927),(552,15705161839),(569,128658095661223),(575,119858982215770),(579,14362787959),(580,14497276047),(592,109412145684622),(596,10604380193),(603,32988570320927),(607,113261912449102),(610,1491001),(619,1491063),(620,30789547065375),(684,12282306713),(695,10738720922),(705,10671570977),(715,972895730301067417),(734,87971601793039),(746,113810125045910),(753,824246703410585742),(755,15638143153),(758,15638143144),(773,15638077608),(774,14362542169),(781,495422350444281870),(782,3758481440),(785,12349530255),(786,13825605713),(795,118209849516198)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x80c17c82710229 0x117c22c8461089a 0x4c229801f086a 0x7e0088165002a) (w 0xbe01b84a101f9 0xbc0ba839f03a9 0x7c0b28013015e 0x1aa009c011002a)) (q (w 0x16408881390306 0xbcc03d40158022 0x1314226820300ba 0x114c00a843508be) (w 0x2a200ac01102ca 0x4402c8015015e 0xbfc02f828a802b 0x3f40b2800f0222))) (q (q (w 0x4c00a80170316 0x110407140138022 0x5d400a801102ca 0x2e2009c0170026) (w 0x4c057810503a6 0x55400840138022 0x58c01440118026 0x5602180d68027)) (q (w 0x5e07380e9019d 0x4200fc0910471 0x5f4008402980a2 0xbc228801e805f) (w 0x114411c401f8212 0x11fa01ac02f0212 0x10e425f822d05e2 0x9cc17b8035090e)))) (q (q (q (w 0x7c03c8109075a 0x7e0408103005e 0xe74034804b0051 0x4e2014c0910096) (w 0xd60658219043a 0xde0ed848700d1 0xfc14f823b006a 0x21401480fb02fa)) (q (w 0xd600f80110096 0x27404f403b804e 0x4401a80730246 0x37c005821c807b) (w 0x10c01e80d30026 0xd4008803b003e 0x56409e85ec8027 0x11c0d9830306d6))) (q (q (w 0xc025801300be 0x7e0148011005e 0xfc17b811901b5 0x4c02f80470206) (w 0x4401780030096 0x2c200fc01f0052 0x5e40084029809e 0x8740ab402f803e)) (q (w 0x2c0af8101029a 0x4400f809d0142 0x440bc8068806b 0xd41ce8091003e) (w 0xde43068398806b 0xb8c04a80c700ea 0x121c0dd83b3006e 0x49c2448071052e))))) (q (q (q (q (w 0x6b418c85e70246 0x6410e831501a6 0x284015800b0002 0xbc04e803f0202) (w 0x4401a801f0026 0x48c07786228003 0x2dc025809f00e6 0x40598141051e)) (q (w 0x12a4090400b8022 0x2c09681970336 0x27c0b08143002e 0x504059828f0096) (w 0xb2005c0110002 0x2cc06880c10292 0x9f401481208027 0xc540b8831d03f6))) (q (q (w 0x52c0168289029e 0x66c08780130292 0x2cc005808301a2 0x36a000c0110002) (w 0x3c10e40038006 0xc401f80ad0132 0x4008801d01a6 0x2e00080110342)) (q (w 0x4400581690029 0x5f4001400b8002 0x6ec0d0805f008e 0x121c008800b02d2) (w 0x1132001c00102ca 0x554001400b849a 0x1fc03240018002 0x3e15f80008007)))) (q (q (q (w 0x2008c61d0001 0xc6c00040138436 0x68c08b80d8802b 0x136425b813101e2) (w 0x5e0a3834f02e6 0x5a00cc0230179 0x5fc000844d025e 0x5e20e8015060a)) (q (w 0x51c07081d70c6d 0x4d409f80cf0002 0x400b82bb000a 0x41a180db002a) (w 0x672002c01706ba 0x51401980d30ab2 0x7600082bb026a 0x16c30e819b01a9))) (q (q (w 0x4d4000801d02da 0x36c00b80150576 0x141a980010686 0x6ba002c41d002e) (w 0x22c00280010686 0x2002c37f002a 0xa002c0050686 0x1c05780b1009e)) (q (w 0xe240074003800a 0xc1cf80050362 0x16010861a8007 0x6c41c48059030d) (w 0x5e0a38124801f 0x5c02a80050159 0x9c0818001028e 0x16405f40058006)))))) (q (q (q (q (q (w 0xc3a002c003000a 0x2424486370032 0x8ac0054009873e 0x17541cf800902de) (w 0x2b401080c9014e 0x32431281f900c2 0x1400180610baa 0xe40eb810c8013)) (q (w 0x141cf8001028e 0xd0c001800900b2 0x3c2b740058002 0xd0c00280af0006) (w 0xde400840038002 0x66c04940058816 0xc005c0110013 0x1072002c0050816))) (q (q (w 0xc062400f8026 0x2e403385828023 0xa2c02f81d08027 0x99c05a816b015a) (w 0x187200bc003050a 0x1400083790026 0x26004861c8027 0x34001800b0025)) (q (w 0x182a002c013000a 0x85c16a822f01ee 0x3a005c003014a 0xc0048435033e) (w 0x6c03e40098002 0xa14002836304ce 0x37406980e50006 0x2bc14280ff026a)))) (q (q (q (w 0xc00480b10952 0xe44029819f0146 0x400481b1086a 0x16c002400d883a) (w 0x65403180f4801f 0x4dc022800f011a 0x3400280030106 0x2f2006c0090162)) (q (w 0x4e171810b02a6 0xe8c03f8459009e 0x3423080b10002 0x4a00cc0090952) (w 0x12a4006800100fe 0x4e00480b1009e 0x4075801903c9 0x6c421a8391001a))) (q (q (w 0x52c1c940198012 0xa2c239800f0292 0x1c00680050026 0x2400c80830952) (w 0x1640fb40078006 0x2c00880168013 0xc841aa400b800e 0x51c1db84610236)) (q (w 0x941f38120801b 0x18942268147001a 0x1400081130186 0x1400480070016) (w 0x7a41204009800e 0x2600580090002 0xafa005c2f30009 0x6004800109ae))))) (q (q (w 0x2bc08282f30175 0x600380050002 0x16f2004c00b000d 0x113431281e700ce) (w 0x78c004845f0176 0x1400a80af0362 0xbfa000c001000e 0x1b42cb815b010e)) (q (w 0x5240a580ed0bc6 0x18c02c81ab01a6 0x15c046811d032a 0xc00380010106) (w 0xa 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  intro h48 h67 h95 h126 h128 h143
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u32 := (R (R (R Z4070 u48 48) u96 96) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u56 := (R (R (R Z4137 u48 48) u112 112) u120 120)
  have u60 := (R (R (R Z4139 u48 48) u112 112) u124 124)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z1746,Z3923,(R u67 (R u65 Z115 65) 67)⟩,⟨Z648,(R (R Z2115 u73 73) u97 97),Z648,Z648⟩,⟨Z1021,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1021,Z1021⟩,⟨Z1355,(R u63 (R u60 Z3023 60) 63),Z1355,Z1355⟩⟩,⟨⟨Z300,(R u98 Z1837 98),Z3976,Z300⟩,⟨Z724,Z2198,Z724,Z724⟩,⟨(R u82 Z1109 82),Z2708,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u60 Z1404 60),(R u63 Z3137 63),(R u60 Z1404 60),(R u60 Z1404 60)⟩⟩,⟨⟨Z401,(R u98 Z1936 98),Z4055,Z401⟩,⟨Z805,(R Z2299 u173 173),Z805,Z805⟩,⟨(R (R Z1181 u95 95) u119 119),(R u63 (R u56 Z2814 56) 63),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1478,(R u63 Z3244 63),Z1478,Z1478⟩⟩,⟨⟨(R u67 Z555 67),(R u56 Z2014 56),(R (R Z4136 u48 48) u112 112),(R u67 Z555 67)⟩,⟨(R u67 Z951 67),Z2364,(R u67 Z951 67),(R u67 Z951 67)⟩,⟨Z1265,Z2946,Z1265,Z1265⟩,⟨(R u63 (R u32 Z1557 32) 63),Z3649,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z1778,(R (R Z3931 u48 48) u112 112),(R u67 (R u65 Z126 65) 67)⟩,⟨(R (R Z666 u69 69) u73 73),(R u98 Z2148 98),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1051,(R Z2615 u179 179),Z1051,Z1051⟩,⟨(R Z1367 u155 155),(R u63 Z3030 63),(R Z1367 u155 155),(R Z1367 u155 155)⟩⟩,⟨⟨(R u67 Z331 67),Z1850,Z4028,(R u67 Z331 67)⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z2219 u111 111) u123 123),(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z1121 82),Z2736,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1423,(R u128 (R u126 Z3214 126) 128),Z1423,Z1423⟩⟩,⟨⟨Z497,(R u98 Z1943 98),Z4103,Z497⟩,⟨(R (R Z829 u96 96) u112 112),Z2309,(R (R Z829 u96 96) u112 112),(R (R Z829 u96 96) u112 112)⟩,⟨(R u56 Z1192 56),(R u63 Z2821 63),(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3328,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R Z561 u73 73),Z2041,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z961,(R Z2377 u112 112),Z961,Z961⟩,⟨(R (R Z1285 u73 73) u81 81),(R (R Z2959 u123 123) u125 125),(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩,⟨(R u63 Z1571 63),Z3849,(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R u67 Z1782 67),(R (R Z3952 u48 48) u112 112),(R u67 (R u65 Z130 65) 67)⟩,⟨Z701,(R u98 Z2157 98),Z701,Z701⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R Z2641 u119 119) u123 123),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨(R Z1388 u95 95),(R u63 Z3037 63),(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩,⟨⟨(R u67 Z343 67),Z1880,Z4039,(R u67 Z343 67)⟩,⟨(R u32 Z780 32),(R u60 Z2226 60),(R u32 Z780 32),(R u32 Z780 32)⟩,⟨(R Z1153 u151 151),(R (R Z2750 u119 119) u125 125),(R Z1153 u151 151),(R Z1153 u151 151)⟩,⟨(R (R Z1445 u96 96) u124 124),(R u128 (R u126 Z3218 126) 128),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩⟩,⟨⟨Z522,(R Z1982 u167 167),Z4109,Z522⟩,⟨(R u82 Z910 82),(R (R Z2325 u111 111) u125 125),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R (R u56 Z2880 56) u64 64) u184 184),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u32 Z1503 32),Z3495,(R u32 Z1503 32),(R u32 Z1503 32)⟩⟩,⟨⟨Z613,Z2076,Z613,Z613⟩,⟨(R u18 Z972 18),(R u63 Z2399 63),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u82 Z1316 82),Z2965,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R (R (R u32 Z1629 32) u64 64) u160 160),Z3897,(R (R (R u32 Z1629 32) u64 64) u160 160),(R (R (R u32 Z1629 32) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨Z184,(R u67 Z1792 67),Z3969,Z184⟩,⟨Z720,(R Z2191 u171 171),Z720,Z720⟩,⟨(R u18 Z1087 18),Z2647,(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R (R u60 Z3096 60) u64 64) u188 188),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z389,(R (R Z1900 u69 69) u97 97),Z4045,Z389⟩,⟨(R u32 Z789 32),Z2258,(R u32 Z789 32),(R u32 Z789 32)⟩,⟨(R Z1176 u95 95),(R u126 Z2788 126),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R Z1468 u157 157),(R u63 Z3239 63),(R Z1468 u157 157),(R Z1468 u157 157)⟩⟩,⟨⟨Z545,(R (R Z2008 u111 111) u119 119),(R (R Z4124 u48 48) u112 112),Z545⟩,⟨(R (R Z941 u3 3) u17 17),Z2338,(R (R Z941 u3 3) u17 17),(R (R Z941 u3 3) u17 17)⟩,⟨Z1235,Z2912,Z1235,Z1235⟩,⟨(R u126 Z1533 126),Z3559,(R u126 Z1533 126),(R u126 Z1533 126)⟩⟩,⟨⟨Z622,Z2096,Z622,Z622⟩,⟨(R u82 Z1007 82),Z2499,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u82 Z1325 82),(R u126 Z2997 126),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u98 Z1735 98),Z3908,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z1763,Z3924,(R u67 (R u65 Z116 65) 67)⟩,⟨Z654,(R (R Z2116 u73 73) u97 97),Z654,Z654⟩,⟨Z1023,(R (R (R Z2539 u81 81) u97 97) u114 114),Z1023,Z1023⟩,⟨(R Z1363 u155 155),(R u63 (R u60 Z3024 60) 63),(R Z1363 u155 155),(R Z1363 u155 155)⟩⟩,⟨⟨Z308,(R u98 Z1839 98),Z4017,Z308⟩,⟨Z751,Z2200,Z751,Z751⟩,⟨(R u82 Z1113 82),Z2710,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u60 (R u32 Z1407 32) 60),(R u63 Z3138 63),(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩⟩,⟨⟨Z404,(R u98 Z1937 98),(R (R Z4056 u48 48) u112 112),Z404⟩,⟨Z808,(R Z2300 u173 173),Z808,Z808⟩,⟨Z1182,(R u63 (R u56 Z2815 56) 63),Z1182,Z1182⟩,⟨Z1481,(R u63 Z3246 63),Z1481,Z1481⟩⟩,⟨⟨(R u67 Z556 67),(R u56 Z2021 56),(R (R Z4138 u48 48) u112 112),(R u67 Z556 67)⟩,⟨Z952,(R u126 Z2365 126),Z952,Z952⟩,⟨Z1268,Z2947,Z1268,Z1268⟩,⟨(R u63 (R u32 Z1560 32) 63),Z3756,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R u67 Z1779 67),Z3935,(R u67 (R u65 Z127 65) 67)⟩,⟨(R (R Z669 u69 69) u73 73),(R u98 Z2151 98),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1053,(R Z2616 u179 179),Z1053,Z1053⟩,⟨Z1370,(R u63 Z3031 63),Z1370,Z1370⟩⟩,⟨⟨(R u67 Z332 67),Z1852,Z4029,(R u67 Z332 67)⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z2221 u111 111) u123 123),(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨Z1126,Z2745,Z1126,Z1126⟩,⟨Z1428,(R u128 (R u126 Z3215 126) 128),Z1428,Z1428⟩⟩,⟨⟨Z498,(R u98 Z1944 98),Z4104,Z498⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2311,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u56 (R u32 Z1202 32) 56),(R u63 Z2823 63),(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3488,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z607,Z2044,Z607,Z607⟩,⟨(R u67 Z962 67),(R u63 Z2394 63),(R u67 Z962 67),(R u67 Z962 67)⟩,⟨(R (R Z1286 u73 73) u81 81),(R (R Z2960 u123 123) u125 125),(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩,⟨(R u63 Z1572 63),Z3866,(R u63 Z1572 63),(R u63 Z1572 63)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z1789,Z3963,(R u67 Z139 67)⟩,⟨Z703,(R u98 Z2160 98),Z703,Z703⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z2642 u119 119) u123 123),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R (R u60 Z3092 60) u64 64) u188 188),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u67 Z344 67),Z1881,Z4040,(R u67 Z344 67)⟩,⟨Z782,(R u60 Z2231 60),Z782,Z782⟩,⟨(R Z1154 u151 151),(R (R Z2752 u119 119) u125 125),(R Z1154 u151 151),(R Z1154 u151 151)⟩,⟨(R (R Z1446 u96 96) u124 124),(R u126 (R Z3228 u125 125) 126),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩⟩,⟨⟨Z531,(R Z1983 u167 167),(R (R Z4115 u48 48) u112 112),Z531⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2326 u111 111) u125 125),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R (R u56 Z2881 56) u64 64) u184 184),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u32 Z1512 32),Z3496,(R u32 Z1512 32),(R u32 Z1512 32)⟩⟩,⟨⟨Z616,Z2077,Z616,Z616⟩,⟨(R u82 Z997 82),(R u63 Z2401 63),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u82 Z1319 82),(R u60 Z2968 60),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R (R (R u32 Z1630 32) u64 64) u160 160),Z3901,(R (R (R u32 Z1630 32) u64 64) u160 160),(R (R (R u32 Z1630 32) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨Z287,(R u98 Z1826 98),Z3971,Z287⟩,⟨Z721,(R Z2193 u171 171),Z721,Z721⟩,⟨(R u82 Z1103 82),(R u60 (R u56 Z2652 56) 60),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1394,(R (R (R u60 Z3097 60) u64 64) u188 188),Z1394,Z1394⟩⟩,⟨⟨Z395,(R (R Z1901 u69 69) u97 97),Z4047,Z395⟩,⟨(R u32 Z791 32),(R (R Z2270 u112 112) u124 124),(R u32 Z791 32),(R u32 Z791 32)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2802 u114 114) u120 120),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R Z1470 u157 157),(R u63 Z3240 63),(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩,⟨⟨(R u67 Z546 67),(R (R Z2009 u111 111) u119 119),Z4127,(R u67 Z546 67)⟩,⟨Z948,(R u126 Z2361 126),Z948,Z948⟩,⟨Z1248,Z2917,Z1248,Z1248⟩,⟨(R u126 Z1535 126),Z3602,(R u126 Z1535 126),(R u126 Z1535 126)⟩⟩,⟨⟨Z628,Z2102,Z628,Z628⟩,⟨(R u82 Z1009 82),(R (R (R Z2513 u17 17) u33 33) u50 50),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u82 Z1328 82),(R u126 Z2998 126),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u98 Z1736 98),(R (R Z3909 u48 48) u112 112),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R (R Z1769 u3 3) u33 33),Z3928,(R u67 (R u65 Z117 65) 67)⟩,⟨Z660,(R u34 Z2131 34),Z660,Z660⟩,⟨Z1027,Z2594,Z1027,Z1027⟩,⟨(R Z1364 u155 155),(R u63 (R u60 Z3025 60) 63),(R Z1364 u155 155),(R Z1364 u155 155)⟩⟩,⟨⟨Z310,(R u98 Z1840 98),Z4018,Z310⟩,⟨Z755,Z2211,Z755,Z755⟩,⟨(R u82 Z1114 82),(R Z2726 u181 181),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u60 (R u32 Z1413 32) 60),(R u63 Z3139 63),(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩⟩,⟨⟨Z405,(R u98 Z1938 98),Z4059,Z405⟩,⟨(R (R Z826 u96 96) u112 112),(R Z2302 u173 173),(R (R Z826 u96 96) u112 112),(R (R Z826 u96 96) u112 112)⟩,⟨(R u32 Z1190 32),(R u63 Z2817 63),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z1490,(R (R (R u63 Z3247 63) u64 64) u191 191),Z1490,Z1490⟩⟩,⟨⟨Z557,(R u56 Z2027 56),Z4153,Z557⟩,⟨(R u67 Z953 67),(R u126 Z2374 126),(R u67 Z953 67),(R u67 Z953 67)⟩,⟨Z1274,Z2948,Z1274,Z1274⟩,⟨(R u63 (R u32 Z1562 32) 63),Z3773,(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z1780,Z3940,(R u67 (R u65 Z128 65) 67)⟩,⟨(R (R Z670 u69 69) u73 73),(R u98 Z2152 98),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1058,(R Z2619 u179 179),Z1058,Z1058⟩,⟨Z1375,(R u63 Z3035 63),Z1375,Z1375⟩⟩,⟨⟨(R u67 Z333 67),Z1854,Z4034,(R u67 Z333 67)⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z2222 u111 111) u123 123),(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨Z1129,(R (R Z2747 u119 119) u125 125),Z1129,Z1129⟩,⟨(R (R Z1442 u96 96) u124 124),(R u128 (R u126 Z3216 126) 128),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u98 Z1948 98),(R (R Z4105 u48 48) u112 112),(R (R Z510 u66 66) u73 73)⟩,⟨(R u82 Z906 82),Z2320,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1211,(R u63 Z2824 63),Z1211,Z1211⟩,⟨(R (R Z1499 u95 95) u125 125),Z3489,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z610,(R (R Z2063 u112 112) u120 120),Z610,Z610⟩,⟨(R u67 Z963 67),(R u63 Z2396 63),(R u67 Z963 67),(R u67 Z963 67)⟩,⟨(R u18 Z1293 18),(R (R Z2961 u123 123) u125 125),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u63 Z1573 63),Z3868,(R u63 Z1573 63),(R u63 Z1573 63)⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),(R u67 Z1790 67),Z3964,(R u67 Z172 67)⟩,⟨Z704,(R u98 Z2161 98),Z704,Z704⟩,⟨(R (R Z1074 u69 69) u81 81),(R (R Z2645 u119 119) u123 123),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R (R u60 Z3093 60) u64 64) u188 188),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u67 Z345 67),Z1886,(R (R Z4041 u48 48) u112 112),(R u67 Z345 67)⟩,⟨(R u32 Z783 32),(R u60 Z2233 60),(R u32 Z783 32),(R u32 Z783 32)⟩,⟨(R Z1155 u151 151),Z2753,(R Z1155 u151 151),(R Z1155 u151 151)⟩,⟨Z1447,(R u63 Z3237 63),Z1447,Z1447⟩⟩,⟨⟨(R u67 Z543 67),(R (R Z2005 u111 111) u119 119),Z4118,(R u67 Z543 67)⟩,⟨Z917,(R (R Z2328 u111 111) u125 125),Z917,Z917⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R (R u56 Z2883 56) u64 64) u184 184),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u32 Z1514 32),Z3500,(R u32 Z1514 32),(R u32 Z1514 32)⟩⟩,⟨⟨Z617,Z2091,Z617,Z617⟩,⟨(R u82 Z998 82),(R u63 Z2402 63),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u82 Z1322 82),(R u60 Z2969 60),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R (R (R u32 Z1631 32) u64 64) u160 160),Z3902,(R (R (R u32 Z1631 32) u64 64) u160 160),(R (R (R u32 Z1631 32) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨Z288,(R u98 Z1827 98),(R (R Z3972 u48 48) u112 112),Z288⟩,⟨Z722,(R Z2195 u171 171),Z722,Z722⟩,⟨(R u82 Z1107 82),(R (R (R Z2699 u114 114) u120 120) u124 124),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u32 Z1400 32),(R u63 Z3135 63),(R u32 Z1400 32),(R u32 Z1400 32)⟩⟩,⟨⟨Z399,(R (R Z1903 u69 69) u97 97),Z4053,Z399⟩,⟨(R u32 Z794 32),(R (R Z2275 u112 112) u124 124),(R u32 Z794 32),(R u32 Z794 32)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u63 (R u56 Z2808 56) 63),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R Z1471 u157 157),(R u63 Z3242 63),(R Z1471 u157 157),(R Z1471 u157 157)⟩⟩,⟨⟨(R u67 Z547 67),(R (R Z2010 u111 111) u119 119),Z4128,(R u67 Z547 67)⟩,⟨(R u67 Z949 67),Z2362,(R u67 Z949 67),(R u67 Z949 67)⟩,⟨(R Z1260 u17 17),Z2919,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u126 Z1536 126),Z3639,(R u126 Z1536 126),(R u126 Z1536 126)⟩⟩,⟨⟨Z634,(R (R Z2112 u73 73) u97 97),Z634,Z634⟩,⟨(R u82 Z1011 82),Z2525,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u82 Z1329 82),(R (R Z3015 u114 114) u124 124),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u98 Z1739 98),Z3918,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z1777,Z3930,(R u67 (R u65 Z125 65) 67)⟩,⟨(R (R Z665 u69 69) u73 73),(R u98 Z2145 98),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1038,Z2604,Z1038,Z1038⟩,⟨(R Z1366 u155 155),(R u63 Z3029 63),(R Z1366 u155 155),(R Z1366 u155 155)⟩⟩,⟨⟨Z320,(R u98 Z1841 98),(R (R Z4025 u48 48) u112 112),Z320⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z2217 u111 111) u123 123),(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1115 82),Z2732,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u60 Z1414 60),(R u63 Z3140 63),(R u60 Z1414 60),(R u60 Z1414 60)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1942 98),Z4060,(R u1 Z426 1)⟩,⟨(R (R Z827 u96 96) u112 112),Z2307,(R (R Z827 u96 96) u112 112),(R (R Z827 u96 96) u112 112)⟩,⟨(R u56 (R u32 Z1191 32) 56),(R u63 Z2820 63),(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3324,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u67 Z558 67),(R u56 Z2030 56),Z4155,(R u67 Z558 67)⟩,⟨(R u67 Z960 67),(R u126 Z2375 126),(R u67 Z960 67),(R u67 Z960 67)⟩,⟨(R (R Z1282 u73 73) u81 81),Z2958,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨(R u63 (R u32 Z1563 32) 63),Z3823,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R u67 Z1781 67),Z3951,(R u67 (R u65 Z129 65) 67)⟩,⟨Z671,(R u98 Z2154 98),Z671,Z671⟩,⟨Z1064,(R Z2620 u179 179),Z1064,Z1064⟩,⟨Z1381,(R u63 Z3036 63),Z1381,Z1381⟩⟩,⟨⟨Z336,Z1866,Z4038,Z336⟩,⟨Z777,Z2223,Z777,Z777⟩,⟨(R Z1151 u151 151),(R (R Z2748 u119 119) u125 125),(R Z1151 u151 151),(R Z1151 u151 151)⟩,⟨(R (R Z1443 u96 96) u124 124),(R u128 (R u126 Z3217 126) 128),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩⟩,⟨⟨Z512,Z1958,Z4108,Z512⟩,⟨(R u82 Z907 82),(R (R Z2323 u111 111) u125 125),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1214,(R u63 Z2826 63),Z1214,Z1214⟩,⟨Z1500,Z3493,Z1500,Z1500⟩⟩,⟨⟨Z612,Z2064,Z612,Z612⟩,⟨(R u18 Z971 18),(R u63 Z2398 63),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R u18 Z1297 18),(R (R Z2964 u123 123) u125 125),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R (R (R u32 Z1628 32) u64 64) u160 160),Z3896,(R (R (R u32 Z1628 32) u64 64) u160 160),(R (R (R u32 Z1628 32) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),(R u67 Z1791 67),Z3965,(R u67 Z175 67)⟩,⟨Z706,Z2170,Z706,Z706⟩,⟨(R u18 Z1081 18),(R (R Z2646 u119 119) u123 123),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R (R u60 Z3094 60) u64 64) u188 188),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z346,Z1892,Z4044,Z346⟩,⟨(R u32 Z785 32),Z2253,(R u32 Z785 32),(R u32 Z785 32)⟩,⟨Z1156,(R u126 Z2787 126),Z1156,Z1156⟩,⟨Z1456,(R u63 Z3238 63),Z1456,Z1456⟩⟩,⟨⟨Z544,(R Z2006 u111 111),Z4121,Z544⟩,⟨Z935,Z2329,Z935,Z935⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R (R u56 Z2884 56) u64 64) u184 184),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R Z1525 u62 62),Z3553,(R Z1525 u62 62),(R Z1525 u62 62)⟩⟩,⟨⟨Z618,Z2093,Z618,Z618⟩,⟨(R u82 Z1000 82),Z2488,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u82 Z1323 82),(R (R Z2990 u50 50) u62 62),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3906,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R u98 Z1836 98),Z3975,(R (R Z298 u66 66) u69 69)⟩,⟨Z723,(R Z2196 u171 171),Z723,Z723⟩,⟨(R u82 Z1108 82),Z2700,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u60 (R u32 Z1401 32) 60),(R u63 Z3136 63),(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩⟩,⟨⟨Z400,(R u98 Z1932 98),Z4054,Z400⟩,⟨Z804,(R Z2298 u173 173),Z804,Z804⟩,⟨(R (R Z1180 u95 95) u119 119),(R u63 (R u56 Z2811 56) 63),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R Z1473 u157 157),(R u63 Z3243 63),(R Z1473 u157 157),(R Z1473 u157 157)⟩⟩,⟨⟨Z548,Z2011,(R (R Z4135 u48 48) u112 112),Z548⟩,⟨Z950,(R u126 Z2363 126),Z950,Z950⟩,⟨Z1262,(R Z2938 u185 185),Z1262,Z1262⟩,⟨(R u126 Z1546 126),Z3641,(R u126 Z1546 126),(R u126 Z1546 126)⟩⟩,⟨⟨Z647,(R (R Z2114 u73 73) u97 97),Z647,Z647⟩,⟨(R u82 Z1012 82),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1341,(R u63 (R u60 Z3019 60) 63),Z1341,Z1341⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3919,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
