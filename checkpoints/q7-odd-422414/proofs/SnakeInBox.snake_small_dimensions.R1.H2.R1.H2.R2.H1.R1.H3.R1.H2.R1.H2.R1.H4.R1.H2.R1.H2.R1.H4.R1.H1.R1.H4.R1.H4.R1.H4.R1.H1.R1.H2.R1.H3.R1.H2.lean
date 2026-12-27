import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s2574720 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3293523) (lf 90119) (lf 90119)) (node (lf 35736342749213) (lf 16242221170) (lf 35736342749213) (lf 35736342749213)) (lf 68723839311925) (lf 9298154428528259072156)) (node (node (lf 7453250302387237781643) (lf 105562780467216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 30239724199943) (lf 1876173) (lf 130307900334251)) (node (node (lf 10134659219) (lf 11677319203) (lf 10134659219) (lf 10134659219)) (lf 11611234445) (lf 5436432399) (lf 16443662549)) (node (node (lf 32437539397643) (lf 128655343566906) (lf 32437539397643) (lf 32437539397643)) (lf 4094074931) (lf 5839151127) (lf 3408159))) (node (node (node (lf 1543577607) (lf 3539297) (lf 1543577607) (lf 1543577607)) (lf 53330676293657) (lf 139101174472877) (lf 123709823778976)) (node (node (lf 2080514063) (lf 10200989720) (lf 2080514063) (lf 2080514063)) (lf 7046832169) (lf 5973286983) (lf 110016824868412175078228012)) (node (node (lf 117108525703317) (lf 15435874339) (lf 117108525703317) (lf 117108525703317)) (lf 11879702695) (lf 62128917192721) (lf 16376463544)) (node (node (lf 102815008776339) (lf 14362001475) (lf 102815008776339) (lf 102815008776339)) (lf 16443154581) (lf 1794139) (lf 3309867))) (node (node (node (lf 13355901063) (lf 3260781) (lf 13355901063) (lf 13355901063)) (lf 106113677861009) (lf 35738221944865) (lf 7047274567)) (node (node (lf 1187857) (lf 10469425180) (lf 1187857) (lf 1187857)) (lf 58827026571307) (lf 7181393995) (lf 9298240007367613317292)) (node (node (lf 118207768879251) (lf 119858445107246) (lf 118207768879251) (lf 118207768879251)) (lf 106114751783085) (lf 63228026183699) (lf 139104060407996)) (node (node (lf 85837127663781805736280076) (lf 16913031292) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 12953526453) (lf 53332555817045) (lf 3506491))) (node (node (node (lf 1812062219) (lf 3187075) (lf 1812062219) (lf 1812062219)) (lf 368681) (lf 614467) (lf 132506789404873)) (node (node (lf 7674566190327676371080) (lf 95668115193886) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 129205167022219) (lf 7315529805) (lf 7852679251)) (node (node (lf 101715094462613) (lf 827446) (lf 101715094462613) (lf 101715094462613)) (lf 8855234388183685070992) (lf 7852466261) (lf 3211529)) (node (node (lf 8117414155484147122316) (lf 133055537627226) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12685107355) (lf 139103053766869) (lf 3293509)))) (node (node (node (node (lf 9518817198302440800262) (lf 3293529) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 53328528793625) (lf 131956831289446) (lf 53328528793625) (lf 53328528793625)) (lf 95509714830349899516968988) (lf 53332287299617)) (node (node (lf 95118293049483) (lf 119856431841296) (lf 95118293049483) (lf 95118293049483)) (lf 127005338443943) (lf 5839069255) (lf 1062978719843958954)) (node (node (lf 10403111059) (lf 12482723875) (lf 10403111059) (lf 10403111059)) (lf 15906250925) (lf 183623408467982) (lf 16980549813)) (node (node (lf 32437673615371) (lf 12885450816) (lf 32437673615371) (lf 32437673615371)) (lf 7852204085) (lf 14430126278) (lf 3522847))) (node (node (node (lf 2617434119) (lf 3309923) (lf 2617434119) (lf 2617434119)) (lf 123705863954589) (lf 7084401006900703232156) (lf 8634112179769926238370)) (node (node (lf 25840603750407) (lf 117657945423896) (lf 25840603750407) (lf 25840603750407)) (lf 12416524455) (lf 7047159881) (lf 132507057873069)) (node (node (lf 17044108140563) (lf 16107044899) (lf 17044108140563) (lf 17044108140563)) (lf 35737416622125) (lf 132506252353737) (lf 2072701)) (node (node (lf 120409073868947) (lf 15033172035) (lf 120409073868947) (lf 120409073868947)) (lf 3691405351) (lf 1558296054712647706) (lf 3440943))) (node (node (node (lf 9740205152083120300038) (lf 3408241) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 7084274890716363292816) (lf 1441187618644951072) (lf 128108608643239)) (node (node (lf 82209907429036952849072136) (lf 13087506460) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 58827831861259) (lf 129207314784459) (lf 1657386792527724592)) (node (node (lf 118208171532435) (lf 126455514972206) (lf 118208171532435) (lf 118208171532435)) (lf 132503030849705) (lf 118211795902611) (lf 3195139)) (node (node (lf 121506572230805) (lf 15369683030) (lf 121506572230805) (lf 121506572230805)) (lf 12953526425) (lf 51133398294557) (lf 3350935))) (node (node (node (lf 5033385995) (lf 3416479) (lf 5033385995) (lf 5033385995)) (lf 1417379) (lf 1663171) (lf 128108608430249)) (node (node (lf 7674638256168252833928) (lf 10603749406) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8633913991695749628042) (lf 100344827939109294114947084) (lf 7718199347)) (node (node (lf 101715094446217) (lf 16107044918) (lf 101715094446217) (lf 101715094446217)) (lf 63225878454323) (lf 14832804051) (lf 3522833)) (node (node (lf 10551681742394114621454) (lf 126458870415456) (lf 10551681742394114621454) (lf 10551681742394114621454)) (lf 12550758555) (lf 139103053766813) (lf 3342663)))) (node (node (node (node (lf 1597575) (lf 3490139) (lf 1597575) (lf 1597575)) (node (lf 18143888220177) (lf 133056611369066) (lf 18143888220177) (lf 18143888220177)) (lf 103916399665309) (lf 1585320401054597152)) (node (node (lf 112711552966797) (lf 128652524994576) (lf 112711552966797) (lf 112711552966797)) (lf 1035923583082487970) (lf 127008023060679) (lf 1941613)) (node (node (lf 14161240211) (lf 1597603) (lf 14161240211) (lf 14161240211)) (lf 8707709976289488486540) (lf 6510223433) (lf 942167)) (node (node (lf 87421711769747) (lf 123158187999296) (lf 87421711769747) (lf 87421711769747)) (lf 12685058227) (lf 14430027926) (lf 3260709))) (node (node (node (lf 9597689991) (lf 3309929) (lf 9597689991) (lf 9597689991)) (lf 123705863954577) (lf 1581231) (lf 860261)) (node (node (lf 96216999387275) (lf 126454038577176) (lf 96216999387275) (lf 96216999387275)) (lf 11879653513) (lf 13490512009) (lf 139104396091597)) (node (node (lf 47832447000599) (lf 16912449571) (lf 47832447000599) (lf 47832447000599)) (lf 35737416622097) (lf 1080987069898653896) (lf 1711436585126035516)) (node (node (lf 8043618172539944263826) (lf 15436636262) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 1515577) (lf 121510733439131) (lf 3162419))) (node (node (node (lf 110511187370119) (lf 3506545) (lf 110511187370119) (lf 110511187370119)) (lf 417827) (lf 12953526433) (lf 1044962122311188646)) (node (node (lf 114908697059465) (lf 15369207836) (lf 114908697059465) (lf 114908697059465)) (lf 96218878664843) (lf 1053962173263995074) (lf 132506789224625)) (node (node (lf 963857191810515078) (lf 138550143057966) (lf 963857191810515078) (lf 963857191810515078)) (lf 132504104607917) (lf 133605092909203) (lf 3326211)) (node (node (lf 103914386137229) (lf 133055269191766) (lf 103914386137229) (lf 103914386137229)) (lf 33539064487963) (lf 53332555767837) (lf 3473729))) (node (node (node (lf 11476770955) (lf 3383707) (lf 11476770955) (lf 11476770955)) (lf 1876137) (lf 11953940565911115726914) (lf 8855486620552901755048)) (node (node (lf 3422724115) (lf 123155906297886) (lf 3422724115) (lf 3422724115)) (lf 7315234859) (lf 13758980237) (lf 133605898215603)) (node (node (lf 828750302635278472) (lf 12482797626) (lf 828750302635278472) (lf 828750302635278472)) (lf 92487031301390908245950482) (lf 14832803989) (lf 3424537)) (node (node (lf 1288046537603203086) (lf 138553498501216) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 35738222026805) (lf 123709890863261) (lf 3375437)))) (node (node (node (node (lf 1335443) (lf 3408225) (lf 1335443) (lf 1335443)) (node (lf 53328528777233) (lf 138554706460786) (lf 53328528777233) (lf 53328528777233)) (lf 139100906021021) (lf 123709823778976)) (node (node (lf 17043571204107) (lf 85772107743256) (lf 17043571204107) (lf 17043571204107)) (lf 3288670247) (lf 963880284776317062) (lf 68726792478765)) (node (node (lf 10182981059645284720658) (lf 14631067738) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 1360113478899384334) (lf 62128917192781) (lf 712759)) (node (node (lf 120407060603027) (lf 128655746220096) (lf 120407060603027) (lf 120407060603027)) (lf 12416622741) (lf 53332287348761) (lf 3211559))) (node (node (node (lf 10134610055) (lf 3457387) (lf 10134610055) (lf 10134610055)) (lf 123705863938201) (lf 1433759) (lf 1908965)) (node (node (lf 783705509597364358) (lf 138548666662936) (lf 783705509597364358) (lf 783705509597364358)) (lf 15637749897) (lf 1044949476249747592) (lf 9298240007368016167116)) (node (node (lf 47830836371463) (lf 105564793733166) (lf 47830836371463) (lf 47830836371463)) (lf 62126769446957) (lf 1080987069898621072) (lf 139104127525053)) (node (node (lf 33537051025421) (lf 16107724912) (lf 33537051025421) (lf 33537051025421)) (lf 35737953542169) (lf 120960977617050) (lf 3211577))) (node (node (node (lf 900812294115631238) (lf 3342709) (lf 900812294115631238) (lf 900812294115631238)) (lf 1466531) (lf 106115288670369) (lf 62129454243913)) (node (node (lf 114909770817677) (lf 133051376877596) (lf 114909770817677) (lf 114909770817677)) (lf 129204227498123) (lf 1679437) (lf 132506722107568)) (node (node (lf 84626873552489231146975240) (lf 1597494) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 132503030800529) (lf 1744981) (lf 3514795)) (node (node (lf 6936696433977169445004) (lf 15369715802) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1414163272302936090) (lf 123709890978005) (lf 3178821))) (node (node (node (lf 13624270987) (lf 10939924496) (lf 13624270987) (lf 13624270987)) (lf 1026919682631073954) (lf 1679561) (lf 1630362445917470762)) (node (node (lf 5570224147) (lf 128653464518686) (lf 5570224147) (lf 5570224147)) (lf 7315365933) (lf 15906611405) (lf 133605831098546)) (node (node (lf 17044376608779) (lf 123157785346106) (lf 17044376608779) (lf 17044376608779)) (lf 837768498751226002) (lf 5973401683) (lf 3391773)) (node (node (lf 720663361889681550) (lf 15705350250) (lf 720663361889681550) (lf 720663361889681550)) (lf 33539064504349) (lf 9298167940976811344076) (lf 3490127))))) (node (node (node (node (node (lf 155655) (lf 3342675) (lf 155655) (lf 155655)) (node (lf 53328528793629) (lf 16912449637) (lf 53328528793629) (lf 53328528793629)) (lf 68723839311917) (lf 9298167940976408625308)) (node (node (lf 9887797121270329483274) (lf 9664225296) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 56628540203047) (lf 1876181) (lf 130307900137643)) (node (node (lf 10403094675) (lf 11678277678) (lf 10403094675) (lf 10403094675)) (lf 15906218155) (lf 183623811153990) (lf 16443662517)) (node (node (lf 50031738724379) (lf 131953878499386) (lf 50031738724379) (lf 50031738724379)) (lf 7852171315) (lf 5839052823) (lf 3440927))) (node (node (node (lf 4764803079) (lf 3162467) (lf 4764803079) (lf 4764803079)) (lf 53330676293649) (lf 139101174472861) (lf 1859683)) (node (node (lf 3154255887) (lf 102264782405656) (lf 3154255887) (lf 3154255887)) (lf 3825541129) (lf 7047028807) (lf 110016824881924623227781164)) (node (node (lf 954862087250813074) (lf 15436374118) (lf 954862087250813074) (lf 954862087250813074)) (lf 11745452199) (lf 132506252353741) (lf 1999032)) (node (node (lf 120407194820755) (lf 14362894422) (lf 120407194820755) (lf 120407194820755)) (lf 3825655859) (lf 51133398278171) (lf 3326251))) (node (node (node (lf 13356032135) (lf 3309933) (lf 13356032135) (lf 13356032135)) (lf 123705863905425) (lf 1441187618913452080) (lf 7047274535)) (node (node (lf 26940249612303) (lf 102265050841116) (lf 26940249612303) (lf 26940249612303)) (lf 58827831877675) (lf 6107521035) (lf 1974385)) (node (node (lf 87421443301511) (lf 123156980039726) (lf 87421443301511) (lf 87421443301511)) (lf 97318524526737) (lf 102158438002440724053245970) (lf 1139544861982818492)) (node (node (lf 121506840682651) (lf 119861129461846) (lf 121506840682651) (lf 121506840682651)) (lf 12416622745) (lf 53332555817037) (lf 3522875))) (node (node (node (lf 2885804043) (lf 3219847) (lf 2885804043) (lf 2885804043)) (lf 434221) (lf 680003) (lf 132506789404841)) (node (node (lf 7674638247921714299016) (lf 10603642910) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 6862972516324592599178) (lf 5436448781) (lf 7852679219)) (node (node (lf 101715631349911) (lf 1876022) (lf 101715631349911) (lf 101715631349911)) (lf 8855301943827363070096) (lf 5973385237) (lf 3326217)) (node (node (lf 8117414157133615890572) (lf 138553095848026) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 103916399648939) (lf 121510733455517) (lf 3342661)))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 1138823) (lf 1138823)) (node (lf 35736342749201) (lf 133056342933606) (lf 35736342749201) (lf 35736342749201)) (lf 106115557187757) (lf 1585320401323098192)) (node (node (lf 95118293082253) (lf 123154966773776) (lf 95118293082253) (lf 95118293082253)) (lf 127004935774343) (lf 6912925767) (lf 129758144315562)) (node (node (lf 12013723795) (lf 12483584058) (lf 12013723795) (lf 12013723795)) (lf 12684992653) (lf 1712209) (lf 16443416757)) (node (node (lf 50029859659787) (lf 13087801408) (lf 50029859659787) (lf 50029859659787)) (lf 4094074901) (lf 118211594469526) (lf 3178789))) (node (node (node (lf 4764917767) (lf 3342691) (lf 4764917767) (lf 4764917767)) (lf 88521357598865) (lf 9298023808194401697964) (lf 8929260084949279064226)) (node (node (lf 2080497671) (lf 119856968712216) (lf 2080497671) (lf 2080497671)) (lf 11342766217) (lf 5973286921) (lf 139104127639757)) (node (node (lf 17044108140551) (lf 16107462768) (lf 17044108140551) (lf 17044108140551)) (lf 62125695688749) (lf 123709085524113) (lf 1711436585663037532)) (node (node (lf 120409073868939) (lf 15033983072) (lf 120409073868939) (lf 120409073868939)) (lf 3691405335) (lf 1558296054712582170) (lf 3457327))) (node (node (node (lf 9740205152083657170950) (lf 3441009) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 8265006124671624773784) (lf 12953559225) (lf 128108608413863)) (node (node (lf 79724190736521) (lf 117658213859356) (lf 79724190736521) (lf 79724190736521)) (lf 90067113590792198824411146) (lf 120410282221707) (lf 1657386792259289136)) (node (node (lf 118208171532423) (lf 128654538260526) (lf 118208171532423) (lf 118208171532423)) (lf 132504104607919) (lf 133605361361107) (lf 3227907)) (node (node (lf 121506572230797) (lf 126458199326806) (lf 121506572230797) (lf 121506572230797)) (lf 12416524441) (lf 51133398229021) (lf 3375425))) (node (node (node (lf 5033517067) (lf 3473789) (lf 5033517067) (lf 5033517067)) (lf 1482915) (lf 1728707) (lf 16175145161)) (node (node (lf 1204243) (lf 13087522846) (lf 1204243) (lf 1204243)) (lf 1417261) (lf 14027432139) (lf 134706483716307)) (node (node (lf 6789122479188201341064) (lf 16241279030) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 32439284424723) (lf 16443416787) (lf 3424531)) (node (node (lf 1288047087694594070) (lf 128657893703776) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 102816351084699) (lf 139103322218709) (lf 3162443)))) (node (node (node (node (lf 1204363) (lf 3539291) (lf 1204363) (lf 1204363)) (node (lf 35736342732825) (lf 138554169589866) (lf 35736342732825) (lf 35736342732825)) (lf 139100906021045) (lf 12986944727638820388896)) (node (node (lf 918820095555379338) (lf 131951059927056) (lf 918820095555379338) (lf 918820095555379338)) (lf 1035920284480454790) (lf 118210990497927) (lf 68727060930667)) (node (node (lf 14161436819) (lf 14362001443) (lf 14161436819) (lf 14161436819)) (lf 1433647) (lf 7584096337) (lf 942135)) (node (node (lf 87421711769739) (lf 12885729344) (lf 87421711769739) (lf 87421711769739)) (lf 12148170901) (lf 118211594469526) (lf 3309861))) (node (node (node (lf 10134560903) (lf 3342697) (lf 10134560903) (lf 10134560903)) (lf 123708011454623) (lf 1581215) (lf 893029)) (node (node (lf 87420906365063) (lf 128653061865496) (lf 87420906365063) (lf 87420906365063)) (lf 15637815465) (lf 15638077641) (lf 139104396091565)) (node (node (lf 30238650327059) (lf 16912769148) (lf 30238650327059) (lf 30238650327059)) (lf 62126769446959) (lf 1008921229187940496) (lf 139104664527069)) (node (node (lf 8043618172539944263818) (lf 15704342595) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 35737953558581) (lf 121510733373595) (lf 3359031))) (node (node (node (lf 92919001391241) (lf 3539313) (lf 92919001391241) (lf 92919001391241)) (lf 811043) (lf 12953460897) (lf 127558852591782)) (node (node (lf 114909770817679) (lf 126454307012636) (lf 114909770817679) (lf 114909770817679)) (lf 129204361732267) (lf 981896882577490058) (lf 132506990739664)) (node (node (lf 1253401) (lf 12482723894) (lf 1253401) (lf 1253401)) (lf 132503030833297) (lf 133605361344659) (lf 3350935)) (node (node (lf 121506572181645) (lf 138552827412566) (lf 121506572181645) (lf 121506572181645)) (lf 33539064422427) (lf 68725987057741) (lf 3506497))) (node (node (node (lf 13624254603) (lf 83572547584016) (lf 13624254603) (lf 13624254603)) (lf 1482925) (lf 1646787) (lf 1925227)) (node (node (lf 5570207763) (lf 10604027934) (lf 5570207763) (lf 5570207763)) (lf 4094042157) (lf 14832771277) (lf 134156727894226)) (node (node (lf 828750302635262088) (lf 13087752250) (lf 828750302635262088) (lf 828750302635262088)) (lf 133603213615283) (lf 16443416725) (lf 3522841)) (node (node (lf 10805829783) (lf 15435874405) (lf 10805829783) (lf 10805829783)) (lf 35738222026797) (lf 139103322218653) (lf 3359055)))) (node (node (node (node (lf 1597587) (lf 3473761) (lf 1597587) (lf 1597587)) (lf 53330676293661) (lf 106115557138589) (lf 15101296800)) (node (node (lf 17043571204103) (lf 86871619387416) (lf 17043571204103) (lf 17043571204103)) (lf 3825541159) (lf 1035937878814244998) (lf 68727060930637)) (node (node (lf 86321931657363) (lf 15033172003) (lf 86321931657363) (lf 86321931657363)) (lf 1360112928808026126) (lf 62127843418129) (lf 1684408939645157430)) (node (node (lf 102814874558603) (lf 131954281152576) (lf 102814874558603) (lf 102814874558603)) (lf 16443187381) (lf 53332287332377) (lf 3309863))) (node (node (node (lf 11208351879) (lf 3506539) (lf 11208351879) (lf 11208351879)) (lf 106113677893777) (lf 105565599940766) (lf 1941733)) (node (node (lf 783713206245908618) (lf 86871887822876) (lf 783713206245908618) (lf 783713206245908618)) (lf 8560118009301034123400) (lf 1663051) (lf 9298240007368016167084)) (node (node (lf 47832447049751) (lf 11677491246) (lf 47832447049751) (lf 47832447049751)) (lf 35737416572945) (lf 8855446076609772716176) (lf 139104597410012)) (node (node (lf 33537319477261) (lf 16241279043) (lf 33537319477261) (lf 33537319477261)) (lf 35737953443865) (lf 120960977551514) (lf 3359035))) (node (node (node (lf 900812294652502150) (lf 3211639) (lf 900812294652502150) (lf 900812294652502150)) (lf 1859747) (lf 869298094524989600) (lf 62129454243881)) (node (node (lf 114910844559501) (lf 138548935098396) (lf 114910844559501) (lf 114910844559501)) (lf 102816082649227) (lf 5436448843) (lf 1085497268139327664)) (node (node (lf 84628054252200188107210772) (lf 14362001462) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 132504104607889) (lf 5973385299) (lf 3547567)) (node (node (lf 8117288054694580748428) (lf 126458467762266) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1414162721943142426) (lf 123709890977997) (lf 3195205))) (node (node (node (lf 11476885643) (lf 95667175669776) (lf 11476885643) (lf 11476885643)) (lf 1368103) (lf 1745097) (lf 1630362445917274154)) (node (node (lf 5570256915) (lf 131951999451166) (lf 5570256915) (lf 5570256915)) (lf 7315234829) (lf 14832738445) (lf 2007157)) (node (node (lf 32437673631771) (lf 12483076154) (lf 32437673631771) (lf 32437673631771)) (lf 8929061900174174208146) (lf 5973401671) (lf 3490077)) (node (node (lf 1318945) (lf 16107044965) (lf 1318945) (lf 1318945)) (lf 68723570860085) (lf 8265136760400524181660) (lf 3539279))))) (node (node (node (node (node (lf 286727) (lf 3359063) (lf 286727) (lf 286727)) (node (lf 18144022437905) (lf 16913309820) (lf 18144022437905) (lf 18144022437905)) (lf 68723839311901) (lf 1843297)) (node (node (lf 86321394720907) (lf 13087408144) (lf 86321394720907) (lf 86321394720907)) (lf 56628003266567) (lf 1026937276964864194) (lf 129758144512202)) (node (node (lf 12013707411) (lf 442403) (lf 12013707411) (lf 12013707411)) (lf 12685025453) (lf 183623811153934) (lf 139104664576213)) (node (node (lf 32437673615379) (lf 133053390143546) (lf 32437673615379) (lf 32437673615379)) (lf 4094107701) (lf 12617969311018801217558) (lf 3473695))) (node (node (node (lf 1543626759) (lf 3195235) (lf 1543626759) (lf 1543626759)) (lf 88521357631641) (lf 139100905971869) (lf 106994141352965631956762658)) (node (node (lf 25840603750411) (lf 105563317338136) (lf 25840603750411) (lf 25840603750411)) (lf 7046897705) (lf 5973352521) (lf 139104396091627)) (node (node (lf 954862087519248530) (lf 15704342563) (lf 954862087519248530) (lf 954862087519248530)) (lf 792729753094504590) (lf 123709085556881) (lf 16376463544)) (node (node (lf 102815008776331) (lf 14630469699) (lf 102815008776331) (lf 102815008776331)) (lf 3825655847) (lf 51133398212635) (lf 3359023))) (node (node (node (lf 7305658333200028598407) (lf 3285391) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 123708011454617) (lf 1441187618913452064) (lf 6912794663)) (node (node (lf 44532435656719) (lf 105563585773596) (lf 44532435656719) (lf 44532435656719)) (lf 58827831894059) (lf 58829979607051) (lf 1657386792527921232)) (node (node (lf 118208171548823) (lf 11677769774) (lf 118208171548823) (lf 118208171548823)) (lf 132503030849709) (lf 120410953392339) (lf 3162371)) (node (node (lf 86322065875085) (lf 123159664394326) (lf 86322065875085) (lf 86322065875085)) (lf 106115288604825) (lf 68725987057755) (lf 3277117))) (node (node (node (lf 5033287691) (lf 3375485) (lf 5033287691) (lf 5033287691)) (lf 10773348927599370633250) (lf 811075) (lf 15638257865)) (node (node (lf 7674638256168252850316) (lf 102265185058846) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8633913991695816810658) (lf 7315628109) (lf 64329148424243)) (node (node (lf 101715094462601) (lf 15435874358) (lf 101715094462601) (lf 101715094462601)) (lf 1466419) (lf 7852499029) (lf 3293453)) (node (node (lf 1302559) (lf 15033213024) (lf 1302559) (lf 1302559)) (lf 12550824107) (lf 139103053766861) (lf 3162439)))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 1204359) (lf 1204359)) (node (lf 53328528793617) (lf 138553901154406) (lf 53328528793617) (lf 53328528793617)) (lf 106115557187741) (lf 1585320401323098144)) (node (node (lf 112710479126669) (lf 15369109520) (lf 112710479126669) (lf 112710479126669)) (lf 127005338427527) (lf 5839052807) (lf 1062978719843958954)) (node (node (lf 14161207443) (lf 12885426211) (lf 14161207443) (lf 14161207443)) (lf 15906349229) (lf 6510223437) (lf 9298262528114529304756)) (node (node (lf 50031738740763) (lf 117660629778496) (lf 50031738740763) (lf 50031738740763)) (lf 7852236853) (lf 14430126230) (lf 3195173))) (node (node (node (lf 4765048839) (lf 3178857) (lf 4765048839) (lf 4765048839)) (lf 123705863954585) (lf 9298010295745849426076) (lf 8929278099347788546210)) (node (node (lf 3154370575) (lf 123155503644696) (lf 3154370575) (lf 3154370575)) (lf 15637749927) (lf 14027399367) (lf 139104127639725)) (node (node (lf 30238650343447) (lf 16241279011) (lf 30238650343447) (lf 30238650343447)) (lf 35737416622121) (lf 132505178546321) (lf 1711436585663037500)) (node (node (lf 6862900449933387776138) (lf 1876163) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 3691307031) (lf 1558295504352788506) (lf 3506479))) (node (node (node (lf 84122371432583) (lf 3457393) (lf 84122371432583) (lf 84122371432583)) (lf 319523) (lf 12953559217) (lf 127558852821190)) (node (node (lf 114908697059469) (lf 119857237147676) (lf 114908697059469) (lf 114908697059469)) (lf 90068884478223274941366282) (lf 129206375243915) (lf 132507057856721)) (node (node (lf 711652314142883974) (lf 131953073193006) (lf 711652314142883974) (lf 711652314142883974)) (lf 132503030849681) (lf 133605361377491) (lf 3260675)) (node (node (lf 121506840682637) (lf 128657222615126) (lf 121506840682637) (lf 121506840682637)) (lf 864792845361676440) (lf 68725718605853) (lf 3408193))) (node (node (node (lf 9597722763) (lf 3506557) (lf 9597722763) (lf 9597722763)) (lf 1417385) (lf 1859779) (lf 16175145129)) (node (node (lf 1543675923) (lf 117658348077086) (lf 1543675923) (lf 1543675923)) (lf 3288703019) (lf 14832738507) (lf 134706483716275)) (node (node (lf 720660063086346376) (lf 16912449590) (lf 720660063086346376) (lf 720660063086346376)) (lf 63225878470707) (lf 14295916693) (lf 3277077)) (node (node (lf 1288047087694594062) (lf 131956428636256) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 846779546229620890) (lf 123709890928797) (lf 3244363)))) (node (node (node (node (lf 1335435) (lf 3318163) (lf 1335435) (lf 1335435)) (node (lf 53328528777241) (lf 133057014022256) (lf 53328528777241) (lf 53328528777241)) (lf 103916399599773) (lf 123709890896033)) (node (node (lf 918828892453707914) (lf 133050571571216) (lf 918828892453707914) (lf 918828892453707914)) (lf 1035923583015338118) (lf 127007083520135) (lf 62129722712141)) (node (node (lf 7748434236364146507923) (lf 14362632278) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1360113478899417126) (lf 6510223377) (lf 843863)) (node (node (lf 120407194837147) (lf 15369502784) (lf 120407194837147) (lf 120407194837147)) (lf 16443154611) (lf 53332287348821) (lf 3326245))) (node (node (node (lf 11208302727) (lf 3359083) (lf 11208302727) (lf 11208302727)) (lf 88521223381137) (lf 1532079) (lf 958565)) (node (node (lf 96216999387271) (lf 131951596797976) (lf 96216999387271) (lf 96216999387271)) (lf 12416524425) (lf 14027399305) (lf 132507057627309)) (node (node (lf 47830836371475) (lf 11677384750) (lf 47830836371475) (lf 47830836371475)) (lf 62125695688721) (lf 1080978823225868432) (lf 139104664527037)) (node (node (lf 8043618172539877081226) (lf 15705071722) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 35737953558569) (lf 120960977617098) (lf 3424567))) (node (node (node (lf 110511187435657) (lf 3277173) (lf 110511187435657) (lf 110511187435657)) (lf 1368227) (lf 106115557171377) (lf 127008761233574)) (node (node (lf 114910844559503) (lf 128653330300956) (lf 114910844559503) (lf 114910844559503)) (lf 102815948431499) (lf 1053954476615417994) (lf 132506990739632)) (node (node (lf 48932092846103) (lf 12885426230) (lf 48932092846103) (lf 48932092846103)) (lf 106114751733905) (lf 8043744303020015894674) (lf 3449251)) (node (node (lf 121508719730837) (lf 123159932829786) (lf 121508719730837) (lf 121508719730837)) (lf 1414163272303001642) (lf 53332555702301) (lf 3522881))) (node (node (node (lf 10403045515) (lf 85771570872336) (lf 10403045515) (lf 10403045515)) (lf 1876141) (lf 1679555) (lf 59930564976683)) (node (node (lf 1812127763) (lf 15369224222) (lf 1812127763) (lf 1812127763)) (lf 3288702989) (lf 15906513101) (lf 134156727894194)) (node (node (lf 1269787) (lf 117660227125306) (lf 1269787) (lf 1269787)) (lf 133602810945683) (lf 1098999269653364884) (lf 3244315)) (node (node (lf 10671579287) (lf 15436914790) (lf 10671579287) (lf 10671579287)) (lf 35738222026781) (lf 139103053717661) (lf 3408207)))) (node (node (node (node (lf 873787397950750854) (lf 3490145) (lf 873787397950750854) (lf 873787397950750854)) (lf 35736342700049) (lf 139101174472885) (lf 123709823778976)) (node (node (lf 1140973575) (lf 10939990040) (lf 1140973575) (lf 1140973575)) (lf 7046766631) (lf 1646665) (lf 68727060930605)) (node (node (lf 117108257235091) (lf 15033720928) (lf 117108257235091) (lf 117108257235091)) (lf 97318524510375) (lf 62128917192777) (lf 16443580601)) (node (node (lf 120407060603019) (lf 133053792796736) (lf 120407060603019) (lf 120407060603019)) (lf 12685058197) (lf 53332287234073) (lf 3326247))) (node (node (node (lf 13355835527) (lf 3539307) (lf 13355835527) (lf 13355835527)) (lf 123705863938193) (lf 1581121) (lf 2007269)) (node (node (lf 783713206245908614) (lf 10940022812) (lf 783713206245908614) (lf 783713206245908614)) (lf 1400875) (lf 6107537483) (lf 8855504637150434525356)) (node (node (lf 84023517546404981246148614) (lf 13087653934) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 62126769446953) (lf 1728595) (lf 139104597409980)) (node (node (lf 85835946946058649289785356) (lf 16241942642) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 11511025036863824265240) (lf 120410617757850) (lf 3391803))) (node (node (node (lf 1138699) (lf 3252619) (lf 1138699) (lf 1138699)) (lf 368675) (lf 1597507) (lf 13282128667113555558440)) (node (node (lf 114910844559497) (lf 10603487262) (lf 114910844559497) (lf 114910844559497)) (lf 129205167055019) (lf 6241755211) (lf 1990771)) (node (node (lf 88520954929301) (lf 14630469686) (lf 88520954929301) (lf 88520954929301)) (lf 7084346957107568115856) (lf 7852433491) (lf 3383707)) (node (node (lf 8117414157133615939732) (lf 128657491050586) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12685107379) (lf 139103322218715) (lf 3227973))) (node (node (node (lf 13624369291) (lf 9664118800) (lf 13624369291) (lf 13624369291)) (lf 30239724216359) (lf 1876169) (lf 1630361895557480490)) (node (node (lf 5570453523) (lf 133051511095326) (lf 5570453523) (lf 5570453523)) (lf 11879686315) (lf 15906480269) (lf 13724904574675183108148)) (node (node (lf 50029859676187) (lf 15369453626) (lf 50029859676187) (lf 50029859676187)) (lf 1482805) (lf 5973401623) (lf 3522845)) (node (node (lf 18144022470681) (lf 16108003440) (lf 18144022470681) (lf 18144022470681)) (lf 68723570860077) (lf 9298167940976811344028) (lf 3162451))))) (node (node (node (node (node (lf 548871) (lf 3211609) (lf 548871) (lf 548871)) (node (lf 35736342749209) (lf 128658296356966) (lf 35736342749209) (lf 35736342749209)) (lf 95509714816837451367415836) (lf 53332555735073)) (node (node (lf 95117487743115) (lf 117657408552976) (lf 95117487743115) (lf 95117487743115)) (lf 88859811120682653817520134) (lf 1630279) (lf 129758144512170)) (node (node (lf 14161191059) (lf 1335350) (lf 14161191059) (lf 14161191059)) (lf 11879686285) (lf 183623811121166) (lf 16980549845)) (node (node (lf 50029859659795) (lf 138550948364346) (lf 50029859659795) (lf 50029859659795)) (lf 3825639445) (lf 118211661586583) (lf 3490079))) (node (node (node (lf 4764852231) (lf 3260771) (lf 4764852231) (lf 4764852231)) (lf 88521357631633) (lf 139100905906333) (lf 133606435250403)) (node (node (lf 2080497675) (lf 13087473688) (lf 2080497675) (lf 2080497675)) (lf 11879653543) (lf 7047094345) (lf 132507057873101)) (node (node (lf 1237015) (lf 15704809578) (lf 1237015) (lf 1237015)) (lf 1450033) (lf 132505178579089) (lf 1900728)) (node (node (lf 120407194820747) (lf 14631329882) (lf 120407194820747) (lf 120407194820747)) (lf 3825655831) (lf 1558296054712647754) (lf 3408175))) (node (node (node (lf 1122313) (lf 3375473) (lf 1122313) (lf 1122313)) (lf 123708011454609) (lf 1441187618913386528) (lf 128108608643271)) (node (node (lf 82209907429036952849072140) (lf 10469531676) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 58827026554891) (lf 99740291233316286277107722) (lf 1657386792527921200)) (node (node (lf 118207768879239) (lf 15369355310) (lf 118207768879239) (lf 118207768879239)) (lf 97318524493969) (lf 133605092925651) (lf 3187075)) (node (node (lf 103914386186389) (lf 14362124374) (lf 103914386186389) (lf 103914386186389)) (lf 12953526441) (lf 53332555816989) (lf 3326269))) (node (node (node (lf 2885902347) (lf 3391869) (lf 2885902347) (lf 2885902347)) (lf 1384611) (lf 1630403) (lf 15638257833)) (node (node (lf 7674638256168252850312) (lf 105563719991326) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8633859947400709554314) (lf 6241755149) (lf 7718330419)) (node (node (lf 101715631349909) (lf 15704342582) (lf 101715631349909) (lf 101715631349909)) (lf 32439284441139) (lf 7852433429) (lf 3457297)) (node (node (lf 17044242358287) (lf 15369764960) (lf 17044242358287) (lf 17044242358287)) (lf 12550824091) (lf 121510733389981) (lf 3211591)))) (node (node (node (node (lf 1335431) (lf 3473755) (lf 1335431) (lf 1335431)) (node (lf 53330676293663) (lf 131957099724906) (lf 53330676293663) (lf 53330676293663)) (lf 139101174472891) (lf 1585320401323032608)) (node (node (lf 112711552868493) (lf 126453501706256) (lf 112711552868493) (lf 112711552868493)) (lf 783718705347707014) (lf 98531217821732469624815622) (lf 129207784521898)) (node (node (lf 12013756563) (lf 12886237248) (lf 12013756563) (lf 12013756563)) (lf 15906218125) (lf 7583965261) (lf 942183)) (node (node (lf 85231410240267290920763402) (lf 119859653066816) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 12416622771) (lf 118211594469526) (lf 3227941))) (node (node (node (lf 79187223900077411688054791) (lf 3211625) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 106113677910161) (lf 1581243) (lf 827491)) (node (node (lf 87420906365067) (lf 15369175064) (lf 87420906365067) (lf 87420906365067)) (lf 12416589993) (lf 15638012103) (lf 130307900154029)) (node (node (lf 47830836387863) (lf 16241680498) (lf 47830836387863) (lf 47830836387863)) (lf 62125695688745) (lf 132506252353681) (lf 1711436585662906428)) (node (node (lf 8043492070650799079562) (lf 15435874371) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 11437233557518980268054) (lf 121510733439179) (lf 3522863))) (node (node (node (lf 92919001325703) (lf 3482023) (lf 92919001325703) (lf 92919001325703)) (lf 352291) (lf 12953526449) (lf 127558852821158)) (node (node (lf 97316511015049) (lf 123155772080156) (lf 97316511015049) (lf 97316511015049)) (lf 90068884532266470469812234) (lf 129207314768011) (lf 132507057856689)) (node (node (lf 963853893275631750) (lf 133052584837166) (lf 963853893275631750) (lf 963853893275631750)) (lf 106114751766673) (lf 120410953375891) (lf 3293443)) (node (node (lf 121508719763613) (lf 131955757547606) (lf 121508719763613) (lf 121508719763613)) (lf 1531963) (lf 68725987057749) (lf 3440961))) (node (node (node (lf 10403029131) (lf 3539325) (lf 10403029131) (lf 10403029131)) (lf 1482921) (lf 696393) (lf 15638012073)) (node (node (lf 1812111379) (lf 119857371365406) (lf 1812111379) (lf 1812111379)) (lf 4094009387) (lf 15906480331) (lf 134706483585203)) (node (node (lf 828750302635278484) (lf 105565599039546) (lf 828750302635278484) (lf 828750302635278484)) (lf 63225878437907) (lf 16443482325) (lf 3211543)) (node (node (lf 1288047087694561294) (lf 133055940280416) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 1548349) (lf 139103322218701) (lf 3342667)))) (node (node (node (node (lf 1597579) (lf 3375457) (lf 1597579) (lf 1597579)) (node (lf 35736342732817) (lf 138554572243056) (lf 35736342732817) (lf 35736342732817)) (lf 139100906021037) (lf 15101296848)) (node (node (lf 1171471) (lf 138548129792016) (lf 1171471) (lf 1171471)) (lf 1384489) (lf 127008023044231) (lf 68726792478797)) (node (node (lf 29138736029715) (lf 14630469667) (lf 29138736029715) (lf 29138736029715)) (lf 1360113478899417102) (lf 7583965201) (lf 843831)) (node (node (lf 102814874558611) (lf 126456722931776) (lf 102814874558611) (lf 102814874558611)) (lf 12685090997) (lf 53332287348809) (lf 3162407))) (node (node (node (lf 13355786375) (lf 3391851) (lf 13355786375) (lf 13355786375)) (lf 106113677893785) (lf 1532063) (lf 1876195)) (node (node (lf 96217938927759) (lf 133051108442136) (lf 96217938927759) (lf 96217938927759)) (lf 15637881001) (lf 15638012041) (lf 139104127393965)) (node (node (lf 30238650327047) (lf 102266258800686) (lf 30238650327047) (lf 30238650327047)) (lf 35737416605713) (lf 1080987069898653840) (lf 139104664395965)) (node (node (lf 1286173) (lf 16107044931) (lf 1286173) (lf 1286173)) (lf 35737953558553) (lf 990912328639266970) (lf 3522871))) (node (node (node (lf 110512261243017) (lf 3309941) (lf 110512261243017) (lf 110512261243017)) (lf 1400995) (lf 106115557171361) (lf 1908841)) (node (node (lf 114908697043081) (lf 131951865233436) (lf 114908697043081) (lf 114908697043081)) (lf 129205167038635) (lf 1053962173196812426) (lf 132506990543024)) (node (node (lf 48932092846101) (lf 548918) (lf 48932092846101) (lf 48932092846101)) (lf 132504104607913) (lf 8929206032956583854226) (lf 3482023)) (node (node (lf 121508719730829) (lf 14630559834) (lf 121508719730829) (lf 121508719730829)) (lf 1414163272303001626) (lf 68725987057693) (lf 3547567))) (node (node (node (lf 11476787339) (lf 86871082516496) (lf 11476787339) (lf 11476787339)) (lf 1876149) (lf 1745091) (lf 1630362445917470794)) (node (node (lf 3422740499) (lf 126454441230366) (lf 3422740499) (lf 3422740499)) (lf 7315267629) (lf 14027432077) (lf 134156727763122)) (node (node (lf 17044376608787) (lf 119859250413626) (lf 17044376608787) (lf 17044376608787)) (lf 133603213598867) (lf 1761367) (lf 3375389)) (node (node (lf 10671579279) (lf 15704342629) (lf 10671579279) (lf 10671579279)) (lf 68723839311931) (lf 139103053652125) (lf 3457359)))) (node (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (lf 53328528744465) (lf 106115557073053) (lf 15101198496)) (node (node (lf 25840603766799) (lf 95667712540696) (lf 25840603766799) (lf 25840603766799)) (lf 3825606697) (lf 5436416071) (lf 110016382146554406048989228)) (node (node (lf 99516339658901) (lf 1876131) (lf 99516339658901) (lf 99516339658901)) (lf 11879702699) (lf 62127843385361) (lf 1999080)) (node (node (lf 120409073885339) (lf 138551351017536) (lf 120409073885339) (lf 120409073885339)) (lf 16443220149) (lf 12691760790363645214744) (lf 3244331))) (node (node (node (lf 11208417415) (lf 3244397) (lf 11208417415) (lf 11208417415)) (lf 123708011454621) (lf 35738222010417) (lf 1892455)) (node (node (lf 783713206178758790) (lf 95667980976156) (lf 783713206178758790) (lf 783713206178758790)) (lf 32438747504683) (lf 7181279307) (lf 9298226494919463764140)) (node (node (lf 87421443301523) (lf 117659421818926) (lf 87421443301523) (lf 87421443301523)) (lf 62126769446929) (lf 63228026200147) (lf 139104597278908)) (node (node (lf 85837127663781805736280084) (lf 16912449603) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115288703129) (lf 1810525) (lf 3473723))) (node (node (node (lf 1006739467) (lf 3449251) (lf 1006739467) (lf 1006739467)) (lf 434211) (lf 581699) (lf 16175145191)) (node (node (lf 6493974569610265067656) (lf 10940039198) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 129204361715851) (lf 7315497035) (lf 7852679267)) (node (node (lf 84122774184073) (lf 15033172022) (lf 84122774184073) (lf 84122774184073)) (lf 8855301943827497320616) (lf 6241853525) (lf 3424519)) (node (node (lf 8117414157133615939724) (lf 131956025983066) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12685107371) (lf 123709890977949) (lf 3260741))) (node (node (node (lf 13624500363) (lf 102264245534736) (lf 13624500363) (lf 13624500363)) (lf 56628003282983) (lf 1745101) (lf 130307900334283)) (node (node (lf 82814444134824463330082835) (lf 138549069316126) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12684992683) (lf 8707854109071898132620) (lf 16980549875)) (node (node (lf 32437539397651) (lf 126456320278586) (lf 32437539397651) (lf 32437539397651)) (lf 3825639475) (lf 5839151175) (lf 3359007)) (node (node (lf 18144022470673) (lf 16241279077) (lf 18144022470673) (lf 18144022470673)) (lf 68723570860061) (lf 9298167940976811278492) (lf 3277139))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a8250dc54d0b11 0xcfc49c4a1d8c66 0xccc4404a1f866a 0x140a510ca1f10f6) (w 0x121c2c44a238a26 0x289e04f8316944b 0x1f2c514c8710efd 0x1f2a516c1eb1457)) (q (w 0x28ac2234a2f90e2 0x28ce0c681ea9463 0x1f4a3eac75b0fa9 0x28d63c384490eb2) (w 0x193251bc18d12f1 0x21c43d24a398c4e 0x28f610786109477 0x7bc51fca29102d))) (q (q (w 0x290e43887ba9483 0x211a522ca2f0f49 0x13fc2424a4790e2 0x1e263ad87889493) (w 0x217441f4a4b83da 0x1a8623886a10fba 0x211a41fc6eb0d09 0xccc2244a4d9476)) (q (w 0x277c2e388d6949f 0x1eac427878494a3 0x11a4236868494a7 0x295e0a3859094ab) (w 0x83c52cc18d03d9 0x2976162831694b7 0x297e107820b1115 0x298612c83770039)))) (q (q (q (w 0xdc43c588610f61 0xfdc221437184ca 0x298e25685908f63 0x7ba532ca5303d9) (w 0xde2533c209025a 0x290c3e54a69871e 0xfdc22283d514d7 0x1a943694a6d841e)) (q (w 0x29c637f86f694df 0x29ce2238a2b03dd 0x29d643388691031 0x238253bc66b0e3d) (w 0x219253cc4330862 0x5140b64a7b8eba 0x239c21188fe94fb 0x2a0640f881c94ff))) (q (q (w 0x2a163078a838fa6 0x213c3fb4a87888e 0x2a26294861e8fef 0x1eb43fcc81f0ff1) (w 0x1ed2546c5071517 0x28fc30747558eaa 0x1f320f4c1e90f6b 0x72547c86710d2)) (q (w 0x202a548c199033a 0x2a5640b8a9390e2 0x1ef254bc7590f81 0x2a6e3c08a9990d2) (w 0x25da54bca971021 0x2a764b9890b1522 0x24664d389190039 0x2a740cf81970336))))) (q (q (q (q (w 0x2a7e5498864953b 0x2a8649989c10039 0x243e4c5890f0039 0x247648e89ab0039) (w 0x242e4b9890b0039 0x9943b688450f21 0x1d4c3f141198232 0x12123b6c79508e2)) (q (w 0x111a551c5ef0bd6 0x1d5c3d54aa59506 0x2a9e3e883190f57 0x1e963ae87a50631) (w 0x6c60d980130361 0x6ce00b801b0359 0x247e242891f0039 0x2aa6234846b0b69))) (q (q (w 0xf5a3d9c8710f65 0x21c44024aab86ca 0x1dfe523877e900b 0x2ab6365875b10a5) (w 0x2634557c71912a9 0x238c38c88ec9563 0x2564483801c9567 0x2ad63ad87ae920f)) (q (w 0x121255bc71912d9 0x201440b4ab98bca 0x2aee4348866900b 0x9e23acc7590f0d) (w 0x11c23c3c9c9122a 0x18f439e49158fb2 0x24cc13c4abd8c76 0x1d4c3ca4933940a)))) (q (q (q (w 0x4342dc475384ca 0x2afe37f87228f2b 0x164a560c43712a5 0x1a2a2c9c46708d6) (w 0x1bfc37a42dd85ba 0x29ee53d87f29587 0x1a1a562c07b0039 0x2a9c2234ac78c4e)) (q (w 0x2b2643887f2954f 0x21a44064acb902e 0x2b3e1e48172959b 0x1e12568c6ff0e3d) (w 0x2b562838ad38fee 0x2b5e4e7865f1395 0x2b661fb83f511b5 0x2b6e46c83f51309))) (q (q (w 0x2b7645f840512a1 0x7256fca3503dd 0x1bca570c903127a 0x7ba571c6370c7a) (w 0x782572c31914a6 0x1632573c5f7084e 0xab436c4ae98a92 0x5ec4694aeb854e)) (q (w 0x1c82576c97f11ee 0x2132577c6390c7a 0x1a2c3164af18eae 0x2752579c01700fa) (w 0x2bd646789f10b9a 0x2bde17f830d0d15 0xf6257cc8711069 0x112257dc3ff058a)))))) (q (q (q (q (q (w 0x1dc06f4afd8662 0x291c41a407180e2 0x2bfe34886d4906b 0xd72580c5450b15) (w 0xaa41484b03855e 0x2c1654784448523 0x12e2583caf910c9 0x52400e4b09856e)) (q (w 0x18ec35f4b0b8296 0x2c3e3e58444961b 0x1114588ca6b07ad 0x2c5643087449627) (w 0x2c5e13280090f16 0x1b5a58cc2c1058e 0xb1418d4b1b864e 0xc5c5228446963b))) (q (q (w 0x1d1c3a28008963f 0x1d1e55d88488e8b 0x2472590c6fb0e59 0x21a43d34b238346) (w 0xf623dec7bd164b 0x1d6c3e14b2794d6 0x1f0e34887308eb7 0x18ae12d86370c55)) (q (w 0x1fca594ca4310c9 0x1d5c3e847f3948e 0x1a9439d4757909a 0x291e2f08ab8909b) (w 0x20e255cc1410b15 0x2cb63df8b2b909e 0x2cbe3a0839f0e75 0x19ea598c36d07ad)))) (q (q (q (w 0x2cb41ec4b33858a 0x21a441b4b2d8cf6 0x29365268316966b 0x16f241bcb25106d) (w 0x1ff2592c46908d6 0x1faa3fec7d910c2 0x1c1c39f47eb90c2 0x25341988892966f)) (q (w 0x2cee18983331673 0x1cc259cca211671 0x2c1c3984b3d8d26 0x2d0632b871e967f) (w 0x1b225a1c54d0b79 0x176c2424b458d26 0x2d261ff88c4968f 0x185a5a5c4ed0b71))) (q (q (w 0x12b42424b4d8966 0x2d3e30b859109d6 0x121258dc6911635 0xe6c3864b518ad2) (w 0x10a25a9c71f0e4e 0x17645a34b558722 0x2d5e0f9861a968f 0x195c5acc6fb0e3d)) (q (w 0xec432b872696b7 0x2d7e1c783cc96bb 0x1c7c39182b70ce1 0x1ebe55687ae96c3) (w 0x2276453889d0039 0x1d763ae88650e61 0x11c40048b150fb1 0xd9c1b58b16955b))))) (q (q (q (q (w 0x22420f81d8962b 0x16342b4861a96c7 0x99e133801c96cb 0x2d4a5b3c5290909) (w 0x186a5b4c71f0c7a 0x9925b5c61f09e6 0xfbc3a0476d8eda 0x18a631b862896db)) (q (w 0x17fa552caa50c19 0x21422fec5fd08fe 0x15342c645ff903e 0x179426485ba96df) (w 0x2dce2b786f296e3 0x16e25bac54b0b72 0x19bc38f4b778bbe 0x1c7c15b872296f3))) (q (q (w 0x24d404f887c856f 0x13cc27d80e296f7 0x7ac51f860c96fb 0x2d2e5a585bc96ff) (w 0x1e025c0c12f03d5 0x2a6c0f64b8390d2 0x2e161fb820b07ae 0x130e25e84c31559)) (q (w 0x2e1e25984ad0ca5 0x2e045c4ca9b07b1 0x1f426a4b8182f6 0x9e25c5c5b90b6a) (w 0xadc39d8397061a 0x10142224b8d8e46 0x186c11e8534971f 0x2e4623f847b0c2e)))) (q (q (q (w 0x202a35fc4f90d7d 0x15d23aec5a70eba 0x1a4c33b4b938b0e 0x2e5e32f86d8972b) (w 0x20325ccc57d0c19 0x16ac519880d9706 0x148c5b34b83831a 0x13040be85aa96cf)) (q (w 0x1b4c18486be9737 0x213c40746bf8db2 0x19f42d388399072 0x28fc3084b9d8982) (w 0x7aa5d0c1ed173f 0x15142694ba382f6 0x22625d2c469090a 0x16a5d3c87303fe))) (q (q (w 0xc607480e50062 0x18325d4c5c50b55 0x11225d5c5a9152a 0x1aac3424bad9442) (w 0x17fe2ff881c975f 0x183a40ec5130d91 0xd9437b4bb18a26 0x2ed656585029767)) (q (w 0x1b125dbcb9f03d5 0x2140404bb98a26 0x2ef6104889e9777 0x5aa3f1c7e308e1) (w 0x10c3274bbf809a 0x2f0e54787309783 0x2f1649c83f7126d 0x29825e3c7151291))))))) (q (q (q (q (q (q (w 0x173445f4bc985c2 0x2f36121861e9797 0x2f3e1bc801305c5 0x1cc25e8c49b0b11) (w 0x24dc1ff83d71652 0xd94087801d0356 0x24f454888bf02ea 0x28fc0f54a919206)) (q (w 0x2f4e21b88e0947f 0x24d23dbc7d70f6d 0x1042c64bd58e2e 0x2f544a44bd78b12) (w 0x29e421b8bc497b3 0xffc1eb4bc591c2 0x2f1e5e3893e97b7 0x2f7636285ff0c15))) (q (q (w 0x1b125efc3eb05c5 0x144c5118be18fe6 0x2f9638086f297c7 0x19325f3cbd90c4e) (w 0x2f5c5e84be98932 0xc9c072887a97a3 0x30e04b80c303f6 0x2f3a5efc07b17bd)) (q (w 0x193432780431792 0x1a3c1ca82790cce 0x2f6431386f30df2 0x2f9c24284ef0d5e) (w 0x2f3e49e89471206 0x185a5f3ca950c1d 0x2fb627c8beb89ea 0x1f625f7c547090a)))) (q (q (q (w 0x1f66238882310c2 0x1a3c2e684bb0eb9 0x1c92411c8bf15ba 0xaa43934bf194d2) (w 0x29a25f9c6670c9e 0x1c0c37a872307ca 0x251c4818bf304f2 0x121427786af0d1e)) (q (w 0x1214357827897eb 0x1c8c5fbc56b0e06 0x1a3a5fcc62717e6 0x2e3439f4bfb85c6) (w 0x1aac37f84850ad2 0x7ec074887a971b 0x2064305860d0a42 0x1714395886710d2))) (q (q (w 0x154c56285ba90cf 0xaac15388671282 0x13f4327868f0516 0x199c27784f909ea) (w 0x1bfc5fb848512a2 0x251c48186fb0ad6 0x189c5e78691127a 0x2f245f842ab97b2)) (q (w 0x2f7432b864d092e 0x1554277868f0a26 0x24f44a38903090a 0xaac37a81130d22) (w 0x219e5e78bd90c4e 0x21c440b85130c15 0x1a3c25d85a71016 0x219c23f86c10606))))) (q (q (q (q (w 0x14f44a385a10b8a 0x25345ec8627179e 0x2f7c2dd48678e52 0x13bc27c86af0d1e) (w 0x2b16313854b090a 0xaac43386f51282 0x25444a68bd90c4e 0x251c49e8bcf171a)) (q (w 0x345f442ab9206 0x15ac5fb85550cce 0x16845ec86271206 0x251c49e8bcf17de) (w 0x2b742e6875c90cf 0x24e411c84bb117e 0xc0c22883cd0d1e 0x186c5f98bf904e6))) (q (q (w 0x155423f85690d82 0x168443386f50226 0x2544313853d0d22 0x2fbc5ec8903171a) (w 0x24f45e782ab1286 0xfa417142ab928e 0x1abc34785bb00f6 0x152c24284ef09f2)) (q (w 0x251c48182ab1282 0x2f643138bcf127a 0x1f763ee84708557 0x2f643138bf317ed) (w 0x240c4a3893d179e 0x2f643138bf490cf 0x2f3c0898947127a 0x7ec0f188be97bb)))) (q (q (q (w 0x1464274860f0376 0x215442287df08e2 0x2194395838d0dfa 0x202c43887f1102e) (w 0x1a3c25d85a70eba 0xc0c186830f0b2e 0x15b42b486c1127e 0x2f7423f85590a8e)) (q (w 0x24ec2e288670dea 0x14f434886dd128a 0xaac4a68bd90c4e 0x24f45e78b8d12a2) (w 0x208a0ddc903128e 0xf74187893903c2 0x15a421783e707ca 0x15541bc82790ada))) (q (q (w 0x2fdc37a8113071e 0x250c5f78bf317f2 0x14f434885a10376 0x2e344a88bd90c4e) (w 0x240c4a3893d179e 0x193c145801c8377 0x1a3c2dd866700f6 0x1bd427784f917ee)) (q (w 0x152c2a98ac5090a 0x251c48181bb1282 0x2f643138bcf127a 0x1b143a3872a8377) (w 0x193c02184988557 0x197c38f44e98c9a 0x208e2698bfa8fe3 0x2c24c828f0ca9)))))) (q (q (q (q (q (w 0x198c13c83731046 0x15ac37a862709d2 0x1a9c242854b0a8e 0x251c48181bb0d52) (w 0x2f643138bcf127a 0x208e0c68bc48377 0x1cea433c3d507b6 0x2ef44704ac58dfe)) (q (w 0x745858141171b 0xf6a585c93d1206 0x1340704bbd831a 0x8cc56e8938978b) (w 0x185c30f85f1179f 0x186c1148bce97bb 0x1cba5e7cbdd09e6 0x8f443d4bdd8df6))) (q (q (w 0x2fa60c685aa97bf 0x142c28b8bdf0c41 0x1f863f0847097bf 0x2daa5f7c4c90b69) (w 0x1d5c2234bf18466 0x1414565860e97eb 0x11c25fcc0a117ef 0x219c49b47fd8ffa)) (q (w 0x219e1b282bd07ca 0x16f25fdc81f1021 0x2f4c49b4bfd8356 0x202e517880a97a7) (w 0x60c5e94a2f888a 0x4842ba4bd382fa 0x17862f0873a97ff 0x1a1c342807f09a5)))) (q (q (q (w 0x300e25d86849803 0xf8e1f182ff05c5 0x16e408783eb06f1 0x1fc49e890309a6) (w 0x1be41ca847f0ade 0x13ac30b43eb8de6 0xfac2428c0589da 0x189c342893d128e)) (q (w 0x301e0dd8bd9158e 0x204439788231751 0x1f04438881f10ca 0xf9443389370f76) (w 0xfac56347bb8b8a 0x2f640dd86270d0a 0x1eee3dd895087d7 0x1eea408cb290e5d))) (q (q (w 0x132427689410e82 0x301c4a183eb090a 0x1bcc37d893d128e 0x1a1403f83e30976) (w 0x2f6456386270df2 0x1b4a1f1c9030376 0x91c43d43eb8cbe 0x2840f647bb9272)) (q (w 0x219e24385069047 0x7b2438c3b70891 0x18aa481c0a115aa 0x96c314462b88da) (w 0xdee12c837a8c53 0xa52147c255051d 0x11ac2aa429584aa 0x1c3631e870c8aab))))) (q (q (q (q (w 0x1262316c25b0c59 0x11ac2ab449988ce 0xb8e12b82e28aaf 0xb9a172c25705c9) (w 0x11a426942e784ae 0xa4e12a829289a7 0xde224dc4670935 0x95c174437984b2)) (q (w 0x1af631d86bc85d3 0x134226ac46909a9 0x11a426b44d188d2 0x19c631c867089af) (w 0x1ae2360c63b0d81 0x18ec35d46b98c76 0x24de12c8a688d77 0xa42534c43d1671))) (q (q (w 0x93c166429184aa 0x123e22f848e859b 0xb3a263c461098d 0x18c432e42cf849e) (w 0x1bf631a86fc8cbb 0x1a7a351c6330d45 0x118c2a1469f8c66 0xb2e12782ca8a87)) (q (w 0x1892143c24d050d 0x504574425384a6 0x2b560488ae68c4b 0xdc2567c245159d) (w 0x17b45c8437184a2 0x2ba612d8af295cf 0x130a579c24f1631 0x1d3c00444c388c2)))) (q (q (q (w 0x1d463a880088e9f 0x223a4c7490011 0x1d34004474b8e96 0xbe3af802e8013) (w 0x99207fc76b01fd 0x1e34132474d8f16 0x1dae3c782648ebf 0x9923c5c79104c9)) (q (w 0x1f6c23842658f26 0x11c63ef84708f1b 0x1de238dc85b0e35 0x217c3b8477990d2) (w 0xbe42f802e8ee3 0x1d9a07fc85f01fd 0x207c3bd4767909e 0x1da63eb87688ef7))) (q (q (w 0x1df23b9c7d70ee5 0x21843f2477d8fae 0x1e4643087968f1f 0x1d223c9c8631049) (w 0x218c3af474990c6 0x1e36431878c8ebf 0x1daa3a5c85d0e95 0x21743ee476b90ba)) (q (w 0x1f5e42288268f2f 0x223edc8451081 0x21143c54009908a 0x11c642284708f17) (w 0x20023b2c8150ec9 0x205440447dd902a 0x1d3e40a874e8fbf 0x1d8a3f0c8150fc1)))))))) (q (q (q (q (q (q (q (w 0x1f243ce47638f92 0x1e8e3e487a28f3b 0x1d423e3c7c90f8d 0x95400e47518f92) (w 0x9ae135801c84ab 0x7212dc25b0039 0x96400e425784ae 0x9a6134801c84b3)) (q (w 0x723e4c8df0039 0x24bc00e47e59246 0x2026495801c9003 0x7240ac8bd0039) (w 0x21e400e481f924e 0x3e0078278803b 0x9e200ac01504f1 0x244413c40198032))) (q (q (w 0x18bc232825284f3 0x2096236862884a7 0x96a316c6370c59 0x26b413c425b88da) (w 0x1f2647587c884f3 0x20023f2c9b10fc9 0x26e44044801937a 0x205646488149013)) (q (w 0x7240fc9b5103d 0x1ec574401d910a 0x21060fe8b80904f 0x1fc242854b09a5) (w 0x251c1f18ac7180a 0x6ec3138685127a 0x2b343fa484597b2 0x216e54c83d6909f)))) (q (q (q (w 0x96242ec18317b5 0x16b242fc015001e 0xfd422248618982 0x155408986f490c7) (w 0x21e627c86d690d3 0x111a45ec4c11705 0xf4c33d48df8faa 0x111c3ab86c887a7)) (q (w 0x248e40681ec9223 0xf5a493c3f707ad 0x24be1fa892b82f6 0x2dca42dc85b0f01) (w 0x15ac37c49ad8ad2 0x2b4c0f649b58dea 0x2c6638c893495d3 0x2ce62c486470e3d))) (q (q (w 0x15bc4d68b19127e 0x2d5c0a64b738ad2 0x186c2c68bd702ba 0x2c6449f415d820a) (w 0x1bdc2ba815d1633 0x251c2428b730e02 0x2c320aecbd9127a 0x2dce36986d90612)) (q (w 0x2c625c0c80d0b59 0x251c242815d0a8e 0xc3435e415d927a 0x100c3a94b918e7e) (w 0x1cc454f85aa97b7 0x301e1ff85cd0306 0x2ab2604c7010fe1 0x2fd2244c48d0912))))) (q (q (q (q (w 0x17345cd448d87ee 0x302e57886c897eb 0x21ec510886b0a2e 0x2fc45e782310e62) (w 0x2f2c5e7cb6b0e52 0x1eea5e5cb6b0452 0x7b439880a1080a 0x204c549878910ca)) (q (w 0x2f3c470817d1736 0x16fc5b581fb0d26 0x204a3ddc5f1117e 0x24e42d58add11be) (w 0x1b5c193845317a6 0x13cc45f87bb129a 0x1ca42df84f90be2 0x1eee5b581fb0982))) (q (q (w 0x1b2445f823f143d 0x2b24566884717ea 0x238405085050fea 0x21ec4a686931796) (w 0x185c28585250a46 0x1eee2608b6b0f76 0x237e57c86230ced 0x21144a587bb02b9)) (q (w 0x21165e184468f77 0x1be250fcbdf117d 0x1d444154bc38c46 0x1d1c3964bcb84a6) (w 0x2f4e3a88802979f 0x5400c800f15c1 0x303629e86f697bf 0x9ec3294c0f86ca)))) (q (q (q (w 0x304e2438c118cae 0x2b1260ac5170d91 0x2ba42824beb97d6 0x2ba260bc0a115d3) (w 0x2f0a60cc0a10a2e 0x2faa5e1c3650a7a 0x5743dd89510bde 0x2fae32f86be8f77)) (q (w 0x306e34984c1180d 0x1b6434883271089 0x16d2422c65f0da6 0x176c30b854d09d6) (w 0x1eec4a08b19183b 0x2aec397415d82ba 0x130e2a084c28f77 0x111260fc4870a05))) (q (q (w 0x2a7c2d44c218faa 0x1cac53d85029847 0x1d7253dc6930982 0x24d23aec6930982) (w 0x574612c94f0e26 0x30a640685a8984f 0xc9c39886910dad 0x308e611872e9857)) (q (w 0x30be1ff8c2d8306 0x16a2618c7f70a11 0x1b96397885d0dca 0x1cfa619ca2b0889) (w 0x307c2c44c358832 0x30de18186c0983f 0x49c2c84c398d1e 0x1a7c3f088429877)))))) (q (q (q (q (q (w 0x2b8261ec2f90d3f 0x1f42c68bd70212 0x30ba61fc5b50b72 0x68c5704c2f8b9a) (w 0x2aec39641a3834e 0x310634986c495c3 0x1ba4370881110b9 0x1d6c42e46e98b9a)) (q (w 0x1c1c5c8873a9887 0x31160ba85ba9723 0x1c1c39d4c478976 0x312e29e858c9893) (w 0xec4626c6fb0e45 0x314637d82aa989f 0x1b962e681830dc9 0x1124629c7570d95))) (q (q (w 0x315e5ad86ca98ab 0x31660be85cd0b51 0x48a62dc39f0e81 0x31760f181df0206) (w 0x317e243853d0b11 0x2b245498a230b4e 0x1a12631c81718c3 0xbc43514c6589da)) (q (w 0x251c5ef46a38cee 0x1ff63fe854297bf 0x1632633c027091d 0x17dc2424c69828a) (w 0x14f42d34c6b8bea 0x1a1425d85a698db 0x31be1f186270a7a 0x5c2638c7d50ff5)))) (q (q (q (w 0xaf45634c738572 0x31de110844498eb 0x155a63cc6930e55 0x31ee2c88589021a) (w 0x19843264c7d8922 0x11ec63e4c7f8922 0x320629e85a898fb 0x1642641c4910c99)) (q (w 0x3ec2a14c858922 0x12bc25686d2990f 0x1b5c25986d49913 0x32360a285909917) (w 0x94c2a187dd1051 0x2ea42d3867701f6 0x1cac4328a9315f2 0xd6c22489388fbb))) (q (q (w 0x321c2d34c8f864e 0x319c2814c879752 0x323c43d4c678a0a 0x142c30485150dae) (w 0x203c3ea87f718ce 0x1f9c3ff8c871026 0x1f7434b878d08e2 0x11c6260893b128a)) (q (w 0x295a304c3270891 0xd6c36c4945892e 0x9c07d8bca990f 0x16ac2d3867700c2) (w 0x11bc6334bcb8a0a 0x1d243ff87e70a86 0x18401380fb0012 0x140c28285ab0b4e))))) (q (q (q (q (w 0x182c40b8ac91526 0x9e31386848013 0x11be38285470de5 0x140c03280250ea1) (w 0x133c2dd4c8f8a0e 0xf8a649c19d1923 0x251c49e84850a96 0x1a9c2648684992b)) (q (w 0x326620d8014992f 0x141c2818065098d 0x52c0a38b8c9937 0x42474b0b9616) (w 0x30fe2a68c3e971b 0x20ca64ec35b08b5 0x132464a4c9f8ea6 0x32862488588992b))) (q (q (w 0xbfc1714ca387c6 0x329e0ce8b42994b 0x1b02654c4bb0a09 0x1a3c0dd830308f2) (w 0x1bd2655c627004e 0x12bc3274cad8df6 0xf843a04caf8caa 0x9c2768c0087c3)) (q (w 0x125c2c84cb18c4e 0x322664485889967 0x322265ac7b503d5 0x4c2aa4c898d4a) (w 0x14a46134cb789a6 0x12b463d4cb98c2e 0x19845b94cbb88f6 0x12ec2dd4cbd88f2)))) (q (q (q (w 0x1e045668c58997f 0x32b63118cac9983 0x5c40b981010249 0x30a661481ea9987) (w 0x2d4a42cc75310b1 0xc9c57f4cc588f6 0x179c2f1848495ff 0x1a3c27c8c36998f)) (q (w 0x1bec3904c378d0a 0x2aec222872f0762 0x183c41088190faa 0xb32422c8450a16) (w 0x32ca664c76b0f3e 0x197c4224ccb8296 0x326c3f58914908b 0x183c53a87308fd7))) (q (q (w 0xa3a64dc5d707fe 0x1ac439d4ccd8086 0x193c666864c999f 0x144c5f5894c999b) (w 0x1122668c9470a16 0x2fcc6664cd38762 0x335e335848499ab 0x334a641c6651905)) (q (w 0x15bc5a94cd38faa 0x336e32f87f119b3 0x337623d866b16a5 0x111266fc6a70da5) (w 0x33861fb872f189e 0x307e25d85af183d 0x1d02671c2af17bd 0x1c9a672c6ad15ee))))))) (q (q (q (q (q (q (w 0x197c66a4ce78792 0x33ae1fb844499d3 0x16e2676c8310cb9 0xfdc2234cef8332) (w 0x33ce154828e99e3 0x33d62c88651007e 0x33e62488cf78e4e 0xf825d7c4c9175d)) (q (w 0x2d4a1f0cb710d56 0x2b7a5b8c47b0966 0x195c3264cfb8142 0x1cac5ad86c499fb) (w 0x206455d881b15e2 0x34061cf870c99ff 0x340e35684270e81 0x19b436a82af0e4d))) (q (q (w 0xbf41ae4d058d4a 0x309e23d8c269a0f 0x24e2246c48d0d95 0x33fc3074bad975a) (w 0x109c5ef4d098d26 0x1adc3a04d0b884a 0x16fc2e68a1e9a1b 0x130e29f84c2943f)) (q (w 0x1cfa552c3f71549 0x16fc2e388bf1a16 0x337e5b38cde9a1f 0x141436580c30c1d) (w 0x13ac3fb8af11032 0x30044078acd09e2 0x6ec63785130976 0x197c332894d1956)))) (q (q (q (w 0x17142d0893d0c4e 0x1622061c65712a2 0xf8e1f18c01895e 0x30e61280c317b1) (w 0x3352582cb050e5d 0x34464a48c6f8c4e 0x30c689c9350e2e 0x15341f140c3984a)) (q (w 0x199464a8caa87c7 0x24fc38a89490cbe 0x328c5ec4c9587c6 0x154c37c4ca38a9a) (w 0x24fc38a8d109957 0x30c4a08c951946 0x2b12061cc251286 0x24f433281bb1962))) (q (q (w 0x1bfc2d0871f17b2 0x328e5238ac4992b 0x6ee4a3893d0376 0x1c7c1f18665178d) (w 0x1bfc64a89410376 0x1c82061cc250186 0x1834381882119a6 0xd4c1ac822117be)) (q (w 0x321c36c8939064e 0x144c28a894d10f6 0x240449d80090a16 0x28ba0ddcc250dba) (w 0xd4c36d43e387ee 0xfdc4224a2f8d6a 0x3256186873e978f 0x1b14669cc61108d))))) (q (q (q (q (w 0x171426085130d26 0x253432f8bd89a23 0x195c4a58d111a2b 0x34662ff860e9a2f) (w 0x2a4c68dc55b0b4d 0x190430588650fba 0x344453d8cff0e56 0x171426085130d26)) (q (w 0x1ad45ef4d118aee 0x227c5b986d30796 0x24ec00481bb0a16 0x130461286dd1202) (w 0x264a885c51296 0x166c3ee869108e1 0x130461286dd0b3a 0x2bfc33b41bb8b8a))) (q (q (w 0x205c3ea8af90892 0x28bc43d44719042 0x183c285851516e6 0x31a4470820f08e2) (w 0x2f7c49c86230dd6 0x227c1e583c9199a 0x13044a480090376 0xec438185770b8a)) (q (w 0x1bec688894d0e4e 0x252c4a88d170e3e 0x2c645ea8c250dba 0x108410d89388013) (w 0xe5c6858bdf117e 0x211c46f89ac8377 0x1a4427c86c5090a 0x183c0dd873f0e7a)))) (q (q (q (w 0x1c5c4a4866518c6 0x251c49e8513126a 0x195c15b87230982 0x6ee61286ff0e3e) (w 0x3452238c3ef1841 0x1bfc38f894b0376 0x343c58c8c250012 0x309400486ff056e)) (q (w 0x7aa004c0c31286 0x13bc2da41bb825a 0x1f6412947dd89f2 0x237e0ce81da8fb3) (w 0x31424a4ca811075 0x191c4a686f30d26 0x12bc5e88cd10cbe 0x25444a5893d0cae))) (q (q (w 0x2382517c5890b7e 0x6740d188bf0406 0x21945648c1f1686 0x1bec307872b1616) (w 0x30fc2df871f19fe 0x144c2a6858d17ae 0x12120d1c9510d26 0x2f642488beb09e6)) (q (w 0x68c4a6871f0e02 0x30fc2a68589145e 0x2c644a58947127a 0x300452341a3984a) (w 0x251c49e8c3f0a9a 0x68c37f871f1632 0x309406180091282 0x144c62040099286)))))) (q (q (q (q (q (w 0x1c0c1b986f68187 0x238604580de8347 0x1b4c36c86a919c5 0x1cf420c85fa9287) (w 0x1cf2517c6ff158a 0x21a43794aff8d66 0x2c2e3328bd890d3 0x2f56612800902ba)) (q (w 0x2f64600c6271905 0x344c6124bd982ba 0x2a4c57c8bca9883 0x1cac32088651592) (w 0x1a4c2608a7b0556 0x240449d8c411296 0x1c7c37d89510dba 0x24064a08c2517aa))) (q (q (w 0x24e649c8add1609 0x1be253dcbd91631 0x12442de86291522 0x30fc50d8c1f17ae) (w 0x2c12314c93d0a9a 0x18a458c4a9183f6 0x1a4c39588651592 0x1bec4a88a7b1296)) (q (w 0x30940ae8bd50e3e 0x24e2314c0091202 0x187c0fd823d048e 0x18a4285851710f6) (w 0xec438f86fb12a2 0x18a60048bd50e4e 0x21ee0fd823f1759 0x1c9c381894316e5)))) (q (q (q (w 0x25345b3866b0e3e 0x309c4a3893d0c52 0x24612815d08f2 0x30945a6815c8c53) (w 0x14ac43d49018012 0x310243dc6170c36 0x24e631485bf1202 0x8fc3e88a211815)) (q (w 0x185c30d887b0a56 0xec449c894b0d26 0x16fc50f89010e4e 0x240ae85cd117e) (w 0x18a44a88941184a 0x21ec61f8b1890f7 0x18a42df8cb9129a 0x1c7a314c009184a))) (q (q (w 0x30940ae86ff1616 0x532004c6290012 0xffc37246298016 0x21ee18182e28dcb) (w 0x1c8a45fc2990ed9 0x1ab439e49018e16 0x24f65c884849273 0x12124a1c4b30e3d)) (q (w 0x16ea4a3ca471892 0x11ec2fd494b998e 0xce419e8752929b 0x287e09d81ee92a3) (w 0x1bf253dc37f06e1 0x1bf242bc7e110ae 0x158442b485990b2 0x151c5f2438d871a))))) (q (q (q (q (w 0x1cc41c6872a95bb 0x2c2e27786d2871b 0x31ba58cc5510b19 0xabc36c4b918cbe) (w 0x2f2e1c88378975b 0x7c2585cb0b16e5 0x2f560c685ab101a 0x1c7a5ecc4ed16a1)) (q (w 0xd9437a4c1f8cca 0x1b142ff8610984b 0x30fe2a98cee984f 0x310633383cb0e4d) (w 0x7e2624c2a7051d 0x2a5c1ec4c518322 0x32e6384872298c7 0x1212668c12d1705))) (q (q (w 0x11443934ce38ade 0x343e4918bf49a17 0x1b2a688c3c70e4d 0x34565788d138a26) (w 0x95268bc1830b51 0x2a9268ec03f021a 0x3cc08c4aa58b8a 0xbd40ab8563070e)) (q (w 0x7040df85a9053e 0x1df45498445088e 0xfd441088170faa 0x4660c8890681e7) (w 0x259a0abc68b12cd 0x219c2c843878d26 0x2a14678477d9592 0x189c34748678b8a)))) (q (q (q (w 0x34861ff87309a3f 0x462691c4c10b55 0x1d5c5a241198326 0x349e260895c9a4b) (w 0x34a60c281890ea1 0x1cba695c4010889 0x34b620084450712 0x34be194832d0e99)) (q (w 0x34c61fb8b2719e1 0x34ce0c3818b0e9d 0x34d62f885ed0909 0x34de1f883b90889) (w 0x99259bc5f5166d 0x241a69cc329065a 0x34ee4b18019002a 0x34ea69ec5c71755))) (q (q (w 0x188c67e4d3b801e 0x88c198886699fb 0x16ec08885b49a7f 0x350e260867c9a83) (w 0x35163068a950b4d 0x34ea6a3cacb0a09 0x107c20d8d3b92c6 0x77c08181e29a93)) (q (w 0xae425b80308207 0xc243a04d4b81d2 0xab41494d4d860a 0x9c3138c389a9f) (w 0x241c5308caa9873 0x1c0c37a4cab92b2 0x60c57d4d5186e6 0xefc1e28d3a9aa7))))))))) (q (q (q (q (q (q (q (q (w 0x355e0be81ec9aab 0x2cf26acc2191175 0x356e1ff8afb1652 0x1c7a6aeca470b71) (w 0x34742c84cd999b2 0x1ebc18c4d1d8b12 0x2d141628a4c8f5f 0x357e2758532949b)) (q (w 0x2472593cb27088d 0x42c12c4d618296 0x35961ca83789ac7 0x1cb26b3c6f90de6) (w 0x153437c4d698d32 0x1bcc1ca86f89ad7 0xbbc58b4d6d8a9a 0x35b41bc86f89adf))) (q (q (w 0x34946784d718a9a 0x13542db4d25867e 0x52c0a489189ae7 0x1954156828e9aeb) (w 0x8844554d778c9a 0xfd410b84469af3 0x2c8e0d38b229af7 0xf526bec4911aed)) (q (w 0x21ec34247bd8f7a 0x20dc33d487b8d1e 0x22a40a4889c906f 0x360624884849aff) (w 0x9fe142827f162d 0xa165a285ff0c25 0x1cfc39e84f90bf5 0x360e19a887e8c27)))) (q (q (q (w 0x195c37d8bcf0d8d 0x21c25e7c7270e46 0x291418a48718666 0x361e25785909b0b) (w 0xadc1cb84570799 0x1cdc68044578e46 0x362e1988cf09b13 0x53e0058013029d)) (q (w 0xf526c6c65f0c9d 0x1b4a6c7c36707f6 0x105c39e4d918cd6 0xe3c31c885f0d5a) (w 0x1c8c15b871f126e 0x1bd4379846b0226 0x13bc3474d938dfe 0x145c4814d958d0e))) (q (q (w 0x28c05688769b2f 0x366e28b86ca9b33 0x222a613c513184d 0x351c3084d9d8a2e) (w 0xccc56f4d478a26 0x239c10688809b3f 0x4b456f4da19322 0x369635486869b47)) (q (w 0x369e4ae87191385 0x134c00584991aed 0x121456e854b086a 0x1a3c6ca8da516c2) (w 0xe3c42f893705ae 0x1c7c31c82b70e46 0x1bd4379846b0226 0x122e2458be29b53))))) (q (q (q (q (w 0x23b447d88f711e2 0x3a452f8da097c7 0x49c56f4dab83f6 0x366405d8a69008a) (w 0x287c4e740458762 0x28a457886c712d2 0x36b622487cb0fa2 0xccc4e787151411)) (q (w 0x11407180971b5a 0x36ac14880090762 0x26342458990808b 0x2f8c022899b132e) (w 0x10d4217861704b2 0x21a42d784cf086e 0x1bcc089893708d6 0x11634884bb0dea))) (q (q (w 0x266c4c88a211a25 0xa445348ade8523 0x36ac0f7878515e2 0x122e38b88f68523) (w 0x36641488a6991c6 0x58c30f80e90012 0x10bc6c383cd024e 0x195c1d88437086a)) (q (w 0x12cc02284b3096e 0x11ec33284af096e 0x1a1c18783091b52 0xb5c6d286570d1e) (w 0x1c8c1c7885f126e 0x44c38f8639056e 0x11637a86f308d6 0x239a148c5130a09)))) (q (q (q (w 0x3c4004be3815a 0x242a6d2ca01002a 0x36a64be8015001e 0x205a6d5c84f0a09) (w 0x646d4477d8efa 0x16c42b485569b53 0x3c00a87c88b63 0x1fcc2824dad91ea)) (q (w 0x23d400c8dac9b5f 0x5400c890e9b5b 0x2c326d8c995001e 0x1b5436c8db389ea) (w 0x6840d2890e9b6b 0x69665784988343 0x193a6dbc6270ca9 0x15a42aa4db98c4e))) (q (q (w 0x16f45a584d49b77 0x36fe028816c9b7b 0x236a64acc950e75 0x18426e0c5c50b8e) (w 0x11fc2994dc38a26 0x371e5b386d89b8b 0x1b526e4cac90a09 0x13042814dcb8d4a)) (q (w 0x373e26085049b9b 0x169c2438c31101d 0xf041e3800e9863 0x23342eb89e29ba3) (w 0x2dac3004dc19b82 0x1bfc39e4dd38c36 0x1f0e55d87c29bab 0x30326ebc4f90d79)))))) (q (q (q (q (q (w 0x11ec3004c0d8df6 0x370457a4dd988f2 0x370634988f895eb 0x375e39e8dd70e7d) (w 0x376e2c68bd70299 0x3776292852b0909 0x13d425986cd0a61 0x37861818dac9bbf)) (q (w 0x13cc5518a470bf5 0x16ea6f1c56f18d6 0x142c30f4de5833a 0x11ec6e24de783f6) (w 0x14dc23c85389b8b 0x14e638c88e28a6f 0x1bd26f4c9ad0c2d 0x5b26f5c39b071e))) (q (q (w 0x91c30f4ded80aa 0x11cc5b38cbc9bdf 0x8c0254cbd88f6 0x32430885070956) (w 0x316c42640238a2a 0x378c3a0404b8d4a 0x197c36a484d8e7a 0x378e323858898b7)) (q (w 0x1cf26f8c07d0359 0x1b6a6f9c7090826 0x2d9c30b46db855e 0x23f438988e29beb) (w 0x37e61e387209bef 0x12126fdc4c111dd 0x197c47b4dfd8a5a 0x38060cf85b89bff)))) (q (q (q (w 0x155c63d800d0935 0x3816212873e9c07 0xf62703c6270089 0x28ec521831700c2) (w 0xb1433c4e09858a 0x38362e288ee9c17 0xa241bc801310f5 0x1be43818bc91b5a)) (q (w 0x383e31388eb0de6 0x1552708c6670c9d 0x1f22709c499001a 0x384a70ac4970aa2) (w 0x1f22709c4850992 0x32de65b8553099e 0xc0c70bcbf31b59 0x125465b80270d1e))) (q (q (w 0x1c0c380862708f2 0x9c3338de0892b 0x121470984e91b2a 0x23d44758e15092a) (w 0x125638187010c4e 0x199c32780431c1d 0x189c01383031b5a 0xa245e482e29bc3)) (q (w 0x36b4333864f0086 0x1fea707c62711d6 0x78451188bb1886 0x185c087810511e2) (w 0x7861b284870f92 0x23940f0800d06f1 0x23ec70782ff05ae 0x13bc27888ef07d6))))) (q (q (q (q (w 0x12ec26484eb09da 0x23ac2428d951bc2 0x1be4381870111ea 0x124455941e18c4e) (w 0x78647f849503c2 0x11224ac11306f1 0x364a0f0c62703c2 0x10d466a44f18c4e)) (q (w 0x365424286651887 0x1c0438183791792 0x2c31388f511d6 0x11427881e10026) (w 0x124465b4bc98c4e 0x23ac3478d95090a 0x13c40f0800b11ea 0x189c5e489b50df2))) (q (q (w 0x32dc16c8e16996f 0x7845e486f50e06 0x35da0f0c62709e2 0x784313800b05be) (w 0x44c14687c885b3 0x354437986f505c6 0xc0c6d68bc98e06 0x28e43138655055a)) (q (w 0x2f2265bc2d903c2 0x784313865504e6 0x346bb4bc985b2 0xb4c2b585551bc3) (w 0x28e41568bc91b5a 0x347431381e10caa 0x26d433284850992 0x23d447584950dea)))) (q (q (q (w 0xb5c65b802705b2 0x19541568bc91b5a 0xb660f08a390c4e 0x1be265bcde106f1) (w 0xb4c16b8cb705b2 0x19541568bc91b5a 0xb660f08a390c4e 0x199424287010089)) (q (w 0xb646ca81e11472 0x78647588f50c4e 0x338a16cc07d0369 0x187c5b5861b0966) (w 0x1bbc089837a9793 0x11fc29a437b872a 0x13045094cb788f6 0x16242578bd099c7))) (q (q (w 0x17ac35e87429bc3 0x12d402c474388fe 0x163e24d858e9c1f 0x384e20f841b1b59) (w 0x38561ab83511b59 0x37fe47187171bfd 0x1634379810b1ac9 0x36b26b2c9b50a8e)) (q (w 0x23f270bc3c70782 0x386e47b8e1983c2 0x6ea70ec66d1b69 0x12bc39341bb83fa) (w 0x1c1434e1f8b12 0x20b441787910f1a 0x1e318829d0cba 0x23c2416c4b100b1))))))) (q (q (q (q (q (q (w 0x297e52f88770446 0x38861ab83511a75 0x25a2711c0ad1269 0x1c544b24e258a26) (w 0x38a615e868a9c4f 0xc5c15e82c502ad 0x13d43658853156a 0x24d4711850b09d6)) (q (w 0x34ec1a7853a9c57 0x12142b7870b0c36 0x12cc36889691c56 0x114c193896312b2) (w 0x254c21988e30862 0xacc32b8723085e 0x214a29dc44f0e4e 0x2304365817b1496))) (q (q (w 0x21f40f1820d0a42 0x34ec1a7830716f6 0xc9c2b7870b0ae6 0x5ec0ef88c09497) (w 0x214c3c481ed02ea 0x83429083070d96 0xc9c5bd887d06c2 0x1c3c4b54e2b92d2)) (q (w 0x259469d87031c5b 0x346668c86ca9c5f 0x38ac10685210b7e 0x38bc715c34f10fa) (w 0x25a452584850cca 0x1134193896312b2 0x254c21988e30862 0xacc32b8723085e)))) (q (q (q (w 0x187c4af844f0e4e 0x1212525c4530a76 0x292c710866b0e16 0x1c9c391896312b2) (w 0x38b44b24a4b889e 0x38b6710865f0e06 0x25744608cc703b9 0x7b452c817502f6)) (q (w 0x1134056896312b2 0xe845258479126a 0x254c227872308a6 0x10c421988e3085e) (w 0x38c668a87849c5f 0x5d4719c0ad03e1 0x2340b781d9024e 0x80c10488c11142))) (q (q (w 0xe841b08e311c5e 0x195c226832704e6 0x38b44b482b31496 0x114c29d861f12be) (w 0x238c22787230e4e 0x292e21889350866 0x25a45258e2b1a75 0x14ec30f895f1c5a)) (q (w 0x1c8c39386570566 0x11342278453064e 0x254c21988e30862 0xd5469d444d885e) (w 0x177c30d453b869e 0x13ac27a868a9497 0x38b608f81729c57 0x351a717c0ad03dd))))) (q (q (q (q (w 0x186c4af4d47815a 0x10cc718c8e3041a 0x1c8c2b7861a9c6b 0xfd410d8a869c6f) (w 0xe5c0fa81d8950f 0x38e608f8e2d02da 0x38ee09f8143120d 0x13f404684290e81)) (q (w 0x18b6236862c9c7b 0x16c26c4c56f1b11 0x297c6d045b18222 0x2f662358bd894bf) (w 0x217a2f0c7050bc1 0x18dc413485f8032 0x337623e8cdc904f 0x1ff25c5caa91715))) (q (q (w 0x18d442b47fd88c6 0x2f2631c8bc890af 0x38e26d0c26d1c39 0x93413f4e1d844a) (w 0x23e0478e3c84ff 0x2f25a7c593169d 0x134a05dc0bb0016 0x2f6342868700fe)) (q (w 0x1ba242fc27910bd 0x17941f046e987fe 0x23e27d808e87c3 0x236a079c18301e5) (w 0x36a271cc9f10406 0x340d64da992fa 0x4442c641ad8016 0x38fe1a68dc69c7b)))) (q (q (q (w 0x1262720c4051609 0x2f0651c86271782 0x10e021864b1a9d 0x134a6a7c515112d) (w 0x18ec05e4e4389d6 0x18e431d86d49c8b 0x206455d8b3c9c8f 0x392e10a88c49c93)) (q (w 0x3936478824710ed 0x1a1c342807f05c5 0x1fc17e82e29c9f 0x1972728cac7004e) (w 0x36543604c9f993e 0x10a439f4e538d0e 0x6960d286549cab 0x316472bca9f0e5d))) (q (q (w 0x396e25b805a9cb3 0x19f227ec4fd0129 0x2a4c5fa48399072 0x6412d4e5d90ca) (w 0x397e31b800f002a 0x1c32730c01904a9 0x145c44a470d8ad6 0x39962a686f29cc7)) (q (w 0x1d42733c54d17ad 0x2ec2734c17902ee 0x2a045d84e499c92 0x39b609587509cd7) (w 0x2ff2737c19f0b75 0x2f743914e71899e 0x2cf43a38b449ce7 0x39de32b8d9a9ceb)))))) (q (q (q (q (q (w 0x1c9a73cc7070e45 0xc243434e7b8966 0xcd443b4e7d9ca6 0x3a0608487c89cff) (w 0x1cba741c8471689 0x23e2606c5a9181a 0x1c9a742c8fd03c2 0x397a743c3c70cce)) (q (w 0x1c846fc8e898782 0x1ec03f8b429bf3 0x3a2e1e6872280ff 0x35fe2bb814b1afd) (w 0x22bc00a80191139 0x207a746c8af001e 0x27e400c8015001e 0xc5c52284429d1f))) (q (q (w 0x640078256948b 0x1c8439a86d49d23 0x3a5633687269d27 0xc440e680d90125) (w 0x1acc17486d70e82 0x11a423a827910f6 0x213436b4093802e 0x18ac04984850d62)) (q (w 0x24e37f87090e0e 0x3663f28717120d 0x121400880170036 0x24c39e86b11cf2) (w 0x2bbc393866b0cbe 0x3a54218845b085e 0x1cf436787208127 0x1b3e0bd88cc839b)))) (q (q (q (w 0x297274bc1ed14b2 0x24a41bc2c5106e 0x197c66641cd839a 0x3a6e389844c9d33) (w 0x1bfc38480191b4a 0xd4474a81cd0c7a 0x10c45ef40938126 0x2b0c3898da4839b)) (q (w 0x2f7e00c8e5f10be 0x24c20e842115de 0x24c20e84211a76 0xb140bd88d49b4b) (w 0x1e0454c83d507ae 0x1bfc3904e9d9d2e 0x2cb61628b2c9d3f 0x1b3a750c4c113a9))) (q (q (w 0x19b474946cf831a 0x24e0498da506ae 0x20026d2caa30c35 0x2f7c69d4e938e26) (w 0xf1c1e0863b0d66 0x1c5c3f24bdf8126 0x24c1e083c71a76 0xf1c38b8d3a9d47)) (q (w 0x3c4fa80930782 0x24c1e383c11d46 0x5438b89f49d47 0xf041e38d3b1d46) (w 0x115436a4ea38126 0x2f7c75180190c72 0x1cf404983c1078e 0x2f7c75180190c7a))))) (q (q (q (q (w 0x3a6404983c70782 0xf041e38e5f0626 0xf1c1e081cd0126 0x2d445eb41cd8126) (w 0x1c7457f43c78022 0x10841a880930daa 0x282a049cbdf039a 0x4b445441cd8e2e)) (q (w 0xb144b344558276 0x3c48e473d92a6 0x22ea505c0150032 0x230a57fc183031a) (w 0x4bc4ad4b5182fa 0x222a5efc4551142 0x2962751c2050412 0x282a752c31714a6))) (q (q (w 0x3c3f249e793ce 0x282e4fa80150032 0x1412753c28315c9 0x286a545c3171516) (w 0x12b450d4ea9895e 0x286c3238de09d57 0x2c947548485135a 0x3ab62a685b91696)) (q (w 0x29065d880ad1481 0x111a757c17b0375 0x81c2224eb18666 0xa7432e4eb3876e) (w 0xf0c0a6429d8c86 0x2b9275ac0130016 0x1a445634eb7815a 0x76404685f89d73)))) (q (q (q (w 0x27c56f4ebb83ba 0x17a439f4ebd8662 0x3afe4e989c31196 0x3b06389871913a1) (w 0x2f263918bc90e4d 0x18e438f4ec3845a 0x28844cd4ec58c7a 0xabc1af4a219676)) (q (w 0x3b263498e0a9d8f 0xd7a765c01306f1 0x3b3607280e10562 0x396620285cd1cb1) (w 0x187a767c10b0b19 0x318c2d54ed1845a 0xc3c18480e498c7 0x31407288869da7))) (q (q (w 0x7b2062c1fb0a16 0x2f6a76ac18d013e 0x144c5a24bdb8802 0x173c1c488569daf) (w 0x2cf439684450ba6 0x173c3f143898d26 0x1bec6124ed98ba6 0x3b6e267868e984b)) (q (w 0x20aa3dec7bd0629 0x12b42744edd92a2 0x14743ec4edf8c9a 0x2d142e985cf0dbe) (w 0x2aec5788b3d0e5a 0x1b7e22387cd0fa2 0x147436284a90c21 0x1f445788ed68fb3)))))))) (q (q (q (q (q (q (q (w 0x1b7e34986de9daf 0x31276bced7088d 0x2140ec40c5812e 0x3b0431389ca9dc3) (w 0x66c12d4ee38e2e 0x31d63488c749dcb 0x232a350c4e50d41 0x17142eb89c3187e)) (q (w 0x17143074ee78b7e 0x1d443f4848e9dd3 0x3bb61538ccc9dd7 0x2be41ec8c470cf9) (w 0x6243a24c479486 0x3bbe32f87208313 0x27344ad8ee30de9 0x38461448e109de3))) (q (q (w 0x1c5c4e54ef38c4e 0x1c0c3c38ef31deb 0x2734169895b1de2 0x111a169c95b1d82) (w 0x36d258dc7311636 0x273c56b8c5b0606 0x1fc44e74ef18c7e 0x21943ec83889def)) (q (w 0x2be43ea8a81108e 0x1a4c33c883d1076 0xaf44d0820f1dee 0x3be618f8ef08713) (w 0x16fc46582390c35 0xf6459e88a902f6 0x1f543ad88651d66 0x1a4c33c883d15f2)))) (q (q (q (w 0x20941c489c51df2 0x1ca44ad86f50c46 0xaf4476898d07ee 0x1b744ba82d30ce6) (w 0xd241a287868713 0x3bc64e78ef11df3 0xe8c1298edd0f61 0x2be41ea8d8f0cf2)) (q (w 0x21bc43287d50eb6 0x272c77886930e5a 0xe2437d87170e06 0x1ca44ad8913138e) (w 0x19cc15e898d07ee 0x3b0436e897505a6 0x31428442d392b6 0x121c1d884450a06))) (q (q (w 0x28e439387d51592 0x21bc432830f0612 0x121439687870cca 0x1bec38186910976) (w 0x1a1c34789b51de6 0x3b8c4e580451b2a 0x256c4d189c90e2e 0x3164e6898d07ee)) (q (w 0x3141c4cec112b5 0x186c2f68ddc818b 0x221c4658edd8c3e 0x3bee77a895a9de3) (w 0x1a4439686fb0fe1 0x1a4477c8c5a9dfb 0x1fc437d87030e5a 0x30c5ad872c9df3))))) (q (q (q (q (w 0x2d6e77c89cf0d26 0x1f343e88abb15e2 0x3bfe4e2820f088a 0x1e1c780c7030fe1) (w 0x30246e38349068a 0x3c0e4d189c90cbe 0x2aec59e85bf0c2d 0x187a782c4450f9a)) (q (w 0xfdc7828f0783f6 0x2bc45a086c49e0b 0x1a4c1fb84450fa2 0x8047784b418a16) (w 0x3c145a081fb0416 0x12125a0c9a31392 0x188407485f100aa 0x232c3c38ddd0116))) (q (q (w 0x8041938c41110e 0x1ec445481fb0416 0x21bc3ea8eb3088a 0x1bec38087030e5a) (w 0x3c0c4e786931682 0x256c4d189c91dfe 0x1c9a310c8ed07ee 0x327c5dc4b418cbe)) (q (w 0x2a0422387d90672 0x21ac43687d515e2 0x1c8c37d872d10de 0x83c5a089cf0d26) (w 0xfdc48989c7138a 0xecc1da83b10c7e 0x221c6ee8bcc9dff 0x2b5c3498bcf067e)))) (q (q (q (w 0x3bfc39187270e02 0x18841d883b71152 0x268c4e48efb0c7e 0x23b44c683f712b6) (w 0x256c1698ec1018a 0x3bc44e240c592ea 0x7ec107820b0402 0x366a169c9a31392)) (q (w 0x26d42aa4621867e 0x10e40624ef18df2 0x14f437d8c22818b 0x156c25288569847) (w 0x183c306836709b6 0xf5c5d485a90e5e 0x2a645668abb102e 0x3bfe2e287811452))) (q (q (w 0x3032781cc0916cd 0x186a606cabb159a 0x232c2ef8f05847e 0x205c5d84f0982f6) (w 0x12942b388569e17 0x183c0df872f09c2 0x3c362eb860d0e62 0xf64787ca9b03e1)) (q (w 0x63478489c29e23 0x1c0c1e087229e13 0x3ba62908ee89e27 0x542062c4310189) (w 0xe3c0b78e2d0066 0x2c5a1c7c3750726 0x4cc1da83b3066e 0x1f2c0f58445088e)))))) (q (q (q (q (q (w 0x290c04d80990eb2 0xfdc1eb8b850f82 0x63452589c28133 0x268476e88870132) (w 0x268c48989c9138e 0xe4e6ee861e8137 0x2e164e68ee31cf9 0x272c3948b5b1df2)) (q (w 0x256c4e28ef98e2e 0x1f4457887cd1576 0x3c560fd8327088e 0x9bc1398eef06c5) (w 0xde449b837b1396 0x8f461f85b90e2e 0x270c4658f150bbe 0x5d40c6817b057a))) (q (q (w 0x1f2c52183d707aa 0xd944ad8327088e 0x23b44c683f7018a 0x3bba1b1c1fb12ea) (w 0x3b9c2dc893706f6 0x3c564ba8bc70b7e 0x183c1bd8ee71acd 0x27345408ee3008a)) (q (w 0x14842238d250fa6 0x272c78a89cf067e 0x5d40c689c30e2e 0x8d44e288870132) (w 0x244c4e389a10472 0xfdc062836512b6 0xc9204cc1fb12ea 0x25c13d837b857a)))) (q (q (q (w 0x290c0f783af07aa 0x3acc3e58a290f66 0x256c4548bdf076e 0x16fc6fa452187ee) (w 0x1bec38089cf0e5e 0x90c4438723067e 0xec41d98f0d138a 0x1f2c4328445088e)) (q (w 0x1f04521877b1502 0x264465817b07ae 0x26840fd83630a42 0xd944ad89a31392) (w 0x23b44c683f7018a 0x256a04cc9750dba 0x2bc43e68abb1df2 0x290c1ea82bd0fa2))) (q (q (w 0xfdc19384470f96 0xd8e4ba80c506ca 0x232c1b18a4b1389 0xf5c0c6817b1386) (w 0xc9c22387cb1486 0x25d41fb80c506ca 0x1ece604848486c7 0x1b2415e8eb91399)) (q (w 0x2aec57883d516b6 0x1f2c3e687d11486 0x2d6e28983f7088e 0x111275cc0ab0e89) (w 0x3be651987cb074e 0x6341eb8eff1486 0xe3c1bc4eff87ee 0x3b9e4ba8bc71dce))))) (q (q (q (q (w 0x1c5c4e5833f16b5 0x25d44ad80c506ca 0x5b402a8cc696b7 0xde40858105187e) (w 0x221c4d189c9071e 0x1b7477f89c316b6 0x256c062836511da 0x273a082c9a112ea)) (q (w 0x1c5c4e581051dce 0x263404c80c512b6 0x26e04d88ec820b 0x1f0452187591df1) (w 0x23b44e1818d07ae 0x21946968f0c871f 0x290c3bd8a810f96 0x5ec2eb83d70f82))) (q (q (w 0xd944d081051196 0x23b44c683f7018a 0x2f72082c9750dba 0xec430d87230b7e) (w 0x290c3e58865088a 0x26c465817b07ae 0xd944ad8105138a 0x23b44c683f7018a)) (q (w 0x2634169809912ea 0xd8c290409b91da 0x26404d88a9040e 0x2634062836512ea) (w 0x10e44ad8ec111da 0x942528aac8133 0x138c02f856701da 0x7ac306860f0e5e)))) (q (q (q (w 0x21940e081bf03da 0x290c3bd87591502 0x5ec2eb83d70f82 0x171465a402587fe) (w 0x10c404c409b831a 0x109421387868133 0x3b637f873e818b 0x291a082c80d1735)) (q (w 0x15407343639916 0x19fc33b89cc8a43 0x2d6e34886230976 0x5d40c685bb1385) (w 0x290c1d583d697bb 0x2be45ad8bdd03d6 0xfbc22287cb1452 0x256c37f86f50e76))) (q (q (w 0x2afa61fc8ed131a 0x5b261fcc3f0762 0x15c37b8555021a 0x31ac39b81cf03aa) (w 0x31461f85e90bea 0x28ca02bc9a31392 0x30fe40987890756 0x3b9e2d4853d14e1)) (q (w 0x6344ad838f187e 0xe3e4c688ed1386 0x1c5c38f86651395 0x1ccc6ea4ef992b6) (w 0x15c0768c6b1df2 0x274c4ba89a31392 0x2d6c39d40578132 0x7ac5ee86ff0dea))))))) (q (q (q (q (q (q (w 0x2d6e3e58a2915f2 0x2d6c75983ef01d9 0x23b44ad88a917be 0x2d6e4ba809913a6) (w 0x28cc3c08acd1dcd 0x16fc2f489c3031a 0x25d402b8bdf16b6 0x2644e988ed131a)) (q (w 0x2d6e2e38d1680af 0xc3421483970e45 0x2644e980ed0e76 0x2f7439a8ac497bb) (w 0x15c04c89d301da 0x158c2718aac97bb 0x1834099813700be 0x7b40e081bf0c1e))) (q (q (w 0x28a43bc8a811746 0x5ec3e587cd0fa6 0x11141d8872289c7 0xe3c523849d09c6) (w 0x27244e389a1138a 0x23b44ad89a31226 0xe3e2df898d07ea 0x204c3ad8c3f07ad)) (q (w 0xe3c2ee89c31a2e 0xfd44ad86f70a7a 0x16fc476817b131a 0x2644e98bdd0dfe) (w 0x15e4ba80571196 0xe221c7c3cb1d29 0xe5439f44e380ae 0xadc06243958722)))) (q (q (q (w 0x274c1c486ff0e7e 0xc345aa40c58132 0xe2437f8ac50e7e 0x26427189d3018a) (w 0xdb402b89d0818b 0x15e4ad897506ca 0x138e0bd885b1d5d 0x158e2ad84db1559)) (q (w 0x183c099813700ca 0x29645f485a90c1a 0x1d645fd8a811466 0x27140c683d70f82) (w 0x31ac2f989c3093a 0x27244e389a10bd2 0x16fc47689a31226 0x2ab60bd8b1090b7))) (q (q (w 0x4cc09b805f0e89 0x1d340bd8ba303da 0x1dec3ac81c105ea 0xed41d983d70f82) (w 0x271c4d08447088a 0x16fc4c6895b1226 0x19ac6e3405f82f6 0x232c556805e85eb)) (q (w 0x17e476895b10b6 0x4cc09b80630ac5 0x2fa42d4860d0c1e 0x2a040f581ed07b6) (w 0x1f4c5148a431526 0x2fa22b1c18d0f96 0x18c03283db152e 0x7b409981370e8a))))) (q (q (q (q (w 0x167a031c18d03d6 0x205c2d4860d0a7e 0x18c3c08a29159a 0x9943ef8abf13a2) (w 0x26841d883b50e9a 0x54c4ad8913138e 0x4ce4c6818d093a 0x273c11a852d0a41)) (q (w 0x1d3419d833d110e 0x26840f68063012e 0xc9c0c68913138e 0x1e8426082cc80c7) (w 0x1ac2ad84db0fc2 0x2fa42d4860d0c1e 0x2a64566881707b6 0x112403187811452))) (q (q (w 0x27140c685630266 0x31ac2f989c3093a 0xfd41f888cb0bd2 0x271c4d0805f07e6) (w 0x256c4d189131392 0x16fc476898d0626 0xfcc2ad88be80bf 0x136c2d483af0c1a)) (q (w 0x205c7598d370892 0x158c65a8acd0eaa 0x2e0c3c087831452 0x12744e2818d1466) (w 0x17a463585f31386 0x244c4e489c71342 0x18e1db85bf1346 0x18c46583f509c5)))) (q (q (q (w 0x31402f88a917be 0x274c4ad897500ae 0xb4c476898d0132 0xf5a02bc98d11da) (w 0x18e222805f8746 0x1f4a02bc43900ad 0x2e34263406b9cd6 0x20843c488228133)) (q (w 0x10843c340c58c1e 0x15e21880568267 0xccc1fb86df1d91 0xe6c3f88ec6859b) (w 0x256c38b89cb04e6 0xc541d48a6c89c7 0xe2456389cd058a 0x138c3c3830905fa))) (q (q (w 0xec415787171396 0x1f2c51d893f12b6 0x23b4107832719e2 0x142c1f544e3931a) (w 0x14fe56b87268a43 0x158e18a83a907a9 0x27347718e7d057a 0x1c5c29f86c3059a)) (q (w 0x28ec5218af909c6 0x26841938cf10f96 0xfdc49f895b138e 0x2634476820f13a6) (w 0x273c77e8c5a89c7 0x1c7466a46df9396 0xb344e68ee3008a 0x272c57c8abb0dbe)))))) (q (q (q (q (q (w 0x1c5c1c487cb0f9a 0x271c4d083b1088a 0x83c1fb893f12b6 0x2c7a36fc98d11da) (w 0x2b1c15e877b815a 0x11437d872d0d22 0x2aec16689cd1dc6 0x1f2c3e68ec115f2)) (q (w 0x272c29f833319e2 0x83c27186df0e2e 0x256c4e389a1138a 0x274c4c683f7127e) (w 0x2d6439642cd91da 0x30245b383eb0d22 0x268c4e489cf15ae 0x2e12271c9cb07ee))) (q (q (w 0x1b0c2b182bd058a 0x28ec5218abb09c6 0x33c43e587cd1d82 0x274c1fb893f12b6) (w 0x256c38b82d3064e 0x25d416688ed131a 0x30246e344e380ae 0x268c4e489cf15ae)) (q (w 0x1a4459046df9396 0x3b8c3d0cac7008a 0x158c15e82c5139a 0x1f3451d8a431576) (w 0x1b7c1998cf10f96 0x256c38b8ec11396 0x263427182d307ee 0xb3449f89d311da)))) (q (q (q (w 0x14fa166c05712ea 0x31d439644e38c7e 0x28ec5218abb0ac6 0x1b7e1fb87cb0f9a) (w 0x182c15f84a9193d 0x2bc454083150d96 0x21bc435886d156a 0x1c9a3efc3f70e5e)) (q (w 0x1324242885b8cca 0x17144e181950b76 0x138c28987df0b7e 0xed41d983a51196) (w 0x33c43d8821b0762 0x244c4e489c70dbe 0x3b0477a863f1346 0xccc56b8cd489c7))) (q (q (w 0x11437d870109c6 0x3b0477a863f1dc6 0x138e4ad893f13a6 0x158e51d8a430ac5) (w 0x1ec41d183a50f79 0x1b7e1fb85630f96 0x1b6427a852d0f65 0x273c56b888718b6)) (q (w 0x1b7c19383330662 0x3b0427189cd058a 0x27244e28ef50c7e 0x24fc4ad89751346) (w 0xb344c689d300ae 0x8c4297861e89c7 0xccc19889cf110e 0x1ef66c287b08f67))))) (q (q (q (q (w 0x20a434c82531c15 0xdac3a2874f0e9a 0x38241ea8d8f06da 0xa0413e8a4315f2) (w 0xfdc3d887bd0f96 0x2aec73947df858a 0x2ab618a87a7117f 0xbac38186670f0d)) (q (w 0x189c13280450c9e 0xdb41b589d10e9e 0x18413d828104fa 0x1ef41ea8d8f07b2) (w 0x244c4e389a1148a 0x1f2c52183f712b6 0x189c3d0436d8f62 0x2aec1b682bd1d82))) (q (q (w 0xfdc4ad87b10f9a 0x3b0c454436d9396 0xdb43d0c3b1076e 0x256c4d187b30e2e) (w 0x16fc556436d93a6 0xedc454822d0c36 0x1ef61fb87bd0762 0x1ef414187a10fbd)) (q (w 0xdb44e682c50f66 0x26844c682cd09c6 0x256c4d18913138e 0x25d44e98057127e) (w 0x9c3038ca8859b 0x1cbc1d5869103de 0x1d643fc83d50e5a 0x1e9c3d68a991576)))) (w 0x1b6c7171396 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,31738066279019207557824551),(4,1425454),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,657604719695413264),(17,479173073410974450646344410554907928698894),(18,20771215915279992755492794126762762269),(19,1094504467595583690),(23,127242025229758921382625287),(24,515043509127709532471063355532),(33,15637995687),(34,134156727967970),(37,1139543212648267957),(43,117660227854422),(47,11584825526706659319834),(49,792376528217830102324822147098),(53,1445717609303212064),(56,6494024117452704669832),(63,1094495120404078731),(71,76472122120488911333630093),(73,16980517057),(76,54837267154132689459542323985201561671),(77,309514329630138465305336471574),(93,95668115996815),(94,1062978719844090060),(97,13577366650333239771233),(98,29319845686869884500394001),(108,126453636219014),(118,139104530170044),(121,58654213782778251633642296189116481565),(127,127242468005662085500534803),(129,8117414157133615882380),(130,10588913034053053308957),(140,716158662817660982),(153,76472454166387487000559702),(167,117657945956491),(171,1062960574143217718),(174,1094498417932353582),(196,963137300016918435382201303046),(208,7084391984856363483200),(209,133604757168309),(210,1040455773099180166),(214,837756402579759239),(216,981886983952629915),(217,878304192523108507),(221,10551785325185745502233),(230,133056342933559),(240,1094503917570736158),(244,240188175866838093827227697166),(297,194621209362531),(298,873790146729820294),(299,873792345753075846),(300,873796743799586950),(301,124804368777350),(306,14905419600110310195234),(307,873791246241448070),(308,873793445264703622),(309,873797843311214726),(316,107214464712872),(319,2089335797133173826439968242941962),(322,2535581007247682056356713288040480),(323,10847144912192706764806),(327,95668787273862),(328,1504264404458881038),(329,126455112851590),(330,126455515504774),(334,197919140020263),(341,37783212016548400826384464),(347,1999017),(357,10994520702001000833034),(358,1135024766727962710),(359,10994736881380184383498),(361,963817603619627039),(364,8043694749126906568850),(366,1062978718233223343),(369,837765199746654346),(370,1053944579064430763),(371,1053937981860438154),(372,1053944579064422538),(378,72846193360505497212960944),(433,626470506366924345523415040176),(438,226753717185712781511490044966537555037530364269813774),(440,282280554095039643588122443794),(444,102266662445202),(445,792729752825872427),(451,1053911039865626678),(452,16242098262),(454,63140865383266934065693321275441217602),(455,16174620825),(457,8412728724088966873233),(458,139102986346675),(483,8412710711340396249223),(489,109411771653769707727052827),(496,1139539913039519931),(497,12802603372845937917984),(501,132506990731472),(550,12953460790),(554,963853886832238615),(555,134153103483032),(567,1139544311555875029),(568,1950162546862784544),(580,2028456387322249135360833805762570),(581,126454440845342),(582,309519165813032273038830600224),(583,12027736550504451858438),(586,116010960453811),(588,117661167575174),(589,126457260597382),(609,284756435538809090376894529542),(611,12175328519691929477130),(616,128657491853515),(617,119860459298954),(618,128656552321162),(619,128657491845258),(628,8560329705974331408578),(632,139104530292967),(638,1067447680156934282),(656,132506990731345),(667,131956429430928),(668,10603913246),(669,869293696008462390),(671,963871482844069974),(673,12470512451469814947858),(682,981902380739747986),(683,1089990970819895442),(689,124823804750241925240840234),(711,8486470663288422318214),(713,14430003350),(728,133055739748507),(752,1139544312226996437),(766,1135030266232520860),(767,3023201),(772,1441249191900151840),(777,76473561110659443088392348),(784,1657386792259166225),(786,118211795427475),(788,711652314142883979),(789,16242229475),(790,16242262243),(814,1621353597059530792),(824,1080992019110232232),(847,2271899778577775247328590166507564),(848,2515288693821595332952751874785324),(849,7383693401798483610300883088785451),(860,1135039063399416012),(861,1135039063399415980),(862,1080994218401956012),(863,76171219020335037466517712),(864,1135039063399170220),(871,981870484633411611),(877,8892393620597372297385),(879,37781330205429361757511722),(882,940939013525403965817992208413),(884,4612203982417885093917),(894,1675403390463148084),(902,1135041812513841332),(909,1765473732937826358),(926,1053944571010342955),(929,626471413208890032881357258924),(930,14351864145614343323654),(931,3121521),(932,14499438098204019736582),(933,14647012050793696149510),(934,14315123789751604543522),(935,14942159955973048975366),(936,15089733908562725388294),(937,15089887040847405711394),(938,3449143),(939,3023169),(940,3514655),(941,3547451),(942,37783101309053563839332412),(943,14499591230488700059682),(945,3350793),(946,3318029),(947,3481873),(948,3547409),(949,14647165183078376472610),(950,2028448957264014187371642338213922),(952,3449113),(953,3547417),(956,3416349),(957,19647258394225192691040287),(958,1589888876028755982),(959,3023135),(963,963869287847886934),(964,3547423),(965,14794739135668052885538),(966,14499591248083033849922),(967,3187015),(968,3186983),(969,3219811),(970,990912324880752787),(971,14647165200672710262850),(974,3350823),(977,3350827),(978,1860013037537509390),(981,3481903),(983,34155991687194967395319822),(984,11806479192865622130736),(986,1292586425543950368),(987,3547447),(989,1878069771875614780),(993,1878131345130750012),(995,3350845),(996,711649014735487006),(1002,3547457),(1003,3285347),(1004,111234162421339913628229664),(1005,3285357),(1006,130306826453197),(1008,14942313105852063088706),(1009,15052993570294320398402),(1010,1035908187906162790),(1013,55497419007053436558229601451265015874),(1016,16376537319),(1017,3023183),(1019,3481935),(1020,3514703),(1022,282280555275775397087943393298),(1024,1089951383434608754),(1026,2892119),(1028,1080944184179867760),(1029,2842945),(1030,2842911),(1032,1418702609883824188),(1034,702641815480746012),(1038,1657386792527863856),(1039,1053922586415644778),(1041,1288047087694594065),(1042,15705358563),(1043,1090000867430719627),(1046,896308694488260742),(1050,3023211),(1051,32644945066125572801159182),(1052,1562807901146923050),(1055,9039999100585275711690),(1056,26296350451642499535708185),(1058,596756919013758955509357445152),(1062,76473265980763713637466300),(1063,2842959),(1067,35365286459720864111280180),(1068,289712427268365146958739079202),(1069,15503794360),(1070,11585118278274758623261),(1071,1026919683100868776),(1072,1558304301049856026),(1073,11806208973589243494429),(1075,309514329630138468605683433504),(1076,9003105606939157643476),(1080,96718234826095207838384153),(1084,1085489020191482032),(1085,8670987639222433071242),(1102,684627416971264024),(1118,32342160285460896812359702),(1119,1878102208072613948),(1135,66499000473371151367766155),(1136,53199119357155448965939336),(1152,14295695541),(1153,2951794321361710825489),(1155,80273610948662),(1157,837749804301860922),(1159,864771402066083904),(1160,34156139261156903793066016),(1162,14315123807345938333762),(1164,981864992377716826),(1166,1008886590141939808),(1167,64080595611984007657504902),(1169,1562766664964194318),(1171,11585118263981107462170),(1173,11584825526706189361181),(1175,11584848044704326213661),(1177,1135006073687965820),(1179,102266997989522),(1180,1139544861915447469),(1182,626470204061682465020520759490),(1185,16376275145),(1186,127008022667399),(1187,76473265980769211464089794),(1188,2974049),(1189,68916852301775236653883546),(1190,8265136760399987286172),(1192,123616834470152191827386402),(1238,133605831188693),(1242,133605831123122),(1267,1008905284121591904),(1285,1035926881885814886),(1293,133605361377478),(1294,13429788191944845393964),(1295,10551929453568162258958),(1296,8855301942176215605295),(1297,1504264404458881094),(1298,14430126151),(1299,11142049619144025038865),(1300,3383583),(1301,2629919),(1302,1445673074652561430),(1303,626471110829816136789755789499),(1304,1292568831210160160),(1305,10551947470165694996502),(1306,1292568830941724704),(1307,8264979067335235330075),(1308,1094503917638443206),(1309,3383599),(1310,12986944725439260139551),(1311,1589788262728417302),(1312,34155733486820580227538966),(1313,3383611),(1315,9335079443522806939842),(1316,4787213233618450788608549353701516),(1317,123709756276893),(1318,309519165923712734181814820878),(1319,11806425149669892284448),(1320,8855419025868775497821),(1321,2482463),(1322,15839617219),(1323,118210788794503),(1324,10551947470165694996494),(1325,86441775180659589822799886),(1326,11142315338119512449038),(1327,1008911880251637793),(1328,8965991420966902775942),(1329,118211527385238),(1330,1364608281359892494),(1331,10551974489564368805902),(1332,15436333086),(1333,2629947),(1334,309514328670813196232205615135),(1335,1139543212648366288),(1336,139104530088114),(1337,19647258394216945615552526),(1338,3121505),(1339,16376537289),(1340,12952387614),(1341,282280554205729115229634494482),(1342,7932820615056929751176),(1343,6973580914923319853086),(1344,3514721),(1345,2892097),(1346,1445708812874547232),(1347,29319845686888028321480733),(1348,132506252288160),(1349,2951812344557387202574),(1350,166581380890638),(1351,3121473),(1352,48663876447975390342250552),(1353,3383643),(1354,2892123),(1355,2842939),(1356,3416379),(1357,2580767),(1358,707150362641645626),(1359,3121499),(1360,1134987379708313724),(1361,9335079445721964413122),(1362,309514329630174497402702397472),(1363,19647258394225192422604814),(1364,14765744323),(1365,1414228693312036890),(1367,12885614656),(1368,14362869824),(1369,14362591262),(1370,3547439),(1371,16912449623),(1372,968389381894381715),(1373,3416445),(1374,16980418748),(1375,16980533432),(1376,10670784566),(1377,139104530219186),(1378,139104530301148),(1379,1094504467595583658),(1380,3383631),(1381,2892111),(1382,3416411),(1383,1013416029299310728),(1384,16980533480),(1385,2744607),(1386,9334975834338937225364),(1387,1049456368438526038),(1388,1134992872366907451),(1389,8929061886975671803965),(1390,133605831139541),(1391,19647110820264355939139598),(1392,1878069771875745852),(1393,16309330130),(1394,14508844000472858901004302),(1395,131956496572573),(1396,2951812335760220307470),(1397,132505111175335),(1398,8486340030308973068315),(1399,1876152),(1400,3481969),(1401,2170465435547780508135207559380998),(1402,1135030266030686301),(1403,129206173802669),(1404,3383659),(1405,94905289007684416478355482),(1406,11806208971939372072977),(1407,711654509138894875),(1408,986406530189934742),(1409,7084382987553988771984),(1410,37783211921949166198521888),(1411,3121515),(1412,7674750867052342616200),(1413,9298244509318241714379),(1414,1135037413930401964),(1415,1855518784631537696),(1416,1445688469694595098),(1417,19647258443769736931311642),(1418,16616688732438838669006218255830958086),(1419,2028404384168011861222355525255174),(1420,133605092409491),(1421,7708108003858232444792497196466208),(1422,11142315338119445266446),(1423,19647258394225192691040270),(1425,8265127720761850642528),(1426,14698438810),(1427,19647258443765338347929626),(1428,3121467),(1429,3481963),(1430,32644945066126123295170586),(1431,139104060407989),(1432,11585073225236054728730),(1433,13355929156954310008879),(1434,3416427),(1435,139102516641949),(1436,1099005317906882770),(1437,1080943079768596527),(1438,14020088508102268911676),(1439,1634875391460737084),(1440,16175128760),(1441,1094495120404332698),(1442,13577366650333239574576),(1443,8412728729038447247554),(1444,7084252354570109820987),(1445,120410617782426),(1446,128108205932745),(1447,68917073743777162006716566),(1448,6862891406993494630427),(1449,1135040162575450324),(1451,123709823377559),(1452,1900661),(1453,12765583798204147130397),(1454,860217),(1455,864792845294567576),(1456,1099010265910640840),(1457,58337054090517623562469515),(1458,1013428127953846422),(1459,8892357587952331268290),(1460,138554707345620),(1461,15101173920),(1462,139104060407869),(1463,133605361377430),(1464,1135040162306859209),(1465,9298244509318241714380),(1466,1094498968963555482),(1467,1013430326775750810),(1468,16376209577),(1469,783705503623798799),(1470,8154384215269987958920),(1471,29319845722898681519357974),(1472,1292583126337929242),(1473,27808651491856696322809878),(1475,127007620407462),(1476,1292566082363932698),(1477,1053963273782313164),(1479,11806479192865420607517),(1480,1094507216374653102),(1481,73752592532275843088703636),(1482,13356005721448725102666),(1483,132506654998704),(1484,12986944727638752886807),(1485,12765628834750780399645),(1486,3948044635120968810538),(1487,1292586425275514912),(1488,29319698112917294823981070),(1489,10551803340134145040406),(1490,68916704768357243251392650),(1491,5756068777307792465944),(1492,12765709902292852490266),(1493,29319845736440270149648410),(1494,1085495067505270953),(1495,1139539913509396685),(1496,1585329197751697440),(1497,134156727762995),(1498,194069171617862),(1499,29319698112917294823981078),(1500,1657386792527921249),(1501,61057026490673648194666635),(1502,11584965138294637936671),(1503,55616491349509745386070151),(1504,8966176093294126874824),(1505,133597307232307),(1506,62870046267194771252543623),(1507,596756919013758955509357436960),(1508,123708078751904),(1509,103916332540050),(1510,123709018022033),(1511,6788964831208191524912),(1512,1035946125889700034),(1513,12507189738243388162054),(1514,27808651491856696255627278),(1515,14430126215),(1516,1026942225236975816),(1517,123617277192009961460531234),(1519,117657944973335),(1520,1508768004824694864),(1521,864777994169081871),(1522,133605831123154),(1523,1562802403186180128),(1524,12765561280205473407007),(1525,76171219020334487710703824),(1526,15906644173),(1527,1058466873409683661),(1528,123708817023135),(1529,15503999145),(1530,12765709907790410276893),(1531,3579082725450802528270),(1532,29319845686892974311727121),(1534,986403780672577675),(1535,9003002017000365203609),(1536,1094503917571203273),(1537,129758144512075),(1538,15101173963),(1539,4612172457219889520669),(1540,133606837903573),(1541,1914091971287842864),(1542,1032515441575152628765896966170),(1543,134156726722611),(1544,127006881423399),(1545,127000640020519),(1546,1657386792527462417),(1547,2951812335760220307473),(1548,4169297444625050714129),(1549,4612194984015260246045),(1550,1094498419207758029),(1551,16376455369),(1552,1950094376806318112),(1553,74054491540395679445123098),(1554,133605830336563),(1555,4169450606599229603872),(1556,27808651527870649867649046),(1557,114856845130850747745271857),(1558,309520072064724675183499501597),(1559,4612208486017445355549),(1560,7342218522535402225678),(1561,1292568831210225696),(1562,1139544860908806301),(1563,9298240006267967611082),(1564,76171292834334579537576138),(1565,14430027799),(1566,2271899778577775247328590166507581),(1568,15503532185),(1569,127558852821179),(1570,120960977551387),(1571,1022604971449958754996294475818),(1572,97318457368710),(1573,14429634643),(1574,1507445),(1575,958521),(1576,5903674262249538740366),(1577,1445717609772875824),(1578,34155991687204313848217632),(1579,1657388991886524464),(1580,12765709898993713274909),(1581,132506990731440),(1582,544757697290793403921059741836),(1583,14429085767),(1584,124829523484122247777181770),(1585,27808651491857247890653210),(1586,1062978719844114637),(1587,100957333674372041076719688),(1588,118211594150041),(1589,9335079443521531822237),(1590,1558361475721683018),(1591,1094503917638443182),(1592,2744641),(1593,8597011493599558443158),(1595,11806353092076122865689),(1596,14020088509751939129436),(1597,1089990971021230278),(1598,1089998118048161993),(1599,1085494518957662409),(1600,1558361475721682970),(1601,127008761372873),(1602,127008023060630),(1603,1085495067505336465),(1604,9335137998014275797193),(1605,132506990485680),(1606,118210788843673),(1607,1012735900393173226457181380626),(1608,1058466873409224843),(1609,1058466873409249419),(1610,139104597278893),(1611,1085496717980950733),(1612,68915893012521213693763723),(1613,37782916796570231252451357),(1614,8892199941622528737425),(1615,259998239548003133278107533346),(1616,127008023134409),(1617,76473524271219989225734338),(1618,851282595832750218),(1619,8966104026352293486731),(1621,73450582456301171074187318),(1622,133602609111139),(1623,127008761258150),(1624,73450951463264434129682626),(1625,127008022642823),(1626,29319845686869884500394006),(1627,131955691233424),(1628,16980050101),(1629,1089990971021205705),(1630,76171219020334487710736585),(1631,120960977158219),(1632,10588994098295986184221),(1633,64079857652130375701569672),(1634,1135040162575450313),(1635,8412710713539151020189),(1636,2150183021712667094620374800023562),(1637,127008022716551),(1638,1044962122310992040),(1639,1139544862318362829),(1640,227808473021290068920909422617),(1641,111531339468361326855413834),(1642,127558852821166),(1643,8892380107599735521474),(1644,1135040162575450333),(1645,9298249016766092837085),(1646,138554707419337),(1647,596758131887771846590951170242),(1648,114859759342597481028870176),(1649,1135035757280059467),(1650,1139539913106604205),(1651,15570837657),(1652,132506655146158),(1653,11806479192865622130720),(1654,1819511980663832616),(1655,990912328638898323),(1656,11806479192865622065184),(1657,101716503879814),(1658,70126220951342272520593582),(1659,8560329705974398501038),(1660,8560329705974398525614),(1661,19647110820264355939139601),(1662,127006881423459),(1663,13023964328122020233296),(1664,1135041812513849533),(1665,1139539913106366621),(1666,139104396075177),(1667,7084346957107501006992),(1668,37783101309056312685494304),(1669,15570837665),(1670,1139531665762648237),(1671,309517351944471313702795296782),(1672,15570837673),(1673,1657386792259428400),(1674,1914091971019546672),(1675,12765561280206010277917),(1676,34155991763780352531103776),(1677,12765561280206480253002),(1678,968382784556294282),(1679,1094503917571096746),(1680,14020088505352482938909),(1681,1558304301117038618),(1682,309519165923712737481087778833),(1683,119853948690486),(1684,123615100291544634567647238),(1685,11806479192865420779552),(1686,114859759342597481028821024),(1687,117269494144196338226946082),(1688,37781330205425513064038426),(1689,122407096840658888262115334),(1690,8412728729037172129949),(1692,122105197422654854925770786),(1693,98967590600758),(1694,29319808829438021958082586),(1695,309514329630138468605683425297),(1696,120960977551507),(1697,1630361895557619754),(1698,29319845736440270149992480),(1699,34155733468821026131673119),(1700,869298643206905910),(1701,70427603630808318149271692),(1702,139102986313901),(1703,1134986279256858705),(1704,133605830910133),(1705,94905289007702009469853725),(1706,869296444452053046),(1707,10551947455322220896270),(1708,5829873742162616893457),(1709,309519165923766777377276010522),(1710,76472970792326687394119834),(1711,1008921229120831632),(1712,67707778714526292569571424),(1713,873796744135131270),(1714,1094498968695120058),(1715,1094498968359354514),(1716,14020088509751536091181),(1717,1094498968963571890),(1718,1094498968963571893),(1719,16616688737389691836617105506075492358),(1720,8966135553749580988562),(1721,70730278001252019729547402),(1722,8043748777478558138458),(1723,1040455772025503878),(1724,8043465016613079097377),(1725,11806208973588706598929),(1726,8523413693780588871814),(1727,7932816107608877383704),(1728,69823878766432928203858114),(1729,6862837375892594237487),(1730,1445681871819456550),(1731,128107534688406),(1732,134706416558269),(1733,96718677547955175890878481),(1734,132506655146150),(1735,11585118260682304167978),(1736,132506990543049),(1737,139104530292962),(1738,129207784546474),(1739,4169279430226541232145),(1740,86871082655759),(1741,1657386792259026961),(1742,1008885488952279121),(1743,279794095989311702883513843726),(1744,1135039612953428137),(1745,160949132097932079029763121166),(1746,9335079445720555077792),(1747,14631485530),(1748,837768498281513018),(1749,190770636734478),(1750,810742502202261534),(1751,202865264640014),(1752,864790096045736000),(1753,1135037413930442924),(1754,9298244509318241452204),(1755,1094503917571063974),(1756,1094503917638443174),(1757,995415378779332754),(1758,1053962723422060682),(1759,7416311777694326096007),(1760,8633787863964255625246),(1761,1585329197751664672),(1762,123159598211216),(1763,72846340947976033335263408),(1764,227054520451086),(1765,1139543212648366256),(1766,1504261105521393734),(1767,1504261105521393678),(1768,1026926830329102471),(1769,9298172442926768193692),(1770,139104530301116),(1771,9335151511563211866284),(1772,1135028616763613340),(1773,968389379210018962),(1774,8412728724089973784721),(1775,130307766091985),(1776,1049465171444646082),(1777,1049465722005807314),(1778,990912328102027403),(1779,15100157985),(1780,1094498969366208720),(1781,133605830893749),(1782,7416311777694326096017),(1783,123709018349713),(1784,7490215850328657715346),(1785,139104060137653),(1786,8892357587952868163778),(1787,16241639454),(1788,1099005867662516396),(1789,981871587366625310),(1790,72846193301957052991029393),(1791,132506788806686),(1792,990912328639144093),(1793,73148498570861901959028936),(1794,1139544860908757149),(1795,134156727967975),(1797,13355929156955920621615),(1798,8043492053604476100638),(1799,941344690761965702),(1800,127008761045161),(1801,7121294485151041167390),(1802,8892199937224012447774),(1803,869296444452093982),(1804,1058472916629209118),(1805,1058432781501906974),(1806,6678437513345541177480),(1807,118211594494136),(1808,1085473625149415478),(1809,95661135749135),(1810,131947905556534),(1811,15435751478),(1812,129758144315435),(1813,129206643695786),(1814,6789217058629136621704),(1815,1288055334098952214),(1816,8117288055237624733713),(1817,1288055334031802390),(1818,8117436675124839587857),(1819,123709353820320),(1820,9298167905236373741599),(1821,716156463526002742),(1822,118207903088787),(1823,596757225045819665082477830289),(1824,37783211921949165929889821),(1825,119860794843274),(1826,1058471821681836236),(1827,16175112368),(1828,37783101309056312685330464),(1829,7084252339176946802713),(1830,7121168378859754864656),(1831,8707921672960638042284),(1832,73450951463264431780536494),(1833,9298240006267967209642),(1834,626471412470831097305934168220),(1835,1562817797959680060),(1836,37783211917454912755327005),(1837,1049431082355728518),(1838,14056981992950078890013),(1839,124806650757288),(1840,564559297457987292910505246854),(1841,1089950282312196177),(1842,1099011914909573335),(1843,133605361377415),(1844,123615100178952994481725446),(1845,1932106369059225632),(1846,1012654900665982928595003260938),(1847,990912328102273181),(1848,1058466323049701515),(1850,37783101309053563100954672),(1851,1657452763560673297),(1852,16980287672),(1853,14027399352),(1855,5829819707764255350814),(1856,5829869268256850755614),(1857,15200680128819680116784),(1858,1040418382992457758),(1859,15503728809),(1860,1022423230701732008),(1861,1098983874275639448),(1862,810742502202212376),(1863,1053941280395296874),(1864,68915929865476964667949194),(1865,1089951383434608695),(1866,16174743721),(1867,86446239585456102966550542),(1868,1085494518957326504),(1869,12953460851),(1870,38884340828257813667862648739894386702),(1871,139104530268344),(1872,1008926170479853643),(1873,1008885483583037465),(1874,225322920576877649162462814222),(1875,255032272593907155633241767950),(1876,1094502817254269129),(1877,1094495120404390089),(1878,8966167083895043580058),(1879,10551803352778528759833),(1880,11806425149670160719904),(1881,11806208974138932191257),(1882,833265447470293131),(1883,1771099121151472033814),(1884,117570471080879847869898762),(1885,41875225666782005104206695762565955729),(1886,19647110815760756311769105),(1887,73752371049700833052246044),(1888,16242098231),(1890,229),(1891,8855301948225745174700),(1892,109412398870107956040917039),(1893,102266662445195),(1894,4868293345967603203088656224075916),(1895,118211594313875),(1896,123709018071193),(1897,8744693534779314937998),(1898,86441553675605619815735313),(1899,309519165923789298674820317216),(1900,123315045737123898500644930),(1901,1058470171944239243),(1902,8412728714191080497297),(1903,8560329705974331482306),(1904,56825417187140972093513867),(1905,1058470721363820599),(1906,8375664068916520566918),(1908,106390084321065885076029457),(1909,2069018727022511956627962493747206),(1910,8560329705971848167591),(1911,134156593717432),(1912,8966135553199758000274),(1913,1094503917570875561),(1915,1099005317033623638),(1917,15436791894),(1920,133606837903541),(1921,73451135912689123716636866),(1922,123709823656093),(1923,15101198369),(1924,68009973429028449807491099),(1925,1855545175393927200),(1927,1418650926796947470),(1928,18136064199188363872485390),(1929,16309035189)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574720,get4 s2574720 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574720 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22c663823b03bd 0x270c4658887083e 0x6340bd83350f0e 0x3c4456b866702ea) (w 0x9ec1d68caf0c9e 0x27241b683170636 0x1c5c4e58ee31346 0x11437d8703015a)) (q (w 0x15c49f89751dc6 0xdb64ad82cd13a6 0x138e7058cad0e59 0xf2427186930a7d) (w 0xf5453383651152 0x2a6459a8abb0eb2 0x1c5c4e987a70f5a 0x22a41e4853e89c7))) (q (q (w 0x1d641298a671d92 0x1efc3e0882b1656 0xea478883d51a52 0x138c18d8281075a) (w 0x1b744e989131342 0x147464f44e38e2e 0x1a4c5a286c706fa 0xd541a789cf0f0e)) (q (w 0x14fe48989c706b6 0xdb44e680ad09c5 0xb344ba8057127e 0x8ec443436d92b6) (w 0x2b5c38e833508b6 0xc6c193827b0c9e 0x1e1a271c9cb062e 0x116c72883091d0e)))) (q (q (q (w 0x299c45483c9046e 0x256c27187ad0eb2 0x272c1668057127e 0x3b8c05680450e06) (w 0x256c38b8057127e 0x6260c2818889c7 0x1d340c48f0f07b5 0xa041d683a904fa)) (q (w 0x1e1e1d581f08c0f 0x1bac2de43d187a2 0x273c25d8eef1d32 0x94c14b8ec90cfa) (w 0x34a40c4882b0e9a 0x24fc48989c71342 0x270c0ba89cb0dba 0x1a4c36347a1831a))) (q (q (w 0xd6c29f89cf054a 0xebc572820d110e 0xf441ed87a1026e 0xf2411b845b064e) (w 0x1d644238a671152 0x28ec54c8b350eaa 0xc6c3d387a90f5a 0x244c4e389a10c0e)) (q (w 0xfbc4ad8717127e 0xffc46583fb07fa 0x232c27189cd015a 0x24fc1b683ef07fe) (w 0xb344ba89d300ae 0x12143328cd486db 0x272c02287011b2a 0x2734271c7171dc6))))) (q (q (q (q (w 0x27241b682bd058a 0x24fc4ad89751346 0x1d321b6c9c500ae 0xdb4760453f8312) (w 0xc6a1b6c8ed12b6 0x3c443df83ad0f56 0xf441ed475587b2 0x1e9c3d68a990eb2)) (q (w 0xff41fd86070636 0x271c4d080ad0eaa 0x23b4784895b1226 0x268c4e484e287a3) (w 0xaf416289cd12b6 0xdb44e9893f07a2 0xe244ba8057059a 0x256a166c2cd0866))) (q (q (w 0x1f2c221436d8e2e 0xccc77b43898ac6 0x2734162838907a3 0xe8c5618ee30713) (w 0x364a271c6ff06ca 0xc522b1c95b1dc6 0xf543df87ab07a2 0x138c2b189cd058a)) (q (w 0xf4637f89cb12b6 0xf442b183a50711 0x24fc4ad89750dfe 0x3b044e582cd00ae) (w 0xe264c6836d12b6 0x3b41e8cc1f18d5 0x272c4d189c90dfe 0x232c1f787171d82)))) (q (q (q (w 0x25d44c6838907ea 0x23b21c4c2cd12b6 0x181e0f384e38866 0x37e2099c41d0265) (w 0x4ce21081330cce 0x15a43aacc1f0909 0x4cc39f8dd509f2 0x268c4e48ac30dee)) (q (w 0x37523d0c6ff1396 0x188c0998e0b0d22 0x26b449e41338dfe 0x1cfa3d3c47b08fe) (w 0x107433287a9948e 0x21a449b83791d3e 0x4cc37987a70226 0xd941ea87bf1656))) (q (q (w 0x1bfc04989a31392 0xb3427889cd058a 0x1e8402b893f12ea 0xb341c4836d1396) (w 0x1d3a3d3c95b1d82 0x138c052c0a9014a 0xc54195832f04ca 0x244c4e389a10636)) (q (w 0x12523d9c093139e 0x1af456186f304e6 0x3b44e684f90266 0x25d427886ff1baa) (w 0x1e9c1f78057127e 0x272c1c482cd0126 0x90422d413386da 0x10cc4768bdf0792)))))) (q (q (q (q (q (w 0xc5c1938335110e 0x129c32e46078c0e 0xbcc17c86c90d8e 0x3b041b287a08f7b) (w 0xe1407587b28f7f 0x1edc3d083af06f2 0x3b427c86bd04e6 0x1efc1ed86071baa)) (q (w 0x158c4e682c50eb6 0x3b04099883d156a 0xdb404989cf12b6 0xe243d383ef059a) (w 0xebe4ba8057127e 0x10240c0817f0e9d 0x5fe132878b0f8a 0xfe475f818d09c5))) (q (q (w 0xebc140827d02fe 0x1d6c17587bf07b6 0x13e441e82c50d7a 0x37540768133139a) (w 0x24c76085630dfe 0x244c4e389a106da 0x15c49f895b12ea 0xe2421e82cd0e52)) (q (w 0x187202bc7a707de 0x186a099c2310a5e 0x2f7c476417f83f6 0xb361e487228303) (w 0x30321b6ca53062d 0x63455585c5031a 0xebe2608be88713 0x10263c688070b3d)))) (q (q (q (w 0x138e17e83090d15 0x158e1fb83331dad 0x1b5c36c86b519ad 0x181e2938dfc8b3f) (w 0xb141ea461d8b3e 0x98c1c1869f0d6b 0x1cbc270856110ae 0x12945218abb0e62)) (q (w 0x219c55287cb0f9a 0x98e2e283f7088e 0x2ec21c1c08b01c9 0x130454544a58b8a) (w 0x14b436c469f8146 0x16fc5d8452d8cc2 0x1e860568a588d7b 0x130459947a79452))) (q (q (w 0x1ede32183188f67 0x186a3dfc52b1545 0x2d9c30f47c18486 0xc5a3efc5ed0f8b) (w 0x105469d48078146 0x121c32948cb8822 0x1f8427087309227 0xc6a49fc3b31a72)) (q (w 0x1e024bac1ef14a6 0x19b44b449c3981a 0x160451f49c59a76 0x30a24e3cbab0c1a) (w 0x271e4e385790afa 0x29ca4e5c5c50e5d 0x1abc3454a3f813e 0x291637587228d5f))))) (q (q (q (q (w 0x112529c6fb0f75 0x316a556c6ef0de2 0x1aba56bc30d060a 0xcc451f46af85ae) (w 0x259432f8968947f 0x2cce25b80589643 0x2d5628a85131125 0x194a5bfc17d16fd)) (q (w 0x2a46994b858cce 0x2f7638c8e26971b 0x367a5fdc0ad11c5 0x9ec4894c3f815a) (w 0x2f7c098889a84f7 0x4bc71741318aee 0x9e400a8e90825f 0x1c241e187229227))) (q (q (w 0x105c20989e698eb 0x2bf41d283189953 0x217a656c7d5156a 0x2dfa66bc35306b2) (w 0x28c44a4b7f8b8e 0xcc40518b1e9a6f 0x2076199881c9a73 0x266a6fec4cf0d15)) (q (w 0x17fc5d84e098a26 0x144c68c4e27903a 0x39ce2608ba89ca3 0x39f644b85c51111) (w 0x285a706ce0d11fd 0x277a748c8d7080a 0x293a75fc8d702fa 0x355a541cbb11506)))) (q (q (q (w 0x6344e34ec38f12 0x25b428a8d3e938f 0x28ac5c74d3f90fa 0xef63dc83bc9d93) (w 0x1d32011c7610045 0x30f2151c7450546 0x1386395872f09c2 0x1d8623684670c99)) (q (w 0x77a1c1c3530705 0x340d747b98116 0x293c74841af8016 0x2f6c76c4c3d888a) (w 0x3b5e2eb88d89d23 0x3b8e005800d0369 0x254a773c3ef0621 0x1ab449e4ef5831a))) (q (q (w 0x3be604681da9def 0xb6277ec4270f71 0x76a16cc4ff0206 0x5aa77fc5e30242) (w 0x10940ee4f09823e 0xe9c75b4f0d823e 0xeb43d24f0f874a 0x1dbc09e47a58f96)) (q (w 0x2a643e58062827b 0x3752031c7811452 0x18223b7c6ad084e 0x65c48e46098f96) (w 0x2140704f118336 0xb6616c81de9e2b 0x63a78bcea113d5 0x63e07d874b0eea))))))) (q (q (q (q (q (q (w 0x21d23a5cbb112d1 0x23ea3bac21b0446 0x3c6632b8dff0186 0x386e38b87131c35) (w 0x130e2d584c30b51 0xf0c78dc7030e45 0x10542088dac9e3b 0x3c8609081729e3f)) (q (w 0x3bea4e9cab713a5 0x6440a4ab797ba 0x1c8277dc015001e 0x2022791c3cb0cce) (w 0x3c9600a800f0032 0x275c48b89a50ed9 0x284c2e289dc8edb 0x10ac18581da9e4f))) (q (q (w 0x1bd408989368617 0x21bc39741138de6 0x3cae6af83ea9e53 0x1c82796c41710bd) (w 0x80c4624f2f8e06 0x2ef61628bbc9e63 0x2e6a799c6b107d5 0x20e45f44f358b8e)) (q (w 0x2a7c3954839858a 0x3ce60cd890e9e6f 0xacc79dc2fd1225 0x5400c8e929e7b) (w 0x2592749cd3b001e 0x25aa79fc7130e1e 0x230a0e6cf3f039a 0x3b0c4094f418406)))) (q (q (q (w 0x3d0e79a82031d87 0x5f460c4f45815a 0x3b544484f478982 0x397a76ac98111f2) (w 0x107472f4f4986a2 0x1ed46ab441d8842 0x199c20e4f4b8b8e 0x80c10688749e9b)) (q (w 0x39fe73f88fa9e9f 0x23fa778c85f1de1 0xb145074e399c72 0x3c6447f4f519306) (w 0x3b0c5fa4f5391f2 0x3d3c6ac88769d87 0x3d3e05688e49ab3 0x239447f8a4d11f5))) (q (q (w 0x360e6c189829eab 0x1b5a7abc2031745 0x386c47147c38f86 0x3d6e0ff88ce9eb3) (w 0x266a76aced513b9 0x22927aec8b50442 0x226a7afc20f0412 0x22c27b0c20f0442)) (q (w 0x3bc27b1c8a10e2e 0x2462778c0191cbe 0x3d9600c8015001e 0x3d9e10482031131) (w 0x3d9c44d82151175 0x27f64fe8f249ecf 0x9a792c9d91ec9 0x27f27b2cd1f0606))))) (q (q (q (q (w 0x355a7b4c34f06b6 0x226a7b5c8db015a 0x21ca7b6c20d043e 0x3db67b688770412) (w 0x7640ef85710245 0x8ec1a7845a9edf 0x107c20d8f249ee3 0x3dd642f8ac29ee7)) (q (w 0x24418784d30d19 0x107c7b843018602 0x261c0c689e28d1b 0x3dde27985f89ee3) (w 0x225264cc41f1931 0xb145094f798a2a 0x14546e44f7b930e 0xb843474dc9902e))) (q (q (w 0x9e40078e609efb 0x108449c4279802a 0x39863318db49273 0x23ea7bfc26d06ae) (w 0x326422d4f818a26 0x2fc0724f83846e 0x3e1e193845a9f0b 0x2b2418c86450a0d)) (q (w 0x3e264298847156a 0x23326cdc3351b36 0xc5a7c5cba31466 0x234477d4a6594ca) (w 0x22d42cc89ce9df7 0x3e3e59e89de9f1b 0x1aec35c84f51da5 0x39425a805a9f23)))) (q (q (q (w 0xae472d4f9381be 0x13f618784fc9cb7 0x35fa510c3131441 0x18e47564d7f828a) (w 0x3da61aa8f689d5b 0x337a65ec47d1979 0x11f45b84cdf8902 0x2dc63188c9e88fb)) (q (w 0x1a8217ac47b05e9 0x8d476e46a18c66 0x28fe1058a3e993f 0x3d1a75ec20b1d79) (w 0x2c944a54f4783fe 0x9610180249297 0x2c523dec2610f79 0x9d42cf4b1584a2))) (q (q (w 0x187613a861c8b3f 0xbd266fc47519bd 0xd4c30e42f588e6 0x18761018b7e88e7) (w 0x14125bfc2031e95 0xc0c4894f4b8a2a 0x34f60c18d3c9f2b 0x27aa7cbc4870971)) (q (w 0xb145324f998d26 0x3d4419a88909f37 0x60c46d4f9d858a 0x25dc2e688c29f3f) (w 0x3e8e10288749f43 0x27c7d2c1ff1aad 0x23fc44b89e311b6 0x2e9e5d3889a9f4f)))))) (q (q (q (q (q (w 0x3ea647f81fd11b5 0x3eae47d81fd11ad 0x3e8a7d6c41b13cd 0x29327d1cba703fa) (w 0x60c6ad4faf8a2e 0x234c0c189da9f63 0x3ed63c48e969f67 0x35644458f5b11e1)) (q (w 0x3d6e7d588b49ab3 0x30ea7d5c1fd119d 0x2fd44614c3b890e 0x2a4c62c4fb792ee) (w 0x23fc05088969f73 0x3ef62a685b89f77 0x2a4c1eb8c0f1a2d 0xcd47d74c0f9486))) (q (q (w 0x3efe2a685b49f5f 0x39fc43b85171ea9 0x24aa7aacd9911f2 0x17347d8492b87fe) (w 0x239447c88bb11de 0x164c5b28ddc9f63 0x3ec67d888fa96cb 0x23ea6cbc17b1b2d)) (q (w 0x32842424f559eaa 0x16445b58d809943 0x49c7174fc18b26 0x21fc04f8d569f87) (w 0xa1a7e2c9771186 0x1d7c1b887990006 0x18cc705400384a2 0xe0414c80030c5e)))) (q (q (q (w 0x2ef41ec831b05e6 0x1eac001c2c514ba 0x1e043c28a99166a 0xd945de4251831a) (w 0x22ec10888768533 0x348a108cfa3174e 0x60c2e38bb1152a 0x2bfc36788ee8703)) (q (w 0x23dc5d188d28c5f 0x3e8e7e288e4974f 0x94605682510f41 0x26027e2c7a111e1) (w 0x394a7dbc9871f6e 0x3d844734e5384ae 0x87c4404fc79ebe 0x25bc11088a29f93))) (q (q (w 0x3f362e28b3c9f97 0x3b827e7c5131b99 0x65c79c4fd1846a 0x6844738203118a) (w 0x36166c284468343 0x229279cc757149d 0x8d40b54fc99f92 0x3cc44734fd38236)) (q (w 0x3c2e5498f0a9e63 0x1bda76dc2df1db5 0x8d40ec4fd58a8e 0x86c10788ba9faf) (w 0x17a42dc4f319e62 0x265c10788f69fb3 0x3f7610787c89fb7 0x68679881a1032e))))) (q (q (q (q (w 0x37327eecfdd121d 0x8d4072484f909e 0x3f8627684d29fbf 0x23121b1c73906c5) (w 0x227f1c99f0bae 0xe5c2144fe58872 0x43c08886f89fcf 0x88c1108872821f)) (q (w 0x3fae69188f89fd3 0x686798819b0341 0x17e27f6c21b1029 0x8644404fef935a) (w 0xe2210cc775118a 0x39523baca9907ee 0x1c147ea4c95992a 0x3f563808b609cab))) (q (q (w 0x5b27f8c4cb0b69 0x119c2c4456d8ada 0x11f429a4ff388d6 0x3fde5478cf09feb) (w 0x3fe631c863b0da5 0x3fee26581ab0b75 0x2e2a7fec4af0935 0xccc3634ff19fe2)) (q (w 0x2e2c26785b49fff 0x4c0848d72a003 0x400e162867c9ae7 0xa3a098c1310301) (w 0x12e45758321006a 0xd633086d90ca6 0x37620c0c5af186d 0x198611c8163157e)))) (q (q (q (w 0x21f44a985171a49 0x40164b4896d12ce 0x2e2a7d7c0a31f5d 0x2c62803c47f0a96) (w 0x9a47294b198292 0x40261628d389ca7 0x162a805c33f1ce9 0x96c729500d8926)) (q (w 0x32460d38c909ca7 0x38407383070129 0x305619f8c14812b 0x3602807c4051679) (w 0x2c126c0ca1b1fe6 0x1c9c38f83b10df6 0xadc5af86f4a023 0xf345774b5f8e46))) (q (q (w 0x254a13bc27704e2 0x2bbe4b388c115f6 0x404e43e862112d1 0x261a6c2c2831b09) (w 0x230c4c08983201e 0x193c1538da0a02b 0x163280bce990cbe 0x8b430d4b5796ae)) (q (w 0x30242a38bd0a033 0x1c2c1e68726a037 0x40763f88bf30cbe 0x407e37f845701d9) (w 0x1622810cd350c35 0x69c4005023895a 0x402e202900aa04b 0x254a813c7570885)))))))) (q (q (q (q (q (q (q (w 0x359a814c87d1a4a 0x11ae236846b0036 0x359a815c17507ad 0x254a816cbd10c4e) (w 0x40be4b68969091a 0x5b40b883990249 0x40c635280bc824b 0x225c4f18f7b0d3d)) (q (w 0x213c691469f9426 0x284c69189e2909f 0x3e7e7cf89e2a067 0x277281ac4ed09a1) (w 0x40cc2d48f8f9f1e 0x255281bcabb159a 0x239c5f189971d4e 0x1ffc14f878a9d4f))) (q (q (w 0x33c469682ed0c6a 0x1114397855d0a86 0xf401c8590a073 0x28a43d089dca077) (w 0x111c69887cb058a 0x266460d899e9a63 0x40f64cd88c5131e 0x23e445d8c1b11f5)) (q (w 0x3f481c503f91de 0x2aec56c8b1aa073 0x2c6e51487cb0f02 0x4106105820110e9) (w 0x3d6c4598c1b1155 0x16a260dd03f03fa 0xedc67d5043831a 0x228c43f833f025a)))) (q (q (q (w 0x8fc11c823d12de 0x20348214cfb83f6 0x19ac69a50459466 0x348a823cff90d7e) (w 0x63426080a11b56 0x276447a89f9111a 0x22362858b670a5e 0x27e62f685bf208e)) (q (w 0x17b45b3866b0d7d 0x2d126d5c97d1a6a 0x265a823c5171b5e 0x412e4aa90498e2e) (w 0x169c40987d519e2 0x1454433504d8982 0x413e4f589991122 0x37147bb5051a09a))) (q (q (w 0x414e0fd860e9eef 0x27c44cf82230c1d 0x3a8466888f0a0ab 0x33464af89eb115a) (w 0x257482bc71713b5 0x22b475188f0a0b3 0x1c5c5034ea39eda 0x26c4f54f6d92ce)) (q (w 0x83c4cc505b917a 0x83c4c7505d93d6 0x213e0c6884ea0bf 0x41864448223131d) (w 0x2cf2831c2231121 0x23c41fb8be9153e 0x27b44ea89eb1d42 0x417c47750659322))))) (q (q (q (q (w 0x419e82e88f8a0bf 0x25f438b8beb12fd 0x41ae5498d22a0d3 0x208c004834d1101) (w 0x33c446288e71aa6 0x22226a9caff064e 0x34c44118009069a 0x263c36783f71636)) (q (w 0x34c619388ef13c6 0x34d241bc333106d 0x318a836d03d132a 0x239a837c4c115fe) (w 0x41c646288a503fa 0x40fc839c2071131 0xffc63150759836 0x41e626090778306))) (q (q (w 0x41ee7b182212095 0xa126bccd79131d 0xa16552899b0a26 0x27ec2ae869910b1) (w 0x272c398829f1252 0xfdc6968ceb167a 0x2cf434983d28abb 0x169c142855d1336)) (q (w 0x20843ea8d230982 0x2aec40b8af91526 0x3e3a142c60d1032 0x23ea2aec98f07ee) (w 0x348a1d7c9df075e 0x2be454984c107a6 0x230c72e901487a7 0x262a552c9871302)))) (q (q (q (w 0x8a45444e5d840e 0x26b43004f8f9a6a 0x4056658862709f2 0xb1483b8d3910e9) (w 0x222283bc3f70982 0x362a83ec61f0a5e 0x23544488d171016 0xb1483c480ba0ee)) (q (w 0x202c4cc88c520ef 0xb141fb8d389017 0x202c4ee898f1112 0x7ec1188bd10a7a) (w 0x406c5b38dd317d6 0x10e400485bf1d8a 0x2b64631480b9bb2 0x267c7cf8f7b0982))) (q (q (w 0x16fc4058a1313c6 0x202e1e784390012 0x18e4297835d1b69 0x3e3c30f827104ea) (w 0x10cc21c880b0452 0x1b5c3368d069017 0x2fb42768cdf0d16 0x374c30086150462)) (q (w 0x376480a8bd10ad2 0x3e3a66fc4330872 0x202e4058cdf1d8a 0x270a83fc2c520dd) (w 0x80474e87a106ca 0x41fc47c88d5015a 0x22424e1c3f715fe 0xd346ff904d1046)))))) (q (q (q (q (q (w 0x2c6c36b853d064e 0x1afc0fd8bed17a2 0x22346e9860117d6 0x270c0048ec52036) (w 0x202c57f85bf1bb2 0x2fb46a986d69387 0x22346e9860103f6 0x1f543c4875b2036)) (q (w 0x270c4cc8d231026 0x16fc4058dd915fe 0x2bec54d8e969387 0x1b5a58dc6cf015a) (w 0x22343008d3117da 0x263c46682012036 0x202c6ec89c311de 0x2bec45d49c38b7e))) (q (q (w 0x1e243ad8ed50f42 0x2f4429e85a91026 0x374c5f581fb048e 0x2bfc762901b111a) (w 0x242df8dd9079e 0x223640589c30862 0x2c6c0fd81ff20f9 0x223447789dd119a)) (q (w 0x202c4e184310012 0x1afc0218324911b 0x225c2c8852f069a 0xaf40048097024e) (w 0x41fc52c88bd1046 0x281456c820120de 0x204c3c488db11fe 0x270e2df8a131a46)))) (q (q (q (w 0x247d3852f1bdd 0x1e244e1899f0862 0x278c7cf8d231026 0x202c2df888d1426) (w 0x114c18f843a911b 0x2fb4276868b0dae 0x15a46e986010c2a 0x3764446901517a2)) (q (w 0x28b2229c80b079e 0xf32446ceb3025a 0x1c7c39383490e06 0x3fe469a866b05ea) (w 0x39124e1c6150472 0x1c5c4aa4a2d8c6e 0x34d44e18a8895f7 0x30324e1c5f1145a))) (q (q (w 0x1e0454c8d319556 0xf3c4e1843a9aa7 0x8fc229880b13f2 0x27e45168d351512) (w 0x114e40584530be2 0xf1c76980af04d1 0x202e36b84f9161a 0x270e23c847b0bf1)) (q (w 0x1b5c39783271fed 0x17e45af84f90df6 0x16345f58569104a 0xfdc2df8ff903e6) (w 0x17f41138f77044a 0x2774804888893f3 0x27e622989f8945b 0xb1469c86df10f9))))) (q (q (q (q (w 0x1eca586c3f7209e 0x1b5c4488691167e 0xfdc58683270662 0xfdc2df8f77145a) (w 0x19f45e185a6945b 0x290c26082c50d6a 0x98a586caf91526 0x18d458689eb1366)) (q (w 0x1f2c3e68abb0e5e 0x2cfe1fb86dd19e2 0x7d41bc83911dc1 0x26b42c686f704b6) (w 0xf1c2b485710ade 0x391c40584f30bf2 0x15c658c89c30bfa 0x2574405c2c50dbd))) (q (q (w 0x15c41938b3f13ba 0x114c36185bf145a 0x27e41e784390012 0x110c627872e93f3) (w 0x27aa516c7cb10ca 0x30ac5164b3fa0c6 0x3ddc59f8b0d10ca 0x2d0259fc3f70b7e)) (q (w 0x1c5c4598a070786 0x27ac4b38e8f0442 0xd641a98a2d161a 0x16fc59f8571064e) (w 0xf3c21c800908a6 0x281e4fc81fb07ee 0x15c4516c3270dbd 0x277483082c512ba)))) (q (q (q (w 0x27e40fd8a0713aa 0xf3c21c800908a6 0x28c6e4860e93f3 0x20946f54a078a2a) (w 0x36c43818f010e46 0x89c2b8835906a6 0x281c59fc8810bfa 0xf3c21c80090b7e)) (q (w 0x263c4cc84c11322 0x31a45668c6c9787 0x87c7a588a50fea 0x13045e18b3f0146) (w 0x27e44c789991322 0xf3c2df84390012 0x87444549f988a6 0x40b259fcfe9115a))) (q (q (w 0x98c4af4bc39632 0x28b44ab896112ba 0x1a2c36b82bd064e 0x17e427984f909da) (w 0x10e40048bc30ad2 0x270c36183cf0dba 0x41ea131c9f908a6 0x1c8c4e2895f0786)) (q (w 0x1bac15e84e3145a 0x1a1434586d70da6 0x13cc27c84ed1962 0x245e185690bf2) (w 0x270c36183cf0872 0x98e13189f908a6 0x17e427c8cb12091 0xf3c4aa8bc30ad2))))))) (q (q (q (q (q (q (w 0x27e413184531386 0xcc434f42638866 0x1a7e1e78d4f112e 0x24ca4fcc7171419) (w 0x15c41ac83531e02 0x1a7c113896d13f2 0x267c22989f10bfa 0x98c1e784390012)) (q (w 0x13e465889f88ae3 0x25b45e185690bf2 0x98c4e183cf0ae2 0x415444b426388a6) (w 0x98a2b8c9f11a9e 0x5046b342638866 0x1a7e2c4858d0c8e 0x13e436b832720a1))) (q (q (w 0x2f444d6853d0bf2 0x3fe44e18beb104a 0x3ddc2df826314be 0x2f1c82b49f988a6) (w 0x27e44ea898f12ba 0x98c2298a5f0b7e 0x1dd478b8be893f3 0x1f2c3e68dff1526)) (q (w 0x20346914a2d99e2 0x2f0e7fc8bea901b 0x30ae2798c090bf1 0xc9c5164c6d9786) (w 0x13cc27c86bf0dae 0x20944d685f90902 0x114c13185bf18da 0x24162877a945b)))) (q (q (q (w 0x13e436b8327069a 0x20944d685f909e6 0x275447789dd178e 0x98c2df83f7145a) (w 0xe323bdc9f908a6 0x14441a686d70d22 0x1834004850b0a1a 0x205c43287a10c1e)) (q (w 0x348c4098a930f12 0x26444738999031a 0x1dec4c9898f1312 0x114c13186dd0b7e) (w 0x37fc35f477b93f2 0x98c2298c2b11ea 0x13cc2b485f89327 0x1bec34886d70dee))) (q (q (w 0x1cbc398834d06ca 0x1d6c432800907ae 0x318c4098a93058a 0x41740c684c11a46) (w 0xd3421d4a2d8b7e 0x13cc27c86d71a9f 0x264c41289ad0bf2 0x1dec4fc83cf145a)) (q (w 0x264e1fb845304c6 0x197c60484731b69 0xeac0014a2d869a 0x245f18bbd17aa) (w 0x266436e863f145a 0x130482588e7031a 0x2cac409875b156a 0x239c0c68d23101e))))) (q (q (q (q (w 0x264c2df899904c6 0x417c4ea400393f2 0x114c3bd80031327 0x13e47f7400384c6) (w 0x20623bdccb10c4e 0x219c30783270f86 0xfdc47888770a2a 0x1d6c55586f68f87)) (q (w 0x17e443785690ade 0x16fc34884f90e62 0x1f345218d3093f3 0xc9c6788a2d8f96) (w 0x1f0c0c689f90dae 0x1f0e1fb85bf1eee 0x1f2a555c3b119d5 0xd3467880090f4e))) (q (q (w 0x15a45e847a7864e 0x13cc6e4c5f91a63 0x114c4e187a70dae 0x1f0c7ac818d13f2) (w 0x114c001877b04c6 0x3d6400147a787ee 0x1c5c4af47c384c6 0x1f0c10789f993d2)) (q (w 0x114c001877b0f4e 0x31628a80c48f4f 0x1e0429e8acd2085 0x1f0e00487a117a2) (w 0x114c001877b2095 0x13cc43c47a78f4e 0x41626e4cdc910f3 0x114c001877b0f4e)))) (q (q (q (w 0x1e9e6158bea8007 0xd4470a8e171e35 0x26b42fc88791857 0x114c47a87a7104a) (w 0x226f5c00304c6 0x1e243d08dff8862 0x16fc4f58d231026 0x2b47cd4e15831a)) (q (w 0xd6c1a588910012 0x38540628879064e 0x11321a5c18d0b7e 0x21e41ad888f0e2e) (w 0x83441289ad0bf2 0x26b42fc834b13f2 0x37ac76287a7104a 0x37221a5c00308a6))) (q (q (w 0xc13189c31856 0x30ae229834b0ef6 0x114c1a5877b13f1 0x16fc21887c29b93) (w 0x1c8c27c883e8f87 0x15a45ec83c90bf2 0x1f0c1048bd11ec6 0x270c6158ec51b92)) (q (w 0x114c1a5877b0006 0x116478d8e5e8007 0x21e4342835706a2 0x42c2c7434b89f2) (w 0x15a434f4357801a 0x163e1ad887888b3 0x1a7e4ec87a720b1 0xc34f877b20b1)))))) (q (q (q (q (q (w 0x20947f7400388a6 0x241a687a710f2 0x40cc40987890f42 0x83c0628897140a) (w 0x23fc4f1818d133e 0x25b234fc5bf13e2 0x1dec615ca0d0e2e 0x98c229869f1b93)) (q (w 0xd5c49b469f8006 0x8342c7889686af 0x20944d687c30bf2 0x28144f889c30f4e) (w 0xc4f1826311fe 0x114c6e484530d3e 0xd5c39140038006 0x98e2b4856f0dee))) (q (q (w 0x1cba1abcae31941 0x3732229c3d7184a 0x21942c48ac9090e 0x144c3ae8b3d0a7a) (w 0x1a7e59587b28b1f 0x2ec23e1c52b0c3d 0x15441bc4c259032 0x17c476287549943)) (q (w 0x250c30f47558bda 0x33aa4a1cb610452 0x37261d884b31e0e 0x41e26f5c6eb186d) (w 0xf3c50788d71ea2 0xec40fd8bc89c2b 0x3854199844319e2 0x21925e4c3f7145a)))) (q (q (q (w 0x235c722cb3d161a 0xfdc5e4818311aa 0x16fc6ec901520da 0x12443758cf69793) (w 0x1d5469a83570cca 0x245e485ed0be2 0x2f2676280030872 0x7ec83a84591ba5)) (q (w 0x1c8c38f83b119d6 0xe9c4b34459879e 0x2a4c7c58b051a46 0x21bc43281fb0f12) (w 0x1bec2b7872f1ba6 0x41b41fb8a2d08b2 0x376480a903f15fe 0x11665e480030b7e))) (q (q (w 0x199424886eb0c99 0x17c43aa8d3506ae 0x11645e4c5ed0c9b 0x345443544599d8a) (w 0x195c349872f13d6 0x1c8c3938bcf0df6 0x2f3e19984430762 0x24dc2c886470de9)) (q (w 0xec46758f5d028a 0x1cbc37d87230e3e 0x283c58687cb10ca 0x10e40048b1913da) (w 0x144c62b4cf7879e 0x2aec57889eb0e5e 0x1f2c3e687d1161a 0x2467b8333179e))))) (q (q (q (q (w 0x39144cc4bcf8872 0x10e40048bcf1336 0x315e2548b70979f 0x2d1430586c5065e) (w 0xf4c2898817108e 0x266c4cc89910d26 0xfdc1fd83fd121a 0x18fc21c8009179e)) (q (w 0xf6481c83d6979f 0x208440c875b206e 0x33de5d88a751762 0x183c722c5110ff9) (w 0x1f4c5498a810b4e 0xa7c42c4e978f96 0x3a5c6758cf11a5a 0x1a6426082850ac2))) (q (q (w 0x1586398872f0d2e 0x183c2ad850d1c89 0x21b45498a810b4e 0x1304142856110ca) (w 0x30c1508c56850b 0x205c4238b450c16 0x264434983d30a26 0xff4486899b1332)) (q (w 0xf5a150c3f707f6 0x28cc142875b01ee 0x1dd410788130f02 0x27ec47d83af031a) (w 0x163c4cd86dd1252 0x28b467b40f78aee 0x266447c818d041e 0xa1636e8925141e)))) (q (q (q (w 0x19dc061848719f9 0x2b2457c8af11b9a 0x1a4c289886510d6 0xa121e9c4c1167a) (w 0xa845e7906501ee 0x15dc31f84590ef6 0x2c1207bc0030b7e 0x1bec7b19005076e)) (q (w 0x2d840fd822d0462 0x16fc6ec903d1ba6 0x3db2142cec5079e 0x219454985a70982) (w 0xa144a186fb0e5e 0x20944d68d670a7a 0x3b1458c80030b7e 0x37aa142c0f7079e))) (q (q (w 0x37645e88b6117b2 0xa1476280f70006 0x169c25d8dea8543 0x219429e8a9308b3) (w 0x1bec256872f0b12 0x34d411489430c3e 0xc2df82850542 0x412a142c0f71d8a)) (q (w 0x3dc14282a187ee 0x1bec72b9042850b 0x40fc5e88b610a7a 0x158676285bf1bb2) (w 0x2a4c3ad886508a5 0xebc0c684539026 0x42c49b43af91f6 0x163470f86f90b1f))))))))) (q (q (q (q (q (q (q (q (w 0xebe3ae83ae8c17 0x23e40c684532085 0x34d4305853d075e 0xf3c2df88250ac2) (w 0xa1476280f70006 0x1c8c6e4871e875f 0x12b47838a3288a7 0x14f42c68589024e)) (q (w 0x21943c48a932086 0x158637d872f10de 0x2bfc5e88c2316c1 0x1a5e76285bf1bb2) (w 0x8f447d862110ed 0x28b430f8af1031a 0x114c32b84b30fa2 0x2a4430f44538e3e))) (q (q (w 0x162470f84ad0762 0x1dd429e84588eeb 0x1bec39788651526 0x3b1469a85bf08a6) (w 0x187c0fd904488a7 0x378425981270a7a 0x158438f44599b0e 0x34d422988e708b2)) (q (w 0xc2df83af0d2e 0xa161428ec501ee 0xebe3498f371a45 0xa1607b82a10509) (w 0x169c2608c371ed9 0x1bac39788651526 0x2d8429e85bf0df6 0x17e427684810006)))) (q (q (q (w 0xa144e18bd10ad2 0x3de07b82a101ee 0x348a142cec516c1 0x33d2150cb3d153e) (w 0x19942488e7b0dd6 0x37641318dd288a7 0x158621980f688b3 0x374c74e85691765)) (q (w 0x1c8c16684511836 0x11462188009207e 0x374c43781fb1f69 0x114437d856f0e5e) (w 0x2483f80ad11aa 0x114681f85bf0862 0x348c349869f101d 0x11441ff8e1511aa))) (q (q (w 0xc2df901515fe 0x3dc21880090ac2 0xd5c229861e88a3 0x17c411f8d350eaa) (w 0x10c422884538bda 0x2962228c0f71d8a 0x3d546cc818d1aa6 0x1a7e1e781fb0476)) (q (w 0x1e041c4ca990711 0x3a8c3d08cd10eeb 0x352a42cc3cf1eaa 0x26b2435c4f309f6) (w 0x21ac2fc85691bc6 0x1c7c1e4844f10b2 0x10c400485bf0e46 0x2b43c383d6889f))))) (q (q (q (q (w 0x2c3447c8967031a 0x21bc43287890eb6 0x1a7c22786fb0e5e 0x16fc21880090bfa) (w 0x1c7c32386f2889f 0x283c28989ea8d3f 0x16340938d2320b6 0x1e0456690430a7a)) (q (w 0x3d546cc818d14b2 0x10c400481fb0476 0x20d478c4787879e 0x23c447c86930f66) (w 0xa6437a483591f6 0x20e440986230eb6 0xa660c684c11a46 0x144c104812d20b5))) (q (q (w 0x283c4f588b312ce 0x1c7c1e488350532 0x339c01842998e46 0x3d546d68835069e) (w 0xeac5de4835879e 0x2f544b488130eb6 0x63426083af1a46 0x4b45204839815a)) (q (w 0x83472848598412 0x1a3432b83271122 0x22cc1e48ce708b6 0x27ac747896710b2) (w 0x13ec41a8839141e 0x15bc38185f909e6 0xfbc3c382990df6 0x16fc2188009089e)))) (q (q (q (w 0xa664e185fd1d0e 0xa62227cdc111f5 0x3dc00184510ef6 0xf0465042998ac2) (w 0x114639186f30dea 0xffc46b83af11a9 0x1e1e2df8aff0d2e 0x10c441ac0ad0011)) (q (w 0x204c3c481f11073 0x49c5349043031a 0x187c3058a630a7a 0x1bec3c3823f1a6a) (w 0xf3c2df882508a2 0xa642b080f71d8a 0x8fc30f460b8006 0x1c7c6ec84b30f0f))) (q (q (w 0x2302435cec516c2 0x22ec8228899025a 0xffc0fd82450a7a 0x376434b845917a2) (w 0xa642b083cf0b7e 0x3dba22cc00301ee 0x3b8c6e88301083e 0x1544375814d0016)) (q (w 0x12b453183c90b12 0x8fc69a861f1cf6 0x182c435870308b2 0x3dc7628003079e) (w 0x25a207bc2990ac2 0xebc180ca090e2e 0x1a14534818d1eda 0xa1437d8bd10dd6)))))) (q (q (q (q (q (w 0x116638b887c875f 0x121427c84ed075d 0xa6407b89c304c6 0xc1e785bf0ac2) (w 0x3b1422940f79d8a 0x3abc45542638862 0x10e412188ef12ba 0xccc19f80091112)) (q (w 0x162214cc1fb19e2 0x15a42b783af8d3e 0x1f543c4829888a7 0x40546e9855d10de) (w 0x263c4ef85bf119a 0x276400184530c9a 0x10e482f429981ee 0xccc54080091762))) (q (q (w 0x15744ee8e7510da 0xa644ea877b0a26 0xfdc00189df0b7e 0x3dc82c80f7131e) (w 0x158681d8bc48533 0x2fc40fd8b1b1f61 0x12146e9800913ba 0x10c46ec88cd202a)) (q (w 0xc1e7826308a6 0x416414c80f713b2 0xf247c3460b81ee 0x82405688ab149a) (w 0x10c4004843311de 0x7ec7438f730a26 0x27743498cff1762 0x17f414c85bf0ef6)))) (q (q (q (w 0x277c30589d50a26 0x416214cc00301ee 0x374a07bc29901ee 0xe8c229844503f6) (w 0x1f543ad83d712da 0x3e7c56c90331026 0x2f2407b85bf202a 0x2fa214cc0f7140a)) (q (w 0x25b2305c20f17ce 0xcfc3ea8449076e 0x414c45c88971042 0x23fc0fd8225044e) (w 0x144c50984c10c16 0x22e2326c9e313e2 0x2bc11081f9028a 0x318440b85711762))) (q (q (w 0x332c55081930c9a 0x130430588ff1632 0x27c43bd85131426 0x278c2df82990bfa) (w 0xc07b8a17133e 0x3e9a14cc0f71856 0x12146e98bf1048e 0x2cac33e8623135a)) (q (w 0x1304409880f0f12 0x3e7c50990331ef6 0x28142df8dd9202a 0xf3c218800913c6) (w 0x98e14c80f704c6 0x203c3fb88390521 0x130421988ff17d2 0x98c4f8877b1426))))) (q (q (q (q (w 0xc50b89e30b7e 0x3dc615829901ee 0x3de10090728007 0x1eca131cf9913d9) (w 0x21646ff42998d26 0x182e28989de8ae3 0x2752326c4c11729 0xfd469c467d9f8a)) (q (w 0x1ece2958bcc8d2f 0x3332435c49314ad 0x9c631b82710c72 0x18e60c183f518c5) (w 0x27ac4678ea1058a 0x250e1998fe4924b 0x2644467820111e1 0x42c37c49d99e62))) (q (q (w 0x14b2502c58d1ace 0x5040b64a09869a 0x35f42424a2d8236 0x13e423785fa94af) (w 0x2532548ccb10c4e 0x86c466494d88f2 0xccc2214a9f931e 0x10e44ec8444961b)) (q (w 0xfd40048c0f0f96 0x264446789250306 0x2d7a492c6ff13aa 0x361c412861f0cc2) (w 0x3b1455186650966 0xf3258dc6ff0e3e 0x184c2c88397028a 0x24dc5618e550c8e)))) (q (q (q (w 0x1bfc15b871f157e 0x24dc37a4bb39632 0x1bfc58c8bb3104a 0xe0447d4bb3957e) (w 0x2f1682288bb11f2 0x2f1447786cf1969 0x5940b180e916aa 0x2b0c3238591024e)) (q (w 0x10a418283cd126e 0x184c27984fb072e 0x14f42a885690bf6 0x249415b865f075e) (w 0x1bfc38f8abf0762 0xc58d8bb30b7e 0x154449b4925879e 0x20945e889378dea))) (q (q (w 0x253437f8abf124a 0x27641e780031636 0xc58d83cf1766 0x209449b8de0924b) (w 0xf3c4928c6b0cca 0x1bfc38f8ec5157e 0xfd461049258006 0x16a445d88e71026)) (q (w 0x2e8a49bcaff208a 0x233447783f51866 0x7ec0f98937131e 0x12cc6c3861f024e) (w 0x1c7c76285bf1546 0x24de55f83b10dfe 0x2f641cb8af70851 0xf3c49b894d0c26))))))) (q (q (q (q (q (q (w 0x14f455f8ec50dfe 0x367462a44298ad2 0xc0249bc99113da 0x26425d9c9371ca2) (w 0x2ecc5e2cb3f1f92 0x64c0ec80851442 0xf3412d84250732 0x52c00481f31b26)) (q (w 0x13c41d88439191a 0x41147ac4bb38aa2 0x397a5e4d059024e 0x3f1c1e18d930ede) (w 0x361c5d98bc913f2 0x17cc635866b095e 0x13c46f0853d0852 0x3b1455f85bf124a))) (q (q (w 0x1bfc38f8657056e 0x1d5c5dc44298006 0xd5c412476f949e 0x7fc00e4925940a) (w 0x164401f8d769767 0x2f263138491195e 0x2ee23e1c2470f85 0x15a42c44bcd8cae)) (q (w 0x13e43328647090a 0x107449c8dd5104a 0xadc22883c11cbe 0x1bfc55f8ec50e3e) (w 0xe00183cf0852 0x303a20ec3270885 0x1c5c46044298306 0x11ac001445191a6)))) (q (q (q (w 0x4147b54003879e 0x41646d8a1311fe 0x3dc44d82131175 0x8044cf40f7a0e2) (w 0xec45c74bcf91b6 0x219439786fb0e46 0x169c4098a930faa 0x230c4b784c1080a)) (q (w 0x2f564bb8981130e 0x38bc5f4cc3b0a11 0x203c3c487f7181f 0x2b426085a71026) (w 0x7ec21b8a691eda 0x2f4429e901b1ba6 0x2f5482c843502ba 0x2d9c5f58bd10a7a))) (q (q (w 0x406c6e981fb1d8a 0x37642fe85bf0006 0x23946608fa297ab 0x306e4bb89871186) (w 0x130446a8c5911f1 0x10bc60d4c218b4e 0x10c4219824702ba 0x7ec5e8853d17aa)) (q (w 0x406c5b38dd317d6 0x17f47628dd90006 0x25bc55288e497ab 0x402a552c4350872) (w 0x260c43f8beb8a2e 0x26044c388c312de 0x283c73b871e9837 0x1cbc26086fb1122))))) (q (q (q (q (w 0x2a4c55d8af10b4e 0x111c3e587cd0fa2 0x10dc60d4c23880a 0x294c3e64c1b8462) (w 0x101429e8447075e 0x13048234a539846 0x235446b88751847 0x266c7a3888098af)) (q (w 0x315c529899911ce 0x294e0828a211b32 0x315e45a83b712d1 0x31862028eb1171e) (w 0x1cbc29e86fb075d 0x1f345498abb1842 0x31862028c610f96 0x2b409683b71b3d))) (q (q (w 0x22ec46088d71132 0x2f8c7614c6198c2 0x3184462899911ce 0x306c5298243020a) (w 0xc2df8aa502ba 0x17f40fd8bd51bb2 0x2a3e5478eb094a7 0x10d4202900f02ba)) (q (w 0x23344c789dd13be 0x294c630c9e312ee 0x17f46ec80030b7e 0x3db2529c1fb17aa) (w 0x30ac39583010d26 0x4146108a9310ca 0x7ec552815d1836 0x2f4429e82850df6)))) (q (q (q (w 0x16fc0fd8a5318c2 0x2f542fe8dd90006 0x3b142298fd4820b 0x23947a3887e88a7) (w 0x294e4c088c31306 0x283c47d8ebf1a1d 0x294e2178a52954b 0x1da40f681b9018d)) (q (w 0x1b2473a88530f12 0x22243498517066a 0x23344ee89df11de 0x5746cc8a5313c6) (w 0x2fc412381fb0862 0x114c3008dd3020a 0x376400185bf17aa 0x10146c240c78bfa))) (q (q (w 0x41647388f711c6 0x6e6056817d14c9 0x23fa082c451020a 0x41608288db0372) (w 0x10140568283154d 0x263c4ed88ef12ba 0x57408289e3119a 0x21e415e8327063e)) (q (w 0x2f6466f834b0d16 0x180427c8ec517a2 0x40546988dd303f6 0x4162fe8dd9018e) (w 0x13e4082883f0509 0x2f446988bd90c02 0x376476280c7202a 0x4162608a06818f)))))) (q (q (q (q (q (w 0x376a0aec51517f1 0x9b473041b99d9e 0x121421a897c8507 0xd2e2f685f1197a) (w 0x348c030809d031d 0x2b2454985050b4e 0x130428a860f102e 0xd2c4be87a680c3)) (q (w 0x21da04ec003018e 0x23e447488dd00c2 0x27621a809c831f 0x17c465e82710909) (w 0x414440434b8bda 0x20340f641059332 0x164429e8c3088a3 0x10dc82f44538b1a))) (q (q (w 0xd2e1a58c6c8bfb 0x18204ec0c7013a 0xd3443f822302ba 0x36ac2fc897910f2) (w 0x26044b8896f0982 0x6dc00185bf1212 0x27441289ad018e 0x49c75e47a7886a)) (q (w 0x1c9c43f84530762 0x19ac11e88e51e9e 0x34d45b3861f1f1e 0x254a406c97d0b7e) (w 0x254a41fc97f0e2e 0x23362fc84f320d2 0x25bc00484c1101a 0x26b406380031302)))) (q (q (q (w 0x20363d3809d104a 0x34d45b3866b16e5 0x20324edc5f11d8a 0x1e247e1480d886e) (w 0x169c056881308a6 0x14f45e84a0794d2 0x3db42608a0714a7 0x276c4e185bf0012)) (q (w 0x27441289ad018e 0x2bea3d3c7a7101a 0x27e47ed8a69041e 0x31c4ed87a7140f) (w 0x203404e8825135a 0x1f1204ec09d20b2 0x10bc4be88cd047e 0x10c41a58825135a))) (q (q (w 0x27604e80c70006 0x19321a5c42f12ed 0x96a3d3c80f1656 0x68478847c5832e) (w 0x20362898a0e8343 0x3b143758c831a69 0x17b42f8875506ae 0x2ec42208b4486af)) (q (w 0x20ec57c8a81108e 0x41ac42344418a26 0x25441658b4500ce 0x19ec129882b0f46) (w 0x100c2008441172a 0x13041e986930a26 0x261c4b7898312f2 0x18fc484898112f6))))) (q (q (q (q (w 0x2c1c59e467b8626 0x27c44f589ed0c9a 0x20ae1448b848eab 0x20ee37c8bd714c1) (w 0x233624b828d0ca9 0x1b742df84350cf5 0x31c1ab809d0006 0x144c2208e748cf7)) (q (w 0x25e4004864d0666 0x26044c3896f1306 0x65c17383ec8883 0x397c6208ddb0026) (w 0x50477281d893b7 0x9b41e6816302c2 0x1bb42fc84fb13b6 0x10dc1d787270ade))) (q (q (w 0x16345eb85890c8e 0x19ec31184410346 0xc04e80c706ae 0x66c3e249db8b7e) (w 0x141c260880c8f8b 0x3ad42c8480d8a12 0xadc39186471cbe 0xfb421b82d50e3e)) (q (w 0x23c23e2c7c504b6 0x36643c481ed031e 0x16a4070881314be 0x6dc2df81750386) (w 0x1c8c13983cc94cb 0x29941f682e7056e 0x32cc81d81470066 0xce004800b1996)))) (q (q (q (w 0x1f12532c26313e1 0x17e427984fb0066 0x15442b486f10dd6 0x188c22089db0a7a) (w 0x27406383570cf6 0x412019c5bf0006 0x28846cc818f15be 0x1634279812701d2)) (q (w 0xec476382b50bf2 0xadc393856f0dd6 0x188c3aa80031f8e 0x10dc62080090b7e) (w 0xc2208667036e 0x75c1f785bf0c46 0x10542088e5f039e 0xd5c31184410066))) (q (q (w 0x16fc001809d018e 0xa2c32940338cf6 0x334c5a24105892e 0x2426083330a26) (w 0x261c4b7898312f2 0x2a3c59e418f9302 0x1b1c3f98508836f 0x33546bb8657090e)) (q (w 0x29942608333015a 0x27ac4c889ed11e2 0xccc72841d78012 0x65c0d08809121e) (w 0x95c1f641a18336 0xa2e41d8a610aa2 0x266c4b483a50891 0x30c4cd44419ca2)))))))) (q (q (q (q (q (q (w 0x3d4c107905d133e 0x2ad442383190882 0x20343fd8ac90faa 0xc440408327012e) (w 0x684145801505aa 0x35dc5f98657090e 0x13e421b81d719aa 0xd5c0c78d5109f6)) (q (w 0x68600484810b7e 0x2c24b8d1d0ca9 0x216444e41a18342 0x6469d871d02de) (w 0x279c78f801513fa 0x2fcc37c86f50b0e 0x10dc66a83dd1aee 0x75e20a8d510012))) (q (q (w 0x3c68e86670ca1 0x73c0eb800b092e 0x12040d081d5082a 0x16fc1ab818f1aa2) (w 0x6860968e2e831f 0x75e4b488fb116a 0xcc4d6818f0bf1 0x31c00183570cf6)) (q (w 0x389a019c09d206a 0x275421a89410bfa 0x27744ef869306ae 0xcc4f18977131e) (w 0x27406380030b7e 0x576106815c8067 0x2b2467388471799 0x3d3c42c82911146)))) (q (q (q (w 0x244a9843311ca 0x25e426086930862 0x10bc4c089871306 0xcc1a583570b7e) (w 0xce04e80c70006 0x49c2828de71c5d 0x203c22987890fee 0x29a42d380ad1026)) (q (w 0xa2e256861e831f 0x1be40dc85890472 0x3db4260818f0a7a 0x209421a8009086e) (w 0xc41f8ec51a6a 0x63e2df80c70066 0x1b1430786411fb5 0x2bc43fb88171b9a))) (q (q (w 0x203c54986930a26 0x294c26085a70602 0x27e421b8c2b1eda 0x270c001883f0b7e) (w 0x10bc04e8033031e 0x41640198003107e 0x1c5c4bf40338066 0x13e427682dc813b)) (q (w 0x120424185f8831f 0xc46001883e85bb 0x2c0a1a5c0c706ae 0xbd4393823d0d52) (w 0x2d9c3358a891b22 0x291470f42f59d8a 0x30dc3e584490762 0x412c18b84d31476))))) (q (q (q (q (w 0x28846cc82bd05c2 0x73c0e1823d07da 0xfb20e7c5f103f6 0x1b04181819b082a) (w 0x1bac61b80bd09a6 0x12cc256871f0b12 0xd5c2f881cf0c3e 0x34d417a84370012)) (q (w 0xd2c21a85ed1d8a 0xa2a0e7c0c70066 0x16340dc85890cc2 0x34d421b81cf155a) (w 0x31c019834b1d8a 0xc420e7c34b085e 0xa2e0e780330ef6 0x28ec18b80ad1eb1))) (q (q (w 0x3aec0fd84490f96 0x1c8c82583b10732 0xfa468389130e06 0x10dc33682bd07be) (w 0x1b4c357868b064e 0x13e427982dd10f2 0x17e40c7800909da 0x2f443758284831f)) (q (w 0xedc54142858d0a 0x63c14242dd8442 0xa2c27684f9018e 0x270c3bd8d310bf2) (w 0xa2a019c033039e 0x3a2a019c033085e 0x15a42b781a3056e 0x7ec1198fa2818f)))) (q (q (q (w 0x28c282850b0c3e 0x1f0c218887f0012 0x203c3c487f71636 0x14f426085a71026) (w 0x25dc2df89251302 0x2a8c2f985eb0bde 0x28a4304418f92fa 0x5f40dd84fd01c6)) (q (w 0x23946ea8eb52076 0x115c1e6814d0492 0x7ec33088a303e6 0x12cc6f0861f0aa2) (w 0x1c7c1d88d87096e 0x1bfc6008abf16f2 0x2a8c4a9897712de 0x63c2f988c312fa))) (q (q (w 0x3a220d1c0030066 0x364c55f8b791272 0x2a8c0c781a30dfe 0x63e001897d0066) (w 0x205c5d887f11305 0x10e44728f351526 0x23947a78f428347 0x2a0c0d18008839f)) (q (w 0x2afc3f883b11306 0x25dc2df88c30436 0xf4437f896f12f2 0x25f401986ff013a) (w 0xc4c0818f12a6 0x2421981ce8347 0x230c4c089770862 0x307c04e41cf8006)))))) (q (q (q (q (q (w 0x68c37f81cf18d6 0x25e44a9897d0066 0x1df20c7c003031e 0x144c5208bb1024e) (w 0x73e0b081d88347 0x254c0c784f10139 0x2b7a001c0330006 0x8c430f409d9e1e)) (q (w 0x2b7a142c52b031f 0x24d2145c0a1067e 0x2f2424242f5886a 0x11bc2f7863b086a) (w 0xcc3138a911962 0x85c43b43038006 0x86c4f643119176 0x83c471434b91ae))) (q (q (w 0x37ec47c435792be 0xf7e21a800287a3 0x217c33686db1d3d 0xfa61f588251586) (w 0x3a32220c6ff056d 0x32a469d89fd05ba 0x110420b84131b62 0x104c20b84f307d2)) (q (w 0x31c30985fb0e72 0x1bfc00185bf04ee 0xf7c00480331636 0x2b0c7968612818f) (w 0x1bfc00188251a62 0x3dd213bc94d0066 0x184c20b83df9cbe 0xf0c13b83af0ad2)))) (q (q (q (w 0x31c7628abf056e 0xcc37f80031636 0x1a040d783ec818f 0x115c0f98dd5029a) (w 0x1544556861f0cc2 0x1c7c6f084b31b0e 0xc0c37f80031546 0xcc0638d930c6e)) (q (w 0x105c15b8e5e835f 0x253469886130826 0xc0c37f8003035e 0x10bc01980c71b26) (w 0x66c0ec40c78006 0x5840b18259035f 0x2d7c1bb8d8710d6 0x375c412830f1586))) (q (q (w 0x1c7c332866b157e 0x23ea13bc6ff0832 0x24dc5aa876f03d2 0x297c5108d991d4e) (w 0x72c6c38d4b024e 0xfb421b81750386 0xdcc1e18ec70012 0x1ab43408e5f086a)) (q (w 0x1a442df82771b26 0x195c55f83b116f2 0x19ac33285f31bbe 0x2af463586ff0e3e) (w 0x17cc517842f0832 0xc06385f70bea 0xc42001cff30066 0x34c47014033a082))))) (q (q (q (w 0x2252063c00317a2 0x31f469a41c38a5e 0x31e5a380c68397 0x274430b8cdd19b6) (w 0x34420f4c9bd1402 0xf0448042778cda 0x2f7c09888e28607 0xc3e1a8859e8263)) (q (w 0xc4635484e30dad 0xdce46983ff12fd 0x2f21d7c1b31649 0x345a1f4c5230d9a) (w 0x28cc5a8446f952e 0x2840f7448183d6 0x13ee04f81ee896f 0x27bc6fb8571116d))) (q (q (w 0x8be123822f0482 0x2b7a27ec4351309 0x3c3c1998a4f0f4a 0x38ba295c0ad0666) (w 0x1b2c1d688530f12 0x398c19a85718f5e 0x27ba2cfc0ad112a 0x17ae28585130c3e)) (q (w 0x68a2b8c0ad0ae1 0x27bc46c8a190bae 0x3a4c30d868d0842 0xc9c22d839f1b12) (w 0x167c12085eb0ae2 0x1c8c7438a01015a 0x2d0450a8ce70cae 0x68e0e68ec10792))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,133605495619799),(3,31738066279019207557824551),(4,1425454),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,657604719695413264),(17,533621244138844323328230513679004439027726),(18,2535548817783202240660741470543901),(19,1094504467595583690),(23,127242025229758921382625287),(24,515043509127709532471063355532),(25,711654512695713825),(26,1085494517749588166),(33,15637995687),(34,134156727967970),(37,1139543212648267957),(43,14362820694),(47,11584825526706659319834),(48,145656971797817563039802907948494673379345),(49,86742825904327642453377050),(53,1445717609303212064),(56,6494024117452704669832),(63,1094495120404078731),(71,76472122120488911333630093),(73,16980517057),(74,515044717463179285298995609736),(76,54837267154132689459542323985201561671),(77,309514329630138465305336471574),(78,160948829608218254740908326926),(82,122406174417886809864421391),(93,95668115996815),(94,1062978719844090060),(97,13577366650333239771233),(98,3579082699059637731345),(99,69521647356570215724417218),(108,126453636219014),(118,139104530170044),(121,58654213782778251633642296189116481565),(123,864778000343957537),(127,127242468005662085500534803),(129,8117414157133615882380),(130,1044962121572753543),(135,133605830647955),(137,1099011914909302969),(140,716158662817660982),(146,64078972100324597892792456),(151,10551929449170115747865),(152,117658348617751),(153,1085491220019667089),(158,118477903405421912725274630),(167,117657945956491),(171,1062960574143217718),(174,436899746356125713),(191,15101296673),(192,76171182131347190670123219),(196,117570471193471488694116358),(199,123709018071185),(208,10551785333982039891993),(209,599221315330137586061222871071),(210,1040455773099180166),(214,837756402579759239),(215,56826413324833400558813323),(216,981886983952629915),(217,878304192523108507),(219,309519165923766780676683456544),(220,968389380619354264),(221,10551785325185745502233),(225,8929309622894704082960),(229,4908915121298927836564649309388957),(230,1982694),(231,465521373494125413362618785932),(235,86447051251253678101094432),(240,1094503917570736158),(244,76171255945344532643463254),(264,711654513233231905),(268,864776900026572833),(279,599221315625425135269046878263),(296,2312459644815663473045342135779359),(297,194621209362531),(298,873790146729820294),(299,873792345753075846),(300,873796743799586950),(301,124804368777350),(305,8855491120847081283680),(306,14905419600110310195234),(307,873791246241448070),(308,873793445264703622),(309,873797843311214726),(312,15504023726),(315,16174817449),(316,1026919682631073959),(317,127558851551271),(319,2089335797133173826439968242941962),(321,9298244509318174343337),(322,123708548309137),(323,10847144912192706764806),(325,34154552733062029826506769),(327,95668787273862),(328,1504264404458881038),(329,126455112851590),(330,126455515504774),(332,109412398870107955571154991),(334,197919140020263),(336,37783101309053563839152154),(337,16616688727486171559200521059907477510),(341,37783212016548400826384464),(347,1999017),(357,10994520702001000833034),(358,16376144025),(359,10994736881380184383498),(361,963817603619627039),(364,321263112565330333312722423503567937839244),(366,34155733486830477375823897),(369,837765199746654346),(370,1053944579064430763),(371,1053937981860438154),(372,1053944579064422538),(378,12549799982),(384,16108011632),(385,14295769269),(389,41875144472763757057525538908229812372),(391,8892285521011236413613),(392,1085496716772851885),(421,8855446047466539458593),(427,1008893182312103969),(433,626470506071744914045481230512),(438,1292559484488859662),(440,282280554095039643588122443794),(441,8486340029207381065789),(444,102266662445202),(445,792729752825872427),(448,34156102444244243623182365),(449,72845455256526777952116878),(451,1053911039865626678),(452,1032515439619671655611281924127),(454,63140865383266934065693321275441217602),(455,16174620825),(457,8412728724088966873233),(458,139102986346675),(471,986395533261389980),(478,14462504088657352523800),(483,8412710711340396249223),(488,1053962170175938590),(489,571966081251154743316080975932),(495,9335147001362890719400),(496,1139539913039519931),(497,12802603372845937917984),(500,72846451650959024357851345),(501,132506990731472),(516,247614909629780805311978291224),(526,1441249191900184632),(532,1022612225890252600466699935773),(544,16980533417),(550,12953460790),(551,8855491084563197567006),(552,32342160285446053338234894),(553,7932775542222855159822),(554,963853886832238615),(555,134153103483032),(556,9664520208),(565,16309051578),(567,11621863147636018077725),(568,1950162546862784544),(569,1085484071449370769),(574,138554707157193),(576,86445058993852977741291542),(580,2028456387322249135360833805762570),(581,126454440845342),(582,309519165813032273038830600224),(583,12027736550504451858438),(586,116010960453811),(588,117661167575174),(589,126457260597382),(594,12987070839973862924320),(603,1288047087694561297),(609,7017998479299053705291418459914246),(611,12175328519691929477130),(616,128657491853515),(617,119860459298954),(618,128656552321162),(619,128657491845258),(624,517249969260297448407461202620828797698114),(625,129206173704365),(628,8560329705974331408578),(632,139104530292967),(637,10551749296938616537105),(638,133052651946042),(656,132506990731345),(661,4169256924873861890079),(662,1085494517279621265),(667,131956429430928),(668,10603913246),(669,869293696008462390),(671,16616688732437931716369072554770653190),(673,12470512451469814947858),(682,981902380739747986),(683,1089990970819895442),(686,7707909931336695836263705259753531),(688,64987437370481044064665735),(689,309519165923789298674753200160),(694,7859263322892843270280),(696,279805883901532698650211516447),(711,102266997989527),(713,14430003350),(719,4908699685273573723696596567457823),(728,133055739748507),(752,1139544312226996437),(757,1089959078405218385),(767,3023201),(771,8892357580805304238225),(773,1080983763846643793),(782,3579078226246335963158),(784,1657386792259166225),(786,118211795427475),(788,711652314142883979),(789,16242229475),(790,16242262243),(791,981871590654828571),(796,27808651491859996669722653),(806,13356005721448725102683),(814,1621353597059530792),(824,1080992019110232232),(830,708169410360627974135089586208),(838,869295894763380881),(843,19647221496230696194383889),(847,1099011915245043911),(848,307042076882487431396084695084),(849,7383693401798483610300883088785451),(858,11585037196439035723823),(860,1135039063399416012),(861,1135039063399415980),(862,1585388572453380128),(863,76171219020335037466517712),(864,1135039063399170220),(871,981870484633411611),(879,37781330205429361757511722),(882,940939013525403965817992208413),(884,4612203982417885093917),(894,1675403390463148084),(902,1135041812513841332),(909,1765473732937826358),(926,1053944571010342955),(929,626471413208890032881357258924),(930,14351864145614343323654),(931,3121521),(932,14499438098204019736582),(933,12987588745134581661728),(934,14315123789751604543522),(935,14942159955973048975366),(936,15089733908562725388294),(937,15089887040847405711394),(939,3023169),(940,3514655),(941,3547451),(942,37783101309053563839332412),(943,14499591230488700059682),(944,15571148995),(945,3350793),(946,3318029),(947,3481873),(948,3547409),(949,14647165183078376472610),(950,539769061058762446553242501160),(952,3449113),(953,3547417),(954,710651029405472784137509625887),(956,3416349),(959,3023135),(963,123709018349725),(964,3547423),(965,14794739135668052885538),(966,14499591248083033849922),(967,3187015),(968,3186983),(969,3219811),(970,990912324880752787),(971,14647165200672710262850),(974,3350823),(976,10551947470166701637663),(977,3350827),(978,11843057419692470886414),(979,12802603399237438554203),(980,76473561128674390548431036),(981,3481903),(983,34155991687194967395319822),(984,11806479192865622130736),(985,123708548259985),(986,1292586425543950368),(987,11142306355109513519118),(988,66497856833787026402918545),(989,1878069771875614780),(990,13578424996245335941165),(991,76472970819354333076275345),(992,123709823328401),(993,123708548587665),(995,3350845),(996,711649014735487006),(1002,3547457),(1003,3285347),(1004,111234162421339913628229664),(1005,3285357),(1006,130306826453197),(1007,72846193360510444545245341),(1008,14942313105852063088706),(1009,15052993570294320398402),(1010,1035908187906162790),(1013,55497419007053436558229601451265015874),(1016,16376537319),(1019,3481935),(1020,3514703),(1022,282280555275775397087943393298),(1024,1089951383434608754),(1026,2892119),(1027,1360113478899417105),(1028,1080944184179867760),(1029,37782879758955350617096239),(1030,100954161428872561898864654),(1032,1418702609883824188),(1034,702641815480746012),(1038,13577312604388260847663),(1039,1053922586415644778),(1041,1288047087694594065),(1042,15705358563),(1043,1090000867430719627),(1045,127006881996969),(1046,896308694488260742),(1050,11677196303),(1051,279807093823562070999276314638),(1052,12952264719),(1055,15436562490),(1056,26296350451642499535708185),(1058,596756919013758955509357445152),(1062,76473265980763713637466300),(1063,32342160285472444234817567),(1067,35365286459720864111280180),(1068,34155733486824979280683033),(1069,15503794360),(1070,11585118278274758623261),(1071,1026919683100868776),(1072,1558304301049856026),(1073,11806208973589243494429),(1075,309514329630138468605683433504),(1076,9003105606939157643476),(1077,118210990121095),(1080,96718234826095207838384153),(1085,8670987639222433071242),(1094,19647258425742143007178777),(1102,684627416971264024),(1118,32342160285460896812359702),(1119,1878102208072613948),(1125,851283145185796150),(1126,1040455773166362759),(1135,66499000473371151367766155),(1136,53199119357155448965939336),(1153,2951794321361710825489),(1155,80273610948662),(1157,837749804301860922),(1159,864771402066083904),(1160,34156139261156903793066016),(1161,1026919682631098536),(1162,14315123807345938333762),(1164,981864992377716826),(1166,1008886590141939808),(1167,64080595611984007657504902),(1169,1562766664964194318),(1171,11585118263981107462170),(1173,11585118260681968443421),(1175,11584848044704326213661),(1177,1135006073687965820),(1180,1139544861915488429),(1182,626470204061682465020520759490),(1183,2329486767356351424437063343924869841002446768916767563810),(1185,87418758242353),(1186,127008022667399),(1187,76473265980769211464089794),(1188,2974049),(1189,8412701696994047139994),(1192,123616834470152191827386402),(1210,14206428078128464511811598),(1225,8265123235304366096417),(1238,133605831188693),(1242,133605831123122),(1249,1135030266232520905),(1250,1049437680767467574),(1251,29319845736439718850330655),(1253,14020088509750865256508),(1257,16913186940),(1260,1008911880251736097),(1267,1008905284121591904),(1276,15436873824),(1278,1080962878159519856),(1282,1094498968695095482),(1283,1035951072483721249),(1284,1085494517279613073),(1285,1035926881885814886),(1293,133605361377478),(1294,13429788191944845393964),(1295,10551929453568162258958),(1296,1080969473349263407),(1297,1504264404458881094),(1298,14430126151),(1299,11142049619144025038865),(1300,3383583),(1301,2629919),(1302,7932820613957418115208),(1304,1292568831210160160),(1305,10551947470165694996502),(1306,1292568830941724704),(1307,8264979067335235330075),(1308,1094503917638443206),(1309,3383599),(1310,12986944725439260139551),(1311,2398346971400487747601),(1312,34155733486820580227538966),(1313,3383611),(1315,9335079443522806939842),(1316,4787213233618450788608549353701516),(1317,123709756276893),(1318,309519165923712734181814820878),(1319,11806425149669892284448),(1320,8855419025868775497821),(1322,15839617219),(1323,4685801187413691864390696734933126),(1324,10551947470165694996494),(1325,86441775180659589822799886),(1326,11142315338119512449038),(1327,1008911880251637793),(1328,8965991420966902775942),(1329,118211527385238),(1330,9298240005718076661856),(1331,10551974489564368805902),(1332,15436333086),(1333,2629947),(1334,309514328670813196232205615135),(1335,1139543212648366288),(1336,139104530088114),(1337,19647258394216945615552526),(1338,3121505),(1339,16376537289),(1340,12952387614),(1341,282280554205729115229634494482),(1342,7932820615056929751176),(1343,6973580914923319853086),(1344,3514721),(1346,1445708812874547232),(1347,29319845686888028321480733),(1348,132506252288160),(1349,2951812344557387202574),(1350,166581380890638),(1353,3383643),(1354,2892123),(1356,3416379),(1357,2580767),(1358,707150362641645626),(1359,8043645193034236903457),(1360,1134987379708313724),(1361,9335079445721964413122),(1362,326709956584934163515319547520532980408334),(1363,19647258394225192422604814),(1364,14765744323),(1365,11806749441829015871520),(1366,133606435086515),(1367,12885614656),(1368,14362869824),(1369,14362591262),(1370,3547439),(1371,1884374),(1372,968389381894381715),(1373,3416445),(1375,16980533432),(1376,10670784566),(1377,139104530219186),(1378,139104530301148),(1379,1094504467595583658),(1380,3383631),(1381,2892111),(1382,3416411),(1383,1013416029299310728),(1384,16980533480),(1385,2744607),(1386,9334975834338937225364),(1387,132506654843053),(1388,1134992872366907451),(1389,8929061886975671803965),(1390,133605831139541),(1391,19647110820264355939139598),(1392,1878069771875745852),(1393,16309330130),(1394,14508844000472858901004302),(1395,131956496572573),(1396,2951812335760220307470),(1397,132505111175335),(1398,8486340030308973068315),(1399,777497073694557694128294322202),(1400,3481969),(1401,2170465435547780508135207559380998),(1402,1135030266030686301),(1403,129206173802669),(1406,11806208971939372072977),(1407,711654509138894875),(1408,986406530189934742),(1409,7084382987553988771984),(1410,37783211921949166198521888),(1412,7674750867052342616200),(1413,9298244509318241714379),(1414,11806425149670160793647),(1415,1855518784631537696),(1416,1445688469694595098),(1417,19647258443769736931311642),(1418,2028404386284037923462673126735878),(1419,2028404384168011861222355525255174),(1420,133605092483219),(1422,11142315338119445266446),(1423,19647258394225192691040270),(1424,128100621664310),(1425,8265127720761850642528),(1426,14698438810),(1427,19647258443765338347929626),(1428,3121467),(1430,32644945066126123295170586),(1431,139104060407989),(1432,11585073225236054728730),(1433,1049431081818857606),(1434,3416427),(1435,139102516641949),(1436,1099005317906882770),(1437,1080943079768596527),(1438,14020088508102268911676),(1439,1008889889078911009),(1440,16175128760),(1441,1094495120404332698),(1442,13577366650333239574576),(1443,8412728729038447247554),(1444,7084252354570109820987),(1445,120410617782426),(1446,128108205932745),(1447,68917073743777162006716566),(1449,1135040162575450324),(1450,131951059804241),(1451,1013430876867543199),(1452,1900661),(1453,12765583798204147130397),(1454,860217),(1456,1099010265910640840),(1457,58337054090517623562469515),(1458,68917073721255861844885649),(1459,8892357587952331268290),(1460,138554707345620),(1461,15101173920),(1462,139104060407869),(1463,133605361377430),(1464,31738066224962816010682402),(1465,9298244509318241714380),(1466,1094498968963555482),(1467,1013430326775750810),(1469,783705503623798799),(1470,8154384215269987958920),(1471,3579078221848289452046),(1472,1292583126337929242),(1473,27808651491856696322809878),(1475,127007620407462),(1476,1292566082363932698),(1477,1053963273782313164),(1478,1002758937318736161087940681743),(1479,11806479192865420607517),(1480,1094507216374653102),(1481,73752592532275843088703636),(1482,13356005721448725102666),(1483,132506654998704),(1484,12986944727638752886807),(1485,12765628834750780399645),(1486,3948044635120968810538),(1487,1292586425275514912),(1488,29319698112917294823981070),(1489,10551803340134145040406),(1490,68916704768357243251392650),(1491,708171221535739103332985470998),(1492,12765709902292852490266),(1493,29319845736440270149648410),(1494,1085495067505270953),(1495,1139539913509396685),(1496,1585329197751697440),(1497,44131105699797611298676765),(1498,194069171617862),(1499,29319698112917294823981078),(1500,1657386792527921249),(1501,61057026490673648194666635),(1502,94904624852840169098043423),(1503,55616491349509745386070151),(1504,8966176093294126874824),(1505,9298244509318174712016),(1506,1008911879848984609),(1507,596756919013758955509357436960),(1509,103916332540050),(1511,9298023790048297885727),(1512,1035946125889700034),(1513,12507189738243388162054),(1515,14430126215),(1517,123617277192009961460531234),(1518,1884247),(1519,117657944973335),(1520,1508768004824694864),(1521,864777994169081871),(1522,133605831123154),(1523,1562802403186180128),(1524,1504320478007975950),(1525,37783101309053562094067729),(1526,15906644173),(1527,1058466873409683661),(1529,15503999145),(1530,12765709907790410276893),(1531,3579082725450802528270),(1533,86865042857999),(1534,986403780672577675),(1535,9003002017000365203609),(1536,1094503917571203273),(1537,129758144512075),(1538,15101173963),(1539,4612172457219889520669),(1540,133606837903573),(1541,1914091971287842864),(1542,1032515441575152628765896966170),(1543,827030392371169713526810075150),(1544,127006881423399),(1545,127000640020519),(1546,1657386792527601681),(1547,2951812335760220307473),(1548,4169297444625050714129),(1550,1094498419207758029),(1553,37783101309053011197304846),(1554,1873559573903409184),(1555,4169450606599229603872),(1556,27808651527870649867649046),(1557,16913318012),(1558,309520072064724675183499501597),(1559,4612208486017445355549),(1561,1292568831210225696),(1562,1139544860908806301),(1563,9298240006267967611082),(1564,76171292834334579537576138),(1565,14428987415),(1566,792357796324418850233786949664),(1567,34154552733070276230897686),(1568,15503532185),(1569,127558852821179),(1570,120960977551387),(1571,1022604971449958754996294475818),(1572,97318457368710),(1573,14429634643),(1574,1507445),(1575,958521),(1576,5903674262249538740366),(1577,1445717609772875824),(1578,34155991687204313848217632),(1579,1080947480969355321),(1580,12765709898993713274909),(1581,132506990731440),(1582,544757697290793403921059741836),(1583,14429085767),(1585,27808651491857247890653210),(1586,1062978719844114637),(1587,100957333674372041076719688),(1588,118211594150041),(1589,9335079443521531822237),(1591,1094503917638443182),(1592,2744641),(1593,8597011493599558443158),(1594,16980025497),(1595,11806353092076122865689),(1596,14020088509751939129436),(1597,1089990971021230278),(1598,1089998118048161993),(1599,1085494518957662409),(1600,1558361475721682970),(1601,127008761372873),(1602,127008023060630),(1603,1085495067505336465),(1604,9335137998014275797193),(1605,132506990485680),(1606,118210788843673),(1607,1012735900393173226457181380626),(1608,1058466873409265803),(1609,1058466873409249419),(1610,76473561092630749182853276),(1611,1085496717980950733),(1612,8412584596254762442891),(1613,37782916796570231252451357),(1614,8892199941622528737425),(1615,8412728714190879137937),(1617,76473524271219989225734338),(1618,851282595832750218),(1619,8966104026352293486731),(1621,73450582456301171074187318),(1622,1072075721095066102517565890574),(1623,127008761258150),(1624,73450951463264434129682626),(1625,127008022642823),(1626,29319845686869884500394006),(1627,131955691233424),(1628,16980050101),(1629,1089990971021205705),(1631,120960977158219),(1633,64079857652130375701569672),(1634,1135040162575450313),(1635,8412710713539151020189),(1636,2150183021712667094620374800023562),(1637,127008022716551),(1638,1044962122310992040),(1639,1139544862318362829),(1642,127558852821166),(1643,8892357563211104788625),(1644,1135040162575450333),(1645,9298249016766092837085),(1646,138554707419337),(1648,114859759342597481028870176),(1649,1135035757280059467),(1650,1139539913106604205),(1651,15570837657),(1652,132506655146158),(1653,11806479192865622130720),(1654,1819511980663832616),(1655,990912328638898323),(1656,11806479192865622065184),(1657,101716503879814),(1660,8560329705974398525614),(1661,557129238669591922963502260255),(1664,1135041812513849533),(1665,1139539913106366621),(1666,139104396075177),(1668,37783101309056312685494304),(1669,15570837665),(1670,1139531665762648237),(1673,1657386792259428400),(1674,1914091971019546672),(1676,34155991763780352531103776),(1677,12765561280206480253002),(1678,968382784556294282),(1679,1094503917571096746),(1680,14020088505352482938909),(1681,1558304301117038618),(1682,309519165923712737481087778833),(1683,119853948690486),(1684,123615100291544634567647238),(1685,11806479192865420779552),(1686,114859759342597481028821024),(1687,117269494144196338226946082),(1688,8486497687635838435522),(1689,122407096840658888262115334),(1690,8412728729037172129949),(1691,1089950282311655439),(1692,2398346971401226027025),(1693,98967590600758),(1694,29319808829438023770046493),(1695,623965304708415998803279527983),(1696,120960977551507),(1697,1630361895557619754),(1698,29319845736440270149992480),(1699,34155733468821026131673119),(1700,869298643206905910),(1701,70427603630808318149271692),(1702,139102986313901),(1703,8892195436922919960721),(1704,133605830910133),(1706,869296444452053046),(1707,10551947455322220896270),(1708,1008893188419747873),(1709,309519165923766777377276010522),(1710,76472970792326687394119834),(1711,1008921229120831632),(1712,67707778714526292569571424),(1713,873796744135131270),(1714,1094498968695120058),(1715,1094498968359354514),(1716,14020088509751536091181),(1717,1094498968963571890),(1718,1094498968963571893),(1719,16616688737389691836617105506075492358),(1720,8966135553749580988562),(1721,70730278001252019729522835),(1722,8043748777478558138458),(1723,1040455772025503878),(1724,8043645190835213647905),(1725,11806208973588706598929),(1727,968361341193633816),(1728,73450766964291902170104012),(1729,8855274904080005603375),(1732,134706416558269),(1733,96718677547955175890878481),(1734,132506655146150),(1735,11585118260682304167978),(1736,132506990543049),(1737,139104530292962),(1738,129207784546474),(1739,34154737214013565804191761),(1740,86871082655759),(1741,34155991790795351010713614),(1742,1008885488952279121),(1744,1135039612953428137),(1745,160949132097932079029763121166),(1746,9335079445720555077792),(1747,14631485530),(1748,837768498281513018),(1750,810742502202261534),(1751,202865264640014),(1752,864790096045736000),(1753,1135037413930442924),(1754,9298244509318241452204),(1755,1094503917571063974),(1756,1094503917638443174),(1757,995415378779332754),(1758,1053962723422060682),(1759,7416311777694326096007),(1761,1585329197751664672),(1762,123159598211216),(1763,72846340947976033335263408),(1765,1139543212648366256),(1766,1504261105521393734),(1767,1504261105521393678),(1769,9298172442926768193692),(1770,139104530301116),(1771,9335151511563211866284),(1773,968389379210018962),(1774,8412728724089973784721),(1776,1049465171444646082),(1777,1049465722005807314),(1778,990912328102027403),(1780,1094498969366208720),(1782,7416311777694326096017),(1783,123709018349713),(1784,7490215850328657715346),(1785,139104060137653),(1786,8892357587952868163778),(1787,16241639454),(1788,1099005867662516396),(1790,1062978719373934731),(1791,1581102),(1792,990912328639144093),(1794,1139544860908757149),(1795,134156727967975),(1796,1080969470195408960),(1797,13355929156955920621615),(1798,9298140884736309698590),(1799,941344690761965702),(1800,127008761045161),(1801,7121294485151041167390),(1803,869296444452093982),(1804,1058472916629209118),(1805,129203219914782),(1806,6678437513345541177480),(1807,118211594494136),(1808,1085473625149415478),(1809,95661135749135),(1810,131947905556534),(1811,34156139337732941200875552),(1812,129758144315435),(1813,129206643695786),(1814,6789217058629136621704),(1815,1288055334098952214),(1816,8117288055237624733713),(1817,1288055334031802390),(1818,8117436675124839587857),(1819,123709353820320),(1820,9298167906338033598497),(1821,716156463526002742),(1822,118207903088787),(1823,596757225045819665082477830289),(1824,37783211921949165929889821),(1825,119860794843274),(1827,16175112368),(1828,37783101309056312685330464),(1829,7084252339176946802713),(1830,7121168378859754864656),(1831,8707921672960638042284),(1833,76171182131329593450250374),(1834,1139544310817661106),(1836,37783211917454912755327005),(1837,128103306305670),(1838,878307482668359705),(1839,124806650757288),(1841,1089950282312196177),(1842,1099011914909573335),(1843,133605361377415),(1844,123615100178952994481725446),(1845,1932106369059225632),(1846,1012654900665982928595003260938),(1847,990912328102273181),(1848,1058466323049701515),(1849,12765709907790813421594),(1850,37783101309053563100954672),(1852,16980287672),(1853,14027399352),(1854,9298140877039728304144),(1855,8855148803289835233310),(1856,5829869268256850755614),(1857,15200680128819680116784),(1858,1040418382992457758),(1859,15503728809),(1862,810742502202212376),(1863,1053941280395296874),(1864,20771215915288153484462613428554760226),(1865,1089996466230231208),(1866,16174743721),(1868,1085494518957326504),(1869,12953460851),(1871,139104530268344),(1872,1008926170479853643),(1873,1008893188151312417),(1874,225322920576877649162462814222),(1876,1094502817254269129),(1877,1094495120404390089),(1878,1094502817254269082),(1880,11806425149670160719904),(1881,11806208974138932191257),(1882,833265447470293131),(1883,1771099121151472033814),(1884,117570471080879847869898762),(1886,2398328957001978265617),(1887,8855419025868774957083),(1888,16242098231),(1889,37782879876034095910985742),(1890,229),(1891,8855301948225745174700),(1892,10588994084000590200861),(1893,102266662445195),(1894,4868293345967603203088656224075916),(1896,123709018071193),(1897,8744693534779314937998),(1899,8928926761944420720733),(1900,123315045737123898500644930),(1901,1058470171944280203),(1902,8412728714191080497297),(1903,8560329705974331482306),(1905,981886983952621703),(1907,8707655931444491026493),(1908,106390084321065885076029457),(1909,2069018727022511956627962493747206),(1910,8560329705971848167591),(1911,134156593717432),(1912,73450656238788712510881960),(1913,1094503917570875561),(1914,837719562094108699),(1915,5132043912579997118159077942771885),(1916,66498483964537087903039633),(1917,810742502202245148),(1918,76472675437228434505547921),(1919,66196547657538609962229900),(1920,133606837903541),(1921,73451135912689123716636866),(1922,123709823656093),(1924,55617266144289887205113992),(1925,1562811199614844960),(1926,76472675473257231524511897),(1927,2103176548773827706911),(1929,16309035189),(1930,62870046285209169762017416),(1934,16308936857),(1936,7859141725703172726920),(1937,134155922120857),(1938,981883686357368922),(1939,9298212975316300472413),(1940,1945623766286172220),(1941,72846488535438871534043280),(1943,133606233538741),(1945,1139543212379734221),(1948,13614206068893428342816),(1949,1026919682966642856),(1950,1049464069583937707),(1951,1884275),(1952,6862891410292029530143),(1953,3948040130967558660110),(1954,3948040130968632418333),(1955,4169446095848346984465),(1956,8892353066758370107560),(1957,1504255606821888014),(1958,9335101967019038744765),(1960,8855491099955487432747),(1963,10551974491763392094230),(1964,15771877406),(1965,8855148809893817745441),(1966,8855301930079440609313),(1967,864774697848676383),(1968,711652310518341665),(1969,15436283928),(1970,1094503917571096749),(1971,711654513232846881),(1972,869293696008462448),(1974,15705358442),(1975,465519862336850895076083253388),(1976,9298140900131283918875),(1977,8043649714780571410522),(1980,1089950282312065105),(1981,9298212957725321977899),(1982,1058470170803527819),(1983,9298244509318174482601),(1984,1080950778497736734),(1985,564558995374124356240726499467),(1986,4219177005047552725026214029377670),(1988,13614161041142954975246),(1989,86446239585456102966550550),(1990,8855401009271242760281),(1992,76171182140358783877128334),(1993,435805674616520401644369838214),(1994,1067478468093370536),(1995,1044949476249239623),(1998,594281947880267333963476230187),(2000,8043618171438351753274),(2002,10551947454772330766350),(2004,9297870667660967288857),(2005,8264843959342521901081),(2006,67706967192906584519057504),(2007,4612194984013112664081),(2009,8486484144393913065499),(2011,856730678146176985348088217631),(2012,15237573604870793191453),(2013,1134993977180651535),(2014,1094495670428688538),(2015,1094495670428688586),(2016,69823878811470574281556118),(2019,864778000075071521),(2021,7084387477404552478753),(2022,114852565058373787260248124),(2023,12322934006826255736902),(2024,56825306493165181198278795),(2025,55616380669045303061651592),(2026,8966198610192550764744),(2027,56825306493165181198278796),(2028,1139531116342124698),(2029,8486367051903113371681),(2030,58034269170230913495998497),(2031,62870636581023926715531404),(2032,121510666264714),(2033,9298023790046486437952),(2034,1302574),(2035,7084401006901038776476),(2037,104580717184511244448808986),(2038,47153494035810483368894497),(2040,1053963273782313099),(2041,1761475),(2042,9298249016214860431504),(2044,16175112400),(2045,990912328303599755),(2046,128108541304966),(2047,13577312604388730609711),(2048,990912328639283339),(2049,13355924648406880313391),(2051,1094503367077224661),(2054,968389382095683719),(2055,114852565058373786924490781),(2056,8559852250736550707232),(2057,13577884581332615962678),(2059,9298244509318174752942),(2060,123709823377561),(2062,8892371099301036163224),(2063,1139544311152779416),(2064,8412728717491897106589),(2065,118211594559689),(2066,73148092476746912555384946),(2067,1661864000654606384),(2068,3772884750793626197420324711481376),(2069,1414215499172503602),(2071,5111761487557965824537955056091168),(2072,9335137998015014060236),(2074,128657693294795),(2077,14429577351),(2078,623994323983066653078063677499),(2081,12765561280206010277919),(2084,126456722620471),(2085,15436611648),(2092,15436824666),(2099,8634085138376321482785),(2107,37782879880570133010571293),(2108,37782879880570133010530333),(2109,1035933477612822561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574720 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc5c0f882bf0a7d 0x214c1be8ab50f12 0x3a4c1d6827d0502 0xc9c1a787af0d96) (w 0x24b44dd89ff1402 0x80c46c4281815a 0x3a4c30d868d13de 0xa0422d839f1b12)) (q (w 0x1c8c500842f130a 0x7ec2f58ce70cae 0x3a1c2198df70346 0x7341e48b41142a) (w 0x27bc81088d88a7f 0x14fc44a820d03fe 0x10cc6fb81a303f6 0x339c33289bd1402))) (q (q (w 0x1cba0d1cdff039a 0x5dc75c453f880a 0x7ac0f7874d02f2 0x2c4a0bbc3a70766) (w 0x18c5d183ab074e 0x261446c8adb02f6 0x17c63c484b682f3 0x188462a8853074e)) (q (w 0x8d444a8e63067e 0x10e421a8df702f2 0x2d043938a150cae 0x7ec0d1899d039a) (w 0x1f546758a188beb 0x141c24287fb15aa 0x163424384910a8a 0x280452c89e10b22)))) (q (q (q (w 0x267476081cd137a 0x208c0ba84fd0346 0x157c20445f78142 0x28f430784a109ba) (w 0x1fdc40b85070a0a 0x2842fb87851452 0x27bc44a8f791bee 0x27fc11c8235044a)) (q (w 0x26740a987191376 0x5e22fbc1fb0346 0x68c4ce85fb886a 0x17f421c88fc8bfb) (w 0x59c74985f70c13 0x17d41d883c302c6 0x73462081fb1402 0x141c65687fa82cf))) (q (q (w 0x27bc24385150662 0x8b42c888951a6e 0x267476081450456 0x1122116c1fb0346) (w 0xc9c2facadf0f4a 0x18b474986a918b6 0x2d0474c839b0762 0x2b42958a150fe2)) (q (w 0x59c4a7822d1bee 0x26740e68a011882 0x141a0b3c1fb0346 0x1ed40bb422d9876) (w 0x8a0bbc3b50bae 0x1d9c3fb88170ebe 0x29cc3c28a290806 0x8e050833f096e))))) (q (q (q (q (w 0x17de67884371309 0x173c2e284a90fd5 0x1b2430786110d36 0x2bc45408b450d96) (w 0x1f2c3e887d31592 0x26744dd89ff0bee 0x5142c884870346 0x26744a185131d82)) (q (w 0x15a47e045f78346 0xe6c38646138c36 0x285431bc7f11682 0x31a430989ef0bee) (w 0x3b040e68a01028a 0xc922fbc72902ce 0x44417f880100ea 0x37a328c1db03c6))) (q (q (w 0x41c0b488010162 0x76423888208cc3 0x19442df85b10c1e 0xcfc44a808b0cc2) (w 0x195c0218c55064e 0x144c0b385fd0e3e 0x68c4ce852b0012 0x28041e58e930762)) (q (w 0x37dc0e68637142a 0x1c8c394870d0bee 0x16342c88cb30e1a 0x10e0e68ec10e52) (w 0xf0c0b783a10e45 0x2852021c1670086 0x734422844500d6 0x278404488de80d7)))) (q (q (q (w 0x16fc2eb85c511b2 0x261404481ae88e3 0xfbc20283f711b2 0x584749847100d6) (w 0x28041d883c30796 0x20040b381a3133a 0x3b0402181470282 0x11c61fb84fc835f)) (q (w 0x1ac44a83b50045 0x7740ec85bf010a 0x59c0a9892d13fe 0x14ac0048471024e) (w 0x37dc0e68b41142a 0x50440081af0bee 0x68c4ce8043028e 0x2140ed40239d82))) (q (q (w 0x199402c8cc70bfb 0x2784011839f0e4a 0x280421a89850136 0x5044008127137a) (w 0x242898043028e 0x7345a08a150a56 0x17dc6fb81a3133a 0x38b408f837d04de)) (q (w 0x8e76081af02ce 0x67465a85c513c1 0x17dc6fb802302ea 0x51c0a08801024e) (w 0x2d0450a85130086 0x8e0e68ec1035e 0x206c34e83391815 0x175c0358bb102ee)))))) (q (q (q (q (q (w 0x144c49689bb13fe 0x2ec445f881880d7 0x2854295800908e2 0x17dc6fb81cd1682) (w 0x5de0d1899d035e 0x37c1a183471d25 0x21405881db02be 0x28419f8a728ca3)) (q (w 0x27840ce8651112a 0x8c0bb85bf0b8a 0x24238806b11b2 0x6bc5a08a150a56) (w 0x49c0a081471002 0x3b040e68a010086 0x37dc0b381a3133a 0x10d400440238bee))) (q (q (w 0x34d429581790087 0x187c66d847d142a 0x37dc01189ef0c36 0x26f450087290bee) (w 0x59c0d1899d039a 0x1ae2ee8cba8047 0x280430d861f1546 0x17ec1474177937a)) (q (w 0x267463e886b0bd2 0x8c50c8c410346 0x32346fb86650ca6 0x6be76081cd0922) (w 0x28640d78c6b0c11 0x11c64de8a010046 0xfac0798bb11429 0x261427984f91a7a)))) (q (q (q (w 0x14f42b48437090a 0x73449689ff18d2 0x5dc4f781a3133a 0x27842df8ec102ce) (w 0x6bc63588d9148e 0x26f450080231432 0x2844352852081e7 0x2b42288a1516fe)) (q (w 0x3cc6fb817d0a56 0x278446c8471129e 0x16fc0d78a4718d6 0x26740e689bd1402) (w 0x28640bb89ef0346 0x3ce76081670046 0x121435b8ad70e81 0x1fc438487071d26))) (q (q (w 0x6be0e689bd1402 0x3a4c213841702f1 0x28043a0873b073e 0x3cc0d1899d08e3) (w 0x8c50c81cd1882 0x17de35b8ef68a43 0x3cc4de81af0a42 0x28646208c751d26)) (q (w 0x148650081cd0046 0x320c31686ad08e1 0x3cc0d1899d0a42 0x28646208c751d26) (w 0x280476081cd0046 0x153c81285ba88e3 0x171c51189e10976 0x26143e58a871592))))) (q (q (q (q (w 0x105c1998eb111b2 0x1d044a783ef084e 0x28542fb85130872 0x16442438491035e) (w 0x23f4665814518d2 0x3cc63a8e9308e2 0x2864620817713de 0x7344de8a010046)) (q (w 0x59c0d1899d1d82 0x109c686893c8047 0x31ac74981af1a06 0x164424889bd18ea) (w 0x27bc10d88d91882 0x59c0a28c690c26 0x8c5008ec1039a 0x110a079c1a3133a))) (q (q (w 0x1c7c1d8865718a6 0x5ba0d7c3330e46 0x6bc38683c30742 0x18dc1fb8a150a26) (w 0x253c4c280f31432 0x184c4f78439086e 0x734500814518d2 0x59c0d1899d1d82)) (q (w 0x225464f88d881e7 0x83c105820113de 0x267401180f31bee 0x8e4de8a010346) (w 0x2804079c5df0395 0x28942834167937a 0x37d43fb856b0347 0x12dc50a87850fe2)))) (q (q (q (w 0x142c44a80a10516 0x59c30d8617047a 0x4b40e689bd1402 0x8c45b8207076e) (w 0x22dc10385fb1d82 0x3af40e141cb8046 0x2b7c32f83270db2 0x253c29580ad142a)) (q (w 0xedc09681cd0396 0x70e01188b7040e 0x1c1c2ce8e911431 0x12143078a3d0fe2) (w 0x1b6475984f50a16 0x1f2c40b852d18b6 0x28a432f8327065a 0x38bc50a8adf112a))) (q (q (w 0x280429580ad1d7a 0x24b44dd89ff137a 0x81c1db812d039a 0x70c4f78023116e) (w 0x3340818dda8397 0xc940bc842b01a6 0x1aa43408289086a 0x1c2c2b5862d079a)) (q (w 0x2d042b7901d0e0e 0x1b6427a84850fe2 0x197c504834d18b6 0x10f476089bd1402) (w 0x2401188b7040e 0x34e0e68df70396 0x1d44024811702b1 0x16743f1876312a2))))))) (q (q (q (q (q (q (w 0x28f405380ab0b36 0x28a43b88a8114ce 0x4b43e587cf0fa6 0xcf42898207076e) (w 0x166c2ce87e282f3 0xe2c0778b168513 0x299c0ad80a70156 0x184441087890ee6)) (q (w 0x13f20adc12d176e 0xfc64a8838b87e2 0xf343f0829719d9 0x13942cd859d052f) (w 0x1b245d88a3d0736 0x2bc454087270e3e 0x31543e887d30cae 0x144c103843d0892))) (q (q (w 0xa241f88eb28887 0x72c004892d02f2 0xedc0e189ef0886 0x26ec38b8023116e) (w 0x137c5dc417993fe 0x206c5648af118ce 0x319a1f8c513102e 0x2ec426e84e517c2)) (q (w 0x1fa4419865d07e2 0xe2c75943f18a26 0xfc44a881cb0012 0x24b438c8207067a) (w 0x70c4f78a150886 0x1c5c01188b7076e 0x5621c5c9ff1376 0x2ac3a8804901de)))) (q (q (q (w 0x1dc453381eb014e 0xe2c3e587cf1452 0x16740bc83f10ec6 0x81c0968719125a) (w 0x70c4f78443067a 0x1c5c01188b7076e 0x12650a89ff1376 0x56c41087d51d65)) (q (w 0xce419e80490c22 0x34c50a85130886 0x24b44dd89ff0182 0x22dc10383b70e2e) (w 0x37dc0e189ef0046 0x34e1cd83cc8093 0x121c3f88b411056 0x28543c287f70a0e))) (q (q (w 0x3de4050828b096e 0x72c0048049112a 0xedc10381c313de 0x37dc09681cd087a) (w 0x16d2024c023116e 0x16fc2e289e10c6e 0x14547a5860f0976 0x68a077ca19039a)) (q (w 0x27bc0f486370a16 0x28a43fb881701de 0x28410281ef0f0a 0x4b40e687191d82) (w 0x3a62077c023116e 0x3a4c354862d0862 0x316c29384850606 0x22541ad8c870a5a))))) (q (q (q (q (w 0x197c049827701de 0x3be0e689bd1402 0x11fc29882470c35 0x56623e8cd916a6) (w 0x150c03280ab17a5 0x1fdc2d485ab0a0e 0x6ec3c08785159a 0x16240be80eb090e)) (q (w 0xf1c2b489e1029a 0x186c46c85bf168e 0x91c573855916ca 0x26f45008531090a) (w 0x1c64760892d1376 0x26740778023116e 0x56e2858df70092 0x2620bcc8391339))) (q (q (w 0x1e5c3c687ed0fce 0x18442e785c50b3a 0x30c28385051762 0x28a457887f7102e) (w 0x26610481ef0f0a 0x68e11d8ed7045d 0x14944f781790131 0x56432b815b09b2)) (q (w 0x27fc500850b08fa 0x4b438c87171376 0x3bc50a8023116e 0x1244ce88951bee) (w 0x352c66240999432 0x10c44ce40318062 0x27bc2eb885882b3 0x56e04588d91bde)))) (q (q (q (w 0xc0c3918d0108b5 0xc40ad8e930782 0x285401188b71402 0x28640e68e8701de) (w 0x37bc10489788063 0x195c2b88281085e 0xd3c74983c10e4e 0x22dc5008031064e)) (q (w 0x17ac0e68e870046 0x22018c0ef142a 0x267444a803102b2 0x91c0d189ee8063) (w 0x285450c80990062 0x37dc024899d01de 0x7c2474031912a 0x35043c6814d0fce))) (q (q (w 0x121c25d859d0b22 0x205c28385050c22 0x38bc3c28a290fee 0x2784218894f015a) (w 0x17542e385d10a26 0x8bc4f788d90b7e 0x27fc0fd82470476 0x1c6476087171376)) (q (w 0x285401188b7025a 0x37dc024899d01de 0x2ee433a8a1c8133 0x25d4197832b0cba) (w 0x123c0168dff1d6e 0x1e3441888430fce 0x13742cd859d0fc2 0x141c2828bb10c22)))))) (q (q (q (q (q (w 0x28a457887f7102e 0x27bc53382090f0a 0x2640bb85eb02f2 0x26ec4ff80310e52) (w 0x4b438c8ec10e2e 0x3bc50a8023116e 0x22546fb8049133a 0xc60248158805b)) (q (w 0xcd42cf8c111d6d 0x141c2438031129e 0x8140f787850fee 0xb406080a10a2e) (w 0x1244ce80ef142a 0x22dc6fb812d039a 0x32fc633402d8046 0x23644f087e7032a))) (q (q (w 0x175c2e985c50f1a 0x2ec42cd859d0b7e 0x26ec4ff88210c22 0x8c45b87190e2e) (w 0x3f92018c513005a 0xb401188b710e2 0x266219899c8093 0xb401887d50092)) (q (w 0x2cbc14b87268063 0x1a44272859b0b3a 0x2a0432b881d0c22 0x1f4c62a85bf15e2) (w 0x21c419982dd0fa2 0x253c219899d076e 0x1c5c4dd89ff0872 0x144c0168023116e)))) (q (q (q (w 0x3f92018c0311432 0x2842024c02d0146 0x140c6e684bb186e 0x27842c484870c8e) (w 0x377466c8b470ad2 0x5dc2f5861f0c36 0x12444a8231050a 0x26f4500803113de)) (q (w 0x1b0c760802d039a 0x2674438894e8063 0x1f54024c4330872 0x8c45b80310ff6) (w 0xb145454031805a 0x63c4f740ef8982 0x5662858e630a26 0x315418c8c130a0d))) (q (q (w 0xedc1998a3b1592 0x1244ce894f0f96 0x73401884330872 0xb40ac8023116e) (w 0x23640b3861a8063 0x7ec110821313de 0x22dc0e680310132 0xc6760802d0046)) (q (w 0x23640ca86370b71 0x16fc2e285d713c2 0x2fca024ca19178e 0x12404ccd050c5a) (w 0x261401188b70442 0x2854219899d086e 0x5660e6802d0062 0x1c7c38483cd1681))))) (q (q (q (q (w 0x2614110804902b2 0x22dc2198437133a 0x285432f802d0046 0x371a024c1cd0062) (w 0x24c38383cd055e 0x336c5ab41598736 0x1fc45a081590c6e 0x285432f804913de)) (q (w 0x734011802d0062 0x8e4de8a011d82 0xc618c827b0a0d 0x12652c8a2b19d5) (w 0x7b20acca2b1aad 0x5ec6bd815b9456 0x5de11681ee82cf 0x5e62ad85790ff9))) (q (q (w 0x211c30784e50d91 0x141a0d1c519102e 0x170c30741c3815a 0x2b4c14841cb8a1a) (w 0x7a60bd81ec839b 0x7ba117c1290ea1 0x9de04f823b86da 0x9ee7178513173d)) (q (w 0x35ba010c0210545 0x3d403380290536 0x7bc0f68319062e 0xa061c28789156a) (w 0x3d401480670ea1 0x38bc0f68319062e 0xa5e0568a291476 0x2e5a151c7070fe1)))) (q (q (q (w 0x316a16ec3eb0612 0xa945b843038d52 0x11241408446854b 0x8c4b542818faa) (w 0xc5e2f9861a8047 0xcae042819303b5 0x141a197c3b70889 0x144c1b6c6111596)) (q (w 0xf1e2028eb08717 0x289a1f8c3330501 0x4346de4443866a 0x1e9c5fa44718352) (w 0x52c0a4890e89bf 0x1c8c1cb873e89cb 0x9cc3a144fd8e12 0x316a22bc3cd08ae))) (q (q (w 0x18b4315868b063e 0x148632f8760863f 0x149e2f9823d0c35 0x14b611882851b49) (w 0x194c21c8cf31cf5 0x1fea2acc4b3095a 0x10e405c45718be2 0x8a430d40b983f2)) (q (w 0x268a2cfc5f30af3 0x378438f45d19fe6 0x18f45b345d58fe2 0x177400145eb87d6) (w 0x13a63b084e88be3 0x2b4404c45f78cbe 0x2e0452c40998cda 0xa8c2f545fb831a)))))))) (q (q (q (q (q (q (q (w 0x142c28245eb8fe2 0x1e142df87f70c2e 0x182626081ed08a2 0x12067c5848112ed) (w 0x184e3528a551099 0x18f634284eb0179 0x2232328c5bf0c1d 0x17346064661840e)) (q (w 0x1a062c081ea8cf7 0x23b20ddc17d0375 0xb4e1698057086e 0xb4c4c6842f00ad) (w 0x1a76544902085a7 0x5b2357c5c50c19 0x3a407381c50072 0x13040ae46cd809a))) (q (q (w 0x1b62378c5c50db7 0x46c0ed46638cc6 0x273438c89668e3b 0x11241d283148e73) (w 0x181a3a1c7d5156a 0xcc45cb88871812 0x1d564e489a3064e 0x1d543b1cf0f0be9)) (q (w 0x24056852b139e 0x10bc21a88ed131a 0x2adc1698057086e 0xd7a3aac95b1d82) (w 0x3cba3b7c26f04e6 0x34c39347718782 0x1ecc55140d38e3e 0x1c246eb47738f82)))) (q (q (q (w 0x8e434e477b84e6 0x1bbc1f385b88d3b 0x1bbe809895487cf 0x360a3becb470c35) (w 0x1e5e18c831b1f3a 0x16562ca85970fc5 0x2b7a2cbc529168d 0x37c42dc47a58262)) (q (w 0x2fa425b47a78b6a 0x218a3d7ca291592 0x105c4fe47c58402 0x66c40447cf8826) (w 0x173446a47e9832e 0x6344c147ed9426 0x3d7c4c847f393be 0xc5619983149003))) (q (q (w 0x8a419ca9b1255 0x1d5c40e48398e1e 0x1d0417f86868eaf 0x56e0ad84468d0f) (w 0x1e5241dcdaf0d91 0x1d5c75847958212 0x210e11a8dec8eaf 0x368a426c2811041)) (q (w 0x19a425c4863876e 0x143e28784c68cd3 0x13ea438c0ad0a11 0x90407444fb8416) (w 0x221e14889f090f3 0x223619f8a311045 0x22c244acaa513bd 0x22de47b89e90412))))) (q (q (q (q (w 0x22b447882071001 0xccc5a248bf9f8e 0x237e388802291b3 0x17be2f784171a19) (w 0xaaa2b5c56b0aad 0xccc4cf42ab9f02 0x383447848ed942e 0x38bc569887091fb)) (q (w 0x297c0cd85fc9203 0x27b2492c1fb13b2 0x297a496cb551b3a 0x3e4a49bc1fb01be) (w 0x141a043c00b010e 0x41dc467457b8af6 0x25e44ea89eb13e2 0x3b141c9494195ea))) (q (q (w 0xccc34989988727 0x1b1636586c511da 0x235c47d80ad1129 0x1a0462c4895942e) (w 0x1a065498a2902fa 0x1cc434081e1089d 0x237c3e587cd1576 0x101437d87f10b9a)) (q (w 0x2aec47388f70a7e 0x1c543e587cd0d02 0x24143c541e18b9a 0x159c31a86fd10aa) (w 0x14fc696873105f6 0x1ddc43281c1037e 0x1c6429c817d0d02 0x111c14f85cd0e22)))) (q (q (q (w 0x7844aa8b8f080a 0x17144e341c18e32 0x10d427d800883c3 0xbee77488210f12) (w 0x2dec30783311099 0xb7421a850b0012 0x255c06082fb12d2 0xbee2e28961120a)) (q (w 0x2227dcc0908e5 0x25a421a85399482 0x237c17d887d09f6 0x25642bb8ab711c6) (w 0x1c644af85c5155e 0x24196828085f7 0x1d1421a8d2d0e9a 0x1a40f387d51576))) (q (q (w 0x35145d588211032 0x15f409c85811732 0x257c2e282fb026a 0x255c47182eb155e) (w 0xbee38c8961120a 0x159e13a8f0305b9 0x7b431ac4351069 0x22340c71911c6)) (q (w 0x1a040f3843507e2 0x24144ab88e30f12 0x25642b3896912c2 0x1c6446f8577156e) (w 0x1a0628b850687e3 0x12ec2608f650e71 0x1bf62bb8ab711be 0x1bf42d681e70a11)))))) (q (q (q (q (q (w 0x16041f887fb1026 0xfc638c88e30b06 0x129e36384a70549 0x4167869311b2) (w 0x1dac3cc879f050e 0x2b94200829b0ebe 0xccc5278eb10476 0x28a43e5878515e2)) (q (w 0xfc431a804303de 0x256417d856712d2 0x238c4828ab712c2 0x1c5438c857705d6) (w 0x1e92000c8df155e 0x1c0c77783b10786 0x3bc41578b40859f 0x197c6da8327059e))) (q (q (w 0x258c47187290b42 0x15dc55b88df0c4e 0x20f432642cf8e32 0xb3c4b483330502) (w 0x237c311862712ce 0x2adc482895711c6 0xb3e38c89610aee 0xb3c6a88bf31de1)) (q (w 0x237c2d084350012 0x1c644b18577156e 0xbee050887c859f 0x1c644718635059d) (w 0x1c644a98aaf0002 0xb3e29089b88003 0x2e8a1f8cb4112d1 0xa3465745819066)))) (q (q (q (w 0x11ec38387a8851b 0x11ec2a28d5c8c6b 0x18ee31d8f948c9b 0x116a37ecfd913b1) (w 0x22023b5c355078a 0xcc46288e703fe 0xb6389802c8067 0x1daa3bbc6ff0de5)) (q (w 0x89c19542418482 0x159e29085668657 0x347231ac4830c69 0x173483c476b9fe6) (w 0x11c600984708f17 0x218a2f5c5210bd5 0x9b40434799840e 0x1936241864c810f))) (q (q (w 0x2f4235fcff90d7d 0x3b1466c479f9fe6 0x1ea67f98de08f4b 0x35ca419c47b1fa9) (w 0x8340624835821a 0x213623d8d30818b 0x33223b0c7611dbd 0x8040b34855849e)) (q (w 0x1b3611a86cc82cf 0x366a27dc52109f5 0x3fcc06348638a2e 0x1ebe05087ae818f) (w 0x18d221fc43f127d 0x120c419463588ee 0x20ce23b884c8907 0x218a145c20b0515))))) (q (q (q (q (w 0x17141e9484d8146 0x18636d806087a7 0x56e04f833102b5 0x1b6e1e283bf001d) (w 0x316c5cb84fb1b65 0x218e37f87f089f7 0x237e20b84131cbd 0x1cfa0e6c1cd03dd)) (q (w 0x1bac2c448ed91be 0xff61fe8d68927f 0x27c411982471f75 0x253605188929287) (w 0x144c4a7c6931935 0x3a840c68c1692b7 0x13ac268496b93aa 0x25ae4b5888a89a3))) (q (q (w 0x25e22c7c58f0ded 0x1c0434f49759f96 0x3d9c7d588ac8d3f 0x248e49185a892fb) (w 0x1dd61fb877514b5 0x1b4a4bfc6c10179 0x1a9c31e86d71e7a 0x1bc0f146d39b2a)) (q (w 0x7720d8c1b50362 0xa9c141430b8616 0x3c2c2d44283851e 0x26360c68860930b) (w 0xb8a22cc459111d 0xddc37c42e39d96 0x28ec52e499d8aa2 0x26ee25c8a489347)))) (q (q (q (w 0x17ea4dec0750369 0x278c4c38a130982 0x25ac4bc45fb91fe 0x278a4b5c8f113d6) (w 0x285c44389c999c6 0x2b14186885e910f 0x27624e6cac301da 0x40c24e8c1fb03be)) (q (w 0x25245d849db8da6 0x3b41868ac49293 0x5d411a87b893c3 0x27be1fb86608f73) (w 0x23ea4fec1411fa5 0x14f462c49ff815a 0x4560a081149403 0x2b644618405130d))) (q (q (w 0x6c60d881dc9423 0x121438283dd0e7d 0xf7630b8589095a 0x18ee342863b0d1d) (w 0x1d04342cca50d15 0x85c4454a158d56 0x86610c88cf1322 0x329a0c0c1810de5)) (q (w 0x144c4c14a19899e 0x189c5f9863a943b 0x289e3818044944b 0x358c084825b0df1) (w 0x2f5c267858d0b72 0x5b2517cfbf0a9a 0x18ea115c04d0456 0x144476c4a31944e))))))) (q (q (q (q (q (q (w 0x1d32522c60d0c22 0xa7c3988d2d05ee 0x209214fc447088a 0xd946b582f7945e) (w 0x26c42dc817507ae 0x399c12c47318a9a 0x2d0c5b784cf0216 0x20941b283d702ea)) (q (w 0x1cbc37d86f30dee 0x26c42a687310b7e 0x4042398cabb1532 0xbb442a4a4987ee) (w 0xbb61eb83d500ce 0xf565eb8e810b19 0x176c2ec8d8114d1 0x176e55988f50006))) (q (q (w 0x23ac5a380031565 0xa529cdf711ea 0x2ecc40a4a55968e 0x4400b801b11d6) (w 0x12cc368867094cf 0x21f47a389669507 0x3e5a547c9691182 0x3243408657008e)) (q (w 0x2bc43b387f70c42 0x5b2023c33f0a2e 0x621ccc1710732 0x2bfc4614621855e) (w 0x1a06367897702fa 0x13fa367c6651545 0x82c446476780f2 0x2554105887c911b)))) (q (q (q (w 0x2a5e77a895c9523 0x1b22552c44107bd 0xccc3644aafa04e 0x2b2e5a18002957b) (w 0x37fa569c6dd19b9 0x10bc43f878b058a 0xe8c20e8c5a95ab 0x1d6c42e887d08b2)) (q (w 0x1a4440988930faa 0x60c6038d230542 0x220420285cd0982 0x2c942ea441d95aa) (w 0x1a1e356868695ab 0x2b6662d84f5172d 0x1104762839707bd 0x43a56dc0ed157e))) (q (q (w 0x139c041410f8c4e 0x139e2a3858c8107 0x35da572c18d0cc1 0x325c3694af9886a) (w 0x2bee7bf8f488da7 0x2292089c1130e45 0x2bfe44c88ad0436 0xf62583c213119d)) (q (w 0x1ecc5a348119022 0x2b6e4f08ada9627 0x2c5e3528c652061 0x1aa458dc2af1415) (w 0x11e46c88dc716e6 0x26c44fa847b16ce 0x19ac38f87030e4e 0xae45994b2b99ba))))) (q (q (q (q (w 0x2a4654888e29667 0x16d25a8c61314dd 0x15342998d5f09e6 0x50c0fc4b539d56) (w 0xe740ef4b558166 0x2d5e00980850246 0xa025afc18d0b59 0x234a5b8c331013e)) (q (w 0x12125bcca0d080a 0x15ce73d87230ae6 0x3b9a5bdcbdd00ad 0x2e162248445064e) (w 0x2654468c20111a1 0x187c30d8b6514a6 0x3dc01981fb0f66 0x234447a4bab93b2))) (q (q (w 0x80440a48d1932a 0x1ecc3be48f5921e 0x265638c88c08efb 0x37e2588cb1119d5) (w 0x2bc0fc4bb39e9a 0x161c6b34bc98326 0x185c4964bcd9aee 0xa0c5c34bd18a16)) (q (w 0x121456d8ccb1722 0x9c42908dc509ea 0x2b543808d8084e3 0x15345b781f51696) (w 0x10e424b8c488507 0xa0a56aca391b72 0x9c2141c54d15c6 0x316c5cb86070872)))) (q (q (q (w 0x9c614180030a42 0x1214256893f18fd 0x31a4069493f96e6 0x3c043f88afb0dd6) (w 0xabc32f8ad515a2 0xd1413c4ae39682 0xabc571864f202e 0x2b447808b4115aa)) (q (w 0x9c256acec50cbe 0x30247628ad51b8e 0x1c643aa85210cbe 0x24fa138c7130046) (w 0x1fc456884851802 0x14847238ad91812 0x397c6c6493f8cbe 0xd4421d4ad584f2))) (q (q (w 0x3b141578ad5068a 0x193a571cb411e02 0x2b8c49f464f9dda 0x1c4c01187190eaa) (w 0x1212138c271079e 0x18a571cd951aca 0xe9c588406387ee 0xfdc0318a330756)) (q (w 0x23dc6348f629623 0x1d5438b8203042a 0xc2431042158e32 0x28646c886d90fca) (w 0xe6c7338a05104a 0x331c3358e1f0e3e 0x18862a689b113ea 0x27d45a385dd1655)))))) (q (q (q (q (q (w 0x32243014b2b9362 0x2cac3cf847908f6 0x18842a68a05104a 0x1d541388717079e) (w 0x188638980230e32 0x15343108eab0f3d 0x1c4c01187190eaa 0x163c391462184e2)) (q (w 0x1d5431080029657 0x188638980230e32 0x151c3808b2b0b19 0x1b643818b1a96e7) (w 0x26c43d485d50e4e 0x19b45d687269637 0x166c2ce88568cdb 0x2c143e98a810c1a))) (q (q (w 0x3d8c83d8c7709b2 0xec41e183f7090a 0x1c7c39189970cd6 0x282c1be87031e26) (w 0x151c82c85c50cda 0x26bc4fa8b1b0a9a 0x1d5430b89e91362 0x8c56d8a0d0e32)) (q (w 0x9c438b86210e26 0x215e219907a86fb 0xe0c5e4903b0fc9 0x88c10d888f11a6) (w 0x215c0a28433132e 0x1c643aa87171632 0xe0e0fd87130046 0xf24469868d111d)))) (q (q (q (w 0x22dc7ed8203041a 0x185c4f4838311ee 0xdf438b82710c42 0x1ea42a3830e8707) (w 0x26c4389802319ce 0xc3e38c87550e2e 0x9403183ab174d 0x26bc1e788d315da)) (q (w 0x1c5c47b892113e6 0xd4c0458fde804b 0x208c0f6888f012e 0x265c01288f700c6) (w 0x27845068383061e 0x27a4389802306fa 0x9c438b86210c2e 0x6347de9058804b))) (q (q (w 0x1c5c47b802502ea 0x1c4c01187190eaa 0x3ff2012c62104e2 0x89452481f92076) (w 0x5142c881751f66 0x1d6c02f8cea844b 0x8942d488130faa 0x2dbc29e90590b8a)) (q (w 0xfdc012814518d2 0x185c4f4830f132e 0x278450687190eaa 0x1c4c011862106fa) (w 0x961c182710e2e 0xedc1e68c4d1609 0x9b4139843d07ee 0x18841be89e1141a))))) (q (q (q (q (w 0xe0c38b87130046 0x17e13880251ec6 0x17c112c433132d 0x283430b89e90b8a) (w 0x8c310837d13c2 0x17e13887170e26 0x1d542a682f71409 0xf3c38980230e32)) (q (w 0x188438b82711362 0xbdc02f905885ef 0x12ec188405f84e2 0x4b445e8b831eda) (w 0x41642e2805f11ee 0xe0c0128f6305ee 0x27a41be89e1141a 0x188438980230c2e))) (q (q (w 0x1e7a012c71704e2 0x2d9c294805f8a8e 0x17e23d805e85ef 0x3142e28adb1855) (w 0xbdc4f48621031a 0x8c02f860708b2 0x9438c87550e26 0x9c438b89b113ea)) (q (w 0xc46811879e861f 0xdf638b82230449 0x10cc0048d8b132d 0x183c41087d50872) (w 0x2b6c50685c506fa 0xbdc4f4850b0c42 0x8c02f860708b2 0x9438c87550e26)))) (q (q (q (w 0xc3c47b89b113ea 0xcba187c2710e2e 0x20843ea822507ee 0xc3c5a99058844b) (w 0x9417b805f0c0e 0x1c5c13889f51362 0x1c4c01187190eaa 0x2ec425d8bb4804b)) (q (w 0x5040cc88b71596 0x180c50c87e51632 0x121c2df847915a2 0x399c517879f0f52) (w 0x144c4128b6f1436 0x9418083cf140a 0x1c643aa854d1362 0x1c5c4f487130046))) (q (q (w 0x8c38c875500be 0x8cc5d342718e26 0x390439889970f02 0x177c0fd88d306e6) (w 0x28bc30f83b10b7e 0x20941888e1f141a 0x121409386fb0dfe 0x120c2c68b2b140a)) (q (w 0x1d542a68271183a 0xf3c38980230e32 0x1c5c4d889f5004a 0xdcc2e68c2c84e3) (w 0x23da187c3cf11a6 0x3c142bc89970516 0x49c38f86fb061e 0x39ec53184b30762))))))))) (q (q (q (q (q (q (q (q (w 0x283482c80250602 0x1164188853d15b6 0x9c400186171bba 0x1c4c011805f1362) (w 0x1c5c4fa87190eaa 0x3d8c1fb8ae48517 0x8a411c899711ee 0x2d8437d830f1e0a)) (q (w 0x186c188853d0516 0x41644fa80250c2e 0x9c40018adb141a 0x1c4c01187190eaa) (w 0x2f2443d428b8e2e 0x41ec44781450872 0x2ec425d81fb0446 0x3db45498a810b4e))) (q (q (w 0x1cbc3ae886510da 0x1d5438b899707ee 0x9418083cf0e32 0xcbe13890590b8a) (w 0xf24120868d1415 0x272c45b8fdb07de 0x223c40b88651762 0x63482180c51526)) (q (w 0x3164f485c511ee 0xcbc83d86eb18d1 0x1cbc4368a811762 0x1d5438b899707ee) (w 0xc0438980230e32 0x9c482c85c5004a 0xc0406284330df6 0x2b6c5069059004a)))) (q (q (q (w 0x1c643aa82710006 0x1bec38b828b13d2 0x31638980230e06 0x116410f82251761) (w 0x1f947b181230656 0x941808b1918d2 0xa2c4f485c500be 0xc56d8a0d20b2)) (q (w 0x2f5c381871704e2 0x1c643aa80c50a7a 0x3f6a10fc7130046 0x23dc04d88b719ce) (w 0x16343d48127043e 0x283482c80c50a7a 0x1d54138800315b6 0x144c38980230e32))) (q (q (w 0x94180828b13d2 0x85473540c58e2e 0xc3c397853d10da 0x1bec06288d306e6) (w 0x17140128301079e 0x283482c828b13d2 0x1d54138800315b6 0x1c5c38980230e32)) (q (w 0xf2421988b6818b 0xfdc0d742158e46 0x265c7ed84390012 0x941808513042a) (w 0x283414589e9018a 0x1d54138800315b6 0x1c5c38980230e32 0xcf41d182ec835f))))) (q (q (q (q (w 0x11146968eb1167a 0x9418083f710ce 0x41642e2871713e6 0x10cc47b421584e2) (w 0x1c7c3d4853d2086 0x2a4c55d8215132e 0x205c40c87d50eb6 0x3140d78bb11042)) (q (w 0xa2c4f485130b8a 0x941808adb141a 0x9c4001871720b2 0x1c643aa87130046) (w 0x1bd42a88bca818b 0x28ca0d7c6ff0eee 0x69c12d4215825a 0x2dbc5a5814b0292))) (q (q (w 0x89c5e4421f8a9a 0x285c19f8896844b 0x3b2138cceb0892 0x163c39241af835e) (w 0x151c6f18d648517 0x35c410f87a685db 0x107c00c430f8a9a 0x1a7c2c4432f8836)) (q (w 0x191c5024373890a 0x191c4ce437d8b12 0x3b721bec58906fa 0x165c30f4383847a) (w 0x74c0b945798c36 0x12ec2df8bf68b1f 0x16d22cbc5bd0b72 0x28a425d88170ca2)))) (q (q (q (w 0x165c0ba81ed15d2 0x3d40c580208b2f 0x7b40648d2d0806 0x2aec57e844703de) (w 0x20643ea87890ed2 0xcc42e2860f1042 0x2a6c0f44021813e 0x197c3b040c99256)) (q (w 0x8bc144462185ba 0x1260508048845f 0x12da328c2450c3d 0x6340f8469f840a) (w 0x229421788a28e63 0xc423b4c40507fe 0x1e9e30b8df50a8e 0x22c445388af1072))) (q (q (w 0x2294119889a8fcb 0x1f543c48b8f096e 0x7cc44d485783f6 0x3046858248916f) (w 0x3060f280030bbe 0x227c4528ec91c5d 0x3044398e3f048e 0x49c0fd88a7115e)) (q (w 0xc2ef889916de 0xc1d88b6f116e 0x19ac66e8a890e4e 0x22bc3f280c71066) (w 0x286c00140c19172 0x31ec01a8b468493 0x185c2c485690492 0x2d1c0018cda806b)))))) (q (q (q (q (q (w 0x22bc30b80350922 0x3ca201ac8a70182 0x9262e688570ed2 0x12475e80431145) (w 0x3c1411488a51136 0x14bc43982491132 0x186c0fd88b9006a 0xec437d858d024e)) (q (w 0x2d043f88cdb0c6e 0x2272124c0c1115e 0x16345eb90010f2a 0x9244558b470a8a) (w 0x14a445788a716ce 0x2d9c60480350a46 0x229c45780c1006a 0xf740858378806b))) (q (q (w 0x39542a383950b1a 0x17c430b8df50a46 0x229c45780350183 0xf7641c88b08493) (w 0x42444e45298492 0x1934800858d17ae 0x185c6fa85230a8a 0xd445388af0bba)) (q (w 0x2a8c1518df48a47 0xd445388af18fa 0xd612485230a52 0x2f345188003169d) (w 0x189c5f98ead05da 0x926009800b18de 0x148e56d86cf15a1 0x924459880b1172)))) (q (q (q (w 0x10e4011889f0666 0x229c4578f630e26 0x228c4528035116a 0x2d1a124c8a1086e) (w 0x17c600185299d56 0x186c80f880b1171 0x3d8c68f80031166 0x8c21c889f0666)) (q (w 0x69c03e807b0e26 0x228c45288a10492 0x92601a88b5086e 0x2272367c7130045) (w 0x3140118ccb1632 0x228c45087698e26 0x2282124c4370492 0xe0a3f2c0230e26))) (q (q (w 0x82c43988af114e 0x229412480f71136 0x29243328a549067 0x2d0c45548398b7e) (w 0x223402484bb02ea 0x111443987cb0f5e 0x1c9c38083b11bba 0x226c45388af0e3e)) (q (w 0x22d43f288330492 0x229445183f7006a 0xcfc43940498c2e 0x195c176848d1bba) (w 0x20e430b850b0092 0x229c45785231172 0x1f9441988a3114a 0x1267b18035116a))))) (q (q (q (q (w 0x28a43e58eb10085 0x177c09380f703d6 0x229401a88b516de 0xc02482491136) (w 0x92401688a085db 0xa176c2ed0f5f 0x240402147e58bbe 0x121c09384bb1067)) (q (w 0x22ac50d8b6f1686 0x226c44c80f702fa 0x1f940ba80490492 0x2262176c2ed0f5e) (w 0x229417684050fca 0x3cc1ee47af9172 0xbb420288990f5e 0x229445388af1172))) (q (q (w 0x2a8c63e83dc85db 0xbb42ee88af114e 0xbb617685dd0006 0x2294450852b0085) (w 0xd445a82491136 0x124176861b03f6 0x92650088aa8093 0x8b6050822d096d)) (q (w 0x922176c42f0091 0x121c56685891436 0x5ec41189030f02 0x226445c88731136) (w 0x407c0fd82470466 0x22bc2f8861b1e0a 0xbb44518049114e 0x1ac29a42498a16)))) (q (q (q (w 0x1b3a035c4f31fea 0xb2124c8a10492 0x4340a681ad1596 0x12ec24385910b12) (w 0x2840bd8ae91206 0x2264439889b0a2e 0x1e1c0fd82470466 0x22d412486170c3e)) (q (w 0x228c02488a1006a 0x24e4412402d85da 0x148c37f8aa50226 0x36dc01140359e26) (w 0x17042e189148227 0x9265ab832a835b 0x22820a7c14f0449 0x22a2176c8a90e32))) (q (q (w 0x3d841eec7190ed2 0xc36747699142 0x2140a781df0f0f 0x7ec7b088a10ed2) (w 0x64c1ee414f8b42 0x53e7b088a1029e 0x2b141d88691155d 0x3a7c28983330006)) (q (w 0x22a433388b50046 0x1c647b180250e26 0x3d8421c889f1142 0x109474683ef0b42) (w 0x10dc4ba814f084e 0x22b47b0843d15fe 0x189c571414f967e 0x1b7c45982bd1802))))))) (q (q (q (q (q (q (w 0x22d4011833307a6 0x22a47b180250e26 0x25d444f83f70e32 0x53c45c84370872) (w 0x10f445088a7115e 0x12120a7c8ad1ec2 0x364c01143dd96e6 0x153c059889c8ed3)) (q (w 0x1ebe6bf858d03f2 0x36d2367ca190d9d 0x21c06f88b51cb6 0x22e440583270666) (w 0x922043c8b30016 0x1b3c04385e90c9a 0x25d43d780af010a 0x10e444f82ed086e))) (q (q (w 0x22840a788ab032a 0x10f459f8f6115fe 0x21e45681fb114e 0xbb62f385e31b01) (w 0x8a367cd6b0045 0x1fdc0e143898712 0x10cc47c47af8f0a 0x20e6096802c8fcb)) (q (w 0x18b242bc5dd0b71 0x226632f90170ee2 0x8a44ec42f1301 0x10cc6d646f98df2) (w 0x187c3df861a913f 0x10cc47147bf848e 0x22be21988ea9153 0xfe61fc836907ad)))) (q (q (q (w 0x22c60018ea9168d 0x8a45bccb10045 0x327475148bd94e2 0x2b4398492183f6) (w 0x24e60018ac48e63 0x255222ac83908a9 0xc3e048398e26 0x26c6558877d8efa)) (q (w 0x7ec475877d1565 0x1df44ca82d293eb 0x80446880f71192 0x27d40fd89d90066) (w 0x276407b803311a2 0xb747808ad4932b 0x28362e8877c93eb 0x7ec4ca898b1361))) (q (q (w 0x276407b803311a2 0x26562bb8a0c91a3 0x2292400c4311001 0x2b843fa4087810e) (w 0x25ba4d8cdcf0d26 0x81c4394a0da07a 0x82c44d487390ee 0x2f02439c873043a)) (q (w 0x249a1f4c62707d2 0x1ed425b4927831a 0x2c45dd4a2f8a2a 0x29c6101894e94ab) (w 0x3662544c3a907b5 0x2b961a78ae38866 0x289a563cac70045 0xd5444f4aed8c4e))))) (q (q (q (q (w 0x2b940568f1315c6 0x227c74d8022913f 0x15362a68022913f 0x8a1bac3750045) (w 0x1bd401147038e06 0x1bce37980228deb 0x8a37bc6f70045 0x298401146278c4e)) (q (w 0x18b636e862c94c3 0x8a376c6ed0045 0x1b742ab46eb8dd6 0x1bfe37f80228aaf) (w 0x8a382c7050045 0x152c01145478a8e 0x154e2a980228a97 0x8a2a8c5510045))) (q (q (w 0xddc01147018e02 0x209e36e882686ef 0x18aa571cb430045 0x1b745b4462b8dba) (w 0x2bfe5ba802295cb 0x8a562cac50045 0x1b7463d4b1b983a 0x2cfe60480229657)) (q (w 0x8a51cca390045 0x26d401149ad935a 0x17862f08022936b 0x336a56ecadd0045) (w 0x30040114b438dba 0x2d4e5c88022969f 0x31f2013c0270045 0x286c0114b578dba)))) (q (q (q (w 0x11f636e847c9437 0x8a5b0c6dd1975 0x35c4011486990d2 0x2dd66b6802296d3) (w 0x8a022c0450045 0x35440114b839872 0x2e9e65580229723 0x16c23d2c6dd0f49)) (q (w 0x381c01145b18dba 0x2eee6f48022975b 0x8a561cac30045 0x399c0114bc19782) (w 0x2f56732802297a7 0x8a5eccdd50045 0x359c0114be19aca 0x1fe03f802297d3))) (q (q (w 0x8a5f8cca30045 0x3aac0114bf79d5a 0x2dbe5b7802297f3 0x8a076c0ed0045) (w 0x30340114abf957e 0x13c627880229803 0x8a604cd1f0045 0x1b747494c0b9de6)) (q (w 0x120e2418022981b 0x8a608ce550045 0x281401140038006 0x304e8038022940b) (w 0x8a60dcfbf0045 0x3c0401144298852 0x307e6c08022983b 0x8a235c46b0045)))))) (q (q (q (q (q (w 0x2ab40114b199632 0xc7e36e831e955b 0x8a31bc6dd0c6d 0x1ddc0114c219de2) (w 0x2b4656880228eef 0x1c32616cf130045 0x36e4011470d8dba 0x1dc63b880229863)) (q (w 0x8a1f3c3e70045 0x159c01144fb89f6 0x19ee33d80228acf 0x15aa431c8630045) (w 0x2f94011456b8dba 0x176e2ed802297cb 0x8a4f0c9e10045 0x2a9401143df87be))) (q (q (w 0x2b2e5658022954b 0x8a512ca250045 0x27340114a27944e 0x11062208022939b) (w 0x8a50cca190045 0x604011499d933a 0x1dd63ba80228303 0x8a518ca310045)) (q (w 0xc3c01141af835e 0x43e0878022861f 0x8a141c2830045 0x2f34011437386e6) (w 0xbde17b8022979b 0x8a145c28b0045 0x2dcc0114adb95b6 0x139e273802296e7)))) (q (q (q (w 0x8a49fc93f0045 0x87c011405f80be 0xdf61be8022843f 0x8a079c6dd01e5) (w 0x30401147a78f4e 0x14a629480228183 0x8a291c5230045 0x1b7403545f18be2)) (q (w 0xd601a802280d7 0x8a1eec3dd0045 0x22c401142ed85da 0x22c649c80228dbb) (w 0x8a3bec77d0045 0x2344011493993ea 0x27d678e802291a3 0x8a4cac9950045))) (q (q (w 0x2bb401143e987d2 0x2bb658987c08047 0x27c453283f7155d 0x15346de4b1393da) (w 0xd1c1a180149873 0x31362a7858c9893 0x1cb2237c46f10b9 0x14f44c64b299652)) (q (w 0x40c0da81de98a7 0x31661228454836b 0x53a253c4a70d91 0x1c4c4a9414f8442) (w 0x3196389896898c3 0x319e4b38fcf12d1 0x31b646a820311f1 0x2552637c0ab03e1))))) (q (q (q (q (w 0x22a263dc8e30866 0x1dcc43e4c7d8406 0x32261ff8ac098ff 0x116a64bc7110ea9) (w 0x8a45254c9b889a 0x32861e48c9a993b 0x82410788a112aa 0x26c43458f6c9947)) (q (w 0x252c483895d00e2 0x13d42758e230072 0x21e406f84850a16 0x4040e381d10242) (w 0x3a1c33789c50df6 0x1c9c15b817102e6 0x106c6a4896d00a6 0x80c460868d0846))) (q (q (w 0x10cc1f7843111c6 0x25644b183c908b6 0x16645cf42b783f6 0x88463d412f825e) (w 0x7f463d49b18412 0x17cc4e2c8c10426 0x2e7e45089b112be 0x85c63fcc7f12bd)) (q (w 0x32964ac89630436 0x258c10181ff18fd 0x32944aa88a912b2 0x31ea652cb9f18ff) (w 0x17cc4af820d0446 0x241a653cca51182 0x32a65e488430236 0x1c7c73d8737039d)))) (q (q (q (w 0x2bc04280e10966 0x15408c8ca91c76 0x73e4ac896318d6 0x2d540a181c91085) (w 0x258c4ac8c6b039e 0x3840428e3a8287 0x108c65141cf83f2 0x1cde471835712aa)) (q (w 0x257c653887d0286 0x2e7c65288c10be6 0x7ec39b414383f6 0x25644b1877312be) (w 0x46438e89068e6f 0x33606680af0166 0x3b1c5cfc2b30e4d 0x10e477e835f194b))) (q (q (w 0x258c09086070866 0x3b1c0b8435f92b2 0x64c71d84391a9a 0x258c090860706be) (w 0x5aa1afc43312b2 0x109c71d8d3b055e 0xd7c0f1832b084a 0x8aa1afc0cd01be)) (q (w 0x38ec0fc8119038a 0x336066835f010a 0x4640e28e3b0455 0x33407081cf010a) (w 0x241c08d816c819b 0x33405780b31c76 0x3bf47868d3a819b 0x33402680530232)))))))) (q (q (q (q (q (q (w 0x3360a181fb0e6e 0x3360668c7f1181 0x8ae06689c51141 0x2554110852712bd) (w 0x8ac06688a10866 0x82418b895e86bf 0x2284115835f11c6 0x38c2066c1fb019a)) (q (w 0x33443e814303f6 0x257a115c4330287 0x8ac4aa82230b3e 0x50e066887d0286) (w 0x23040ff821718f5 0x336066887d0286 0x21f20a1cc7d12bd 0x7fc450895f0f82))) (q (q (w 0x10cc47181fd0406 0x50c460422b9182 0x37742b782cc8287 0x7fc43e895912c6) (w 0x8ac30f81fd1142 0x238c46081fb0286 0x10a43e541438866 0x10dc58689530e22)) (q (w 0x31a421c8755126a 0x14bc2b4856f12d2 0x10141d8861f1ba6 0x25b44ae87c10b7e) (w 0x84c450895915da 0x7ec066820111c6 0x86c4af821710fa 0x258c460814312aa)))) (q (q (q (w 0x2bb471b8dd28403 0x33410988a112b2 0x257c10b887d03f6 0x23040a189550436) (w 0x18620a1c20112c6 0x7ec0b942018b1e 0x73c1ab8954842f 0x85c08f81c50a76)) (q (w 0x7ec07080e70402 0x2d541ab41cf8286 0x46c22d890712aa 0x2140fd81d1038a) (w 0x7ec0b9822b8286 0x3c846ee40db81b6 0x7ec4ac896301b6 0x10dc21540db8286))) (q (q (w 0x13cc2b942cd860a 0x7ec4ac896303be 0x38ec0b843178286 0xd5c16683170326) (w 0x85c08f853b12aa 0x73c06d80df193e 0x3340fd895912c6 0x2cc48340db8286)) (q (w 0xadc4aa41cf815e 0x35408d81cf06ae 0x50c64f895f01b6 0x241a06ac96312b2) (w 0xe603a81090072 0x3560fd80d502e5 0x2554166cc9f06ad 0x50c4ac89630a76))))) (q (q (q (q (w 0x3a4100822a862f 0x85c06a814303f6 0x50c08f831681ab 0x85c08d81cf01aa) (w 0x3b1a06ac14301b6 0x36e06f80e10c0e 0x46c0e28b55120d 0x2140fd8e3b02da)) (q (w 0x35544aa82cd0286 0x50c4ac89630116 0x258c76e41c581aa 0x8060a181fb12b2) (w 0x3f5c10bc3050855 0x64c06f84371c3a 0x8041ab8e3b015e 0x50c06681fb087a))) (q (q (w 0x8ae06a8161038a 0x352406f803903b1 0x7ec1df83c50a76 0xd5a01cc1610286) (w 0x8ac4aa42cd9dba 0xe60e280d50072 0x390c55784e3070d 0x7e44a9819507ee)) (q (w 0x25a41ab84371792 0x142c3038ddd1a76 0x37c0708327055e 0x3344b6895912c6) (w 0xe640e280d50762 0x7ec01c816d0242 0x73c16641c58286 0x46c4ac8963038a)))) (q (q (q (w 0x50c0fd803902da 0xe41e489548073 0x130441b403981aa 0x1b5c4b389690d26) (w 0x5ba06ac30d15ee 0x257406a8d3b0786 0x3f5c0ed8cc71fc2 0x4fc08d89351582)) (q (w 0x73c05b80af0232 0x257c15b895506ae 0x25b40fd895912c6 0x13402a8143019a) (w 0x33c068809700a6 0x258c64f80390196 0x327a05bc14312b2 0x32e4b1814312b2))) (q (q (w 0x121418284f301c9 0x1bdc1cf87011a76 0x1c445e5895912c6 0xcac0428cc71b76) (w 0x51471d813f0eaa 0xd5c08c81f902be 0x258c6a488cb12aa 0x1540a181fb12b2)) (q (w 0x2dc01c8053009a 0x3f4471d40cf8196 0x7ec08c81f902be 0x2dc01c804d0286) (w 0x328c4714039819e 0x7ec065895f0072 0x7ec71a4039819e 0x257a05bc03910fa)))))) (q (q (q (q (q (w 0x2a44065c2232032 0xe443e80b712aa 0x1a4c260883a816f 0x259c3888a38819f) (w 0x28c38a8965019e 0x142c3aa8439126a 0x12d453e895d067e 0x25a476884b3095a)) (q (w 0x257c34e8d350bbe 0x258c4aa8a910446 0x3344b681fb12b2 0x2dc01c887d0286) (w 0x14d425a8ace81a3 0x13cc01c80d10a6e 0x83445440b7816e 0x2dc34e80d592be))) (q (q (w 0x34401c887d0286 0x35205bc96312b2 0x21f406880b70ca2 0x1c4408940b78072) (w 0x3ebc38a896712ca 0x1a742c889690eaa 0x25544a9822312be 0xf401d8433086e)) (q (w 0x3344b6895912c6 0x24d401c887d1c76 0x2dc08d89070872 0x32c4aa403b8286) (w 0xec0fc84330392 0xe443e81fb1c76 0x302201dc143016e 0xf603b80790e22)))) (q (q (q (w 0x58430f8b6b0ae5 0x1c544b2803d03f2 0x259c0c980b70eaa 0x257c34e89691f5e) (w 0x256421989550446 0x50c21c893512c6 0x25b421b895303f6 0xf601c887d019a)) (q (w 0x186c30f8a631a69 0x88c4af803d028a 0x25644b1843312aa 0xe443e814303f6) (w 0x754650403b8076 0x2a4405b81fb0c36 0xec471820d12be 0xe60a1803910fa))) (q (q (w 0x21f4102821d18f5 0xee01c88a10402 0x2d6201ec47d2041 0x34d455d8c790966) (w 0x2d1430d88490b7e 0x26c44af40b78a16 0xe601c88a10076 0xee4b189590705)) (q (w 0x2dc19a84391269 0xec43e802712ce 0x1f7c4b4859f12da 0x8a44ac861f0c36) (w 0x2dac5c186b912c6 0xc3aa871512ca 0x32742cf861b0fbe 0x2de114896312b2))))) (q (q (q (w 0x259405b8a392069 0x12b400187550e2a 0x327430d8d350966 0x258c11489590c3e) (w 0x2dc2cf803c816f 0x25644b182290c3e 0x2de2438b2a807b 0x32e5148ac90459)) (q (w 0x34632b865f0ddd 0x25b421a8ceb12a5 0xcfc49a89690132 0x34c1d8844915fa) (w 0x1f2c42380d10e4e 0x142c4aa82390196 0x185c43e8f050c36 0x1c443aa803b01e6))) (w 0x238c01c895912c6 0x6acf3f007a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,58034269075629479643529248),(1,121510666362994),(3,31738066279019207557824551),(4,1425454),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,657604719695413264),(16,1393932703973667667987760962823637930990624785),(17,129208119894130),(18,16173719607),(19,1062978720179503218),(22,123709487775768),(23,127242025229758921382625287),(24,827035228702344553834146553870),(25,864778000343892001),(26,76472970819339488595492978),(28,442401),(29,123705595404342),(30,123705729720374),(33,1531950),(34,134156191023218),(35,1052311904951293254506748452878),(36,1013428126544494616),(37,1139543212648267957),(43,14362820694),(47,126458267345010),(48,17780392065163276738257190911681462289),(49,86745039536134485736423450),(53,72543851207124648956395635),(56,6494024117452704669832),(63,986406527370879090),(65,9887873682463994781706),(67,1008911879848075288),(71,76472122120488911333630093),(73,16980517057),(74,515044717463179285298995609736),(76,139104396042409),(77,309514329630138465305336471574),(78,160948829608218254740908326926),(82,122406174417886809864421391),(91,981902930494775367),(92,48362899542837422277607558),(93,95668115996815),(94,1062978719844090060),(96,76473450448213247832637554),(97,13577366650333239771233),(98,15435522103),(99,8486529218331325161672),(100,37781108803955435071840270),(101,15237978922786587140113),(102,16978984993),(103,37783101309053013345042446),(104,13577853103969886404662),(105,127556235100312),(106,123705595158582),(108,126453636219014),(109,2542573544317313572470609018532289537534689416),(118,139102986403954),(119,32342123342433154566053902),(123,864778000343957537),(127,127242468005662085500534803),(129,8117414157133615882380),(130,1044962121572753543),(135,1058472916428152946),(137,1058472919313989746),(138,64987511238522682488291475),(140,716158662817660982),(146,64078972100324597892792456),(151,29319661219437393809235993),(152,117658348617751),(153,1085491220019667089),(158,118477903405421912725274630),(167,8264825945497660825633),(171,1062960574143217718),(172,11843219540481889509390),(173,19647258389713345988214801),(174,436899746356125713),(179,19647221500728248306376718),(187,100955858443749600448995342),(188,34458075608697675058839570),(191,15101296673),(192,623995533130323776481479319666),(196,117570471193471488694116358),(199,123709018071185),(208,10551785333982039891993),(209,15200626076826045120544),(210,1040455773099180166),(214,117269494288334069109948482),(215,9335070435773527834738),(216,4462669911486872350414054800654482),(217,878304192523108507),(218,4462669911486872350414054800588938),(219,309519165923766780676683456544),(220,968389380619354264),(221,10551947467966604615705),(224,58034269075629479643316253),(225,1504246260704862239),(229,1585320401255899168),(230,34155733405747540530479118),(235,86447051251253678101094432),(240,37782510941182860168790047),(244,10551803340134145040398),(264,711654513233231905),(266,86441553675610017862246425),(267,9298023808194401697969),(268,1008911880117420065),(271,8375808215993789177970),(274,716158662482206859),(278,100955858443749600448995345),(279,136129065463146919049809389030130734678022),(285,14508844018487257410486286),(288,869298093518168209),(292,4462655047742924050855373231497355),(296,2312459644815663473045342135779359),(297,194621209362531),(298,873790146729820294),(299,873792345753075846),(300,873796743799586950),(301,124804368777350),(305,8855491120847081283680),(306,14905419600110310195234),(307,873791246241448070),(308,873793445264703622),(309,873797843311214726),(312,792357796324364807038459904032),(315,14508844018487257410486289),(316,1026919682631073959),(317,34155733468806181718056982),(319,2089335797133173826439968242941962),(320,71946493676246668789299004826024402958),(321,8892371095452879413362),(322,123708548309137),(323,10847144912192706764806),(324,123314123386405014953541657),(325,9003056058545015545970),(326,1040455772226838663),(327,95668787273862),(328,1504264404458881038),(329,126455112851590),(330,126455515504774),(331,1022662087549966119252370128927),(332,109412398870107955571154991),(334,197919140020263),(335,64475265903537215234865257122017591328),(336,37783101309053563839152154),(337,139104396042453),(338,31738066224965565326655522),(341,39880044803784925990605695044190699550),(357,10994520702001000833034),(359,15503745136),(361,14362001441),(364,321263112565330333312722423503567937839244),(366,132506654998701),(369,6862999541770848927915),(370,1053944579064430763),(371,1053937981860438154),(372,1053944579064422538),(374,69823878793458374996631666),(378,12549799982),(379,596756620582909859418164707442),(381,79168461332495),(384,16108011632),(385,1085496718316142765),(389,5111711971772808855189187672096916),(391,544759813907214513786699530354),(392,126458267320529),(394,11142342363015744405542),(399,8892393617848190492787),(407,8412584596254762442899),(421,8855446047466539458593),(433,626470506071744914045481230512),(438,3579064711052024610830),(440,282280554095039643588122443794),(441,571997214854609540646818037874),(442,99517816004722),(443,102816350888050),(444,102266662445202),(445,792729752825872427),(446,8597223188074167689330),(448,34156102444244243623182365),(449,1026944423119003793),(452,1032479775902164654429017956383),(453,4169401058205423108110),(454,63140865383266934065693321275441217602),(455,16174620825),(457,1013426477411336337),(458,139102986346675),(460,815239503753166984),(471,986395533261389980),(478,14462504088657352523800),(483,96718677764131256539545629),(488,1053962170175938590),(489,69820078277728850502443068),(490,7933045794488676597790),(494,68916704736829846232449138),(495,9335079420979664191602),(496,1139539913039519931),(497,12802603372845937917984),(499,9039895508444775866482),(500,4888642616122284800380874824155250),(501,132506990731472),(504,127005941956662),(508,11585073224685896048666),(510,14020088509751536082989),(516,247614909629780805311978291224),(526,43525941674080269544693776),(543,284361177655804617240852458975203837999482091549876258),(544,16979927154),(545,11142342353119804121105),(550,12953460790),(551,8855491084563197567006),(552,32342160285446053338234894),(553,7932775542222855159822),(554,1013393482733314071),(555,344406301646218893783781659643416981807256),(556,15436218384),(565,13087752306),(567,37782326473739374294351901),(568,1053962721878532243),(569,1085484071449370769),(576,86446239720617418101612566),(577,131956832116850),(580,2028456387322249135360833805762570),(581,126454440845342),(582,309519165813032273038830600224),(583,12027736550504451858438),(586,116010960453811),(588,117661167575174),(589,126457260597382),(594,12987070839973862924320),(595,7464206541237453734074509424951330),(603,1288047087694561297),(609,7017998479299053705291418459914246),(611,12175328519691929477130),(616,128657491894475),(617,119860459298954),(618,128656552321162),(619,128657491845258),(623,37783101309056862373797917),(624,517249969260297448407461202620828797698114),(626,7932964730244871307328),(627,118211795402866),(628,1044962122311319752),(632,139103993389170),(637,76171219020334484220420210),(638,16980345013),(647,99740549559798609232879626),(656,16175128771),(657,9335092958170382352498),(659,139103321694353),(660,564568668145934015354621149298),(661,4169256924873861890079),(662,9335079445720152137873),(667,131956429430928),(668,52592442554296770995937302),(671,14020088509750529499165),(673,12470512451469814947858),(675,118211795902578),(677,120410819158130),(678,120410953375858),(680,118211661160562),(681,120410684416114),(682,981902380739747986),(683,981901281160478835),(684,1040446426377871494),(686,7707909931336695836263705259753531),(688,64987437370481044064665735),(689,309519165923789298674753200160),(691,1085494518890209394),(693,1103501769634365555),(694,7859263322892843270280),(696,1508723469435715601),(697,8412656662096882630805),(700,8892357587952800907424),(701,1504251209648308238),(704,37781108803955435071840278),(713,14430003350),(714,123314123386405015691821122),(715,66196436693305051794628622),(728,121510196109427),(744,1597526),(746,1099010814659674306),(749,1013431422797365278),(752,1139540462795399282),(757,1139543212715466977),(759,1139534414541709485),(760,68917073748280761432686706),(762,160949132097932087276167487502),(763,1085494518957654216),(765,5111746641951926574232986437550094),(766,66496823744058005491163275),(767,3023201),(771,8892357580805304238225),(772,68006025366399825278615566),(773,1080983763846643793),(777,76473450479740094089068732),(782,3579078226246335963158),(784,1085494518957654189),(786,118211795427475),(787,129208120270962),(788,711652314142883979),(789,15436898419),(790,15705333875),(791,981871590654828571),(794,139102919499964),(795,1135039612752388211),(796,27808651491859996669722653),(797,1058470170803470504),(798,1062978719844090065),(806,9335038907827223019674),(807,1044962122311016622),(808,123709018349721),(814,1621353597059530792),(816,2398346975798534291481),(817,1085494517749383337),(820,8523332621290513440904),(822,16174940329),(824,1080992019110232232),(829,1032495794575179479080858001434),(830,708169410360627974135089586208),(832,8043618172539943247899),(834,71335294236808805858263178),(835,1139539913509404845),(838,869295894763380881),(843,19647221496230696194383889),(846,8892357587951122882713),(847,1288046537536094225),(848,307042076882487431396084695084),(849,7383693401798483610300883088785451),(855,12987070831177367224352),(858,11585037196439035723823),(861,1135039063399415980),(862,1585388572453380128),(863,9298244509318241820880),(864,1135039063399170220),(866,7464550728467797665528642026471471),(870,62870636581025026764054663),(871,1017933926738837618),(873,8892389114799929794740),(877,8412584594056007590023),(878,70428341721281187605397618),(879,37781330205429361757511722),(882,940939013525403965817992208413),(884,4612203982417885093917),(885,134705409843314),(886,134705409581170),(887,13577884607723579703350),(888,4612167956919937654801),(889,134155586912370),(890,134155586650226),(891,134154512908402),(892,124258908258418),(894,626465367804920604102992543777),(895,16980549746),(896,16443416690),(897,16443154546),(898,139104664330354),(902,1135041810433212531),(909,1765473732937826358),(910,66496823744058005826723980),(920,10551947470166701629462),(924,15705227370),(926,1053944571010342955),(929,130868618297737561342558240),(930,14351864145614343323654),(931,3121521),(932,14499438098204019736582),(933,12987588745134581661728),(934,14315123789751604543522),(935,14942159955973048975366),(936,15089733908562725388294),(937,15089887040847405711394),(938,1753174),(939,34156139337718097458356256),(940,3514655),(941,3547451),(942,37783101309053563839332412),(943,14499591230488700059682),(944,1044962122311319761),(945,19647073926784454924427278),(946,3318029),(947,71334740861516985543000203),(948,139103993348210),(949,118210788909194),(950,539769061058762446553242501160),(951,1080969475833340078),(952,127556302315634),(953,9335079445720152088721),(954,309519467786282299260091490318),(955,139103389237362),(956,3416349),(957,1139542662825083061),(958,564568667924460466239094005874),(959,3023135),(963,121510666362935),(964,3547423),(965,4612167953619255377949),(966,14499591248083033849922),(967,3187015),(968,3186983),(969,3219811),(970,120960977133715),(971,747788327911460538984306098190),(972,2398324453952106733582),(974,3350823),(975,126458267320520),(976,10551947470166701637663),(977,3350827),(978,138554036166771),(979,596756620582909862167346430066),(980,128108541436114),(981,3481903),(983,1292577078218448927),(984,11806479192865622130736),(985,123708548259985),(986,1292586425543950368),(987,11142306355109513519118),(988,66497856833785376866967579),(989,1878069771875614780),(990,13578424996245335941165),(991,9335079445720152416401),(992,123709823328401),(993,123708548587665),(994,11806208973589243486237),(995,3350845),(996,711649014735487006),(999,9335133469124001595504),(1002,3547457),(1003,3285347),(1004,111234162421339913628229664),(1005,3285357),(1006,130306826453197),(1007,72846193360510444545245341),(1008,14942313105852063088706),(1009,15052993570294320398402),(1010,128655813328926),(1012,8855279414832968810608),(1013,55497419007053436558229601451265015874),(1014,9298212941231439978587),(1016,16376537319),(1017,8855419042361449373723),(1019,3481935),(1020,3514703),(1022,282280555275775397087943393298),(1024,8264929558523847909407),(1026,2892119),(1027,1360113478899417105),(1028,1080944184179867760),(1029,37782879758955350617096239),(1030,100954161428872561898864654),(1032,37783211921946417352228890),(1034,702641815480746012),(1038,13577312604388260847663),(1039,1053922586415644778),(1041,1288047087694594065),(1042,15705358563),(1043,1062974317032202355),(1045,127006881996969),(1046,896308694488260742),(1049,6899415588424852430870),(1050,8634067138824306352275),(1052,12885844032),(1055,15436562490),(1056,26296350451642499535708185),(1057,7416298266895443984529),(1058,596756919013758955509357445152),(1062,508963939410108433),(1063,32342160285472444234817567),(1066,262473513392659557448776220682),(1067,1139534415481421978),(1068,34155733486824979280683033),(1069,15503794360),(1070,11585118278274758623261),(1071,1026919683100868776),(1072,1558304301049856026),(1073,139104396042354),(1075,309514329630138468605683433504),(1076,9003029041347177382002),(1077,118210990121095),(1080,1504242962169978911),(1081,711652313672458273),(1084,62871263855890825760309384),(1085,8670987639222433071242),(1091,827020117424760866123944001550),(1094,4169256927621567168529),(1098,5111761502069281868893113536602144),(1100,76171219020334485361565870),(1102,128655813328954),(1103,106114750734351),(1108,12952453150),(1111,13087809566),(1112,1139540462728306802),(1115,71335294367430789385699442),(1118,139102315233394),(1119,1008911880251703329),(1126,1040455773166362759),(1128,864778000343646241),(1132,111225787599529898595065903),(1135,1139535512979595432),(1136,53199119357155448965939336),(1142,9335151504415446753448),(1146,58034195383254618657267743),(1150,9298167939323516395550),(1152,2730433400723600564246),(1153,2951794321361710825489),(1155,80273610948662),(1157,837749804301860922),(1159,864771402066083904),(1160,34156139261156903793066016),(1161,1026919682631098536),(1162,14315123807345938333762),(1164,981864992377716826),(1166,1008886590141939808),(1167,64080595611984007657504902),(1168,596754805902741702082668199969),(1169,27808651527870649867649038),(1170,554663635604321152065554440225),(1171,94905288935630121780789279),(1173,11585118260681968443421),(1174,131956428898385),(1175,11584848044704326213661),(1177,1135006073687965820),(1179,554655172533157426116802183201),(1180,8892371100400212050034),(1182,626470204061682465020520759490),(1183,1085494518219145330),(1184,623992510225402346361575964719),(1185,9298028296396704841743),(1186,127008022667399),(1187,76473265980769211464089794),(1188,1634868793652772896),(1189,8412701696994047139994),(1190,1080943082922696719),(1191,309519165923789306921090285597),(1192,123616834470152191827386402),(1197,37783101309056310470508573),(1205,4746638510285410799007433988112416),(1210,8265006138415116664865),(1214,8264852999535111446559),(1215,76171182131347190468673708),(1218,34155733486844772838801434),(1222,12765628834200420835359),(1225,8265123235304366096417),(1226,68917073721228923340202098),(1230,1017931725836279922),(1233,15237492522483032907790),(1238,124259646742642),(1242,124259109585010),(1245,321265106610177819400349458747265062633608),(1246,8043618172539877081231),(1249,1135030266232520905),(1251,29319845736439718850330655),(1252,1135035763588563019),(1253,14020088509750865256508),(1254,76472970823857381001461874),(1256,554663635604325655665584472097),(1257,16913186940),(1260,1008911880251736097),(1261,76473450479740095230066868),(1264,139102986281074),(1267,1008905284121591904),(1271,37781330205429360616488985),(1274,12147957874),(1276,15436873824),(1278,64986551913254707258335368),(1279,1080950779504091151),(1280,12766097227253968789533),(1282,1017931727380103282),(1283,1035951072483721249),(1284,1085494517279613073),(1285,1035926881885814886),(1286,623994323983066653080077697088),(1288,1135009371148263485),(1290,626468692387795519981942587530),(1292,8670956121169920614514),(1293,120410953269362),(1294,1080966171660525626),(1295,10551929453568162258958),(1296,1080969473349263407),(1297,1504264404458881094),(1298,1058472919582539890),(1299,129207784349810),(1300,3383583),(1301,2629919),(1302,7932820613957418115208),(1303,3579082699059637698577),(1304,1058470170803372146),(1305,10551947470165694996502),(1306,1292568830941724704),(1307,8264979067335235330075),(1308,1058473471284658290),(1309,3383599),(1310,12986944725439260139551),(1311,2398346971400487747601),(1312,34155733486820580227538966),(1313,3383611),(1314,1010265462141132823407404531744),(1315,9335079443522806939842),(1316,8559852250736550699040),(1317,123709756276893),(1318,309519165923712734181814820878),(1319,11806425149669892284448),(1320,8855419025868775497821),(1321,1013431425616298014),(1322,61057211016662830317445259),(1323,4685801187413691864390696734933126),(1324,10551947470165694996494),(1325,86441775180659589822799886),(1326,11142315338119512449038),(1327,1008911880251637793),(1328,7158178972145177116786),(1329,118211527385238),(1330,9298240005718076661856),(1331,878288799226003489),(1332,15436333086),(1333,2629947),(1334,309514328670813196232205615135),(1335,1139543212648366288),(1336,309519165923789306921090277405),(1337,19647258394216945615552526),(1338,3121505),(1339,16376537289),(1340,12952387614),(1341,282280554205729115229634494482),(1343,6973580914923319853086),(1344,3514721),(1345,1049465171041722536),(1346,1445708812874547232),(1347,29319845686888028321480733),(1348,11584821020907001929754),(1349,2951812344557387202574),(1350,166581380890638),(1351,72544182955744959366873119),(1353,3383643),(1354,2892123),(1355,981886976972283931),(1356,3416379),(1357,2580767),(1358,707150362641645626),(1359,8043645193034236903457),(1360,1134987379708313724),(1361,9335079445721964413122),(1362,1139536062131306610),(1363,19647258394225192422604814),(1364,14765744323),(1365,11806749441829015871520),(1366,129206777700466),(1367,34156139261156903793131568),(1368,14362869824),(1369,14362591262),(1370,3547439),(1371,1884374),(1372,968389381894381715),(1373,3416445),(1374,13577312604387119996975),(1375,16980050034),(1377,139103388975218),(1378,139104060407922),(1379,1062978720179241074),(1380,3383631),(1381,995413728706117746),(1382,3416411),(1384,16980443250),(1385,138554639982707),(1386,8892371100398333034664),(1387,132506654843053),(1388,132506654974128),(1389,16980344946),(1390,124259244089458),(1391,19647110820264355939139598),(1392,1878069771875745852),(1393,986406529451376754),(1394,138554036093043),(1395,131956496572573),(1396,2951812335760220307470),(1397,132505111175335),(1398,8412728727937257513105),(1399,777497073694557694128294322202),(1400,3481969),(1401,2170465435547780508135207559380998),(1402,1135030266030686301),(1404,1040455772025610374),(1405,623994626214580122774450634929),(1406,11806208971939372072977),(1407,1017933926604423282),(1408,986406530189934742),(1409,7084382987553988771984),(1410,37783211921949166198521888),(1411,8264843959344669401113),(1412,7674750867052342616200),(1413,9298244509318241714379),(1415,1855518784631537696),(1416,309512515282083773737479692314),(1417,41875550224953368170963243486224515120),(1418,2028404386284037923462673126735878),(1419,9335137998015014084826),(1420,118208171499634),(1421,1013430327111688306),(1422,11142315338119445266446),(1423,19647258394225192691040270),(1424,128100621664310),(1425,8265127720761850642528),(1426,14698438810),(1427,19647258443765338347929626),(1428,1418702609883955260),(1429,981902930495455347),(1430,32644945066126123295170586),(1431,139104060407989),(1432,11585073225236054728730),(1433,128102769434758),(1434,3416427),(1435,139102516641949),(1436,1099005317906882770),(1437,1080943079768596527),(1438,14020088508102268911676),(1439,132506655039602),(1440,16175128760),(1441,9298244507668705943667),(1443,8412728729038447247554),(1444,7084252354570109820987),(1445,120410617782426),(1446,128108205932745),(1447,1058472920455127154),(1448,76473450479742294387392700),(1449,1085496718316126322),(1451,1040451375120064627),(1453,12765583798204147130397),(1454,860217),(1455,12765556771658043711519),(1456,981902930294153331),(1457,58337054090517623562469515),(1458,68917073721255861844885649),(1459,8892357587952331268290),(1460,8338914727845094899826),(1461,15101173920),(1462,139104060407869),(1463,120410952876146),(1464,8782530966338704681682979587874833),(1465,118211795697778),(1466,1017933926738862194),(1467,1013430326775750810),(1468,9298194926832661831741),(1469,15436791994),(1470,8154384215269987958920),(1471,3579078221848289452046),(1472,1292583126337929242),(1473,76171182131349938308202610),(1474,792352958149339777467081490464),(1475,127007620407462),(1476,1292566082363932698),(1477,1053963273782313164),(1478,1002758937318736161087940681743),(1479,11806479192865420607517),(1480,124257364779122),(1481,73752592532275843088703636),(1482,13356005721448725102666),(1483,132506654998704),(1484,12986944727638752886807),(1485,12765628834750780399645),(1486,3948044635120968810538),(1487,12349481129),(1488,29319698112917294823981070),(1489,10551803340134145040406),(1490,68916704768357243251392650),(1491,68312389324379838768627766),(1492,12765709902292852490266),(1493,7932964729695451136033),(1494,134156191064178),(1495,1139539913509396685),(1496,1585329197751697440),(1497,76473561142189587007250604),(1498,194069171617862),(1499,29319698112917294823981078),(1500,1657386792527921249),(1501,1017937225139748978),(1502,94904624852840169098043423),(1503,55616491349509745386070151),(1504,8671014676764995158130),(1505,9298244509318174712016),(1506,1008911879848984609),(1507,596756919013758955509357436960),(1509,103916332540050),(1510,4685796232327918636607165634232434),(1511,9298023790048297885727),(1512,131956160462929),(1513,120410952753266),(1514,1099002568590942322),(1515,14430126215),(1516,139104060145778),(1517,123617277192009961460531234),(1518,1884247),(1519,117657944973335),(1520,1017931727581429874),(1521,864777994169081871),(1522,124259109847154),(1523,1562802403186180128),(1524,1017928976990093426),(1525,37783101309053562094067729),(1526,15906644173),(1527,1058466873409683661),(1528,76473265980769211195605106),(1529,15503999145),(1530,12765709907790410276893),(1531,1049459124130234482),(1532,986406529921523826),(1533,86865042857999),(1534,986403780672577675),(1535,9003002017000365203609),(1536,1032495794575179479632694444058),(1537,129758144512075),(1538,15101173963),(1539,4612172457219889520669),(1540,1058472919582457970),(1541,1058472917770510450),(1542,1026919682631073907),(1543,827030392371169713526810075150),(1544,1139528917520367730),(1545,1053963273782337650),(1546,1657386792527601681),(1547,2951812335760220307473),(1548,4169297444625050714129),(1549,990912328974811250),(1550,132506654777458),(1551,69823878784448976517693554),(1552,68916815462319288170643570),(1553,37783101309053011197304846),(1554,1873559573903409184),(1555,4169450606599229603872),(1556,27808651527870649867649046),(1557,16913318012),(1558,12953493618),(1559,4612208486017445355549),(1560,1058473471284396146),(1561,1292568831210225696),(1562,1139544860908806301),(1563,9298240006267967611082),(1564,8634062633022300176498),(1565,14428987415),(1566,792357796324418850233786949664),(1567,34154552733070276230897686),(1568,15503532185),(1569,127558852821179),(1570,120960977551387),(1571,1022604971449958754996294475818),(1572,8412526042863006523531),(1573,14429634643),(1574,120410952876179),(1575,958521),(1576,5903674262249538740366),(1577,12766097217358364368927),(1578,34155991687204313848217632),(1579,1080947480969355321),(1580,8301904116411758010391),(1581,132506990731440),(1582,544757697290793403921059741836),(1583,14429085767),(1584,12483190842),(1585,27808651491857247890653210),(1586,16107069552),(1587,100954161428872561898864694),(1588,118211594150041),(1589,9335079443521531822237),(1590,8633787881006215995425),(1591,1288046537603203079),(1592,2744641),(1593,8597011493599558443158),(1594,16980025497),(1595,11806353092076122865689),(1600,1558361475721682970),(1601,127008761372873),(1602,127008023060630),(1603,1085495067505336465),(1604,716141064322727965),(1605,132506990485680),(1606,118210788843673),(1607,1012735900393173226457181380626),(1608,1058466873409265803),(1609,1058466873409249419),(1610,76473561092630749182853276),(1611,1753203),(1612,8412584596254762442891),(1613,869298094524858422),(1618,8855301943827497320617),(1623,127008761258150),(1625,127008022642823),(1626,29319845686869884500394006),(1627,131955691233424),(1628,16980050101),(1631,120960977158219),(1633,64079857652130375701569672),(1635,8412710713539151020189),(1637,127008022716551),(1638,1044962122310992040),(1639,1139544862318362829),(1642,127558852821166),(1643,8892357563211104788625),(1648,114859759342597481028870176),(1650,1139539913106604205),(1651,15570837657),(1652,132506655146158),(1653,11806479192865622130720),(1655,990912328638898323),(1656,11806479192865622065184),(1660,8560329705974398525614),(1661,557129238669591922963502260255),(1665,1139539913106366621),(1666,139104396075177),(1668,37783101309056312685494304),(1673,1657386792259428400),(1674,1914091971019546672),(1676,34155991763780352531103776),(1677,12765561280206480253002),(1680,14020088505352482938909),(1681,1558304301117038618),(1682,309519165923712737481087778833),(1683,119853948690486),(1684,123615100291544634567647238),(1685,11806479192865420779552),(1686,114859759342597481028821024),(1687,117269494144196338226946082),(1689,122407096840658888262115334),(1690,8412728729037172129949),(1692,2398346971401226027025),(1693,98967590600758),(1695,623965304708415998803279527983),(1696,120960977551507),(1697,1630361895557619754),(1698,29319845736440270149992480),(1699,34155733468821026131673119),(1703,8892195436922919960721),(1707,10551947455322220896270),(1708,1008893188419747873),(1709,309519165923766777377276010522),(1711,1008921229120831632),(1712,67707778714526292569571424),(1713,873796744135131270),(1722,8043748777478558138458),(1723,1040455772025503878),(1724,8043645190835213647905),(1725,11806208973588706598929),(1734,132506655146150),(1735,11585118260682304167978),(1736,132506990543049),(1738,129207784546474),(1739,34154737214013565804191761),(1740,86871082655759),(1744,1135039612953428137),(1747,14631485530),(1748,837768498281513018),(1750,810742502202261534),(1752,864790096045736000),(1757,995415378779332754),(1759,7416311777694326096007),(1761,1585329197751664672),(1762,123159598211216),(1763,72846340947976033335263408),(1765,1139543212648366256),(1766,1504261105521393734),(1767,1504261105521393678),(1769,9298172442926768193692),(1773,968389379210018962),(1774,8412728724089973784721),(1778,990912328102027403),(1785,139104060137653),(1786,8892357587952868163778),(1790,1062978719373934731),(1791,1581102),(1792,990912328639144093),(1794,1139544860908757149),(1796,1080969470195408960),(1797,13355929156955920621615),(1798,9298140884736309698590),(1799,941344690761965702),(1800,127008761045161),(1801,7121294485151041167390),(1803,869296444452093982),(1804,1058472916629209118),(1805,129203219914782),(1807,118211594494136),(1808,1085473625149415478),(1810,131947905556534),(1811,34156139337732941200875552),(1812,129758144315435),(1813,129206643695786),(1814,6789217058629136621704),(1815,1288055334098952214),(1817,1288055334031802390),(1820,9298167906338033598497),(1822,118207903088787),(1828,37783101309056312685330464),(1829,7084252339176946802713),(1830,7121168378859754864656),(1831,8707921672960638042284),(1833,76171182131329593450250374),(1836,37783211917454912755327005),(1837,128103306305670),(1838,878307482668359705),(1839,124806650757288),(1844,123615100178952994481725446),(1846,1012654900665982928595003260938),(1847,990912328102273181),(1848,1058466323049701515),(1849,12765709907790813421594),(1850,37783101309053563100954672),(1852,16980287672),(1854,9298140877039728304144),(1855,8855148803289835233310),(1857,15200680128819680116784),(1858,1040418382992457758),(1859,15503728809),(1862,810742502202212376),(1863,1053941280395296874),(1866,16174743721),(1868,1085494518957326504),(1872,1008926170479853643),(1873,1008893188151312417),(1874,225322920576877649162462814222),(1880,11806425149670160719904),(1881,11806208974138932191257),(1882,833265447470293131),(1883,1771099121151472033814),(1886,2398328957001978265617),(1887,8855419025868774957083),(1889,37782879876034095910985742),(1890,229),(1894,4868293345967603203088656224075916),(1897,8744693534779314937998),(1900,123315045737123898500644930),(1901,1058470171944280203),(1902,8412728714191080497297),(1905,981886983952621703),(1909,2069018727022511956627962493747206),(1916,66498483964537087903039633),(1917,810742502202245148),(1919,66196547657538609962229900),(1922,123709823656093),(1924,55617266144289887205113992),(1927,2103176548773827706911),(1930,62870046285209169762017416),(1937,134155922120857),(1938,981883686357368922),(1939,9298212975316300472413),(1941,72846488535438871534043280),(1945,1139543212379734221),(1948,13614206068893428342816),(1949,1026919682966642856),(1951,1884275),(1952,6862891410292029530143),(1953,3948040130967558660110),(1954,3948040130968632418333),(1960,8855491099955487432747),(1963,10551974491763392094230),(1964,15771877406),(1965,8855148809893817745441),(1966,8855301930079440609313),(1969,15436283928),(1971,711654513232846881),(1972,869293696008462448),(1974,15705358442),(1975,465519862336850895076083253388),(1976,9298140900131283918875),(1977,8043649714780571410522),(1981,9298212957725321977899),(1982,1058470170803527819),(1983,9298244509318174482601),(1984,1080950778497736734),(1985,564558995374124356240726499467),(1986,4219177005047552725026214029377670),(1988,13614161041142954975246),(1990,8855401009271242760281),(1992,76171182140358783877128334),(2000,8043618171438351753274),(2002,10551947454772330766350),(2004,9297870667660967288857),(2006,67706967192906584519057504),(2007,4612194984013112664081),(2011,856730678146176985348088217631),(2012,15237573604870793191453),(2022,114852565058373787260248124),(2029,8486367051903113371681),(2030,58034269170230913495998497),(2032,121510666264714),(2033,9298023790046486437952),(2034,1302574),(2035,7084401006901038776476),(2037,104580717184511244448808986),(2038,47153494035810483368894497),(2040,1053963273782313099),(2041,1761475),(2045,990912328303599755),(2047,13577312604388730609711),(2048,990912328639283339),(2049,13355924648406880313391),(2054,968389382095683719),(2055,114852565058373786924490781),(2059,9298244509318174752942),(2060,123709823377561),(2068,3772884750793626197420324711481376),(2069,1414215499172503602),(2071,5111761487557965824537955056091168),(2077,14429577351),(2078,623994323983066653078063677499),(2081,12765561280206010277919),(2084,126456722620471),(2085,15436611648),(2092,15436824666),(2099,8634085138376321482785)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574720 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32fa079cae10f99 0x2b244ae85050bbe 0x22343e58175031a 0x238c01c83f719e2) (w 0x4fe19f8517007a 0x4fc4b685f315b5 0x4fe01d887d01aa 0xbec09f8f0512a9)) (q (w 0x4fe01e88e30076 0x1d54491857f1205 0x177c4ae8003031a 0xbec28b813f0b7e) (w 0xf4471803912d2 0xec43e895301aa 0x371c15780d2827f 0x2adc59f865f1682))) (q (q (w 0x25644b1869d0287 0x38820e2c13f01aa 0x2cfc32f8dc70ee2 0x25644b181c516f6) (w 0xa0e2c13f01aa 0x2cfc3d341c98bbe 0x7140e7c1c91bea 0x4fc06a895912c6)) (q (w 0x7240008754827f 0x35401e8039085e 0x17cc4b6813f079e 0x716525895d0c36) (w 0x25644b181cf0285 0x3540e2823f0472 0x141409885708287 0x39bc70084bb0a9a)))) (q (q (q (w 0x4fc37f8c348403 0x2d74377422b81aa 0x32c3e588470892 0xcfc01e88e30072) (w 0x145c0e2823f12aa 0xec43e814312d2 0x8ac000896c856f 0x35401c820112ba)) (q (w 0xbec11f813f079e 0x50c4b4851711c6 0xadc3aa803b10fa 0x8060e28239007a) (w 0x1e1469a8615008d 0xadc09884b70402 0x25540a1896905f6 0x21f40e2823f0472))) (q (q (w 0xe44ac89630076 0x2f5201dc03d11c6 0x1c643aa87130dfe 0x1d5438986b31162) (w 0xc4f0403d8e32 0x11e38c87550e26 0x27845ec830506c5 0x11b402386b304ea)) (q (w 0x25e201ec713007a 0x11e4b788c30436 0x262c4648213114d 0x316c1a28e988287) (w 0x3f744d541c584da 0xb4a100c011002e 0xf1400a42138e32 0x80c40a422b877e))))) (q (q (q (q (w 0x83400e4275923a 0x1c4c06642b7923a 0x2c00b8a56819b 0xb4e0a48d60859b) (w 0x2c1a18bc7130071 0x392c4c842218442 0x23c2043c0870442 0x9d447542219ece)) (q (w 0x9d600880170036 0x2dba195c8570df9 0xd5e5b486cf0216 0x25a443e8cd701c5) (w 0x38e4b185130a2a 0xe40718bb50c1d 0x3224582895481c7 0xec40b18ddb0466))) (q (q (w 0x23044b687270c3e 0x38c4af803b0bba 0x121c258807900e6 0x2fe45e98a1b120e) (w 0x2d2c24285bf0976 0x2fdc57f85b915c6 0x2dd42a689590072 0x1b3c1bb8bd50df6)) (q (w 0x38e4b1882506ae 0xd5c36783e717a9 0x241c73880e28467 0x2dbc5a58bd3183e) (w 0xd5c36783770a9a 0x2f4c5d340e392c6 0x38a1afc3570356 0x38e119835f135a)))) (q (q (q (w 0x2f4c483810916dd 0x153460d85b900fa 0x29bc3a5895e8467 0x205c690896d0bba) (w 0x1a443c08a291576 0x238c460868b1746 0x69c50c807f12a6 0x16cc08489071ce2)) (q (w 0x2f4c11985bf0072 0xc443d48b6f024e 0x1fe2a680e30c4e 0x2ac05387510511) (w 0x140c284860d0a1a 0x1e1451487f7102e 0x2ec42cd84e086bf 0x205c432860f0c1a))) (q (q (w 0x288c6c8896886c7 0x17a44b683631592 0x10d44a98ba31182 0x25841af8e2f126a) (w 0x16fc01c8957120a 0x19cc09384870466 0x189c24d849d0622 0x3ac33f84bb1436)) (q (w 0x52447181411142 0x1bdc37d80e304b6 0x1fc57184cf1ac6 0x15345e98b6f12b2) (w 0xffc3dd878086bf 0x24d421a89531746 0x1774460896d1202 0x1bec1af895f0076)))))) (q (q (q (q (q (w 0x358c0a486f711c6 0x2b8c25d84cf04b6 0x15344ac803900fe 0x2f4c11985bf01c6) (w 0x2dbc0938a1b090e 0x238c141896880ff 0x1e245408ba31762 0xe4397886f10da)) (q (w 0x257c5b781270b7e 0x331c46083ff168e 0x20942488a4712da 0x8cc4b18a1b01c6) (w 0x1bec145423392b2 0x2dbc2a689530466 0x286c07188250c8e 0x240417a40e380fe))) (q (q (w 0x238c4838bfd0976 0x1fc071843708e2 0x121c5e9854d0072 0x1fe5b781271436) (w 0x2bb44608d9710f9 0x258c4ac80390076 0x1fc38a875481c7 0x13643b48b828467)) (q (w 0x12ec03287ef098e 0x24145118507191e 0x1b0c33985a112ae 0x370a032c6270a26) (w 0x19456488170afa 0x1d5401c823312ca 0xaa469d406580fe 0x30746c686211682)))) (q (q (q (w 0x29da119c07f0c4e 0xa0e3528bf10dfe 0x1944b48233156d 0x19603f8755026a) (w 0xa0c4b68a7b1255 0xcec54c87cb0f8a 0x59c3c08a29066e 0x21f417d89551046)) (q (w 0x25842bc8aed048a 0x4c44b189590072 0x1fc3aa813503ca 0x254c01d88c102f6) (w 0x59c071896882cf 0x4c44a9806512be 0x1d52032c07f03ca 0x196032807f0b06))) (q (q (w 0x241a071c34d15b1 0x243a0b3c199033a 0x88c48742339fda 0x5aa122c01d123a) (w 0xe6c56a404f809e 0xd241a28b410fe2 0xbd604c80d28507 0x267a19bcad30bed)) (q (w 0x338219dca111692 0xd263ea834590ca 0x389a1afc5df1c01 0x2aa21b1c5c50d26) (w 0x24720d9c1b30bbe 0x6345c043879fba 0x1f40ed43e79466 0x8d42fe407380e6))))) (q (q (q (q (w 0xcec508896e846b 0x222c73e860e8677 0x11f615b87c88853 0x12ce47282091145) (w 0x131e47782091155 0xf9e4f183e7130d 0x13860fd807313b1 0x267a271c0c5107d)) (q (w 0x26644cd896f129e 0x161229dc8c51322 0x25b22b8c611100a 0x257c4ae89530136) (w 0x5322bfc8e30072 0x161615c800b19ce 0xa2c7cec51931 0x10c41b0459f8aae))) (q (q (w 0x163c0ec8089010a 0x8dc0b285851f06 0x596762800b029a 0x5940b98b630455) (w 0x3b14005814d046e 0xc5ab8f3e82cb 0x18b41668f3e8b0b 0x307c41242cd9d8a)) (q (w 0x133c21782cd16d2 0x20427684850b0a 0xbf434680bb03be 0x116c00b83410112) (w 0x339a044cec5046e 0x22400a82cd8566 0x58411b815108b6 0x5340b28121023e)))) (q (q (q (w 0xaea044cec50016 0x2c14a8b9f0cde 0x124433442958b1e 0x186c29b858f052a) (w 0xb940404295846e 0x138a15dcc930996 0xaec2bf82e59d0e 0x186c4968295090a)) (q (w 0x8dc00b81270176 0x10342c7841f0846 0x5840a884311d8a 0x2c0a6812102be) (w 0x59404481d103aa 0x15fc62084e28177 0x186c03c850b0b76 0x2ec1aa80df10f2))) (q (q (w 0x108c2c781d503a2 0x5940af8089081a 0x2c0a68237024e 0x5cc15c8ce68113) (w 0x107c2c781c70456 0x116a05dcec5046e 0x59611b83c5059a 0xf720e8cec50705)) (q (w 0x14dc67384ff0cca 0x47c00a83090d1a 0x138c00181b10c36 0x5c22d8c9b0e26) (w 0x5320eacec5046e 0x5940ea800b0792 0x6740cd806f0176 0x5340a8808900fa))))))) (q (q (q (q (q (q (w 0x197c3b840898016 0xd4438984e3002a 0x8dc22d842f1936 0x2ee1e48ec50b1e) (w 0x22405d83c51d29 0x9a2044c00b029a 0x1b4a05dc1471fe6 0x3b1424241519d8a)) (q (w 0x7567628aa282cb 0x2e9211bcec5148d 0x3b145b342959d8a 0x6676280188573) (w 0x3a00acec50029 0x3b145a1400f9d8a 0xb3676289468577 0x331a17ecec51279))) (q (q (w 0x3b1463543419d8a 0xe0e762885e86a3 0x371a206cec51bb9 0x3b1448944859d8a) (w 0x163e7628c0c8b0b 0x252a2d9cec516c9 0x3b1460f45f79d8a 0x18567628b468bfb)) (q (w 0x181a334cec51a69 0x3b1461046079d8a 0x184e76286128cff 0x31a296cec50a59) (w 0x3b143b940c79d8a 0x1ae67628f3a8d3b 0x1b6a13ccec504f1 0x3b141ef46d39d8a)))) (q (q (q (w 0x1b6e7628aa487bf 0x26ea377cec51399 0x3b1476e46fd9d8a 0x1cde76289da8e2b) (w 0xdca3a5cec516a1 0x3b1456a43739d8a 0xcbe762832e8ed3 0x15e217bcec505ed)) (q (w 0x3b142b945799d8a 0xd676280348ae7 0x1efa291cec50a45 0x3b1457647739d8a) (w 0x1e9e76287a68f7f 0x30236ecec50db9 0x3b143be40c19d8a 0xf7676283dc8efb))) (q (q (w 0x2652176cec505d9 0x3b142f847c59d8a 0x14a676285288be3 0x1f7a402cec51271) (w 0x3b1462447df9d8a 0x36e76280da902b 0x8aa0e7cec5039d 0x3b14141422b9d8a)) (q (w 0x1afe27986be8507 0x1d5241bc71912bd 0x2f6c222483b8a9a 0x1f2c21f87e310af) (w 0x21c221fc32d10ca 0x118422f87ad0ff2 0x21b61d6895690bf 0x21b456f83a512ad))))) (q (q (q (q (w 0x25c418c842f1312 0x262242fc85f14ba 0x217c199886d885e 0x2d041d885f490bf) (w 0x2bea2fac717135e 0x21e680b8c5b1132 0x217c4db85f510d9 0x217e01289708beb)) (q (w 0x10d442f486d885e 0x83c0e789a890bf 0xc9c05685f511a2 0x268421b893f11d2) (w 0x94389871912e2 0x217c004898908ba 0x1c644d041cf90da 0x118c2308b5e8beb))) (q (q (w 0x197c327893e90db 0x1c4c38c86271342 0x73e42f81cf1366 0x73e0e78717135d) (w 0x83c44187151351 0x117447488d10416 0x193e21b81fb1312 0x193c21b852b11d1)) (q (w 0x1c4c4c481cf136e 0x63c441464f9276 0x23a405189a90a16 0x21c42848a230a06) (w 0x17f20c7c46108be 0x1cec45885e10bca 0x1fd459a86770d22 0x119423086ff031e)))) (q (q (q (w 0x1426217864e831f 0xd5c31390031365 0x2b3459a886d134a 0x118422f88710fea) (w 0x23a22f0c97108ca 0x138c38985e10866 0x26fa2f0c93b0a12 0x14244b8880b031e)) (q (w 0x73c4db893b0666 0x59415e8d94831f 0x189c4df8add0dbe 0x63c4d984f1169e) (w 0x1c4c2f089890666 0x73c4db845d09c6 0x17d428489711276 0x203c3fb8a22831f))) (q (q (w 0x10e44b888e910da 0x26dc230845f086a 0x26fa284c18f039e 0x286c5ca864715a2) (w 0x26cc51187f5166a 0x117c21a83570c4e 0x73c4db846508c2 0x269438b89af031e)) (q (w 0x1c4c38c89a10a12 0x189c21a83568a13 0x28c427781648bc3 0x302c5a7863d15ce) (w 0x17344d988c70c4e 0x2b3459a85a7172a 0x185c28585030fea 0x118422f89a50006)))))) (q (q (q (q (q (w 0x73c4db846308ca 0x268429189bf031e 0x1c5c4d787130e32 0x73e28489a908ba) (w 0x286c21a849107b9 0x14244d481cf1636 0x1c4c38c89af1342 0x63e22e818f0e2e)) (q (w 0x2b6a0e7c54b17c9 0xc3d3445d8006 0x132414a85b888bf 0x63e0c78956852b) (w 0x11863138aad1369 0x28c43808c0502c9 0xab431380450cca 0xab608980111472))) (q (q (w 0x36540b280031699 0x10d41918be108d6 0x189c6bb8a390226 0x11842aa4463855a) (w 0x3654269801317d2 0x44c21a83231812 0x118c15686271aee 0x11863998616855b)) (q (w 0x4c2aa8c4317d1 0x594257849109a6 0x119c3138d951812 0x1c045d64463855a) (w 0x1c1464a446388c6 0x14d40b28527048e 0x185c30d8395095a 0xc434439588ce)))) (q (q (q (w 0xf941ca89ad0e66 0x1aac35284630c4e 0x12b40b24395855a 0xe5437a89b508c2) (w 0xab423386270d56 0x18f445b8616872b 0xab4233839508c3 0x189c23043958c4e)) (q (w 0x2eea230c2ad08ce 0xf945f044658c4e 0x26d45c1846507d2 0xe54313847b08fe) (w 0xf9623184610d06 0xab42338bed02c9 0x33321f4c3e508c2 0x2e0c24282a7063a))) (q (q (w 0x189c23c8caf095e 0x1a0c1ca82ad08ce 0xfa41f2846308c2 0x29c0c581ec855b) (w 0x63c0948e6c8317 0xc7620686168253 0x2ac21cac6070dad 0x1a477543e59162)) (q (w 0x2e8407a802b0946 0x2b46a3827b0716 0x7aa015c18f0a26 0x28d40f640699866) (w 0xe2e264816484f7 0x81c0d08a2b1d65 0x28a45648c0e840f 0x15140b243e9815a))))) (q (q (q (q (w 0x256125809488c3 0x239a125cb8903d5 0x21cc4528881040a 0x2fe04280be88c7) (w 0x11964758e5d114d 0x2212100c01b0401 0x128e4d5898b0446 0x8144f881d1112d)) (q (w 0x270447f8fa90412 0x87610e8afc895f 0x139c2c98c8502c9 0x13345138a2489df) (w 0xb8a284c62709de 0xdd4191828f04da 0x26741be86f91862 0x164c28482570aa2))) (q (q (w 0x189c2778d951966 0xdd621b88fa85c7 0x25a21bec22718a1 0x14264e784ef8e32) (w 0x63c0f78b8d03d5 0x14d655f8a168a4f 0x3c9a025cb170095 0x1bd22aac5bf15b6)) (q (w 0x15ec30845f58df6 0x3714572457b8ff6 0x1cda33bcb970c9f 0x63c244404b8096) (w 0xfc24b81128913 0x3afc330403f9966 0xfbc20784191336 0x44c00180ec8227)))) (q (q (q (w 0x23ec0a388b512d2 0x22fc0eb41138296 0x10d40e88009085e 0x6ec44988d71372) (w 0x23ec45a89690d3e 0x1e3468d86ae83af 0x1f9c10481cb0b8a 0x127c30b848f13da)) (q (w 0x27fc4388dcf0a16 0x1fdc40b84350012 0x1e043c28a29159a 0x13040898a1703ae) (w 0x52c45a88fb0006 0x15dc4fd8127028e 0x283c00f863f13be 0x44e659818f007e))) (q (q (w 0x8e451682b502dd 0x199c08241d78236 0x6a40d58808820b 0x27b43df88928353) (w 0x23ec7ad820303fe 0x2dbc4e7449791ae 0x1c4c4b481090e32 0x189c26a449f92d2)) (q (w 0x154c1ab8ae31696 0x25a438c8713139e 0x1a0e180849f0026 0x25a438c8c39139d) (w 0x29842a986f90c4e 0x4c00d800d18ca 0x127e3418301093e 0x1602341c20d145d)))))))) (q (q (q (q (q (q (q (w 0x1b7e47d88d7092e 0x125c107835f13d9 0x5042c6435f91f6 0x3d5c54d892e892f) (w 0x1cce6e78a0e8e0b 0x142439bc7131631 0x524171473b92d2 0x8761db821c90bf)) (q (w 0x21a62e28a8519d5 0x21b630f85f10c35 0x1632439c719139e 0x273c0a088838aa2) (w 0x25a400d88729133 0x1fcc1f7866090e7 0x17cc37f8c350e7e 0x8fc4cd8239116a))) (q (q (w 0x260c3f989ee8be7 0x242f98a17086a 0x127c4b484551d7a 0x8e445a873b11f6) (w 0x8f4449823f1336 0x14d22f9c3b110e6 0x3af4021453587ee 0x8fc4cd88b5076e)) (q (w 0x25a422a823d1126 0x1cec47d88730472 0x1fcc29a8660847b 0x17cc4b4823d1306) (w 0x8e411f88b51336 0x1cec47d849f10e6 0x13bc44c423d98ca 0x1a8c6a1453598ca)))) (q (q (q (w 0x62c09445f38982 0x20f43c486a383d6 0x1f5c3ed82530be6 0x150a2f9c7ff1006) (w 0x17242e585f309de 0x3ac5fa8b9b0b5a 0x23ec75f88d71252 0x1cec11e8f5b116a)) (q (w 0xab450784c10c7e 0x13be24f89df18ca 0x204c3c481bb12d1 0x23ec46b89df09de) (w 0x1cec11e88b5093e 0x16aa0ddc5350602 0x1e043fe8acd09b6 0x17140f58c29196a))) (q (q (w 0x285c104859b0b3a 0x42c0a088bd116a 0x27ec075858d024e 0x27b439d88fb13be) (w 0x14242a885770376 0x19844cd410b893e 0x285c07683ef0846 0x205c30686af0b7e)) (q (w 0x7ac30e8a2911ae 0x22d211ec209025a 0x1544085823d092e 0x127c4ef89690a12) (w 0x6ec4f6873b11f6 0x8f62a881148217 0x1d3a26dc18f15e5 0x63c3a844ef831e))))) (q (q (q (q (w 0x150e0c787e08a6b 0x1f8a2d5c18f1229 0x63c3c645c9831e 0x17ce0c787448b97) (w 0xe3230ec18f0e91 0x63c3f5438d831e 0x1cfe0c78d328cc3 0x9fa3a2c18f1a51)) (q (w 0x63c734427f831e 0x1d3e0c78ed88e93 0x2c52052c18f0149 0x63c0c44751831e) (w 0x1a860c786a08313 0xa02030c18f00c1 0x63c1444281831e 0xa5e0c782968513))) (q (q (w 0x1652204c18f0811 0x63c5224595831e 0x860c780208f1b 0x6b23ebc18f16e1) (w 0x63c11741ad831e 0x63e0c7843e845f 0xec439086670601 0x183441087d5088a)) (q (w 0x1f3c2078a511336 0x103e37f83ef0832 0x3b42d080030a11 0x103e2d08a17081e) (w 0x2426083e906e9 0x10fe1808627141e 0x12ec2608027141d 0x10dc1f4844e8f9f)))) (q (q (q (w 0xb8456343e98012 0xfa634887cf07d2 0x12ec2608f7d141d 0x1bec1f4872a8fb7) (w 0x1f6c6a2853d0de6 0x267418081131012 0x205c2e285a1087e 0x103c35788191576)) (q (w 0x20921f4c4350a12 0x9b416b80d30c8e 0xb9c3138300881f 0xfbc21a83ed081e) (w 0x285c37d85c5160a 0x1be445e86f70026 0x25a40dc8ddb076e 0x22d42178f5d1336))) (q (q (w 0xb9e5eb87e90b12 0x3734177818f0595 0x1fdc5ce8c770892 0x203c54982530faa) (w 0x169c3d188291026 0x136426082890a86 0x12441718165141e 0x24a44fd8591090e)) (q (w 0xedc2ce859b1372 0x5320c7c63f0b8a 0x202402e818f086e 0x25a42a385510a7a) (w 0xc56d8a170602 0x3d7445a85a11f1a 0x44c1e7842f1336 0x63e2d08f8d0602)))))) (q (q (q (q (q (w 0xd7c2c484871065 0x49c25d843711f6 0x2f4c0d48b6f0b7a 0x1534217899b1372) (w 0x1fec3ea821c8353 0x142c29285031126 0x130421a80090c2e 0x283c0b2800312d2)) (q (w 0x22d418082e30922 0x277c217899b1372 0x151c2c884870352 0x8e444a421d8b1a) (w 0x10d45b580090597 0xc4dc90190a46 0xb8c24881650352 0x16342a385911372))) (q (q (w 0x298c30b421d843a 0x6a4001821d0936 0x44c180421d8b22 0x8760d4821d06bf) (w 0x6a410e800302fd 0x266c1078374843b 0x27fc021437593da 0x285c2e28453086e)) (q (w 0x130400189ed15b6 0x164424d82e3141e 0x8760d489df043a 0x164410e84910601) (w 0x373a10ec1a906be 0x8a44a68c3d18e2 0x22d40a683b70462 0x6ee0fd81bb12d2)))) (q (q (q (w 0x7ec0dd81450595 0xab430d850b141e 0xc56d89df0c2e 0x1a443e785a68377) (w 0x1444204838d0ab6 0x2aec40b81cb0c1e 0x38bc3c08a29159a 0x27ec0a9814511f6)) (q (w 0xb2e2e281270aee 0x5341738ebf0215 0x285c165818f11f6 0xdd41f4800315b6) (w 0xc0408981bb13da 0x266c10e84350012 0x10dc0d489df085e 0x44e0f2897c8217))) (q (q (w 0x2220c7c1e50d01 0x44c11040898026 0x53e302814e8227 0x186a0d4c59f1b75) (w 0x82409741bb8fbe 0x87636186c4825f 0x1ce44e9902912d1 0x8863aa87191562)) (q (w 0x23044b68a7112bd 0x2ada165c96712a6 0x16e2173cf3f06ae 0x1b4c784435f8a9a) (w 0x37c1aa834f1266 0x225c4cf804d011a 0x27c471c820d041e 0x5945b588ff03f6))))) (q (q (q (q (w 0x7ec4e08aa110d6 0x220c25788b909ce 0x220c81d8aa087d3 0x7ec5b543e987d2) (w 0x5bc1d0870c881f 0x22e41e4858d0e46 0x27c41078209133e 0xfa447f81fb081e)) (q (w 0x5942498aa08743 0x103e4e08121020e 0x59401b86251541 0x1634207884302da) (w 0xe840fd8e390b22 0x16cc32843a19382 0x27c21d0c1fb0742 0x267c5e7820f03a2))) (q (q (w 0x12bc45c88ff0742 0x155c2c543a19382 0x17b425a84ad145a 0x3c1432885df0cd2) (w 0x83446d899f13e2 0xe8444b81ff0416 0x27041f484af1172 0x30aa0ffc8ff03f6)) (q (w 0x27241f343a19966 0x12bc2c4853d0a9a 0x51c02088ff1172 0x1061d081270296) (w 0x106020803f1855 0xc621d0c331100d 0x1b2c3218641151a 0x150c41843199f12)))) (q (q (q (w 0x197c141867687d3 0x10fe7198008881f 0x2392257c62717d1 0x267a284c96f041e) (w 0x78a288c8ff041e 0x1da22a1c08b084e 0x156e3f8838f0e16 0x95c23383230ca9)) (q (w 0x21ec174432384b6 0x95c234825b0646 0x119c12d8af885d3 0x165a12bc2e904ae) (w 0xc8e05682e98a26 0x296206cc25701b1 0x2c9212bc5c50f6a 0x17a41d741b38366))) (q (q (w 0xb7c6fe43af9552 0x167e0a48c4c8b17 0x370c1c284a90549 0x1f2c40b84470892) (w 0x1cac53a860e854b 0x16f61ac86628b67 0x8bc3e3825f080d 0x4ac2e285c30512)) (q (w 0x12f43c785aa84bf 0x2b242838505091e 0xce412f860f102e 0x4ac0aa8449088a) (w 0x1e240c58a5903de 0x2dfc2ce859b0faa 0x1a845dc425f8a26 0x12f619e83390cba))))))) (q (q (q (q (q (q (w 0x1b2c36482f90549 0x143e584bd088e 0x20bc0f6848f1452 0x172c2e285a50f1e) (w 0x373c0e5860f0b56 0x208442985070a0a 0x16742cd825f0ff6 0x1a8436440058a26)) (q (w 0x97e3fd88531b9a 0xee40aa8a33080d 0x1f543c484470892 0x1dfc0f5425f84be) (w 0x14d432e81870d96 0x97c12e82610252 0x1e3c3e3882f091e 0x170c0d682890b96))) (q (q (w 0x16742cd85c50b8e 0x1405580a70a26 0x183c54a84c284bb 0x45c07f878284bf) (w 0x1a442e285b281ff 0x26462d850b12da 0x34c37d82af0cda 0x25a459087f11682)) (q (w 0x20343058506822f 0x263c0c6896e84c3 0x4f630e813c85f3 0x592203cd0312cd) (w 0x1341cc44bd8d4e 0x3d044724399828e 0x1c0433781648987 0x30b439187271b5a)))) (q (q (q (w 0x227c52645a591d6 0x11e447f86711d0a 0x385c2d28abf0ee2 0x1c4c47d83271b5a) (w 0x384c22d89211f02 0x29e421784b30072 0x385c0fd86051ece 0x21922d2c4330412)) (q (w 0xbb43968623188e 0x1c8426386fb06ae 0x199c47d83d3058a 0x138c01288f9089e) (w 0xfbc53f83171eb2 0x385c2d2835508b6 0x10bc2598039087a 0x18147518f6714f2))) (q (q (w 0x12ce10481fb0866 0x2fe450c8bd31f09 0xd5c1768341104a 0x131e5b98c5d0006) (w 0x107c045834f0e26 0x10bc21884b304e6 0x10cc7518f6711d6 0x181401c81fb0412)) (q (w 0x12ce18b8c2c8413 0x12cc746842f05c9 0x131a172c2090072 0x10bc20f808b069e) (w 0xc5c17282731002 0x3a8c453843d03f6 0x82444d8f670c0a 0xb445642098866))))) (q (q (q (q (w 0x23ac102888485cb 0x279c04584c6840b 0x26ac1e0844b0e26 0x1a347d643c1885e) (w 0x7ec1e0843d88b6 0xe410484330862 0x82474389f88783 0x3fcc0e843c18782)) (q (w 0x30b21e0c3c10967 0xd3c25989e70e26 0x82401c83c106aa 0xf063138ccc86ab) (w 0x31e30d87c3018d 0x12ce30d87c314a5 0x186c30f87130be1 0x12cc0fe80391192))) (q (q (w 0xb941aa811303f6 0x187a089c4330412 0x72433485df16c2 0xb9410281fb03fb) (w 0x44c75182110412 0x44c751861b0866 0x722089c1fb0866 0x186a0e4c66916c2)) (q (w 0x8167f981fd83fa 0x814533831710d9 0x1c4c3e2420583f6 0xe40fd8113040a) (w 0x51c0448266840b 0xf144fe81710413 0x7ec0898ff300a6 0x234531891e8423)))) (q (q (q (w 0x37c073822b0da6 0x4840b4816111c2 0x620b0c45b0362 0x77a00cc11b0a86) (w 0x58481d89bd017e 0x10c422d83bf0032 0x22c49940198846 0x2fe22d81df077e)) (q (w 0x5a620d841f1265 0x26f403a814103fd 0x22c081816085cb 0x2fc1df893305ca) (w 0x84400c816908b6 0x660fd81131fe6 0x6d4081807502c1 0x3c9403ac08b03be))) (q (q (w 0x2fe7b9845b077e 0xefc4f3841f00e9 0x6405f85c5087a 0x7ec08982051fe6) (w 0x116a00cc5bf0422 0x1c4c1ab40758792 0xe4081ce5f017f 0x44c0fd807482c3)) (q (w 0x106c20f8102836b 0xe400c81b50207 0x40c01c40198422 0x44c0fd80750422) (w 0x10c43c0843e8207 0x63409387131802 0x17d44e542e59b52 0x2a4c3ad88651662)))))) (q (q (q (q (q (w 0x63472f90431026 0x279c1728c4b1b52 0xcbc7b98bcb02d2 0x108c20d841f1c26) (w 0x6408181b507de 0x10bc10882050072 0x40e0a38bbe8033 0x5a608f814102dd)) (q (w 0x5a4135808902dd 0x40e1df811f0206 0x203a05fc0bf0071 0x14f432b90431a2a) (w 0x171419386f919ce 0xf7c1c18e5f1266 0x279c0b08f25062e 0x40c6d48f691b5a))) (q (q (w 0x44c1028ff3085e 0x641a7821103f6 0x36b410189e68033 0x15b42c641039df6) (w 0xd3c03a4125824a 0x44c0fd82410206 0x112c0b0c019040a 0x195c37d82aa82d3)) (q (w 0x339c47d844f0e46 0x130c2eb8f59004a 0xe4210840b1c72 0x81447881610226) (w 0x5a60b480191176 0x5cc608811d1795 0x1104216411d9986 0x646d6842f02e7)))) (q (q (q (w 0xe4389816902c2 0x6d663689ea82d3 0xc5c0b9c1730205 0x8460b082050032) (w 0x16fc57a84bb1835 0x6d45328d5b165a 0x90671c89ed119e 0xc341208ac713f1)) (q (w 0x24108842105fe 0x233c4bc817b0862 0x5841f782050032 0x138a108c31702d2) (w 0x2ee2120c039158e 0x1bec32b872d0e8e 0x1a4c1e4872319ce 0xc3471c8241036a))) (q (q (w 0x814089842105fe 0x5cc10188d707de 0x58410280190422 0x5a6217831702d2) (w 0x2f842c486470f3d 0x322c36b86070a8e 0x58413a830d0daa 0x5a4217835b062e)) (q (w 0x4720b4c2050032 0x40c2168053078a 0x58418b842f02d2 0x81400c811303f6) (w 0x641df87228033 0x1c4c38141038226 0x6600c80390206 0x10bc01c802512f1))))) (q (q (q (q (w 0x116c139826f06c2 0x35640fd83bf0836 0x40e08982050032 0x476106802510fd) (w 0xe408e802511c9 0x9bc1b0842f0206 0x356420d845b04e6 0x44c1df82050032)) (q (w 0xadc475410383f6 0x47600880170036 0x3a081c4310205 0x13e0a386d3009e) (w 0x44c0a0808908f9 0x58610280191ab2 0x116a0b4c42f1dc5 0x5ce1e2816b0562))) (q (q (w 0x5cc516882d1571 0x5a40b0847d0222 0x7ec0ee81e300de 0x81400c8d590226) (w 0x6d61e2816e82e7 0x107c0278161065e 0x81400c8d5902e6 0x80e0fd81130206)) (q (w 0x80c23e822b02dd 0x5cc20f804f02c2 0x40c10280191ab2 0x11f20b9c1fb0226) (w 0x80e6ac819d0332 0x13c0b0844b02dd 0x356408981fb083e 0x83608182050032)))) (q (q (q (w 0x14401b8b0102c9 0x51c027809102da 0x8340ee81e30406 0x356408981fb02e6) (w 0x40c1028019023a 0x2460a38dbe80a3 0x5b40b9c4b10b21 0x7ec1a0809102c2)) (q (w 0x6408e8d590226 0x162028c051040a 0x44c0fd8173036a 0x5aa02cc1610032) (w 0x7ec0b080590792 0x5a40ec40598226 0x13c20f8051060e 0x646ac81fb0206))) (q (q (w 0x1d40898059040a 0x7ec02c804f083e 0x81400c8d590226 0x5423e404f8206) (w 0x12440b24051801e 0xf241048c7280b3 0xdc599407599ce 0x2ea0b0c1710b22)) (q (w 0x1d402881610112 0x4740fd83c919ce 0x44c027811b0206 0x6610280191ab2) (w 0x62027c4cb0bed 0x88c4f440198866 0x138a028c997111e 0x37a03ac039086e))))))))) (q (q (q (q (q (q (q (q (w 0x1d2044c0e709ee 0x124c58440759996 0x2340458165001e 0x7ec2b0408b8022) (w 0x2ec30f8a5e8177 0x2ee03a801903f6 0x2ec073c61f117d 0x2ee03a801903f6)) (q (w 0x1d400c81fb01cd 0x19a40e9809081cf 0x22a048c0110c32 0xe640b8816d0242) (w 0x51c0488a5f009a 0x640fd80bb01ce 0x187c4ec408b80ea 0x1d400c81fb0116))) (q (q (w 0x2467ed89e88117 0x186a05dc50912f1 0x7ec52f80330cd2 0x12d403a80110032) (w 0x74407b408b8116 0x64045804d117e 0x118a026c0750022 0x64045c0f703a2)) (q (w 0x4032073c0750022 0x186c2ef86690352 0x5b4008800d0242 0x1340fd80e7028e) (w 0x7ec0738147024a 0x281a006c04d001a 0x6445f81471966 0x16da006c075001a)))) (q (q (q (w 0xe1a026c54f0332 0x2764006804d1bca 0xc5c565404d8032 0x27640068387033a) (w 0xd0203ac04d0032 0x6c0a0811b1086 0x276445f804d00ea 0x7fa026c01914be)) (q (w 0x5042a781990656 0x644ec88bf0026 0x39e28889f080eb 0x17a40ce831706bd) (w 0x3403a80e7070e 0x85a03ac01913b2 0x21411a81df023e 0x40c2d785888207))) (q (q (w 0x15407080df095a 0x1e42658eff02ca 0x276445f81fb010a 0x1ca4234801914be) (w 0xd0402a8a2c8227 0x7741c8830a823b 0x46c2a78115023a 0x340fd8113070e)) (q (w 0x6452f89d9117e 0xe1a089c72908d2 0x1d4089819d0332 0x3400c89d9009a) (w 0x1342ef817e809b 0xcc00b87be80eb 0x1f22089c01901ee 0x6403a811311ea))))) (q (q (q (q (w 0xca03ac04d001a 0x6c00c80f70f7e 0x3dc2ef8cee81ef 0x13602680750a9e) (w 0x15e4294840d00d5 0x7ec30d861f0bb2 0x5145bb80190286 0x96c05f40758b1a)) (q (w 0x3403a81a7017f 0xc5c2a640758b3e 0x3405f407580ea 0x209205fc04d0b3e) (w 0x28642f185e70bfa 0xe4389835f06ae 0x8cc48e40bf817e 0x8640a281f9015e))) (q (q (w 0x3400c80bf010e 0x13403a81fb0b3e 0x6541198b22817f 0x167c03a80bf034e) (w 0x1360068019009a 0x1d600687371239 0xe403a87370465 0x3b3203ac019001a)) (q (w 0x59427f8ed3004a 0x236a05fc0e100aa 0xd2c06288d507a6 0x2b1419d903d0436) (w 0x181c0b284f50d16 0x139c00180bf14c6 0x11c0268a9f0e26 0x1f401c80170872)))) (q (q (q (w 0x2bc0fc807b00de 0x21c0a2821900ea 0x250207bc1fb0032 0x59427a868b158a) (w 0x1c4c00180bf14c6 0x5c21c8009009a 0x1ec037807d0072 0x86403a80af03f2)) (q (w 0x3dc0fd8087028a 0x139a023c019008e 0x51401c80470e26 0xf72023c019010e) (w 0x11fc23b847b0e26 0x53c272406f8072 0x1d600c81451aea 0x38407282b100b5))) (q (q (w 0x21e0c9824880fb 0x17e44e184f300f9 0x2140438003019a 0x7ec0a28075015e) (w 0x41c2c64075801a 0x243c0fb878703b6 0x7ec6bc814f00fa 0x89401c800d0032)) (q (w 0x11e4026806f00ea 0x1c7203ec047011a 0x1c4c1ef40bf8322 0xe40fd81e30856) (w 0xb1440f40cd8032 0x17141fb881105c6 0x2b0c2c88aa10936 0x3412d8019121e)))))) (q (q (q (q (q (w 0x11e42fa84390012 0x11d412c825b1232 0x8940fd808d017e 0xe40268713001a) (w 0x7ec04680bf1216 0x1bd207bc00d044a 0x135c27f87350e26 0x5d40ef842b1b2a)) (q (w 0x9ac12c826901ee 0x7ec05f825b01b2 0xe4026800d0032 0x1e1c0468475044a) (w 0x1bc03a803900fa 0x25d203ec047009a 0x2fe0fd890b017e 0x2a840fc81c70e81))) (q (q (w 0xccc077880b012e 0x33474784390012 0x9a413388090d12 0x243c12d80d904d6) (w 0x3400c81fb1232 0x2c641128039009a 0x181c27a80bf062e 0x1f428584f309d6)) (q (w 0x3400c8475011a 0x1340378075044a 0x1c4c2a8407d808e 0x138a05fc0390b1a) (w 0x164c64681650922 0x2fc48c890f029e 0xe4026800d0032 0x1340378075044a)))) (q (q (q (w 0x247203ac07d008e 0x1d40068225017e 0x1e1c043407d808e 0x1d403e814505a6) (w 0x1340fd803900de 0x64405c406f808e 0x34122800d03f6 0x1d600c8bc5028a)) (q (w 0x110203ec3170005 0xc3421580150e26 0x76c0ef839d0072 0x2f140a281f900da) (w 0x64c026807d0032 0x11c0fd806f00ea 0x13403e8ada810f 0x85c62d84e28173))) (q (q (w 0x76c0ef839d0072 0x1e404384ff0a6e 0x7ec0c981f900da 0x1d400c8bc5028a) (w 0x1bc026804700fa 0x2e42b58c68817f 0x13fc29b80bf199e 0x1b403c8013010e)) (q (w 0x645e2814503f2 0x1d40c9804d00fa 0x21e02381fb00de 0x3234248871700a1) (w 0x76c090808702ca 0x64c0fc803900da 0x51425181fb00ea 0x1bc03e8019178a))))) (q (q (q (q (w 0x186a023c04d008e 0xccc40540518392 0x7ec3c3861a80db 0x11c037c039009a) (w 0x1d618b88d0808f 0x1c52043c0470032 0x21c05ccff303f6 0x28b40eb8e0e810f)) (q (w 0x2fe00681fb0282 0x1f2400e820b121d 0x1340fd8050803b 0x3405f801d002e) (w 0x11c04384630066 0x23f42d340878032 0x13043fa8acd131a 0x1c742ab40cd9b9a))) (q (q (w 0x3de23f84f309ee 0x44e21384250029 0x59429886a90ab5 0x48411a411589ea) (w 0x49630382bb023b 0x40c03b815f126d 0x14c42798e2b046a 0x7ec31e8827024a)) (q (w 0x297c4ec8085117e 0x5042c38387095e 0x3424d804d022a 0x6445f8467095a) (w 0x155a08ac047010e 0x14c423f80f70222 0x4542c682e30c6e 0x126c4ec88bf03f6)))) (q (q (q (w 0x6402684ad001a 0x1d4207bc047010e 0xb0c6378aaf067a 0x23c453289ed0746) (w 0x2ea41eb83d913ca 0x45601284c107ee 0x6342d18b3d11f5 0x5041c3805d022a)) (q (w 0x2b3455d858d024e 0x9429e87890eb6 0x373406687fb0fea 0x39c1fb80f720ce) (w 0x264c05d88bf0a16 0x11c00c8087009a 0x3de01c800d090e 0xd4408ac71315b5))) (q (q (w 0x119c256803901ee 0x11c00c808713b2 0x4962a3858881ef 0x80430381438e26) (w 0x51e00c8a5f0072 0x205406e8eb51c59 0xa4c563906681bb 0x1ec2d683250982)) (q (w 0x14c40ed84f502ea 0x37c029805502be 0x22fc0fd80b101ba 0x53e52f89d9010a) (w 0x23ec47e875d1d09 0x1ec41d1892682c3 0x28a41998a990f96 0x1d320b4c7310f02))))))) (q (q (q (q (q (q (w 0x2c4c2f982c3067a 0xe8c1b3836b20ce 0x249c1ec807b1812 0x1d6c0ed807318de) (w 0x37c409815f0f12 0x2405880dd029e 0x246c4f289ed02d2 0xfdc0b0820f031a)) (q (w 0x6a4271811501ce 0x264c28581fb1656 0x17445f8039009a 0x51c52f89d9010a) (w 0x49c05d800d070e 0x21c2c4853d0b22 0x50c07b8019008e 0x16420a1c0f70072))) (q (q (w 0x22fc07b81430282 0x3de00c8047010e 0x5942798e3d03b5 0x7ec516884301ae) (w 0x276445f811b0282 0x64043820114be 0x6441c40d7808e 0x17141f280e68287)) (q (w 0x50c0139067109e 0x126c0b284eb09ea 0x2ec2858487095a 0x239c02689911326) (w 0x11c043820101ee 0x419a0a3c019001a 0x13d41f780270eba 0x57c0b280730362)))) (q (q (q (w 0x25c06e80df00aa 0x1e2439881f10012 0x39c2e290431026 0x264c05d81fb022a) (w 0x266c47382f91322 0x21407b82010c0e 0x276400680d7070e 0x21c45f803914be)) (q (w 0x1340018019008e 0x162429e8591024e 0xe405d80c5028e 0x2cac00c8047010e) (w 0x2ffa013c04d028e 0x50c00185470e02 0x22fc4ec80f7004e 0x11c0268019010e))) (q (q (w 0x1ce232808a804f 0x16340b281111df1 0x21e0a0811b0c4a 0x3a407089bd0205) (w 0x9c30f8a068117 0x35e00c804703f6 0x1f2045c0850115 0x210c043807d809a)) (q (w 0x46c0a0801b03f6 0x16444168a2c810f 0x7ec0438a5f03ae 0x504023800d0032) (w 0x11c00c81411756 0x3765c98124810f 0x3e44596834d0011 0x3740b284ff0d22))))) (q (q (q (q (w 0x13041cf839702de 0xc148338113002a 0x394604805300aa 0x26f403d83ef01c2) (w 0x76c27081b102ea 0x15dc2e8802703f6 0x35c02689930176 0x340438387010a)) (q (w 0x11c0378a5f13b2 0x1ee18b807d0032 0x57c01c81150115 0xe1c026802703f6) (w 0x1f452f800d010e 0x6403789d900f6 0xabc0b8408b808e 0x39205dc05301d2))) (q (q (w 0x5410b830d0ece 0x12440b280bb0226 0x9c0fd808b0b22 0x21406b85770ba2) (w 0x297c0068087070e 0x1ec090811f00fa 0x11c00c806f13b2 0x59418482d88117)) (q (w 0x3940298055002a 0x22c4e889bd01c2 0x1f403d811f0242 0x276452f8387010a) (w 0x7ec2bb85d100de 0x11c026800d0032 0x22fa013c087004e 0x64023802700de)))) (q (q (q (w 0x2fe403c8f14804f 0x125c1a0838700aa 0x67c2a6835f15c6 0x276445f800d03f6) (w 0x9c00c820114be 0x13600181de808f 0x9c0fd819b010a 0x65c08d823c80ab)) (q (w 0x9c006838714c2 0x6410089d9117e 0x38406d857280df 0x1ee1008a5f03f6) (w 0x1f660487170121 0xe4042807b00f2 0x540298003124a 0x11c02a84150822))) (q (q (w 0x276421a8a5f117e 0x9c03782e10032 0x154266807c80ab 0x9c037803905c2) (w 0xc49240558032 0x11c45f80550242 0x644ec806f004e 0x1bf4248809080ab)) (q (w 0x13fc15981650e2e 0xe410081fb01d2 0x5402989250242 0xc4e884150822) (w 0x1bc042819b008e 0x297c45f802713b2 0x3f344c8407b8032 0x33c3fa83331576)))))) (q (q (q (q (q (w 0x1aec03d850b1b9e 0x154833899306ea 0xfbc04b8a550012 0x274420c80e7082a) (w 0x66c02380810006 0x9c52f806f010a 0x3a203dc01913b2 0x14c03d860706b2)) (q (w 0x10542088121002a 0x7ec00189d1124a 0x66c0238201117e 0x27640378085004e) (w 0x76203dc01914be 0x39a03ec11f0822 0xfbc20c88fd1cea 0x130454589d1015a))) (q (q (w 0xd6428583750006 0x14c03880e1064e 0xb6c03b8009002a 0x11c4c982bd05aa) (w 0x21403e805520ce 0x2764037819b14be 0x7ec0138019117e 0x14c26880e080e3)) (q (w 0x5420a804c80a7 0x1c403d807900a6 0x66c042805500fa 0x9c0fd804700de) (w 0x6452f89d9117e 0x18941c94015862e 0x11e2bb85d103f6 0x11c3e481d111e9)))) (q (q (q (w 0x3400c85770ba2 0x2fc30f4047802a 0x7ec0238033003a 0x1cc00a800d0032) (w 0x52006c0150032 0x7600c80750172 0x5400e81fd0065 0x640fd800d002e)) (q (w 0x56028861e801b 0x3601384370019 0x246437788671541 0x9ac13383330a26) (w 0x174440483570006 0x342bb80250e26 0x2412d890b120e 0x2474219890f0872))) (q (q (w 0xacc5414019886e 0x2340448a4901c2 0x124c4b683dd0b8a 0x342c88adb006e) (w 0xc21989550022 0x89c0a581f9032a 0x27e482c8f3f0166 0x7e40ca8437018a)) (q (w 0x332c05982270296 0x332c41f401d8032 0x6621b8019003a 0x762698fe11df1) (w 0x25b44b383511429 0xccc43380ef02ca 0x25744af8513190a 0x3cfc00e895512a6))))) (q (q (q (q (w 0x15442a481070e26 0x10cc21b800d0b1a 0x167c00d84390012 0xdf404b8191044e) (w 0x59200ec0190292 0x32141f586370d62 0x15442a48f3f0c0e 0x7439d858d0036)) (q (w 0x34a00cc0190292 0x44a00ec3590da2 0x3dbc10b8305194a 0x64c00982270ede) (w 0x4e1128145010a 0x396c39382b501a5 0x9c00980de804f 0x10e42198437044e))) (q (q (w 0x51404280af0016 0x382009c019044a 0x4c01380df003a 0x2bc0058433044e) (w 0x641128145010a 0x4e00687388017 0x95c4ee854d0b2d 0x4c2188009015a)) (q (w 0x283c289842f1302 0xf2455f8b411426 0x259c3898f6d0e72 0x165a00cc43311f2) (w 0x16fc7f8401d815a 0xde23d85fc8067 0x87c2fe404786e6 0x7447c404d8e26)))) (q (q (q (w 0x283c5b98513009a 0x3db401283570a9a 0x1ce421789810e26 0x10c400489670026) (w 0x242aa88588027 0x22cc4b380130862 0x9444e40138032 0x4c3f2401992ce)) (q (w 0x259c3898019141e 0x2d041cd87f08027 0x2b4433282368033 0xfcc223401d95b6) (w 0x14e59f847280a3 0x1e6a009c01313d5 0x28dc4ea405589de 0x11a406c868e80df))) (q (q (w 0x93418d401b8036 0x3c0d24071849e 0x259c4ad8968801f 0x192039c9531182) (w 0x205c2bd40658276 0x28403aca290f12 0x1c6443e8515096e 0x15f42c1836c80ef)) (q (w 0x21f417d851500f3 0x1e403b407b8276 0x163203ec71905f6 0x2602040c96718a6) (w 0x15a042c9791ce6 0x21e093813b05c6 0x22628982a50d95 0x183a045c691158d)))))))) (q (q (q (q (q (q (w 0x1e32046c50d0ba6 0xee43a980918512 0xa542fb40a1811a 0x211c04440af9926) (w 0x1463e580510167 0x2bfc2a5810f095d 0x13c23040b98c4e 0x7aa027c19d0b72)) (q (w 0x96c36740bb80c6 0x4dc0f740bf84b2 0x19e431186f481af 0xb0c1fe86990df6) (w 0x93418a892881b3 0x3762e3863881b7 0x6340c489d70e99 0x386079844481bf))) (q (q (w 0x21844b340e58d22 0x3fc412c40e792ba 0x28ac75840e98df2 0x103c5818b4081e7) (w 0x2c7a07bc2dd172e 0xfbc15e80091b32 0x357c3098e2b063e 0x372c5b08533064e)) (q (w 0x12e352804b14de 0x15c025864f01ed 0x12e32f81e50e22 0x29bc38f87070c0d) (w 0x16f400c876881ef 0x49c2bf401985ba 0x142c081c6370b1a 0x1c4c38880570032)))) (q (q (q (w 0x197c29080f703ca 0xa8c0b240198096 0x71413c404b8a42 0x1ac427982a7165e) (w 0x320c0258ad91e66 0xa0c581404b9b1a 0x1d843108b971682 0xc841ae41078cbe)) (q (w 0x193c16e8b9715d6 0x363432f81070096 0x3a62025c0190c5a 0x41e5cb85bd069a) (w 0x148408382a30c0d 0x2e5c1a690168227 0x64316804b0226 0x142c3898102822b))) (q (q (w 0x12c0898337022a 0x660f280190c5a 0x2f45f986a904f1 0x8c3138c3102a2) (w 0x19b4402404b8cbe 0x1c0c1e18720817b 0x2a0411684288207 0x1f2c3e98a291592)) (q (w 0xec449f83270892 0x1f402b41159682 0x142c4b58863022a 0x6402581e5017a) (w 0x7946a78b9680fb 0x2cfc303411580fa 0x148400c807d022a 0x1f6389895e8033))))) (q (q (q (q (w 0x211a08ac71100ad 0x1c4c068887d0196 0x240a08dc71100ae 0x1c4c08fc87d152e) (w 0x1c1c08a8b2b090e 0x64496811b0e3e 0x2ad403882808237 0x27b41fb888c8243)) (q (w 0x25e4037888b13e2 0x257412b8952824b 0x1c4c09bc96d05f6 0x64496811b024a) (w 0x4963898e248237 0x2a5a0a1c01900fa 0xdbc07f41478e26 0x17cc35189510a82))) (q (q (w 0x170c0d685c9045e 0x29c055825f04ba 0x162ce80050b36 0x23042608351080d) (w 0x319a07fcb7f15d2 0x102446084a11a06 0x17042e185c70fee 0x28cc65a87850b7e)) (q (w 0x241c16883248297 0x4f42c880eb0c96 0x29c055814b024e 0x163c1a180ff012e) (w 0x144508c75128a 0x15dc31f8713120a 0x25820a7c6671fe6 0x300c2d6415f8e26)))) (q (q (q (w 0x1644040853d0c8e 0x49c3488a930b1a 0x2edc6138713102e 0x57c32b814f147a) (w 0x53e389895c8103 0x2d5c63081470102 0x1634075856a8103 0x3ae2bb8127027a)) (q (w 0x2ac075814b176d 0x163c0a980ff014e 0x1c247f9857701a6 0x1c4c482895d0e3e) (w 0x2df45b6844481d7 0x2e8441080970faa 0x18b400286ab147a 0x38441a382b51142))) (q (q (w 0x257448280eb0796 0xec42bb863f0e26 0x1c7c38381650e4e 0x51c0af8ff316ae) (w 0x50c632808118c2 0x1f421d80190236 0x1122002c11503ca 0x1c4c4b64081867a)) (q (w 0x16345498c8081d7 0x15c3078127102e 0x6340f085c50136 0x4f61d980de8237) (w 0x3184075811b029d 0x64002807d024a 0x1f638c8056800b 0x46e4af80eb88ba)))))) (q (w 0x2b6a075c0eb12a5 0x117402b89c70b7e 0x11746d340eb81d6 0x2ea2075c11b01d6) (w 0x28cc28083a707c6 0x144c50b806314b6 0x38943058a1d031a 0x237)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,58034269075629479643529248),(1,121510666362994),(2,4685791281474677274749321315876895),(3,31738066279019207557824551),(4,1425454),(5,1008924524702572689),(6,1761313),(7,69823804974935439404499110),(9,128657894416490),(10,8302016736098585411741),(12,4888632710486091961487049502228511),(13,1058470170333364358),(14,1139537714016174194),(16,170157800778035604002375252347094693044241),(17,129208119894130),(18,16173719607),(19,105563317936262),(21,18777475346039407842518312406393028639),(22,123709487775768),(23,127242025229758921382625287),(24,827035228702344553834146553870),(25,1053962723421937757),(26,9335065917878772908146),(27,8523382168583398826098),(28,442401),(29,15100780598),(30,139104395567159),(31,1058472920454586482),(32,9298127389333140766834),(33,1531950),(34,134156191023218),(35,69823546725038501920260210),(36,1013428126544494616),(37,1085496718316486770),(38,69823841890960829098221623),(39,66499000721092773460287627),(40,8356632561984554071898152933539872),(41,8892371081706165379186),(42,1328580582980009990),(43,14362820694),(44,8523364152535621886146),(47,126458267345010),(48,2170458015767001518921044707213329),(49,86745039536134485736423450),(50,71032472413995957490016279),(52,19647258430245742634549270),(53,72543851207124648956395635),(54,37783101309038718284652591),(55,8265123232001669980187),(56,166029410197518),(57,594281947880321413446109675552),(58,10588867995307262345230),(59,5313099190223109349398),(60,3579060207449847029774),(61,5313099190223109349399),(62,14362820663),(63,120410952581174),(64,11806425149669892235296),(65,9887873682463994781706),(66,856725237610909689315068428314),(67,71032915135853724371771415),(68,68462705989462591335119302030732312608),(69,1058472917434515565),(70,1585335794821341216),(71,76472122120488911333630093),(72,1010265462141132823406598946841),(73,16980517057),(74,304927564827138246954231443308949397389448),(76,139104396042409),(77,309514329630138465305336471574),(78,160948829608218254740908326926),(80,479138343840596636246881671159805177495577),(82,14942074387581001416719),(87,71032509456158425533882522),(89,8356632561984554071892105351151648),(91,981902930494775367),(92,8671010166568230797426),(93,309504657042877322720369131542),(94,132506654998642),(95,66196621597631243743182962),(96,9335137992516717527154),(97,13577366650333239771233),(98,15435522103),(99,8486515702033005412497),(100,37781108803955435071840270),(101,15237978922786587140113),(102,41875225666765681616958568716818759739),(103,37783101309053013345042446),(104,13577853103969886404662),(105,127556235100312),(106,123705595158582),(107,10551785325735635435527),(108,940943844211168035737010921517),(109,11142914320168420458531),(110,29319808766378283138105373),(111,4421711386238358975924283461820422),(112,37783211994006760236449824),(113,1085494517548048529),(114,71633467020638500919115808),(115,12766200861172085211162),(116,4746643462651248569659384772214898),(117,76472823213857298178113567),(118,139102986403954),(119,32342123342433154566053902),(121,10588940040805330313248),(123,9335137998015416516753),(127,2821316525744948573008554353558897143174086670),(129,127555496779890),(130,127008022798471),(131,1085494518957605009),(133,1080982120619196528),(135,1058472916428152946),(137,1139543212379881617),(138,14362820723),(139,4685712033361935129406290302255136),(140,716158662817660982),(141,5111761497232397724053067316592671),(142,66498779098929819039178891),(143,539798077492060499797713616927),(144,1072086299564922611997035716622),(148,15089589791725851959306),(151,3579060207450853728281),(152,117658348617751),(153,1085491220019667089),(155,5111707018197713083901196261130271),(158,296737025129327400985810602819409450065926),(159,123707541659702),(168,1085496717980836020),(171,1062960574143217718),(172,11843219540481889509390),(173,19647258389713345988214801),(174,436899746356125713),(178,116561924391106),(179,986374640459890742),(187,100955858443749600448995342),(188,34458075608697675058839570),(192,623995533130323776481479319666),(197,1288079523354763275),(199,981886983817388059),(208,10551785333982039891993),(209,15200626076826045120544),(215,9335070435773527834738),(217,1013430325769355422),(219,309519165923766780676683456544),(220,968389380619354264),(221,1085491218274844829),(224,58034269075629479643316253),(225,1504246260704862239),(229,1585320401255899168),(230,34155733405747540530479118),(231,124259512524914),(232,123708078530705),(234,1139534415615557826),(240,37782510941182860168790047),(244,10551803340134145040398),(259,2398346975799608074265),(265,14361747489),(266,86441553675610017862246425),(270,911200039874616583717674156079),(272,5111761502069134448079406012956704),(283,1139532216458084546),(285,14508844018487257410486286),(293,18136064199188913963876374),(296,2312459644815663473045342135779359),(297,194621209362531),(298,873790146729820294),(299,309514329630138465305336471566),(301,124804368777350),(304,100954161428939082754998286),(305,8855491120847081283680),(306,14905419600110310195234),(312,792357796324364807038459904032),(315,14508844018487257410486289),(316,98967590600871),(317,19647110820264355939172366),(319,255045873156951779398740230154),(320,8782530966035846037480816169443342),(321,132506654744751),(322,123708548309137),(323,10847144912192706764806),(324,15052993577442018426905),(325,9003056058545015545970),(326,1040455772226838663),(327,95668787273862),(328,1504264404458881038),(331,124836680528061379620634655),(332,109412398870107955571154991),(334,197919140020263),(335,64475265903537215234865257122017591328),(336,37783101309053563839152154),(342,1058472921126355058),(348,1085491219483205826),(349,1135039612752470131),(357,5111746643765315294641683496878111),(358,9335115471219307643074),(359,15503745136),(366,132506654998701),(369,1058472920454709362),(371,126459005591738),(372,66196436765371991681392654),(374,8523391177982414659698),(378,9335137996366081949848),(379,72846267147483441855479922),(380,8043645209524696244251),(381,79168461332495),(382,76473413581743948660539586),(384,16108011632),(385,1085496718316142765),(391,544759813907214513786699530354),(392,126458267320529),(394,11142342363015744405542),(395,942113),(396,4169428075403664547854),(398,1013430876666085521),(401,66196436765371992688033823),(413,1135012671697158205),(416,995415927595483293),(418,124531165899514514426519584),(420,130881420653400880151224352),(424,1139532215182966941),(427,1017933926738903154),(431,990912328974418034),(433,309519165923789312968807014432),(440,282280554095039643588122443794),(441,69823399128564615303676018),(443,102816350888050),(444,102266662445202),(445,792729752825872427),(448,34156102444244243623182365),(452,1032479775902164654429017956383),(453,8670956119523740680386),(454,7707625168855826912316079257256008),(455,16174620825),(457,1013426477411336337),(458,8892393609601316421777),(464,1360122824748253201),(471,1139531115335729310),(478,14462504088657352523800),(480,8671014676762310541426),(483,96718677764131256539545629),(488,1053962170175938590),(490,7933045794488676597790),(494,7933018795983274197106),(495,1139509673315336306),(496,1139539913039519931),(499,5111707018196975146580953457221654),(500,1625854446699905096),(504,127005941956662),(508,11585073224685896048666),(516,30226429398166602210934808),(518,1013426478418247825),(526,43525941674080269544693776),(545,11142342353119804121105),(550,12953460790),(551,8855491084563197567006),(552,32342160285446053338234894),(553,7932775542222855159822),(554,1013393482733314071),(555,344406301646218893783781659643416981807256),(556,15436218384),(558,139102852407410),(559,72846267147485091525574770),(565,13087752306),(567,37782326473739374294351901),(568,1053962721878532243),(569,1085484071449370769),(576,86446239720617418101612566),(577,131956832116850),(578,8892375602350840627376),(580,247614305093047990154204168202),(581,126454440845342),(582,309519165813032273038830600224),(583,12027736550504451858438),(586,116010960453811),(587,118211594100883),(588,117661167575174),(591,131956093378672),(594,12987070839973862924320),(595,7464206541237453734074509424951330),(606,8892398125846535667906),(618,128656552321162),(621,264949393471234821048244518918),(623,37783101309056862373797917),(625,15436562487),(628,1044962122311319752),(631,1823976541990764550),(632,139103993389170),(637,76171219020334484220420210),(638,16980345013),(647,99740549559798609232879626),(656,16175128771),(657,1139537714418827378),(659,1002817873374779577945752330262),(661,4169256924873861890079),(662,1139534413803282577),(666,1841990940500246534),(668,52592442554296770995937302),(669,41875550224953371713215537228148113440),(671,14020088509750529499165),(675,118211795902578),(678,120410953375858),(680,118211661160562),(681,120410684416114),(684,1040446426377871494),(686,7707909931336695836263705259753531),(689,309519165923789298674753200160),(691,1085494518890209394),(696,240186967199498103152342990870),(703,623989487689348250317785317398),(704,37781108803955435071840278),(706,98967590625448),(709,1062978719373975691),(711,98967590600819),(714,15052993577442018517068),(715,66196436693305051794628622),(719,120410952949907),(728,121510196109427),(734,1085494517749325969),(740,1837523629186318408),(741,1769969634775760968),(744,1597526),(746,1099010814659674306),(749,1013431422797365278),(752,8671010166568364925042),(757,1139543212715466977),(759,1139534414541709485),(760,8302030246898474434674),(761,1751918947952836614),(763,986399382491603098),(765,5111746641951926574232986437550094),(766,8523382168583935721586),(767,3023201),(771,1085484072456175761),(772,68006025366399825278615566),(773,1080983763846643793),(778,1013431426891710658),(787,129208120270962),(788,711652314142883979),(789,15436898419),(790,15705333875),(791,981871590654828571),(794,139102919499964),(795,1135039612752388211),(797,1058470170803470504),(806,9335038907827223019674),(816,6774587281134452704862011895906374),(822,16174940329),(829,1032495794575179479080858001434),(830,708169410360627974135089586208),(831,8043744285425212391538),(833,436899743470370833),(834,71335294236808805858263178),(835,1139539913509404845),(843,19647221496230696194383889),(846,1139534413803233425),(847,1288046537536094225),(848,37480722275694266527842348),(855,12987070831177367224352),(858,11585037196439035723823),(860,98967926169768),(862,1585388572453380128),(863,9298244509318241820877),(864,1135039063399170220),(870,62870636581025026764054663),(871,1017933926738837618),(877,139100301918322),(878,8597196169775274279026),(879,39881282201619169471486543297115471894),(882,940939013525403965817992208413),(884,4612203982417885093917),(885,134705409843314),(886,134705409581170),(888,4612167956919937654801),(889,134155586912370),(892,124258908258418),(895,16980549746),(896,16443416690),(898,29318849468124207614500886),(906,1013416579524960401),(909,1765473732937826358),(921,100954161428880808236154894),(924,15705227370),(926,1053944571010342955),(927,14942272545964605792262),(929,130868618297737561342558240),(930,15089702383366206349318),(932,15089589791726120427526),(933,9335137998015416565948),(935,15053106169082507141192),(938,1753174),(939,34156139337718097458356256),(940,3514655),(941,3547451),(943,14499591230488700059682),(945,19647073926784454924427278),(946,3318029),(948,1085494515870302376),(949,118210788909194),(950,539769061058762446553242501160),(952,127556302315634),(953,1139534413803561105),(954,309519467786282299260091490318),(955,139103389237362),(956,3416349),(957,1139542662825083061),(958,68010010327060885093359730),(964,3547423),(965,4612167953619255377949),(968,3186983),(969,3219811),(970,120960977133715),(971,747788327911460538984306098190),(972,2398324453952106733582),(974,3350823),(975,126458267320520),(976,10551947470166701637663),(978,138554036166771),(979,72846267147486191037202546),(980,128108541436114),(981,3481903),(983,1292577078218448927),(985,123708548259985),(987,11142306355109513519118),(988,66497856833785376866967579),(989,1878069771875614780),(990,13578424996245335941165),(991,1013430325701976209),(992,123709823328401),(993,123708548587665),(1002,3547457),(1003,1072086299564918101250582765585),(1004,111234162421339913628229664),(1006,130306826453197),(1014,9298212941231439978587),(1016,16376537319),(1019,3481935),(1020,3514703),(1029,37782879758955350617096239),(1038,13577312604388260847663),(1041,1288047087694594065),(1042,15705358563),(1045,127006881996969),(1050,8634067138824306352275),(1051,15033172055),(1053,120410684145750),(1055,15436562490),(1056,26296350451642499535708185),(1058,596756919013758955509357445152),(1062,508963939410108433),(1066,262473513392659557448776220682),(1067,8296297847301297351307029624668192),(1069,15503794360),(1070,11585118278274758623261),(1071,8671010164365583343730),(1073,139104396042354),(1075,309514329630138468605683433504),(1076,309514329630138468605683499040),(1080,1504242962169978911),(1084,76171219029343336433983662),(1085,8670987639222433071242),(1091,827020117424760866123944001550),(1094,4169256927621567168529),(1108,12952453150),(1111,13087809566),(1119,1008911880251703329),(1126,1040455773166362759),(1132,111225787599529898595065903),(1135,1139535512979595432),(1142,9335151504415446753448),(1150,9298167939323516395550),(1152,2730433400723600564246),(1153,2951794321361710825489),(1155,80273610948662),(1160,34156139261156903793066016),(1164,981864992377716826),(1169,27808651527870649867649038),(1175,11584848044704326213661),(1183,1085494518219145330),(1185,9298028296396704841743),(1188,1634868793652772896),(1190,1080943082922696719),(1191,309519165923789306921090285597),(1192,123616834470152191827386402),(1215,76171182131347190468673708),(1218,34155733486844772838801434),(1230,1017931725836279922),(1233,15237492522483032907790),(1238,124259646742642),(1252,1135035763588563019),(1257,16913186940),(1264,139102986281074),(1274,12147957874),(1276,15436873824),(1279,1080950779504091151),(1280,12766097227253968789533),(1282,1017931727380103282),(1284,1085494517279613073),(1285,1035926881885814886),(1286,623994323983066653080077697088),(1293,120410953269362),(1294,1080966171660525626),(1295,10551929453568162258958),(1296,1080969473349263407),(1297,1504264404458881094),(1300,3383583),(1304,1058470170803372146),(1305,10551947470165694996502),(1308,1058473471284658290),(1309,3383599),(1310,12986944725439260139551),(1311,2398346971400487747601),(1312,34155733486820580227538966),(1313,3383611),(1319,11806425149669892284448),(1321,1013431425616298014),(1324,10551947470165694996494),(1327,1008911880251637793),(1328,7158178972145177116786),(1330,9298240005718076661856),(1332,15436333086),(1333,2629947),(1334,309514328670813196232205615135),(1337,19647258394216945615552526),(1338,3121505),(1340,12952387614),(1344,3514721),(1347,29319845686888028321480733),(1348,11584821020907001929754),(1351,72544182955744959366873119),(1353,3383643),(1355,981886976972283931),(1356,3416379),(1358,707150362641645626),(1360,1134987379708313724),(1363,19647258394225192422604814),(1365,11806749441829015871520),(1366,129206777700466),(1368,14362869824),(1369,14362591262),(1371,1884374),(1373,3416445),(1374,13577312604387119996975),(1375,16980050034),(1377,139103388975218),(1378,139104060407922),(1379,1062978720179241074),(1380,3383631),(1382,3416411),(1384,16980443250),(1385,138554639982707),(1387,132506654843053),(1389,16980344946),(1390,124259244089458),(1391,19647110820264355939139598),(1393,986406529451376754),(1394,138554036093043),(1396,2951812335760220307470),(1399,777497073694557694128294322202),(1400,3481969),(1410,37783211921949166198521888),(1413,9298244509318241714379),(1415,1855518784631537696),(1416,309512515282083773737479692314),(1421,1013430327111688306),(1422,11142315338119445266446),(1423,19647258394225192691040270),(1427,19647258443765338347929626),(1428,1418702609883955260),(1431,139104060407989),(1434,3416427),(1435,139102516641949),(1436,1099005317906882770),(1437,1080943079768596527),(1439,132506655039602),(1440,16175128760),(1445,120410617782426),(1447,1058472920455127154),(1449,1085496718316126322),(1451,1040451375120064627),(1453,12765583798204147130397),(1461,15101173920),(1463,120410952876146),(1465,118211795697778),(1468,9298194926832661831741),(1474,792352958149339777467081490464),(1475,127007620407462),(1476,1292566082363932698),(1477,1053963273782313164),(1479,11806479192865420607517),(1480,124257364779122),(1484,12986944727638752886807),(1489,10551803340134145040406),(1492,12765709902292852490266),(1495,1139539913509396685),(1496,1585329197751697440),(1497,76473561142189587007250604),(1499,29319698112917294823981078),(1502,94904624852840169098043423),(1504,8671014676764995158130),(1505,9298244509318174712016),(1507,596756919013758955509357436960),(1510,4685796232327918636607165634232434),(1512,131956160462929),(1513,120410952753266),(1514,1099002568590942322),(1515,14430126215),(1516,139104060145778),(1517,123617277192009961460531234),(1518,1884247),(1519,117657944973335),(1521,864777994169081871),(1523,1562802403186180128),(1524,1017928976990093426),(1525,37783101309053562094067729),(1527,1058466873409683661),(1529,15503999145),(1533,86865042857999),(1534,986403780672577675),(1536,1032495794575179479632694444058),(1539,4612172457219889520669),(1541,1058472917770510450),(1545,1053963273782337650),(1546,1657386792527601681),(1547,2951812335760220307473),(1548,4169297444625050714129),(1549,990912328974811250),(1550,132506654777458),(1553,37783101309053011197304846),(1554,1873559573903409184),(1555,4169450606599229603872),(1557,16913318012),(1558,12953493618),(1559,4612208486017445355549),(1563,9298240006267967611082),(1564,8634062633022300176498),(1565,14428987415),(1567,34154552733070276230897686),(1568,15503532185),(1570,120960977551387),(1571,1022604971449958754996294475818),(1575,958521),(1578,34155991687204313848217632),(1579,1080947480969355321),(1580,8301904116411758010391),(1581,132506990731440),(1583,14429085767),(1584,12483190842),(1585,27808651491857247890653210),(1588,118211594150041),(1601,127008761372873),(1602,127008023060630),(1603,1085495067505336465),(1608,1058466873409265803),(1610,76473561092630749182853276),(1611,1753203),(1625,127008022642823),(1626,29319845686869884500394006),(1627,131955691233424),(1628,16980050101),(1631,120960977158219),(1637,127008022716551),(1642,127558852821166),(1650,1139539913106604205),(1652,132506655146158),(1653,11806479192865622130720),(1656,11806479192865622065184),(1660,8560329705974398525614),(1661,557129238669591922963502260255),(1666,139104396075177),(1668,37783101309056312685494304),(1673,1657386792259428400),(1676,34155991763780352531103776),(1681,1558304301117038618),(1682,309519165923712737481087778833),(1683,119853948690486),(1685,11806479192865420779552),(1686,114859759342597481028821024),(1687,117269494144196338226946082),(1692,2398346971401226027025),(1693,98967590600758),(1695,623965304708415998803279527983),(1696,120960977551507),(1707,10551947455322220896270),(1713,873796744135131270),(1723,1040455772025503878),(1725,11806208973588706598929),(1734,132506655146150),(1735,11585118260682304167978),(1738,129207784546474),(1740,86871082655759),(1744,1135039612953428137),(1747,14631485530),(1748,837768498281513018),(1750,810742502202261534),(1752,864790096045736000),(1757,995415378779332754),(1761,1585329197751664672),(1762,123159598211216),(1767,1504261105521393678),(1769,9298172442926768193692),(1773,968389379210018962),(1785,139104060137653),(1791,1581102),(1794,1139544860908757149),(1796,1080969470195408960),(1797,13355929156955920621615),(1798,9298140884736309698590),(1800,127008761045161),(1804,1058472916629209118),(1805,129203219914782),(1807,118211594494136),(1810,131947905556534),(1811,34156139337732941200875552),(1812,129758144315435),(1815,1288055334098952214),(1828,37783101309056312685330464),(1830,7121168378859754864656),(1831,8707921672960638042284),(1833,76171182131329593450250374),(1836,37783211917454912755327005),(1839,124806650757288),(1847,990912328102273181),(1848,1058466323049701515),(1852,16980287672),(1855,8855148803289835233310),(1857,15200680128819680116784),(1858,1040418382992457758),(1859,15503728809),(1868,1085494518957326504),(1872,1008926170479853643),(1874,225322920576877649162462814222),(1880,11806425149670160719904),(1881,11806208974138932191257),(1883,1771099121151472033814),(1886,2398328957001978265617),(1889,37782879876034095910985742),(1901,1058470171944280203),(1922,123709823656093),(1927,2103176548773827706911),(1937,134155922120857),(1939,9298212975316300472413),(1941,72846488535438871534043280),(1948,13614206068893428342816),(1951,1884275),(1953,3948040130967558660110),(1954,3948040130968632418333),(1960,8855491099955487432747),(1964,15771877406),(1969,15436283928),(1974,15705358442),(1976,9298140900131283918875),(1981,9298212957725321977899),(1983,9298244509318174482601),(1984,1080950778497736734),(2000,8043618171438351753274),(2002,10551947454772330766350),(2007,4612194984013112664081),(2011,856730678146176985348088217631),(2012,15237573604870793191453),(2033,9298023790046486437952),(2034,1302574),(2035,7084401006901038776476),(2037,104580717184511244448808986),(2040,1053963273782313099),(2041,1761475),(2045,990912328303599755),(2047,13577312604388730609711),(2048,990912328639283339),(2055,114852565058373786924490781),(2059,9298244509318174752942),(2060,123709823377561),(2069,1414215499172503602),(2071,5111761487557965824537955056091168),(2078,623994323983066653078063677499),(2084,126456722620471),(2085,15436611648),(2092,15436824666)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574720 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa7a040c3b50101 0x17cc41882650f7a 0x4960c38d2d0e7e 0x32d206bc0ab01ad) (w 0x35c0928085010e 0x2bc455d818b0102 0x20643ea87891526 0x183c41088171036)) (q (w 0x261c4c189530b8a 0x20631f897b1212 0xa8402b82e312cd 0x49c1fb81e10b8a) (w 0x7942bf896d12d2 0xe9c04d4085831a 0xb7c550412590d2 0x28140b285511b2a))) (q (q (w 0x27043138b4f15ba 0xf9c62f85028287 0x2402081431392 0x28cc3c2852b0fee) (w 0x121c0664041824a 0x284c2c685910a7a 0x7940208127010e 0x285c09289d3024a)) (q (w 0x46c0408085024a 0x154437c404181d6 0x365416f89191ac6 0xb8c01f8add02ca) (w 0x2064d38627169e 0x2163078a750ab9 0x1f64055802f1095 0x102406f84a10956)))) (q (q (q (w 0x33ac75983b3074a 0x1d142e4402f87ee 0x28a457880d70fb2 0x28f401787cb0fa2) (w 0x33ac06b813c805f 0xbc41087d50f12 0x2142e985cf0176 0x1a4c488833d0672)) (q (w 0x14ac004808113ba 0xfdc4ef89d7122e 0x1c7a017c57712ee 0xaf405883250c96) (w 0x38453689190df6 0xe9c1d58551064e 0x164448880091112 0x158c6928cb30b1a))) (q (q (w 0x49c04389dd0d26 0xfdc4ef895d005e 0x1044f18da712ee 0x6400280eb0236) (w 0x27c4588895e8033 0x644bc89d500de 0xf72002c00501d6 0x1b5c36c86a70cd6)) (q (w 0x20843c481768033 0xc62017c8171592 0x181c00c40418666 0x2160028f3e8103) (w 0x1dd2040c34d0101 0x41640628c2b05f6 0x11ac02f845d0102 0x79421d883f156e))))) (q (q (q (q (w 0x3092040c085000a 0x30ac1fb85c50712 0x2adc0018adb0602 0x2140409059107e) (w 0x2a4c1a44081800a 0x13042e28ba91026 0x20fc0c68f6d1856 0x2adc4128003035e)) (q (w 0x14040808520b2 0x16ea040c00513f2 0x4844294085986e 0xccc24686cb1406) (w 0xebc00e40bb815a 0xde23c8036819b 0x7ba06bcb8903d9 0xf5a03ac07900ea))) (q (q (w 0xd9437d81751652 0x1e637c86f30b72 0x1d1424485950ae1 0x29c055818503ce) (w 0x2a641bf83d681bf 0x1a42ca878112a2 0x1752075cbb703d6 0x286a08dc54d0dfe)) (q (w 0x1ea438f4125890e 0x44a09ec54d0dfe 0x148432f80f70c5a 0x316c3598d3a81ef) (w 0x2d0414180d30786 0x1c4c089c65f0132 0x39462d41438876 0xfdc1d886fb01cb)))) (q (q (q (w 0x25b45a087f10506 0x50c21d8713028f 0xb9a0a1cc6103ca 0x2040a1814b8c56) (w 0xcfc06580508287 0x1c8c0e38fe6829f 0x19342a285750d5a 0x59416687070c6a)) (q (w 0x4142c7415f846e 0x2cbc6a08ce504b6 0x57c35584c90b16 0x162a082c62d046e) (w 0x1c243b582790d5a 0x124438f86531056 0x18b421d81050cca 0x320c0af4105875e))) (q (q (w 0x30ec5114161975e 0x28a4564867503d6 0x5a60288911164e 0x25443af82890779) (w 0x1c140348bb706d2 0x13ba0b5c33d02f6 0x24bc055826506de 0x28a452181ed07f2)) (q (w 0x1c9c1d88b850f96 0x17405883250c96 0x16342c8854f120e 0x5a419e816b024e) (w 0x109c17f88c102f6 0xd0c35b874107de 0x13f42c7808f05d6 0x320c11b82fd09b2)))))) (q (q (q (q (q (w 0x21f44b08e11119a 0x18fc4828969029e 0xebc082816112ce 0x14202ec71303ca) (w 0x2419980ad1346 0x4140b0896700ba 0x1c4c48289691c4a 0x17631f81e5075e)) (q (w 0x3182047c7091c09 0x454040814300ba 0x96a02ec0810296 0x2f5c2b787952002) (w 0x2c62a28b390b1a 0x2b940b4c66502c9 0xdec12540b18162 0x17dc12d8175016a))) (q (q (w 0x5ac4608341009e 0xc9c19c8127021a 0x191c81785910b12 0x132457286570c92) (w 0x2c423c847f09b2 0x25a448289611fe6 0x18b44a9896d07ee 0x25a4712814f10fa)) (q (w 0x2d631f8953120a 0x2ec425485cf000d 0xbc0158aa70d36 0x2b405d83330eae) (w 0x252015c3f70aee 0x2d2c02d83410a62 0x25c08481410b72 0x394c2a782e90b1a)))) (q (q (q (w 0x135202dc1e51db6 0x16dc41a814d023a 0xd040b285450b1a 0x33ac627872c812b) (w 0x214c42487d51576 0xfdc57286570186 0x59c04a847f0d26 0x233402d89670596)) (q (w 0x2405a8c831c22 0x38940a7887d0056 0x254c482896d12d2 0x18fc02e81430102) (w 0x45438981e51fe6 0x3caa015c0810296 0x10ec3ee8c1b01c6 0x11ac32f83730d7e))) (q (q (w 0x189c01b80cd0a9a 0x16fc187405b86ae 0x5d454e8109196a 0xa2c38085fd1696) (w 0x2f4c50d81270c8e 0xd5c2a685a116de 0xe8c36f405d943a 0x16fc17686fb160a)) (q (w 0x96c3238ff10516 0x2dbc5e98a1b024e 0xfdc24f86270a9a 0x2560f280cd142e) (w 0x42465a803304b5 0x1c042fe8b4b02ea 0x286c09386470516 0x2f4c313854d16de))))) (q (q (q (q (w 0x25604a85130067 0xe8c5a5875b2055 0x1cb407085fd10de 0x191c14586fb0e02) (w 0xfdc2a68b6f1436 0x16c04a805c812f 0x11ac0f2807f06ae 0x1da02dc02b0102)) (q (w 0x2f0427d407b80f6 0x25632f834d1412 0x79421d886300f6 0x2d602d80570056) (w 0x13ac07586cd0261 0x16d45c5817502ce 0x24144b081e50b72 0x2aac39240bb864e))) (q (q (w 0x309c41086570faa 0x37c075857d1b86 0x174c05d853d0dd6 0x392448885bf0b9e) (w 0x189c39c80730d26 0xfdc03d890512c2 0x11ac4b4801d12da 0x389402b807512a6)) (q (w 0x1bec3dd881880e7 0x1ee2df81811762 0x2ee5f4810f0b71 0xa340b284c91461) (w 0x1ec05d85531ca6 0x25a42358edb0172 0x38444a9896d07ee 0x195c24e84e880f7)))) (q (q (q (w 0x15f429a8c270e9e 0x14f406f80eb026a 0x16fc2e785d300f2 0x1ce43498e491222) (w 0xfdc482896100f6 0x11ac4b4801d12da 0x2405380ab12a6 0x389402b807517f6)) (q (w 0x2d438c807303ca 0xac040805b00ae 0x1ce03f8ab680b7 0x2dac00a85690c01) (w 0x49c62c858d0c36 0x5203cc5770ba2 0x174403c8481047e 0x9446ff40158aee))) (q (q (w 0x25744a9807b92ce 0x186c3e186148157 0x1b8c23740b5848e 0x47a05dcc2f0b9a) (w 0x1dcc04981d517a2 0x14f424380bb12da 0x25744ac858d0b22 0x1c4402b80d51182)) (q (w 0x32dc05b40c392a6 0x7545e88617023e 0x1b944b687730126 0x1e0454c8acd1576) (w 0x2d5c06181270902 0x254c460871100ae 0x1c4c06a895912ba 0x3fcc01a8014816f))))))) (q (q (q (q (q (q (w 0x224420e8942802b 0x141c48188751112 0xf6c16288d48187 0x1e5c2fd83a90b02) (w 0x14f42188009015a 0x181406184870b12 0x3fcc01a8079055a 0x63c30b850b03ca)) (q (w 0xc30d82471e0a 0x1fdc3d587811532 0x1c6402b80150f0a 0x2b347db8025016e) (w 0x5401a8f050f02 0x1c6402b80031fe6 0xab405580b7055a 0x11a00ac63f016e))) (q (q (w 0x1cb2023c54d1636 0x92c37d82bd0116 0xffc3138065008a 0x2aec54c817b15de) (w 0x7945fd81e90f02 0x25b203cc9531182 0x4fc03c808b8a46 0x2402380570e32)) (q (w 0x540f284310366 0x55a055c71300f3 0x142c57484bb0cea 0xaf42df86910c2e) (w 0x1b8c125872f0e5a 0x23040bd80c907fe 0x1ab471440b781aa 0x163c221873d0976)))) (q (q (q (w 0x25a427e80091832 0x3a1c04985dd0862 0x21f441187850f56 0x23040bd8959016a) (w 0x141a061c95301aa 0x16fc31b848717a2 0x49c397858d0b22 0x3241ff80b70dc6)) (q (w 0x1c4402b80c312da 0x1e043c28abb0fee 0x5ec43e82fb1046 0x25644a988c1016a) (w 0x5403c80ab01aa 0x157c250876c802b 0x12fc06c86110c1e 0x15441bc8ea11b9e))) (q (q (w 0x141c28284870b12 0x2ef4305806e80f3 0xea413e807907b6 0x4c1628b1d1b1e) (w 0x1eac3fb8817110e 0x28a454c8b351576 0x38bc05687810f0a 0x9400a84310012)) (q (w 0x161c6bb406f985a 0xfc3138a050862 0x2eca037c06f05c6 0x1bfc0d780ed13c2) (w 0x1fe4130867c80f3 0x2b458e87ad0eb2 0x16442438dff03ca 0x21c1d68013024e))))) (q (q (q (q (w 0x1e400a802500de 0x34244c1406f8006 0x36a41a7893f143a 0x4c055cc2d1d0e) (w 0x25dc2e2868310fe 0x25e40018079130e 0x10c429c40c3802a 0x1714061804b1306)) (q (w 0xc03c898712ee 0x21fa061c01512f2 0x21c00986f10156 0x25dc4c385c50186) (w 0xc03c801512f2 0x3892037c07d00de 0x257c2bf850b017a 0x1f4278807a80fb))) (q (q (w 0x254c4ae863f03ca 0x18fc171807a80fb 0x25b203dc95312ba 0x4c40f083c9157e) (w 0x257c0f2807b00ae 0x1f4093895312ba 0x1c4c037c01500de 0x17144c2896880f7)) (q (w 0x1f629e896d0c6e 0x10c400487af0f41 0x121c03e80931c4a 0x1f64ae858d0b22) (w 0x145432f8c8710f9 0x34ea055c50b1c4a 0x2405680ff011e 0x16fc2e388c10862)))) (q (q (q (w 0x49c055857f196a 0x1c4402b8b5700fa 0x257454b89531d0e 0x1bc03d895f12b2) (w 0x32fa037c01503ca 0x121c2488871046e 0x16442a2805880f7 0x2dbc02b40598b1a)) (q (w 0x1bc093813b00fb 0x98c705408f8e26 0x2c72061c97913e2 0xba402e8f511512) (w 0x4c0ba88790186 0x188c3138b4b0fba 0xd5c066803706e6 0x2a6459a87ab0a9a))) (q (q (w 0x1c643c0878500ae 0x794056808f03de 0x10c4004846b002a 0x7b202ec71300de) (w 0x183c3c485bf188a 0x2fec0e1802f0ff6 0x241c26584310012 0x16442c684870a9e)) (q (w 0x25640f28cb300b2 0x49c08a808f8156 0x17400a895f00de 0x123c00f814c8187) (w 0x10242a787e702a6 0x128426e85890b96 0x157c0e18505090e 0x1e1430786110fee)))))) (q (q (q (q (q (w 0x245fd8e2f005e 0x7942bb808f0862 0x2ac4b0806f0c7e 0x30c02e801512be) (w 0x2fec03a401f822a 0x15c05584310012 0x1744af801f00fe 0x560f2801500de)) (q (w 0xe400fc00d0425 0x3cfc00ac01500bb 0x23e41282e680df 0x138a055c00d156d) (w 0x2b6c61540c3802a 0x38945fd800304ae 0x2adc03f895d03ca 0x24061895f00de))) (q (q (w 0x5405580150862 0x20941738a968193 0x9fa06ac0c3002a 0x2ea458e80fd098a) (w 0x2a6456687ab07b6 0x1e043c282f307f6 0x2964752892301ae 0x25744b685c517f6)) (q (w 0x258406a82e70126 0x2416280c312ca 0x79441280130862 0x4da06ac0c9002a) (w 0x2dcc00c850b0c0e 0x256403f844d0126 0x5406480c31e7e 0x27e400a8ab701aa)))) (q (q (q (w 0x5405540c9802a 0x12f2064c0c901ab 0x5441f40d78cd6 0x30aa064c0c901b3) (w 0xd42c68acd1402 0x19403e40df8f02 0x37c3d04065824e 0x32400a84310012)) (q (w 0xec4ae88c1156e 0x1bc03280c312b2 0x5406c80c9024e 0x1bc061807280cb) (w 0x2ab4600407d802a 0xc443c083ff0b9a 0x185c5198c2b1182 0xd401d8a970006))) (q (q (w 0x31455b905908d6 0x54032807d00de 0x6a01ac0d90192 0x2ada008c011002e) (w 0x11b4008401788be 0x6e06a80348023 0x32400a84e30075 0x3240638ab6806b)) (q (w 0xbec3044065802a 0x1be061896712ba 0x1f401a818f00ca 0x54055801b0192) (w 0x7ec123806e802b 0x1f401a818f002a 0x125a00ac01b0192 0x10cc7ac401b8a9e))))) (q (q (q (q (w 0x3342714035802a 0xd7c02783d480cb 0x2acc01b854d05da 0x23fc4a788bb09c6) (w 0x5447d88e500ca 0x2acc0018078809f 0xa62032c01509c6 0x19447f8e0d1292)) (q (w 0x23ec7c0804f11de 0x54472801311e2 0x29e44728035004a 0x4e00a87130866) (w 0x213419a80a30f6d 0x5400988a8806b 0x13e38c85d08027 0x4e00a88af0025))) (q (q (w 0x19656184950eed 0x21d421c8faf0011 0x405a037c8c311b6 0x122a03cc62d0862) (w 0xa3a03ec433002a 0xc4c21d40c38626 0x3261898b52818f 0x33a206ac31319a9)) (q (w 0xc4c43d40d98626 0x3861898e9881bf 0x22071c3131c9d 0xc4c80b40eb9816) (w 0x3fe708800881fb 0x2f32084c8cd0011 0x1784004410d8626 0x47618983c0821f)))) (q (q (q (w 0x33e208fc3130d09 0x25400441358626 0x44e0898008812b 0x4a004c1470011) (w 0x397c0074013803e 0x4c00a88a8801f 0x4de5f38d228027 0x4fe21980151c35)) (q (w 0x3bc47787130199 0x23e44728d991cfe 0x23ec43b8517027e 0x1f42198dff002a) (w 0x37fa03ec0130ee6 0x3be43b80cd9f5e 0x1c540774141816a 0x23bc1e88c071176))) (q (q (w 0x113c47d88f90282 0x33472640ef91fe 0x23e447d88ff01de 0x4fc302801511ca) (w 0x1f6219801300fa 0x197c2b387710ed1 0x138c0498f7f00f2 0x22bc009813f00fa)) (q (w 0x1ba405d4013802a 0x5400988a880f3 0x2b6c09e80028027 0x1f67f288e4802b) (w 0x24e52187cb0689 0x220205dc013018d 0x35c36c40c78016 0xcea066c607072a)))))))) (q (q (q (q (q (q (q (w 0x217c08640d78452 0x3be313803f05c6 0x13243a08c91023d 0x3a086c6ab0bca) (w 0x1a1c5f984fd04f2 0x4400985dd02c2 0x462e28bc6801f 0x2d0462083c30ed1)) (q (w 0x51431b858c823f 0x4fe34884a6827b 0x4c4b7805b12f1 0x263c0878ab08283) (w 0x26444cf8e090136 0x51e38c87548287 0x142718713021e 0x21c27880130286))) (q (q (w 0x1c4c3398e850282 0xd5c4c7400589c6 0x267c704809b1562 0x27b204dc0131322) (w 0x26c02d810f8a56 0x3a140438141000a 0x189c27886730026 0x3f94002c4e30e26)) (q (w 0x21c0778146810f 0x162718713000a 0x141568047028d 0x1638984e308d6) (w 0x12043c6c101c5 0x69c0424005803e 0x9b40434085899e 0x13240b28665023a)))) (q (q (q (w 0x13c405c808501be 0x2f2042c46b0c4e 0x5443808165095a 0x197c01180451472) (w 0x1c4c313846b000a 0x2534399400589c6 0x1941c8877a810f 0x19638980051586)) (q (w 0x1403281411049 0x148c412409b80fa 0x144b9871300ca 0x20fa04dc09b0173) (w 0x6541af40df8282 0x3be06f807c81c7 0xcec0c78fa10541 0x144c0801319f6))) (q (q (w 0x2faa0a0c977130e 0x8a443f806f1f42 0x186c0a088e50462 0x1d5407780470006) (w 0x26c4c38719107e 0x144c089730e26 0x1be4c1801312de 0x1a4454086bd1589)) (q (w 0x26e75887570fa6 0x2f642df86911c4d 0x26e04d83ef01da 0x260c009896f0e26) (w 0x25da076c97900de 0xcec2df85c501c6 0x1c643aa87571c4e 0x261c34980df11ca))))) (q (q (q (q (w 0x2604389897901da 0x260c009896f000a 0x2e605c80df80de 0x142c47280d71221) (w 0xc30d86170a56 0x138c38c8755008e 0x37c05c89870d26 0x25cc389806f0666)) (q (w 0x4c4b780051302 0x19d4282406f9306 0xe8460a80a30a2e 0x1be00f806e8173) (w 0x23ea06bc01300b5 0x37e47388f10136 0x1d5456d801d0005 0x2094389846b0e32))) (q (q (w 0x27c2032c00500ca 0xcc1ab406d80da 0xbe42e281368067 0x239c7048033131e) (w 0x1c4c2718fe51562 0x1944cf80051332 0x2ac2071c0131322 0x4c07180ed801a)) (q (w 0xcc12b898e81c7 0x2ac40f28e0917c6 0x267c4c880e309c6 0x4c389806f00ca) (w 0x3ebc063853a8067 0x2ac401988e71c12 0x144cc899b00de 0x4c4c88065133e)))) (q (q (q (w 0xce00980ed01c6 0x31e009805b11fd 0x38e27180d70065 0x23f404bc09706ad) (w 0x38c742844f1c92 0x1c4c00280c707ee 0x3f94271803300ca 0x31e38c875500de)) (q (w 0x3f94063805b11f5 0x31e019801309c6 0x31447880970101 0x27c441b87551fca) (w 0x1c4c00980c714ca 0xcc002806500de 0xc541f4829c812f 0x1a5451d84a90abe))) (q (q (w 0x20740288dc31762 0x1d0c41088531a26 0x284c4988a031ef6 0x18fc002806500de) (w 0x25c019833309c6 0x3c9c0928660818f 0x23443384a90b9e 0x344c2898dc31762)) (q (w 0x27dc5648af11502 0x202c3e587d10fa6 0x1c643aa80c719e2 0x19403787130666) (w 0x31e00280970066 0x13432387010515 0xd5c2a68b6f1436 0x2c46b878b13be)))))) (q (q (q (q (q (w 0x1c643aa80d711f6 0x283c7a8880b1676 0x1c4c27180c7142e 0x25c019806500de) (w 0x1b44f5404d800a 0x1404b804d13da 0x7c019806500de 0x1c4c29180c48067)) (q (w 0x4c4c5803300de 0x130460c8880809b 0x263c17c903d03a2 0x2ac406288e7008e) (w 0x266c4cc804d1fca 0x1c4c00280131316 0x305a026c03300de 0x1b647f88971392))) (q (q (w 0xe9c1eb8a6b04e1 0x349447d40978756 0x7ac063c8f910ee 0x18bc0368063012e) (w 0x4c3e082390676 0x3f940028065009a 0xc30b850b0c36 0x3fcc03780c5008e)) (q (w 0x1c4c01987190eaa 0x23fc7b8806c80c7 0x85434f888880db 0x9c43e58a2908aa) (w 0x11c031802d076e 0x1c643aa8ff3018a 0x1bc03287130066 0x1403680c7009a)))) (q (q (q (w 0x142c7f28065009a 0x31402380030c2e 0x1c643aa8ff300de 0x376a026c7130066) (w 0x151c2ba858d0202 0x18c026840d0e02 0x3fcc02380030c2e 0x3f9438c80c50eaa)) (q (w 0x136019806f0e26 0x2e444b40638176 0x1fb44ee40659426 0x1bec032880b160a) (w 0x28ec10e86570e3e 0x1f4457887cb1592 0x21c4ef4065888e 0xedc3e58ac900ca))) (q (q (w 0x288419d903d088e 0x142c01682310452 0xc30b90190c36 0x13c3aa8523008e) (w 0x1340318719018a 0x1bc38980050026 0x382016c01f0066 0x46c22e40338132)) (q (w 0x18e36182cf009b 0x138c32f811f05e9 0x196016803d0026 0x297a036c2290375) (w 0x25ba037c0951fca 0x21e0168013004a 0x944bc805b00f9 0x21c01684e30026))))) (q (q (q (q (w 0x1f4006806e80fb 0x138c03280130e26 0x31a41e6406f805a 0x1fc460e82af0dd6) (w 0x16c472893f1682 0x1c64012875512f2 0x3f431680870026 0x138c032802d00de)) (q (w 0x185a00fc01f000a 0x1c4c59f82b91786 0x1b0c167800500ca 0x1600f802d09c6) (w 0x363200fc5d7178d 0x1832012c25b04aa 0x2a0455d802d871a 0x2144424851d0a32))) (q (q (w 0x16a2032c6c71a32 0x28a4549852701f2 0x1be054873f014a 0x205c43281a30059) (w 0x1f66dd8ada805b 0x257a012c5210049 0x4c4aa88e30056 0x16c0394087800a)) (q (w 0x2554471895f0102 0x21e04380050026 0x21a04ac6650269 0x43402c40979fca) (w 0x2c4608b5b12ba 0x14f428380a310fa 0x254c2c8858d090e 0x12e2052c00512b2)))) (q (q (q (w 0x332c2ac86650922 0x4c086815e8153 0x77459b81228173 0xec44608cb906a2) (w 0x3ac452783ef07ea 0xafc18a40bb92b2 0x166c2ce86a1000e 0x1b2c5d881cb1b86)) (q (w 0x1f4c5788a81157a 0x2e44ae80bb0fa2 0x7d445080270152 0x2940a4814503e6) (w 0x28ec66589590e52 0x1c3c0288a931592 0x19cc482833312a6 0x1400989551e7e))) (q (q (w 0x167c6488906800f 0x219c32b895d0f4a 0x254c003896d205e 0x389479f8ccb0666) (w 0x25c009895512d2 0x311a003c005010e 0x257435a85bf0dce 0x23041c083f5150e)) (q (w 0x259c1d0887d0016 0x28ec52180070e7a 0x24144a9870f00a2 0x25c7128333010e) (w 0x144b4801312aa 0x1e002895f022a 0x2574433809b12d9 0x254c712807f0666))))))) (q (q (q (q (q (q (w 0x1c002801312aa 0x2552013cab7012e 0x2572028c0050026 0x158c4338967010a) (w 0x254c712809b12da 0x9c0038087000a 0x25a404b80510666 0x1e002895f000a)) (q (w 0x3cfc013c00500e5 0x120c001831c810f 0x223404bc87d156e 0xec54b88c107ea) (w 0x254c4ac88e312d2 0x1c002801312aa 0x1f02052c0871e7e 0x292054c7b314a6))) (q (q (w 0xd404b40a59fca 0x1f2c51d870f010e 0x259446083f51d62 0x254c4ac89690076) (w 0x1c002801312aa 0xc4430b4035814a 0x41400740878a9a 0x3e38880570026)) (q (w 0x16430a85250c2d 0x29c42a4097990a 0x1cb405b83bb05e2 0x1e041dc86e31576) (w 0x2e8c034824b0b02 0x3c4b68097024e 0xfd44b087bf1142 0x23040bd801312aa)))) (q (q (q (w 0x144a988e30076 0x3e339871100ae 0x13f420687071929 0x1e44b681d50c2e) (w 0x4c007895d16ae 0x1401d88c112a6 0x20d2007c71100ae 0x18540a686170a4a)) (q (w 0x115a04bc7bf012e 0x186c2068e790e0e 0x25b434e81d50c2e 0x320c04b895d00f2) (w 0x3c31680ff0212 0xd4009871100ae 0x1c01d88c112a6 0x216c0b2400f800a))) (q (q (w 0x18ec3df83cd0992 0x3ac1568023039e 0x20c0df40238c4e 0x1d941b880f1037a) (w 0x1de454c826507ae 0xb243c083bb0772 0x21045d180690586 0x1efc02b8bdf1142)) (q (w 0xfd44b0890500fe 0x23040bd801312aa 0x1443e89530076 0x25b412984de80d3) (w 0x15dc38d85230f26 0x1e601d88c10c7e 0x1e402b81c10115 0x8c4b3806912ba))))) (q (q (q (q (w 0x5ec446887d001e 0xec47188c107ea 0x14009895512a6 0x7a2007c035000e) (w 0x2fec46083f501e6 0x25544a9803b11c6 0x186a011c0050026 0x3a034c61f00d6)) (q (w 0x25a2007c0070046 0x3f94007c00f000a 0xa1430a861a8047 0x344018406b8462) (w 0x1f4451d8ac915e2 0x145c0518d7b0f96 0x25544a9887d1182 0x1a411480050026))) (q (q (w 0xccc81740319442 0x142c3d2865712aa 0x8c4296861f0c36 0x1c00780050026) (w 0x15c01180310046 0x1c01a80130e22 0x195c62a4023801e 0xccc391871f0762)) (q (w 0x187c50687010a16 0x8c400985230726 0x1ac15681d11fca 0xd40038023001e) (w 0x21428b82208063 0xc4002801310fa 0x3c0038fe5008e 0x1c29180350046)))) (q (q (q (w 0x1a5a034c0350046 0xec43e88c10e7a 0x14009895512a6 0x1a41568fe500f3) (w 0xd400380230062 0x25640028969001e 0x1401c4007800a 0x1ca003c007001f)) (q (w 0x4c040895f0056 0x117a011c051000a 0x25943878ab7004e 0x185a013c007000a) (w 0x9c011402b8a16 0x254a011c00511c6 0x4c0894027800a 0x1440048007000a))) (q (q (w 0x260038005004e 0x257a013c08d0121 0x144002801300b6 0xec458740318046) (w 0xfd40f48b411452 0x254c01d8bfb1182 0x1c002801312aa 0x238c01180310012)) (q (w 0x260028039000a 0x4f424c40239fca 0x2b5c3298b870e96 0x1da4061862d05ba) (w 0xe6c32f8c4101aa 0xc60038b410fe2 0x368432980af0931 0xabc1548ad30576)))))) (q (q (q (q (q (w 0x45c069895d0132 0x18fc32f8b410062 0x1b0c00981191e7e 0x1b44af8023001e) (w 0xd600280070012 0x1c4402b8ccb1e7d 0x25b201ac0350012 0x34c04c82af01ca)) (q (w 0x1c4402b8ccb0062 0x2d043f883b10df6 0x25544a988c107ea 0x1c32f80050026) (w 0x3cfc01180350012 0x32455b400f801e 0x3f94002807f0063 0xd60038009001e))) (q (q (w 0x1460078863000d 0x16ec43e86071615 0xfdc2df8d391826 0x197c028896d178e) (w 0x3f9401a873d156e 0x1c004807f032a 0x254c0098955001e 0x146002895f0072)) (q (w 0x1c026800b1a7d 0x4c4aa800f0012 0x1444ae895f12a6 0x25b2005c023000a) (w 0x2adc32f801115a2 0x1c028895d0016 0x254c0098955001e 0x2e002895f0072)))) (q (q (q (w 0x25b2008c00f0039 0xd40478011003e 0x254c0098955000e 0x2c460895f0072) (w 0x142c00c4011800a 0x2064678860f064e 0x21741b2867b0f9a 0x2adc026896d0126)) (q (w 0xfd400780070096 0x171c01c801312aa 0x444ae818312be 0x1400588c112a6) (w 0x37439e8fe48033 0x257400c89670982 0x257c00588c10022 0x254c00989550012))) (q (q (w 0xc403c400b800a 0x3c03f806b1fca 0x1c004800b0072 0xab400b4011800a) (w 0x44003800b001e 0x2cfc17b8ab6801f 0x16fc63140178572 0x8c03c873d0266)) (q (w 0x60c00789670982 0x23041fa801112ba 0x254c01c800b00da 0x1c002801312aa) (w 0x1f43bb40078012 0x144ac80068013 0x12003c3cf000b 0x104c002400b885e))))) (q (q (q (q (w 0x4616b8004801f 0x12009ca610009 0x67c00240198356 0x8e1f68004803f) (w 0x12018c0430009 0xddc0024035886e 0x10e20b80048073 0x12028c4150009)) (q (w 0x2ff4002405787c2 0x1a65c8800480b7 0x12035cdf30009 0x3fec002406d9ce2) (w 0x186003806080e7 0x1203cce6f0009 0x1c000407d88e2 0x1e2f780048003))) (q (q (w 0x12040c8df0009 0x2674002408391da 0x160858004810b 0x22e25d85bf00f1) (w 0x111a047c03b151d 0xec460896d080a 0x387c3cf409192aa 0x2dbc09840938a9a)) (q (w 0x58c0dc4097824e 0x1b3c04985f10c3e 0x21e043854d16de 0x22044c786f11321) (w 0x21f204cc999133e 0x3b0c46040a38de2 0x46d340a592ba 0x21c2000c75513a6)))) (q (q (q (w 0x1fbc24385070a1e 0x49c03382970b22 0x293c56f827b0f96 0xaf401140a78666) (w 0x2be00589548047 0x2de12780db1219 0x121c03d8d2710e1 0x3cfa03dc0310b22)) (q (w 0x2e6018862d0066 0x39c483807305f9 0x14f408885b102ea 0x259c659858d00f6) (w 0x1fec018862d012a 0x7543a0407b9026 0x2cc253895f0d22 0x28a416083ef070a))) (q (q (w 0x7bc11d8adf14e6 0xa04429807b024e 0x2584482863f0666 0x1d54018862d012a) (w 0x2bc4b389690e22 0x1c4c4718f3f0172 0x1ee018871317f6 0xfbc393863502d1)) (q (w 0x49c56f8a730762 0x163a02bc05700b2 0x199c4af8165000e 0x32e439380890e0e) (w 0x28a41d882ef0e46 0x38bc56f8a730476 0xccc14088530c7e 0x1e0188961120a))))))))) (q (q (q (q (q (q (q (w 0x144c4af81d50c2d 0x164424381c30a16 0x15c5ab8007024e 0x255419982810ff6) (w 0xc44b089050016 0x12ec0ae4007992e 0x257c3a0868b0b7e 0x1ac04086b910fa)) (q (w 0x316c07b85eb1a0a 0x1c4b486a50066 0x238c03d803117f6 0xc6a003cf3f0e26) (w 0x1e4460405789b6 0x2ec42eb84bb0b7e 0x1ae41087fb0522 0xa6c14380f500a9))) (q (q (w 0x7b405380670052 0x28a458f8aa714e6 0x24446087cb080a 0x1684035895f0076) (w 0x4843fd896d120a 0xa64aa89610666 0xec04881591181 0xa44ae84a512be)) (q (w 0x1c4409087551042 0x25b44b089550666 0xc431f89690016 0x2fbc05840298ce6) (w 0x1d5415d80d90c6e 0x371202ac0310e22 0x2b9416e830306a6 0x2c32f8117023e)))) (q (q (q (w 0x19e361863f12be 0x2c55d853f12a9 0x355c49187810dc2 0xec460817d0b9a) (w 0xa402a895d00ce 0x16fc039402992da 0x16401789070c1e 0x1c443aa854f1966)) (q (w 0x1ac3c48e2f024e 0x25a40188e2505d2 0xccc202891080ab 0xcd40658e8280b3) (w 0x1644aa80b510fa 0x25430a86170a16 0xec46087110eaa 0x18b4018805512be))) (q (q (w 0x1564b389690d26 0x257c712802f0949 0x3b0c3aa88c10076 0x25a402a895d0e22) (w 0x3f4014896712da 0xc45fd80290c5a 0x1c38988e31e7e 0x3e007877a800f)) (q (w 0xca419680a110ad 0x1f2c40b8029804e 0xa1c163831a80ab 0x166095879d0252) (w 0x34bc3c8828700ad 0xee46954057865a 0x9c41087d500ae 0x3d4095832d00b2))))) (q (q (q (q (w 0x15451481ed1c5e 0x15e02a8a3b015a 0x16605684c108a5 0x18c43198fff13f5) (w 0x1e18b800680cf 0x1ae2eb8405036d 0xce018803301f9 0x2ada003c035000d)) (q (w 0x5600384f1002a 0x189c17180850299 0x38240974073807e 0x30fa03dc991114a) (w 0x28a402a40818262 0x285c4b48a1f15be 0x27b445a89fb1252 0x4c43aa808113fe))) (q (q (w 0x2bc409f8ac68103 0x93415e82ef070a 0x3adc11d8a730f0a 0x18fc00380ad1c5e) (w 0x20462b80310666 0x386400a803100f6 0x1c03981310eaa 0x1c01880c9117e)) (q (w 0x28c4332838a80e7 0xc40e78bf3023a 0x1c156807b8c4e 0x9a039c0730103) (w 0x27e47b18089852e 0x2a043e583331856 0x19c5348a4f0fa6 0x1f4451d8af1016e)))) (q (q (q (w 0x548258a4f0f96 0x1445f803100e6 0x389418c4067800e 0x2b478789f912ca) (w 0xc400380050666 0x226c1db88e2812b 0x19c8258095014f 0x25b2033c8bf00e6)) (q (w 0x25844af88a10052 0x3d8c4f980548053 0xa438b8c2b13f2 0x1eac3e5881700e2) (w 0x2b7c71787851452 0x33443e4029815a 0x1c601883270662 0x4843e588210111))) (q (q (w 0x24144b080710892 0x27e47b1805f025a 0x1c05680291856 0x29ca044cf590062) (w 0x1834013815517b6 0x416409085c51042 0x24144b0807f00e2 0x27e47b183b70776)) (q (w 0x1c01880ad1856 0x19c044805f014e 0x1cc82588bf000e 0x9e0398ab7002a) (w 0x25b401d8b8f1181 0x1e9c36e848480cf 0x30fc56f8301064e 0x1f2a038c0070062)))))) (q (q (q (q (q (w 0x416429e88c11f72 0x25c2c6803b00ce 0x17c038812708aa 0xc40568c2b156e) (w 0x9c8258015000e 0x3962038cf5900e6 0x1bec3d488c10a7a 0x1c8c39390590076)) (q (w 0x2adc7b18093076e 0x1c1d880151856 0x9c039904b00e2 0x1cc8258071014e) (w 0x263a013c0730156 0x70c6e784871436 0x3822038c0070062 0x2ac4038850b017a))) (q (q (w 0x9c4cc8991000e 0x6843c287f717c6 0xc4452895511ce 0x257a038d04b117e) (w 0xccc04d88ad0f32 0x2b4003804d000a 0x16fc04140738062 0x205c2de81070c1a)) (q (w 0x1664514850b1c4a 0x257c0f7807700ea 0x1c6437f8bfb1142 0x1c03987550262) (w 0x1d603888bf0062 0x1fc71280cf12b9 0x14ac4b3896d12be 0x2b400380050666)))) (q (q (q (w 0x2b43b140778062 0x1fc08b895c8107 0x24fc193808312be 0x1b0c01880070c7e) (w 0x1f4314407780ee 0x1da03ecb6f1872 0x1d403888bf004e 0xeec16080a080ef)) (q (w 0x28a456f823b102e 0x22844af81ef00ae 0x1c64482896117f6 0x1d5409889d30e72) (w 0x9c31f807500ee 0x15e03888bf0062 0x1ce03888bf00e5 0xa61db812d0051))) (q (q (w 0x28a432280551d6d 0x16202ace2f1202 0x17142608055024e 0x258403f896520b2) (w 0x27e47b18029120a 0x1c0188f6d1856 0x1c445f802700e6 0xa602b8ab700ae)) (q (w 0x1c018804d01bd 0x1479c881c809b 0x1560038031089e 0x153403e801907a9) (w 0x167407d817880af 0xf443578feb0b4e 0x23402b88ef11fa 0x1f2c3e98a931502))))) (q (q (q (q (w 0x15449f83270892 0x1c5c47b804d11fe 0x23cc45f8027000e 0x1c447183b711e2) (w 0xa455980291136 0x1c5c29189968053 0x136014800712aa 0xc429580c10009)) (q (w 0x5f43044055800e 0x1fc01d895d1182 0x1c056805512ce 0xa4013804d0062) (w 0x263c0158dce809b 0x1e1402387f70006 0x2f8c38b81a1132e 0x1c01889551332))) (q (q (w 0x11640e88b788057 0x3af40028327127e 0x14ac38b8083040e 0x1c0188455076e) (w 0x1fc01d80a480ab 0x2b402a896712da 0x13401580070062 0xae01480270092)) (q (w 0xfc2024c0070a45 0x274c03383c70762 0x230451487cb0092 0x1c645fd803b03de) (w 0x1d540988bdd1562 0x17401480310056 0x1479c8abc8057 0x185c2858017089e)))) (q (q (q (w 0x11c291800311fe 0x1c559871711ee 0x238c44d83b70062 0x1340068ab2809b) (w 0x9c014802b11ce 0x199c5e0400d806a 0x444bf858508f2 0x117a008c62700d2)) (q (w 0x17fc51e4027800e 0x2c006402991b2 0x15345a58372801b 0x1ea015c007006e) (w 0x3f8c5204037800e 0x6c03680be809b 0x1c0068bd30a9a 0x181c3368d3a80ab))) (q (q (w 0x15455b405788e6 0x28c201bc03700ab 0x31040b28e53099a 0x345a7803f010a) (w 0x47201fc0070c4e 0x445f98d9502d2 0x114380803f0062 0xdc00384f10c4e)) (q (w 0xc429590488023 0x10201fc007000a 0x25545fd89651c4a 0x1c00289f9007e) (w 0xdc0008a690062 0x2402008c0150022 0x12a020c4870976 0x11cc22c4045800e))))))) (q (q (q (q (q (q (w 0x20c38b83311416 0x344fa838f0062 0x1454010404b800e 0x24144b0805708b2) (w 0x30ac02f89f50096 0x412c55b89f920b2 0x5400680070062 0x29a401b8011008a)) (q (w 0x460088037008a 0x86008808100a9 0xde00880812095 0xc4003852b0009) (w 0x40408027008b 0xdc0088021002a 0x187c2978482804f 0x56c43e82431ba6))) (q (q (w 0xec460817d080a 0xdc013895d12da 0xc40408021002a 0x3d64008800d000e) (w 0x1c00e401180ba 0x4ec41d8596802b 0x1c0268e0917c6 0x7600a899b0062)) (q (w 0x6c01580190049 0x66003800d17a6 0xd7a00ec01d1562 0x8600f800705da) (w 0x764c8801d1562 0x49c09d8b6f0ea9 0x7600e904a804b 0x153400283230061)))) (q (q (q (w 0xc40878147000e 0x1c37687f0800b 0x1400c8146804f 0x290404581cc800b) (w 0x2f540a34019815a 0xae41280070dfe 0x3a402d84ed0c05 0x153400d86cf0026)) (q (w 0x1c0e7800d17a6 0x140158825156e 0x286c0208ae28027 0x9455b80070062) (w 0x140038013003e 0x2302002c011003a 0x4e018806b0032 0x4c2be8e250051))) (q (q (w 0x259c4b4801512da 0x1c03f87550062 0x175c20288448027 0x14c1ac8e5e8033) (w 0x197c081803309f6 0x8a00dc00d000e 0xcc451f827707de 0x2c2c03c401d8062)) (q (w 0x2e6451e85bf0a16 0x1f5c410801d0afa 0x230400f801b10fa 0x9c00a896d0032) (w 0x241400980330cbe 0x1d54018895512c2 0x1fc55b800700fe 0x44003800512be))))) (q (q (q (q (w 0x15a459c8146800b 0x2b443328165135a 0x27840218bd909f2 0x3c37f8f2307be) (w 0x183a007c007001a 0xc47048be3005e 0x263c4cf85c50002 0x2009c0051322)) (q (w 0x4c008800f008a 0x3e0028011001e 0x18c01e8f230cfd 0x1c32f81030dfe) (w 0x6c04c4013801a 0x44002800f0026 0x3664093809c802b 0xc9c37586070b1a))) (q (q (w 0x24fc59f87f1017a 0x5400080070062 0x1400780130066 0x1174004400f8022) (w 0x260038ac30072 0x2094004803f0001 0x4e0088005001e 0x1c034803d0db5)) (q (w 0xc47a288d2802b 0x11443dc8458803b 0xc400180ad0de2 0x41642e2800d000e) (w 0x282c00e801f80a2 0x27e482c8c2b0e2e 0x1a4006838f1eda 0x20940098015000e)))) (q (q (q (w 0x40028011001e 0x3c4128013002a 0x26a007c0050022 0x4e0188969000e) (w 0x25a4009836312d9 0x444b3895d12aa 0x1c56840138062 0x25b400d80a2802b)) (q (w 0x2574009865f002a 0x1eda009c01112ce 0xb41328a3b00de 0x100420186590cb6) (w 0x171434981b700ca 0x25a4004833312da 0x25744b08905000e 0x230200ac9650062))) (q (q (w 0xc45fd801f1e86 0xe3c69d8ab712ba 0x1a400a800912da 0x257c4b38013104a) (w 0x34002800f12aa 0xc2002c0070022 0x3e002800701be 0x22ec0108e0d1c4d)) (q (w 0x23fc227806b1566 0x239c01888fb001e 0x4400288f911e2 0x4e0108ab2801f) (w 0x4c4778e0d00c1 0x6445d801b10ee 0x2374007886311fe 0x23e447888e7000e)))))) (q (q (q (q (w 0x238c2458011000a 0x2b6a002c05d000a 0x124002400f800e 0x3c2ee80088027) (w 0x140088013104a 0x146c2b285c88013 0x403c3a4872d0a3e 0x25a409c869311b2)) (q (w 0x214c4378a3f02b6 0x34ec3eb84050ace 0x259c43e88c112da 0x1c6448289610076) (w 0x11c3df87551562 0x27d400480110062 0x140068c41000e 0x90c3be8000801f))) (q (q (w 0x140068009000e 0x288404f8c228027 0x159c4cd80131102 0x26644cf898f1b62) (w 0x27d400480110062 0x140068c41000e 0x23c4ae4015801e 0x185c00b8a210ec6)) (q (w 0x1c0188d990006 0x5400980050022 0x240078001001e 0x343df80128003) (w 0x48254003800a 0x2adc0038086801f 0x440008825000a 0x1f2c5148fa48027)))) (q (q (w 0x1d8c01d80911182 0x116482c809f0662 0x14001800f0026 0x601880010012) (w 0x2f446cc80cf11dd 0x23ec55985db008e 0x27d46208dad0ace 0x2a443b8331000e)) (q (w 0x23fc2458031001a 0x447388e311f2 0x17400280110012 0x13c000c00b006a) (w 0x112b2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h39 h59 h91 h95 h108 h124
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574720 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3704,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z780,Z4148,Z780,Z780⟩,Z1513,Z2380⟩,⟨⟨Z244,Z3903,Z244,Z244⟩,Z934,(R u98 Z1740 98),Z2733⟩,⟨⟨(R u65 Z434 65),Z3981,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1108 82),(R u39 Z1962 39),(R u124 Z2994 124)⟩,⟨⟨Z626,Z4060,Z626,Z626⟩,(R u18 Z1293 18),(R u59 Z2186 59),Z3462⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3764,(R u1 Z90 1),(R u1 Z90 1)⟩,Z796,Z1541,(R (R Z2487 u108 108) u128 128)⟩,⟨⟨(R u39 Z309 39),(R Z3923 u91 91),(R u39 Z309 39),(R u39 Z309 39)⟩,(R u18 Z983 18),(R u34 Z1801 34),Z2778⟩,⟨⟨Z498,Z4005,Z498,Z498⟩,(R u95 Z1160 95),Z2031,(R (R u124 (R Z3119 u123 123) 124) u128 128)⟩,⟨⟨Z656,Z4081,Z656,Z656⟩,(R u82 Z1334 82),Z2276,Z3524⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3814,(R u65 Z129 65),(R u65 Z129 65)⟩,Z820,Z1620,(R u59 Z2602 59)⟩,⟨⟨Z353,(R Z3944 u91 91),Z353,Z353⟩,Z1027,(R u39 Z1866 39),Z2805⟩,⟨⟨Z542,Z4024,Z542,Z542⟩,Z1210,Z2083,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z695,Z4102,Z695,Z695⟩,(R u124 Z1433 124),Z2330,Z3595⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3866,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z890 18),(R u34 (R u1 Z1666 1) 34),Z2679⟩,⟨⟨Z401,Z3963,Z401,Z401⟩,Z1069,(R u34 Z1917 34),(R u59 Z2915 59)⟩,⟨⟨Z594,(R Z4042 u91 91),Z594,Z594⟩,Z1231,(R u34 Z2131 34),Z3352⟩,⟨⟨Z722,Z4130,Z722,Z722⟩,(R u95 Z1476 95),Z2361,Z3639⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3730,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z784,Z4154,Z784,Z784⟩,Z1526,Z2453⟩,⟨⟨Z281,Z3908,Z281,Z281⟩,Z950,(R u39 Z1751 39),(R Z2749 u119 119)⟩,⟨⟨(R u65 Z443 65),Z3985,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1115 82),(R (R (R u39 Z1984 39) u47 47) u55 55),(R u124 Z3004 124)⟩,⟨⟨Z632,Z4065,Z632,Z632⟩,(R u18 Z1303 18),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3467⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3773,(R u1 Z102 1),(R u1 Z102 1)⟩,Z807,Z1547,Z2537⟩,⟨⟨Z317,Z3929,Z317,Z317⟩,(R u82 Z998 82),(R u34 Z1813 34),Z2783⟩,⟨⟨Z513,Z4009,Z513,Z513⟩,Z1184,Z2054,Z3177⟩,⟨⟨Z663,Z4085,Z663,Z663⟩,(R u59 Z1356 59),(R (R Z2299 u47 47) u61 61),Z3539⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3827,(R Z164 u2 2),(R Z164 u2 2)⟩,Z824,(R (R Z1631 u31 31) u64 64),Z2624⟩,⟨⟨Z378,Z3948,Z378,Z378⟩,Z1043,Z1886,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z551,Z4028,Z551,Z551⟩,Z1215,Z2094,Z3319⟩,⟨⟨Z704,Z4117,Z704,Z704⟩,(R u124 Z1439 124),Z2336,Z3613⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3875,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z902 82),(R u98 (R u65 Z1692 65) 98),Z2683⟩,⟨⟨Z405,Z3967,Z405,Z405⟩,Z1075,Z1929,(R u59 Z2928 59)⟩,⟨⟨Z605,(R Z4046 u91 91),Z605,Z605⟩,Z1242,(R u98 Z2148 98),Z3399⟩,⟨⟨(R Z746 u47 47),Z4135,(R Z746 u47 47),(R Z746 u47 47)⟩,(R u95 Z1487 95),Z2365,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3739,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z788,Z4159,Z788,Z788⟩,Z1532,(R (R Z2460 u47 47) u64 64)⟩,⟨⟨Z293,Z3913,Z293,Z293⟩,(R Z965 u91 91),Z1780,Z2753⟩,⟨⟨(R u65 Z450 65),Z3992,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1126,(R u39 Z2016 39),(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z645,Z4070,Z645,Z645⟩,(R u82 Z1319 82),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3493⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3799,(R u65 Z115 65),(R u65 Z115 65)⟩,Z812,(R u127 (R u95 Z1588 95) 127),(R u34 (R u18 Z2557 18) 34)⟩,⟨⟨Z329,Z3934,Z329,Z329⟩,(R u82 Z1008 82),(R u98 Z1829 98),Z2793⟩,⟨⟨Z522,Z4015,Z522,Z522⟩,Z1190,(R Z2058 u103 103),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z667,Z4092,Z667,Z667⟩,Z1394,Z2309,Z3553⟩⟩,⟨⟨⟨Z176,Z3831,Z176,Z176⟩,(R u18 (R u1 Z838 1) 18),(R u95 Z1638 95),(R Z2644 u123 123)⟩,⟨⟨Z386,Z3954,Z386,Z386⟩,Z1052,(R Z1899 u103 103),Z2904⟩,⟨⟨(R Z564 u91 91),Z4033,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1223,Z2106,Z3327⟩,⟨⟨Z714,Z4121,Z714,Z714⟩,Z1453,Z2342,Z3617⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3881,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z909 82),(R u34 (R Z1729 u2 2) 34),Z2696⟩,⟨⟨(R u1 Z414 1),Z3972,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u18 Z1083 18),(R u98 Z1938 98),Z2958⟩,⟨⟨(R Z616 u108 108),Z4051,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1259,(R u98 Z2161 98),Z3434⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z4140,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,Z1501,Z2370,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3759,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z792,Z4166,Z792,Z792⟩,Z1536,(R (R Z2483 u108 108) u111 111)⟩,⟨⟨Z302,Z3918,Z302,Z302⟩,(R u18 Z971 18),(R Z1794 u103 103),Z2762⟩,⟨⟨(R Z483 u2 2),Z3998,(R Z483 u2 2),(R Z483 u2 2)⟩,(R (R Z1154 u31 31) u55 55),Z2025,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z651,Z4074,Z651,Z651⟩,(R u82 Z1328 82),Z2230,Z3500⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3806,(R u65 Z125 65),(R u65 Z125 65)⟩,Z816,(R u127 (R u95 Z1599 95) 127),(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨(R Z349 u103 103),Z3939,(R Z349 u103 103),(R Z349 u103 103)⟩,(R u82 Z1012 82),(R Z1850 u108 108),Z2800⟩,⟨⟨Z530,Z4019,Z530,Z530⟩,Z1197,(R Z2062 u103 103),Z3223⟩,⟨⟨Z679,Z4096,Z679,Z679⟩,Z1406,(R (R Z2325 u111 111) u125 125),Z3582⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3849,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 (R u65 Z864 65) 82),Z1649,Z2653⟩,⟨⟨Z394,Z3958,Z394,Z394⟩,Z1059,Z1905,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z586,(R Z4037 u91 91),Z586,Z586⟩,Z1227,Z2117,Z3337⟩,⟨⟨Z718,Z4126,Z718,Z718⟩,(R (R Z1471 u31 31) u61 61),Z2356,Z3632⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3899,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1735 98),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨(R u1 Z421 1),Z3976,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1094 18),(R u98 Z1948 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z620,Z4056,Z620,Z620⟩,(R Z1282 u91 91),(R u59 Z2173 59),Z3452⟩,⟨⟨(R Z772 u111 111),Z4144,(R Z772 u111 111),(R Z772 u111 111)⟩,Z1506,Z2376,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3706,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z781,Z4151,Z781,Z781⟩,Z1515,Z2381⟩,⟨⟨(R Z270 u2 2),Z3904,(R Z270 u2 2),(R Z270 u2 2)⟩,Z935,(R u98 Z1742 98),Z2736⟩,⟨⟨(R u65 Z437 65),Z3982,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1109 82),(R (R (R u39 Z1979 39) u47 47) u55 55),(R u124 Z2995 124)⟩,⟨⟨Z628,Z4061,Z628,Z628⟩,(R u18 Z1297 18),(R u59 Z2190 59),Z3463⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3765,(R u1 Z92 1),(R u1 Z92 1)⟩,Z797,Z1542,Z2488⟩,⟨⟨(R u39 Z310 39),Z3924,(R u39 Z310 39),(R u39 Z310 39)⟩,(R u18 Z984 18),(R u34 Z1802 34),Z2779⟩,⟨⟨(R Z509 u66 66),Z4006,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u95 Z1166 95),Z2051,(R (R u124 (R (R Z3120 u108 108) u123 123) 124) u128 128)⟩,⟨⟨Z657,Z4082,Z657,Z657⟩,(R u59 Z1345 59),Z2283,Z3525⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3816,(R u65 Z130 65),(R u65 Z130 65)⟩,Z821,(R (R Z1628 u31 31) u64 64),(R u59 Z2603 59)⟩,⟨⟨Z361,Z3945,Z361,Z361⟩,Z1032,(R u39 Z1867 39),Z2859⟩,⟨⟨Z543,Z4025,Z543,Z543⟩,Z1211,Z2088,(R Z3229 u128 128)⟩,⟨⟨Z701,Z4114,Z701,Z701⟩,(R u124 Z1436 124),Z2331,Z3596⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3868,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z894 18),(R u34 (R u1 Z1668 1) 34),Z2680⟩,⟨⟨Z402,(R Z3964 u91 91),Z402,Z402⟩,Z1070,(R u34 Z1918 34),(R u59 Z2916 59)⟩,⟨⟨Z597,(R Z4043 u91 91),Z597,Z597⟩,Z1234,(R u34 Z2132 34),Z3359⟩,⟨⟨Z723,Z4132,Z723,Z723⟩,Z1478,Z2362,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z785,Z4155,Z785,Z785⟩,Z1528,(R (R Z2456 u47 47) u64 64)⟩,⟨⟨Z287,Z3909,Z287,Z287⟩,Z953,(R u39 Z1763 39),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R u65 Z446 65),Z3986,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1119 82),Z2011,(R u124 Z3007 124)⟩,⟨⟨Z633,Z4066,Z633,Z633⟩,(R u18 Z1305 18),(R (R Z2218 u108 108) u111 111),Z3488⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3774,(R u1 Z103 1),(R u1 Z103 1)⟩,Z808,Z1548,Z2538⟩,⟨⟨(R u39 Z318 39),Z3930,(R u39 Z318 39),(R u39 Z318 39)⟩,(R u82 Z999 82),(R u34 Z1814 34),Z2787⟩,⟨⟨Z517,Z4010,Z517,Z517⟩,Z1186,Z2055,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z664,Z4086,Z664,Z664⟩,(R u59 Z1357 59),(R (R Z2300 u47 47) u61 61),Z3540⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3828,(R Z165 u2 2),(R Z165 u2 2)⟩,Z826,(R u95 Z1633 95),Z2630⟩,⟨⟨Z380,Z3950,Z380,Z380⟩,Z1044,Z1887,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z556,Z4029,Z556,Z556⟩,Z1217,Z2096,Z3321⟩,⟨⟨Z706,Z4118,Z706,Z706⟩,(R u124 Z1440 124),Z2338,Z3614⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3877,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z903 82),(R u98 (R u65 Z1694 65) 98),(R u124 Z2690 124)⟩,⟨⟨Z406,Z3968,Z406,Z406⟩,Z1076,(R u98 Z1932 98),Z2946⟩,⟨⟨Z612,(R Z4047 u91 91),Z612,Z612⟩,Z1247,(R u98 Z2151 98),Z3405⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4136,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,Z1490,Z2367,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3741,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z789,Z4161,Z789,Z789⟩,Z1533,(R Z2461 u64 64)⟩,⟨⟨(R Z295 u66 66),Z3914,(R Z295 u66 66),(R Z295 u66 66)⟩,(R Z967 u91 91),Z1781,Z2755⟩,⟨⟨(R u65 Z452 65),Z3995,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1129,(R u39 Z2019 39),(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z646,Z4071,Z646,Z646⟩,(R u82 Z1322 82),(R (R Z2222 u111 111) u123 123),Z3495⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3800,(R u65 Z116 65),(R u65 Z116 65)⟩,Z813,(R u127 (R u95 Z1589 95) 127),(R u34 (R u18 Z2560 18) 34)⟩,⟨⟨Z331,Z3935,Z331,Z331⟩,(R u82 Z1009 82),(R u98 Z1837 98),Z2794⟩,⟨⟨Z524,Z4016,Z524,Z524⟩,Z1191,(R Z2059 u103 103),Z3220⟩,⟨⟨Z668,Z4093,Z668,Z668⟩,Z1395,Z2311,Z3572⟩⟩,⟨⟨⟨Z184,Z3832,Z184,Z184⟩,(R u18 (R u1 Z840 1) 18),(R u95 Z1640 95),(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z388,Z3955,Z388,Z388⟩,Z1053,(R Z1900 u103 103),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z565,(R Z4034 u91 91),Z565,Z565⟩,Z1224,Z2109,Z3328⟩,⟨⟨Z715,Z4123,Z715,Z715⟩,Z1455,Z2343,Z3618⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3895,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z910 82),(R u98 Z1730 98),Z2700⟩,⟨⟨(R u1 Z415 1),Z3973,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u18 Z1087 18),(R u98 Z1942 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R Z617 u108 108),Z4052,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1268,(R u98 Z2163 98),Z3439⟩,⟨⟨(R u95 Z756 95),Z4141,(R u95 Z756 95),(R u95 Z756 95)⟩,Z1502,Z2371,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3761,(R u65 Z32 65),(R u65 Z32 65)⟩,Z793,Z1538,(R (R (R Z2484 u108 108) u111 111) u128 128)⟩,⟨⟨Z305,Z3919,Z305,Z305⟩,(R u18 Z972 18),(R Z1795 u103 103),Z2767⟩,⟨⟨Z486,Z3999,Z486,Z486⟩,(R (R Z1155 u31 31) u55 55),Z2027,(R (R u59 Z3042 59) u60 60)⟩,⟨⟨Z652,Z4075,Z652,Z652⟩,(R u82 Z1329 82),Z2236,Z3505⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3808,(R u65 Z126 65),(R u65 Z126 65)⟩,Z817,(R u95 (R Z1600 u91 91) 95),(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨(R Z350 u103 103),Z3940,(R Z350 u103 103),(R Z350 u103 103)⟩,Z1021,Z1852,Z2801⟩,⟨⟨Z531,Z4020,Z531,Z531⟩,Z1199,Z2063,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z685,Z4097,Z685,Z685⟩,Z1411,(R (R Z2326 u111 111) u125 125),Z3589⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3852,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 (R u65 Z866 65) 82),(R Z1658 u128 128),Z2654⟩,⟨⟨Z395,Z3960,Z395,Z395⟩,Z1063,(R u34 Z1906 34),(R Z2911 u128 128)⟩,⟨⟨Z588,(R Z4039 u91 91),Z588,Z588⟩,Z1228,(R u34 Z2119 34),Z3339⟩,⟨⟨Z719,Z4127,Z719,Z719⟩,(R (R Z1473 u31 31) u61 61),Z2357,Z3633⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3900,(R u65 Z237 65),(R u65 Z237 65)⟩,Z917,(R u98 Z1736 98),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨(R u1 Z424 1),Z3977,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1095 18),(R u98 Z1949 98),Z2965⟩,⟨⟨Z621,Z4057,Z621,Z621⟩,Z1286,(R u59 Z2178 59),Z3456⟩,⟨⟨Z777,Z4145,Z777,Z777⟩,Z1507,Z2377,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3716,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z782,Z4152,Z782,Z782⟩,Z1516,Z2435⟩,⟨⟨Z275,Z3905,Z275,Z275⟩,Z936,(R u98 (R Z1745 u66 66) 98),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R u65 Z440 65),(R Z3983 u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1113 82),(R (R (R u39 Z1982 39) u47 47) u55 55),Z2997⟩,⟨⟨Z630,Z4062,Z630,Z630⟩,(R u18 Z1299 18),(R Z2192 u47 47),Z3464⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3767,(R u1 Z99 1),(R u1 Z99 1)⟩,Z804,Z1545,Z2512⟩,⟨⟨Z314,Z3925,Z314,Z314⟩,(R u18 Z985 18),(R u34 Z1810 34),Z2781⟩,⟨⟨(R Z510 u66 66),Z4007,(R Z510 u66 66),(R Z510 u66 66)⟩,(R Z1178 u119 119),Z2052,(R u124 (R (R Z3121 u108 108) u123 123) 124)⟩,⟨⟨Z658,Z4083,Z658,Z658⟩,(R u59 Z1350 59),Z2285,Z3536⟩⟩,⟨⟨⟨Z139,Z3823,Z139,Z139⟩,Z822,(R (R Z1629 u31 31) u64 64),(R u59 Z2614 59)⟩,⟨⟨Z362,Z3946,Z362,Z362⟩,Z1038,Z1872,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z545,Z4026,Z545,Z545⟩,Z1212,Z2091,Z3317⟩,⟨⟨Z702,Z4115,Z702,Z702⟩,Z1437,Z2332,Z3602⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3873,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 (R Z900 u2 2) 18),(R u34 (R u1 Z1669 1) 34),(R u124 Z2681 124)⟩,⟨⟨Z403,Z3965,Z403,Z403⟩,Z1071,(R u34 Z1922 34),Z2922⟩,⟨⟨Z599,(R Z4044 u91 91),Z599,Z599⟩,Z1235,(R u34 Z2134 34),Z3378⟩,⟨⟨Z724,Z4133,Z724,Z724⟩,(R u95 Z1484 95),Z2363,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z786,Z4157,Z786,Z786⟩,Z1529,(R (R Z2458 u47 47) u64 64)⟩,⟨⟨Z288,Z3911,Z288,Z288⟩,Z962,(R u39 Z1764 39),(R Z2751 u125 125)⟩,⟨⟨(R u65 Z447 65),Z3987,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1120 82),(R u39 Z2013 39),Z3016⟩,⟨⟨Z634,Z4068,Z634,Z634⟩,(R u18 Z1306 18),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3489⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3793,(R u1 Z104 1),(R u1 Z104 1)⟩,Z810,Z1551,Z2539⟩,⟨⟨(R u39 Z320 39),Z3931,(R u39 Z320 39),(R u39 Z320 39)⟩,(R u82 Z1000 82),(R u98 Z1826 98),Z2788⟩,⟨⟨Z518,Z4011,Z518,Z518⟩,Z1187,Z2056,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z665,Z4090,Z665,Z665⟩,(R u59 Z1361 59),(R (R Z2302 u47 47) u61 61),Z3542⟩⟩,⟨⟨⟨Z172,Z3829,Z172,Z172⟩,(R u18 (R u1 Z833 1) 18),(R u95 Z1634 95),(R (R Z2641 u119 119) u123 123)⟩,⟨⟨Z383,Z3951,Z383,Z383⟩,Z1046,Z1888,Z2897⟩,⟨⟨(R Z559 u91 91),Z4030,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1218,Z2102,Z3323⟩,⟨⟨Z712,Z4119,Z712,Z712⟩,(R Z1441 u91 91),Z2339,Z3615⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3878,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z906 82),(R u98 (R u65 Z1695 65) 98),(R u124 Z2691 124)⟩,⟨⟨(R u1 Z408 1),Z3970,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u18 Z1077 18),(R u98 Z1936 98),Z2947⟩,⟨⟨(R Z613 u108 108),(R Z4049 u91 91),(R Z613 u108 108),(R Z613 u108 108)⟩,Z1248,(R u98 Z2152 98),Z3417⟩,⟨⟨(R (R Z748 u31 31) u47 47),Z4137,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,(R Z1498 u125 125),Z2368,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3756,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z790,Z4162,Z790,Z790⟩,Z1534,Z2476⟩,⟨⟨(R Z298 u66 66),Z3915,(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z969 u91 91),Z1782,Z2756⟩,⟨⟨Z455,Z3996,Z455,Z455⟩,(R (R Z1151 u31 31) u55 55),(R u39 Z2020 39),(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨Z648,Z4072,Z648,Z648⟩,(R u82 Z1323 82),Z2224,Z3496⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3801,(R u65 Z117 65),(R u65 Z117 65)⟩,Z814,(R u127 (R u95 Z1594 95) 127),(R u34 (R u18 Z2561 18) 34)⟩,⟨⟨Z332,Z3936,Z332,Z332⟩,(R u82 Z1010 82),(R u98 Z1838 98),Z2795⟩,⟨⟨Z525,(R Z4017 u91 91),Z525,Z525⟩,Z1192,(R Z2060 u103 103),Z3221⟩,⟨⟨Z670,Z4094,Z670,Z670⟩,Z1399,(R (R Z2323 u111 111) u125 125),Z3575⟩⟩,⟨⟨⟨Z185,Z3847,Z185,Z185⟩,(R u82 (R u65 Z859 65) 82),Z1643,(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z389,Z3956,Z389,Z389⟩,Z1057,(R Z1901 u103 103),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z575,(R Z4035 u91 91),Z575,Z575⟩,Z1225,Z2112,Z3333⟩,⟨⟨Z716,Z4124,Z716,Z716⟩,(R (R Z1469 u31 31) u61 61),Z2344,Z3619⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3896,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z912 82),(R u98 Z1731 98),Z2710⟩,⟨⟨(R u1 Z417 1),Z3974,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1088 18),(R u98 Z1943 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z618,Z4054,Z618,Z618⟩,Z1271,(R Z2166 u108 108),Z3445⟩,⟨⟨(R u95 Z762 95),Z4142,(R u95 Z762 95),(R u95 Z762 95)⟩,Z1503,Z2374,Z3682⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3762,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z794,Z1539,(R (R Z2485 u111 111) u128 128)⟩,⟨⟨(R u39 Z307 39),Z3921,(R u39 Z307 39),(R u39 Z307 39)⟩,(R u18 Z974 18),Z1799,Z2768⟩,⟨⟨Z489,Z4000,Z489,Z489⟩,Z1156,Z2028,(R u124 Z3112 124)⟩,⟨⟨Z653,Z4076,Z653,Z653⟩,(R u82 Z1331 82),Z2241,Z3506⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3809,(R u65 Z127 65),(R u65 Z127 65)⟩,Z818,Z1606,(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨(R Z351 u103 103),Z3942,(R Z351 u103 103),(R Z351 u103 103)⟩,Z1023,(R u39 Z1854 39),Z2802⟩,⟨⟨Z536,Z4021,Z536,Z536⟩,Z1200,Z2064,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z692,Z4098,Z692,Z692⟩,(R Z1418 u60 60),(R (R Z2328 u111 111) u125 125),Z3591⟩⟩,⟨⟨⟨Z194,Z3854,Z194,Z194⟩,(R u18 Z886 18),Z1659,(R Z2671 u60 60)⟩,⟨⟨Z398,Z3961,Z398,Z398⟩,Z1064,(R u34 Z1910 34),Z2912⟩,⟨⟨Z592,(R Z4040 u91 91),Z592,Z592⟩,Z1229,(R u34 Z2125 34),Z3341⟩,⟨⟨Z720,Z4128,Z720,Z720⟩,(R u95 Z1474 95),Z2358,Z3635⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3901 u91 91),(R u65 Z238 65),(R u65 Z238 65)⟩,Z922,(R u98 Z1737 98),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨(R u1 Z426 1),Z3978,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1103 82),(R u98 Z1950 98),(R Z2989 u60 60)⟩,⟨⟨Z622,Z4058,Z622,Z622⟩,Z1288,(R u59 Z2180 59),Z3458⟩,⟨⟨Z778,Z4146,Z778,Z778⟩,Z1509,Z2378,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3726,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z783,Z4153,Z783,Z783⟩,Z1525,Z2450⟩,⟨⟨Z276,Z3907,Z276,Z276⟩,Z941,Z1746,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R u65 Z441 65),(R Z3984 u91 91),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1114 82),(R (R (R u39 Z1983 39) u47 47) u55 55),(R u124 Z3003 124)⟩,⟨⟨Z631,Z4064,Z631,Z631⟩,(R u18 Z1302 18),Z2211,Z3465⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3771,(R u1 Z101 1),(R u1 Z101 1)⟩,Z805,Z1546,Z2525⟩,⟨⟨(R u39 Z315 39),Z3927,(R u39 Z315 39),(R u39 Z315 39)⟩,(R u82 Z997 82),(R u34 Z1811 34),Z2782⟩,⟨⟨Z512,Z4008,Z512,Z512⟩,Z1182,Z2053,(R (R u124 (R (R Z3122 u108 108) u123 123) 124) u128 128)⟩,⟨⟨Z659,Z4084,Z659,Z659⟩,(R u59 Z1351 59),(R (R Z2297 u47 47) u61 61),Z3538⟩⟩,⟨⟨⟨Z141,Z3826,Z141,Z141⟩,Z823,(R (R Z1630 u31 31) u64 64),Z2623⟩,⟨⟨Z377,Z3947,Z377,Z377⟩,Z1039,Z1877,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z547,Z4027,Z547,Z547⟩,Z1214,Z2093,Z3318⟩,⟨⟨Z703,Z4116,Z703,Z703⟩,(R u124 Z1438 124),Z2333,Z3604⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3874,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z901 82),(R u98 (R u65 Z1689 65) 98),(R u124 Z2682 124)⟩,⟨⟨Z404,Z3966,Z404,Z404⟩,Z1072,(R u34 Z1923 34),(R u59 Z2927 59)⟩,⟨⟨Z603,(R Z4045 u91 91),Z603,Z603⟩,Z1236,(R u34 Z2137 34),Z3395⟩,⟨⟨Z735,Z4134,Z735,Z735⟩,(R u95 Z1485 95),Z2364,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3738,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z787,Z4158,Z787,Z787⟩,Z1530,(R (R Z2459 u47 47) u64 64)⟩,⟨⟨Z289,Z3912,Z289,Z289⟩,(R Z964 u91 91),Z1770,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R u65 Z449 65),Z3988,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1121 82),(R u39 Z2014 39),(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z639,Z4069,Z639,Z639⟩,(R u82 Z1316 82),(R (R Z2220 u108 108) u123 123),Z3491⟩⟩,⟨⟨⟨Z113,Z3794,Z113,Z113⟩,Z811,(R u127 (R u95 Z1583 95) 127),(R u34 (R u18 Z2551 18) 34)⟩,⟨⟨Z328,Z3933,Z328,Z328⟩,(R u82 Z1007 82),(R u98 Z1828 98),Z2789⟩,⟨⟨Z519,Z4012,Z519,Z519⟩,Z1189,Z2057,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z666,Z4091,Z666,Z666⟩,(R Z1362 u31 31),Z2307,Z3543⟩⟩,⟨⟨⟨Z175,Z3830,Z175,Z175⟩,(R u18 (R u1 Z836 1) 18),(R u95 Z1637 95),(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z385,Z3952,Z385,Z385⟩,Z1048,Z1898,Z2898⟩,⟨⟨(R Z562 u91 91),Z4031,(R Z562 u91 91),(R Z562 u91 91)⟩,Z1222,Z2103,Z3325⟩,⟨⟨Z713,Z4120,Z713,Z713⟩,Z1447,Z2341,Z3616⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3879,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z907 82),(R u34 Z1720 34),(R u124 Z2693 124)⟩,⟨⟨(R u1 Z411 1),Z3971,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1081 18),(R u98 Z1937 98),Z2948⟩,⟨⟨(R Z614 u108 108),Z4050,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1254,(R u98 Z2160 98),Z3424⟩,⟨⟨(R (R Z749 u31 31) u47 47),Z4138,(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,Z1500,Z2369,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3758,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z791,Z4164,Z791,Z791⟩,Z1535,(R (R (R Z2482 u108 108) u111 111) u128 128)⟩,⟨⟨Z300,Z3917,Z300,Z300⟩,Z970,Z1792,Z2761⟩,⟨⟨Z462,Z3997,Z462,Z462⟩,(R (R Z1153 u31 31) u55 55),(R u39 Z2021 39),(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨Z650,Z4073,Z650,Z650⟩,(R u82 Z1325 82),Z2228,Z3498⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3803,(R u65 Z118 65),(R u65 Z118 65)⟩,Z815,(R u127 (R u95 Z1595 95) 127),(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨Z334,Z3937,Z334,Z334⟩,(R u82 Z1011 82),(R u98 Z1841 98),Z2799⟩,⟨⟨Z529,Z4018,Z529,Z529⟩,Z1196,(R Z2061 u103 103),Z3222⟩,⟨⟨Z671,Z4095,Z671,Z671⟩,Z1400,(R Z2324 u111 111),Z3579⟩⟩,⟨⟨⟨Z187,Z3848,Z187,Z187⟩,(R u82 (R u65 Z862 65) 82),Z1644,Z2647⟩,⟨⟨Z392,Z3957,Z392,Z392⟩,Z1058,(R Z1904 u103 103),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z581,(R Z4036 u91 91),Z581,Z581⟩,Z1226,Z2115,Z3335⟩,⟨⟨Z717,Z4125,Z717,Z717⟩,(R (R Z1470 u31 31) u61 61),Z2345,Z3620⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3897,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z914 82),(R u98 Z1732 98),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨(R u1 Z420 1),Z3975,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1089 18),(R u98 Z1944 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z619,Z4055,Z619,Z619⟩,Z1280,Z2170,Z3451⟩,⟨⟨(R u95 Z764 95),Z4143,(R u95 Z764 95),(R u95 Z764 95)⟩,Z1504,Z2375,Z3684⟩⟩⟩,⟨⟨⟨⟨Z88,Z3763,Z88,Z88⟩,Z795,Z1540,(R (R (R Z2486 u108 108) u111 111) u128 128)⟩,⟨⟨Z308,Z3922,Z308,Z308⟩,(R u18 Z981 18),(R u34 Z1800 34),Z2776⟩,⟨⟨Z497,Z4004,Z497,Z497⟩,(R u95 Z1157 95),Z2030,(R (R u124 (R (R Z3118 u108 108) u123 123) 124) u128 128)⟩,⟨⟨Z654,Z4078,Z654,Z654⟩,(R u82 Z1332 82),(R Z2247 u60 60),Z3521⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3813,(R u65 Z128 65),(R u65 Z128 65)⟩,Z819,Z1617,Z2594⟩,⟨⟨(R Z352 u103 103),Z3943,(R Z352 u103 103),(R Z352 u103 103)⟩,Z1025,(R u39 Z1855 39),Z2804⟩,⟨⟨Z539,Z4023,Z539,Z539⟩,Z1202,Z2070,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z694,Z4101,Z694,Z694⟩,Z1432,Z2329,Z3594⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3861,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z887 18),(R u34 (R u1 Z1663 1) 34),(R u124 Z2678 124)⟩,⟨⟨Z400,Z3962,Z400,Z400⟩,Z1065,(R u34 Z1911 34),(R u59 Z2914 59)⟩,⟨⟨Z593,(R Z4041 u91 91),Z593,Z593⟩,Z1230,(R u34 Z2128 34),Z3343⟩,⟨⟨Z721,Z4129,Z721,Z721⟩,(R u95 Z1475 95),Z2359,Z3637⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3902,(R u65 Z239 65),(R u65 Z239 65)⟩,Z924,(R u98 Z1739 98),Z2732⟩,⟨⟨Z429,Z3980,Z429,Z429⟩,(R u82 Z1107 82),Z1955,(R u124 Z2992 124)⟩,⟨⟨Z624,Z4059,Z624,Z624⟩,(R u18 Z1290 18),(R u59 Z2184 59),Z3460⟩,⟨⟨Z779,Z4147,Z779,Z779⟩,Z1510,Z2379,Z3703⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
