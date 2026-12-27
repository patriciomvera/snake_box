import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s2568226 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 3539327) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637749897) (lf 14564270217) (lf 67627683307571)) (node (node (lf 1204243) (lf 827422) (lf 1204243) (lf 1204243)) (lf 91880723694654925561987088) (lf 120410819158163) (lf 1139544861982818492)) (node (node (lf 7969822190145161560200) (lf 12482797626) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11511025036863824265240) (lf 104576584825608357357961242) (lf 3522863)) (node (node (lf 35736342749213) (lf 917600) (lf 35736342749213) (lf 35736342749213)) (lf 139101174472877) (lf 893029) (lf 3490139))) (node (node (node (lf 13355786375) (lf 917520) (lf 13355786375) (lf 13355786375)) (lf 129204227498123) (lf 1679437) (lf 13724904574675183108148)) (node (node (lf 14161240211) (lf 1335374) (lf 14161240211) (lf 14161240211)) (lf 92487031319405306755432466) (lf 14564368595) (lf 3285391)) (node (node (lf 50031738707987) (lf 12885688384) (lf 50031738707987) (lf 50031738707987)) (lf 33539064487979) (lf 68725987057749) (lf 3391803)) (node (node (lf 106113677893785) (lf 16912449638) (lf 106113677893785) (lf 106113677893785)) (lf 11806492703664571351088) (lf 13282128667113555558440) (lf 3359079))) (node (node (node (lf 5033517067) (lf 10201382936) (lf 5033517067) (lf 5033517067)) (lf 7315365933) (lf 43435743043599) (lf 134155989614776)) (node (node (lf 30238650343447) (lf 16912449571) (lf 30238650343447) (lf 30238650343447)) (lf 4094107701) (lf 118761685926086) (lf 3424537)) (node (node (lf 981886983751221386) (lf 16241279043) (lf 981886983751221386) (lf 981886983751221386)) (lf 12685107371) (lf 1135028616763703452) (lf 3227973)) (node (lf 1876137) (lf 1876169) (lf 129207851638955) (lf 3342701))) (node (node (node (lf 25840603750411) (lf 10469818396) (lf 25840603750411) (lf 25840603750411)) (lf 1360113478899417102) (lf 1728595) (lf 68727329366109)) (node (node (lf 118209782145159) (lf 138550143057966) (lf 118209782145159) (lf 118209782145159)) (lf 11437233557518980268054) (lf 119311441666201) (lf 3178789)) (node (node (lf 8117414157133615939724) (lf 128657222615126) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35738221977629) (lf 53332287299617) (lf 3539279)) (node (lf 819750800901554310) (lf 118210990497927) (lf 139104127639757) (lf 3252619)))) (node (node (node (node (lf 1204363) (lf 1335312) (lf 1204363) (lf 1204363)) (lf 58827026571307) (lf 58829174317131) (lf 13651140117478999998514)) (node (node (lf 5570224147) (lf 917534) (lf 5570224147) (lf 5570224147)) (lf 105564995961000) (lf 133605361344659) (lf 210015311839326)) (node (node (lf 32437673631771) (lf 12483035194) (lf 32437673631771) (lf 32437673631771)) (lf 101717107875993) (lf 121510733439131) (lf 3309875)) (node (node (lf 53328528793625) (lf 1876070) (lf 53328528793625) (lf 53328528793625)) (lf 7084401006900703232156) (lf 1941733) (lf 3318163))) (node (node (node (lf 110511187370119) (lf 10200793112) (lf 110511187370119) (lf 110511187370119)) (lf 6862972516324592599178) (lf 6241787981) (lf 16443662517)) (node (node (lf 29139004497941) (lf 14631067738) (lf 29139004497941) (lf 29139004497941)) (lf 133603213631667) (lf 14832836821) (lf 3449251)) (node (node (lf 85232590957988797898440714) (lf 128655746220096) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 67624059232299) (lf 68725987057693) (lf 3244349)) (node (node (lf 417827) (lf 16241279088) (lf 417827) (lf 417827)) (lf 12953559225) (lf 1925227) (lf 3539303))) (node (node (node (lf 11476885643) (lf 138548666662936) (lf 11476885643) (lf 11476885643)) (lf 15906218155) (lf 12322848423038629232654) (lf 8389615675)) (node (node (lf 47830836371475) (lf 105564793733166) (lf 47830836371475) (lf 47830836371475)) (lf 7852236853) (lf 118761685827734) (lf 3277083)) (node (node (lf 51131384569877) (lf 827470) (lf 51131384569877) (lf 51131384569877)) (lf 12550824107) (lf 6510338135) (lf 3162439)) (node (lf 1026919682631073954) (lf 125358554317000) (lf 1062978719843958954) (lf 3457393))) (node (node (node (lf 43432789794823) (lf 138548935098396) (lf 43432789794823) (lf 43432789794823)) (lf 1450033) (lf 63228026200147) (lf 114852675792889672658419772)) (node (node (lf 1253401) (lf 12214452278) (lf 1253401) (lf 1253401)) (lf 1396146124410372118) (lf 977398781112287384) (lf 3309861)) (node (node (lf 18144022454287) (lf 14630518874) (lf 18144022454287) (lf 18144022454287)) (lf 68723839311901) (lf 106390194929471084095471648) (lf 3293523)) (node (lf 7046766631) (lf 5436416071) (lf 1135037413527748780) (lf 3244411)))) (node (node (node (node (lf 1105927) (lf 12885426192) (lf 1105927) (lf 1105927)) (lf 58827026554891) (lf 99739700883462732043010058) (lf 134706483585203)) (node (node (lf 10134659219) (lf 11678277678) (lf 10134659219) (lf 10134659219)) (lf 63225878454323) (lf 1089990970819895442) (lf 8657969249)) (node (node (lf 32437539397643) (lf 128655343566906) (lf 32437539397643) (lf 32437539397643)) (lf 12953526453) (lf 120960977551514) (lf 3424567)) (node (node (lf 35736342732825) (lf 1876080) (lf 35736342732825) (lf 35736342732825)) (lf 1532087) (lf 57731273252903) (lf 3473761))) (node (node (node (lf 1006739467) (lf 102264782405656) (lf 1006739467) (lf 1006739467)) (lf 3288703019) (lf 14832738507) (lf 9298262528114529304756)) (node (node (lf 117108525703317) (lf 835619) (lf 117108525703317) (lf 117108525703317)) (lf 8929061901273753084066) (lf 1761367) (lf 3383707)) (node (node (lf 120407060603019) (lf 639043) (lf 120407060603019) (lf 120407060603019)) (lf 67623924949019) (lf 121510733455517) (lf 3375425)) (node (lf 1466531) (lf 614467) (lf 67627146371115) (lf 3342697))) (node (node (node (lf 95118293049483) (lf 102265050841116) (lf 95118293049483) (lf 95118293049483)) (lf 15906218125) (lf 62127843434569) (lf 8255266907)) (node (node (lf 47832447049751) (lf 119858445107246) (lf 47832447049751) (lf 47832447049751)) (lf 12685090997) (lf 53332287348809) (lf 3490077)) (node (node (lf 103914654638235) (lf 917582) (lf 103914654638235) (lf 103914654638235)) (lf 1548349) (lf 6376087631) (lf 3195211)) (node (lf 56628540153895) (lf 56630687899719) (lf 62129722712109) (lf 3391859))) (node (node (node (lf 81605370723237347941498886) (lf 12214255646) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 62125695688745) (lf 63227757748243) (lf 139104664527037)) (node (node (lf 84122774184073) (lf 12214640694) (lf 84122774184073) (lf 84122774184073)) (lf 1515577) (lf 51133398278171) (lf 3244331)) (node (node (lf 86441664234464075638292494) (lf 128657491050586) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 106115557187741) (lf 106993846205060452603936802) (lf 3424599)) (node (lf 3825541129) (lf 7047094345) (lf 13577380161132188991568) (lf 3416479)))) (node (node (node (node (lf 2617368583) (lf 786448) (lf 2617368583) (lf 2617368583)) (lf 90068884532266470469812234) (lf 120410282221707) (lf 133605831098546)) (node (node (lf 10403111059) (lf 12483584058) (lf 10403111059) (lf 10403111059)) (lf 63225610002451) (lf 6241853525) (lf 3187075)) (node (node (lf 50029859659795) (lf 12885450816) (lf 50029859659795) (lf 50029859659795)) (lf 12953526425) (lf 53332555817045) (lf 3211577)) (node (node (lf 35736342700049) (lf 16913309820) (lf 35736342700049) (lf 35736342700049)) (lf 35738222010417) (lf 1612345298024710182) (lf 3162467))) (node (node (node (lf 2885804043) (lf 119856968712216) (lf 2885804043) (lf 2885804043)) (lf 4094042157) (lf 15906480269) (lf 16376463544)) (node (node (lf 17044108140563) (lf 917539) (lf 17044108140563) (lf 17044108140563)) (lf 1482805) (lf 12617996333166656897094) (lf 3457297)) (node (node (lf 837755303000948874) (lf 1876035) (lf 837755303000948874) (lf 837755303000948874)) (lf 11585104750433446281242) (lf 139103053717661) (lf 3522881)) (node (lf 1417379) (lf 696397) (lf 13355992207350703931434) (lf 3539307))) (node (node (node (lf 17043571204107) (lf 119857237147676) (lf 17043571204107) (lf 17043571204107)) (lf 26941189349391) (lf 62128917192781) (lf 2072701)) (node (node (lf 100615582834823) (lf 11677777966) (lf 100615582834823) (lf 100615582834823)) (lf 31339772796967) (lf 12691760790363645214744) (lf 3440927)) (node (node (lf 121508719730837) (lf 14362083414) (lf 121508719730837) (lf 121508719730837)) (lf 68723839311931) (lf 6375989279) (lf 3408207)) (node (lf 56628540137479) (lf 56630151012359) (lf 62129722466349) (lf 3178869))) (node (node (node (lf 44532435656719) (lf 639006) (lf 44532435656719) (lf 44532435656719)) (lf 62126769446957) (lf 102158438020455122562727954) (lf 139104597409980)) (node (node (lf 7969714099905612644488) (lf 12214730806) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953558553) (lf 67626072694859) (lf 3408175)) (node (node (lf 10551960965571011592206) (lf 827488) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 139100906021021) (lf 133056209641634) (lf 3211609)) (node (lf 12416589993) (lf 14564270279) (lf 1990771) (lf 3408255))))) (node (node (node (node (node (lf 1138823) (lf 10200743952) (lf 1138823) (lf 1138823)) (lf 8560118009301034123400) (lf 15638012041) (lf 63228563054643)) (node (node (lf 1812111379) (lf 1875998) (lf 1812111379) (lf 1812111379)) (lf 106114751783085) (lf 133605361377491) (lf 1056891)) (node (node (lf 1269787) (lf 12482887738) (lf 1269787) (lf 1269787)) (lf 11511056563710483300376) (lf 104576584825608357357895706) (lf 3211569)) (node (node (lf 53328528793629) (lf 16241279072) (lf 53328528793629) (lf 53328528793629)) (lf 139101174472861) (lf 958565) (lf 3539291))) (node (node (node (lf 13355901063) (lf 16241278992) (lf 13355901063) (lf 13355901063)) (lf 129205167055019) (lf 5436448843) (lf 13724936101521842143284)) (node (node (lf 14161436819) (lf 14362001443) (lf 14161436819) (lf 14161436819)) (lf 133602945179827) (lf 14832804051) (lf 3293443)) (node (node (lf 50031738707979) (lf 12885729344) (lf 50031738707979) (lf 50031738707979)) (lf 33539064487963) (lf 53332555767837) (lf 3473723)) (node (node (lf 12886220952) (lf 15704391786) (lf 12886220952) (lf 12886220952)) (lf 11806492703664571351072) (lf 13282160193960214593576) (lf 3424615))) (node (node (node (lf 10403029131) (lf 128653061865496) (lf 10403029131) (lf 10403029131)) (lf 11879686315) (lf 12322848423588720623686) (lf 8389615731)) (node (node (lf 47830836387863) (lf 16912769148) (lf 47830836387863) (lf 47830836387863)) (lf 3825639445) (lf 972895731106496662) (lf 3490073)) (node (node (lf 1286173) (lf 14362001486) (lf 1286173) (lf 1286173)) (lf 103916399648939) (lf 1135028616763637916) (lf 3260741)) (node (lf 1482925) (lf 1745101) (lf 129758144512202) (lf 3285391))) (node (node (node (lf 43432789794827) (lf 128653330300956) (lf 43432789794827) (lf 43432789794827)) (lf 1360113478899384334) (lf 50033618231379) (lf 68727329235005)) (node (node (lf 819738705199775878) (lf 102266795671606) (lf 819738705199775878) (lf 819738705199775878)) (lf 1396146674501828646) (lf 14564384921) (lf 3195173)) (node (node (lf 8117414155484147122316) (lf 14362214486) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 68723839311925) (lf 106390194929471084095537232) (lf 3211601)) (node (lf 1384489) (lf 13423403142) (lf 139104127639725) (lf 3449251)))) (node (node (node (node (lf 1335435) (lf 11677319184) (lf 1335435) (lf 1335435)) (lf 58827831877675) (lf 58829979639883) (lf 13651140116928103333938)) (node (node (lf 3422773267) (lf 16241279006) (lf 3422773267) (lf 3422773267)) (lf 1466419) (lf 1089990970954121427) (lf 8658067569)) (node (node (lf 50029859676187) (lf 12483076154) (lf 50029859676187) (lf 50029859676187)) (lf 12416639145) (lf 120410684874907) (lf 3326259)) (node (node (lf 35736342749201) (lf 15704342629) (lf 35736342749201) (lf 35736342749201)) (lf 1581243) (lf 2007269) (lf 3375457))) (node (node (node (lf 110512261243017) (lf 10200834072) (lf 110512261243017) (lf 110512261243017)) (lf 8633913991695816810658) (lf 7315529805) (lf 139104664576213)) (node (node (lf 46731190542357) (lf 786467) (lf 46731190542357) (lf 46731190542357)) (lf 133602945163411) (lf 16443449557) (lf 3482023)) (node (node (lf 102814874558611) (lf 12885819456) (lf 102814874558611) (lf 102814874558611)) (lf 67624059232283) (lf 105180088500219139439820828) (lf 3277117)) (node (node (lf 811043) (lf 16912449648) (lf 811043) (lf 811043)) (lf 12953559201) (lf 67627280851019) (lf 3178857))) (node (node (node (lf 13624369291) (lf 10469228572) (lf 13624369291) (lf 13624369291)) (lf 11879686285) (lf 53331750412365) (lf 8255332459)) (node (node (lf 47832446984211) (lf 11677491246) (lf 47832446984211) (lf 47832446984211)) (lf 12416622771) (lf 118211594469526) (lf 3293467)) (node (node (lf 85837127663781805736280084) (lf 1876046) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12550824091) (lf 6510338127) (lf 3211591)) (node (lf 1368103) (lf 1630279) (lf 129207784521898) (lf 3482023))) (node (node (node (lf 43433863536647) (lf 286750) (lf 43433863536647) (lf 43433863536647)) (lf 35737416622125) (lf 63227623530515) (lf 114852675792889672658288700)) (node (node (lf 31337759285257) (lf 117659958689846) (lf 31337759285257) (lf 31337759285257)) (lf 12416639155) (lf 1794139) (lf 3326245)) (node (node (lf 18144022421519) (lf 14630559834) (lf 18144022421519) (lf 18144022421519)) (lf 68723570810909) (lf 106390194929471083827036192) (lf 3342675)) (node (lf 3825606697) (lf 5973286983) (lf 70926084186217) (lf 3342715)))) (node (node (node (node (lf 1006706695) (lf 638992) (lf 1006706695) (lf 1006706695)) (lf 58827831861259) (lf 99740291179273090748661770) (lf 134156727894226)) (node (node (lf 10403094675) (lf 12214255651) (lf 10403094675) (lf 10403094675)) (lf 63225475784723) (lf 5973385299) (lf 8657969217)) (node (node (lf 50029725442059) (lf 12483166266) (lf 50029725442059) (lf 50029725442059)) (lf 12416622745) (lf 990912328639266970) (lf 3473719)) (node (node (lf 53328528777241) (lf 16241279077) (lf 53328528777241) (lf 53328528777241)) (lf 1532079) (lf 1612345848116297798) (lf 3490145))) (node (node (node (lf 1812045835) (lf 105563317338136) (lf 1812045835) (lf 1812045835)) (lf 4094009387) (lf 15906480331) (lf 16443580633)) (node (node (lf 954862087250813074) (lf 1335398) (lf 954862087250813074) (lf 954862087250813074)) (lf 8929043885775664726162) (lf 48934106587159) (lf 3293449)) (node (node (lf 120409073885339) (lf 14362001475) (lf 120409073885339) (lf 120409073885339)) (lf 67623924883483) (lf 139103053766861) (lf 3408193)) (node (lf 1859747) (lf 680003) (lf 13355992207901063921738) (lf 3359083))) (node (node (node (lf 112711552966797) (lf 105563585773596) (lf 112711552966797) (lf 112711552966797)) (lf 8707709976289488486540) (lf 62128917192783) (lf 8255266875)) (node (node (lf 47832446984199) (lf 11677728814) (lf 47832446984199) (lf 47832446984199)) (lf 16443187381) (lf 53332287348761) (lf 3522845)) (node (node (lf 103914386186389) (lf 16241279054) (lf 103914386186389) (lf 103914386186389)) (lf 35738222026805) (lf 6376087583) (lf 3244363)) (node (lf 30239724199943) (lf 56629748359175) (lf 68726792478765) (lf 3424627))) (node (node (node (lf 11678113930) (lf 12482723870) (lf 11678113930) (lf 11678113930)) (lf 35737416622097) (lf 63228026183699) (lf 139104664395965)) (node (node (lf 101715094462613) (lf 15369420854) (lf 101715094462613) (lf 101715094462613)) (lf 35737953558581) (lf 67626206978123) (lf 3309867)) (node (node (lf 10551960966121102983190) (lf 14630649946) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 139101174472891) (lf 106994141352965631956762658) (lf 3473751)) (node (lf 7046897705) (lf 7047159881) (lf 13577380161132188991536) (lf 3539325)))) (node (node (node (node (lf 4764852231) (lf 1875984) (lf 4764852231) (lf 4764852231)) (lf 129204361732267) (lf 129207314768011) (lf 2007157)) (node (node (lf 12013723795) (lf 12885426211) (lf 12013723795) (lf 12013723795)) (lf 63225878437907) (lf 7852466261) (lf 3195139)) (node (node (lf 32437673615371) (lf 12885540928) (lf 32437673615371) (lf 32437673615371)) (lf 12416524441) (lf 53332555817037) (lf 3277113)) (node (node (lf 53328528744465) (lf 15704342630) (lf 53328528744465) (lf 53328528744465)) (lf 35738222010401) (lf 1908841) (lf 3228003))) (node (node (node (lf 5033287691) (lf 10201333784) (lf 5033287691) (lf 5033287691)) (lf 3288702989) (lf 44535523139655) (lf 16376332472)) (node (node (lf 30238247673875) (lf 1335408) (lf 30238247673875) (lf 30238247673875)) (lf 3825639475) (lf 12617996333166656897046) (lf 3490065)) (node (node (lf 981870491076804746) (lf 835651) (lf 981870491076804746) (lf 981870491076804746)) (lf 11585104750433446215706) (lf 139103053652125) (lf 3547567)) (node (lf 1482915) (lf 11953940565911115726914) (lf 130307900334283) (lf 3178861))) (node (node (node (lf 25840603766799) (lf 10469769244) (lf 25840603766799) (lf 25840603766799)) (lf 26941189316623) (lf 62128917192777) (lf 68727732019293)) (node (node (lf 118207768879239) (lf 128654538260526) (lf 118207768879239) (lf 118207768879239)) (lf 31339772796951) (lf 14564384981) (lf 3473695)) (node (node (lf 6936696433977169445004) (lf 14362124374) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723570860085) (lf 53332555800657) (lf 3440975)) (node (lf 88858040197222780681601030) (lf 56630687883271) (lf 110016382146554406048989228) (lf 3277173))) (node (node (node (lf 44533509529617) (lf 14362001438) (lf 44533509529617) (lf 44533509529617)) (lf 35737416572945) (lf 120410953392339) (lf 139104597278908)) (node (node (lf 7969822190145161576596) (lf 133053121708086) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 31339772715033) (lf 67626072694811) (lf 3440943)) (node (node (lf 1318945) (lf 1876064) (lf 1318945) (lf 1318945)) (lf 106115557138589) (lf 1876069) (lf 3293529)) (node (lf 11879653513) (lf 15638012103) (lf 64329148555315) (lf 3441023))))) (node (node (node (node (node (lf 1204359) (lf 10469212176) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 1663051) (lf 13651140117479000129618)) (node (node (lf 1812127763) (lf 835614) (lf 1812127763) (lf 1812127763)) (lf 97318457409704) (lf 120410953375891) (lf 1056863)) (node (node (lf 17044376608787) (lf 117660227125306) (lf 17044376608787) (lf 17044376608787)) (lf 12416639157) (lf 104576584825607806998102042) (lf 3162419)) (node (node (lf 18144022437905) (lf 16912449632) (lf 18144022437905) (lf 18144022437905)) (lf 139100905971869) (lf 1876195) (lf 3244381))) (node (node (node (lf 9740205152083657170950) (lf 16912449552) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 129204361715851) (lf 6241755211) (lf 16980549875)) (node (node (lf 7748434236364146507923) (lf 14362632278) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 133603213615283) (lf 16443416787) (lf 3326211)) (node (node (lf 85231410240267290920763402) (lf 15369502784) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 67624059232307) (lf 68725987057741) (lf 3506491)) (node (node (lf 319523) (lf 133056611369066) (lf 319523) (lf 319523)) (lf 11806492703664571285536) (lf 15638012073) (lf 3457383))) (node (node (node (lf 13624254603) (lf 10201464856) (lf 13624254603) (lf 13624254603)) (lf 12684992683) (lf 12322848423588720623630) (lf 8389615723)) (node (node (lf 47832447000599) (lf 100067235512366) (lf 47832447000599) (lf 47832447000599)) (lf 7852204085) (lf 118761685926038) (lf 3522841)) (node (node (lf 33537051025421) (lf 14630469710) (lf 33537051025421) (lf 33537051025421)) (lf 103916399648923) (lf 1135028616360984732) (lf 3293509)) (node (lf 1876141) (lf 1876173) (lf 129758144512170) (lf 3375473))) (node (node (node (lf 43433863536651) (lf 10469900316) (lf 43433863536651) (lf 43433863536651)) (lf 1360112928808026126) (lf 63227757764691) (lf 68726792364093)) (node (node (lf 963853893275631750) (lf 105565330604086) (lf 963853893275631750) (lf 963853893275631750)) (lf 1396146674501828630) (lf 14564368537) (lf 3227941)) (node (node (lf 8117414157133615890572) (lf 133055269191766) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35738221912093) (lf 106389051217826615441096736) (lf 3162451)) (node (lf 3288670247) (lf 14362927238) (lf 130307900154029) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 12214255632) (lf 1335443) (lf 1335443)) (lf 32438747488267) (lf 50033081278475) (lf 134706483716307)) (node (node (lf 5570256915) (lf 16912449566) (lf 5570256915) (lf 5570256915)) (lf 32439284441139) (lf 981902380739747986) (lf 8658067553)) (node (node (lf 32437539397651) (lf 15369453626) (lf 32437539397651) (lf 32437539397651)) (lf 12416639129) (lf 120960977617098) (lf 3359031)) (node (node (lf 53328528793617) (lf 15705350250) (lf 53328528793617) (lf 53328528793617)) (lf 1581239) (lf 57731273482311) (lf 3408225))) (node (node (node (lf 109962438189190) (lf 95667712540696) (lf 109962438189190) (lf 109962438189190)) (lf 8633859947400709554314) (lf 5436448781) (lf 16980549845)) (node (node (lf 86321931657363) (lf 1335392) (lf 86321931657363) (lf 86321931657363)) (lf 133603213598867) (lf 16443482325) (lf 3514795)) (node (node (lf 120407060603027) (lf 133053792796736) (lf 120407060603027) (lf 120407060603027)) (lf 32439015923739) (lf 105181121517887267174711324) (lf 3309885)) (node (node (lf 1368227) (lf 138554706460786) (lf 1368227) (lf 1368227)) (lf 869298094524989600) (lf 59930564976683) (lf 3228009))) (node (node (node (lf 13624500363) (lf 95667980976156) (lf 13624500363) (lf 13624500363)) (lf 15906250925) (lf 62127843434573) (lf 8255332443)) (node (node (lf 30238650327047) (lf 11677581358) (lf 30238650327047) (lf 30238650327047)) (lf 12685058227) (lf 1777753) (lf 3375389)) (node (node (lf 85837127663781805736280076) (lf 835662) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 12550758555) (lf 6510338079) (lf 3375433)) (node (lf 30239724216359) (lf 47834058006599) (lf 1941613) (lf 3506545))) (node (node (node (lf 43433863667727) (lf 1335326) (lf 43433863667727) (lf 43433863667727)) (lf 62125695688749) (lf 63228026216531) (lf 114852675792889672121417788)) (node (node (lf 84628054252200188107210772) (lf 119858981978166) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 101717107957911) (lf 51133398278219) (lf 3309863)) (node (node (lf 17044242358287) (lf 15369715802) (lf 17044242358287) (lf 17044242358287)) (lf 95509714816837451367415836) (lf 1859683) (lf 3359063)) (node (lf 3288670217) (lf 7047028807) (lf 62129722695729) (lf 3375485)))) (node (node (node (node (lf 1543577607) (lf 14362001424) (lf 1543577607) (lf 1543577607)) (lf 90067113590792198824411146) (lf 99740291233316286277107722) (lf 134156727894194)) (node (node (lf 12013707411) (lf 12215148598) (lf 12013707411) (lf 12013707411)) (lf 32439284424723) (lf 6241820755) (lf 8657838145)) (node (node (lf 50031738724379) (lf 133053390143546) (lf 50031738724379) (lf 50031738724379)) (lf 106115288604825) (lf 120410617757850) (lf 3506487)) (node (node (lf 53328528777233) (lf 16242221170) (lf 53328528777233) (lf 53328528777233)) (lf 1499311) (lf 1612345848116297766) (lf 3514795))) (node (node (node (lf 2885787659) (lf 10201186328) (lf 2885787659) (lf 2885787659)) (lf 3020251149) (lf 13758980237) (lf 16443580601)) (node (node (lf 954862087519248530) (lf 15704342563) (lf 954862087519248530) (lf 954862087519248530)) (lf 8929061900174174208146) (lf 48934106488855) (lf 3244303)) (node (node (lf 120409073868947) (lf 14630469699) (lf 120409073868947) (lf 120409073868947)) (lf 11584825526706189451290) (lf 121510733389981) (lf 3473729)) (node (lf 10773348927599370633250) (lf 811075) (lf 13355992207901063921706) (lf 3391851))) (node (node (node (lf 112161729912970) (lf 10469621788) (lf 112161729912970) (lf 112161729912970)) (lf 1433647) (lf 53331750412305) (lf 8255135803)) (node (node (lf 84023517438318590189256710) (lf 11677769774) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 16443220149) (lf 53332287332377) (lf 3359007)) (node (node (lf 121508719763613) (lf 16912449614) (lf 121508719763613) (lf 121508719763613)) (lf 35738222026797) (lf 6376054863) (lf 3342667)) (node (lf 56628540203047) (lf 56630687948871) (lf 68727060930637) (lf 3506547))) (node (node (node (lf 11678113926) (lf 12885426206) (lf 11678113926) (lf 11678113926)) (lf 62126769446959) (lf 102157552558725185994768402) (lf 139104127525053)) (node (node (lf 101715631349911) (lf 12214648886) (lf 101715631349911) (lf 101715631349911)) (lf 31339772813337) (lf 51133398212635) (lf 3326251)) (node (node (lf 10551960966121102983182) (lf 133055537627226) (lf 10551960966121102983182) (lf 10551960966121102983182)) (lf 139100906021045) (lf 106994141370980030466244642) (lf 3490135)) (node (lf 12416524455) (lf 5973286921) (lf 13577380161132188794928) (lf 3359103)))) (node (node (node (node (lf 2617434119) (lf 835600) (lf 2617434119) (lf 2617434119)) (lf 102815948431499) (lf 119860459298954) (lf 68727329415253)) (node (node (lf 14161207443) (lf 12886237248) (lf 14161207443) (lf 14161207443)) (lf 92484965266054652776169490) (lf 5973385237) (lf 3227907)) (node (node (lf 50029859659787) (lf 117660629778496) (lf 50029859659787) (lf 50029859659787)) (lf 7084382990303170461848) (lf 68725987057755) (lf 3309881)) (node (node (lf 53330676293657) (lf 917606) (lf 53330676293657) (lf 53330676293657)) (lf 35738221944865) (lf 62129454243913) (lf 3309923))) (node (node (node (lf 2885902347) (lf 10201374744) (lf 2885902347) (lf 2885902347)) (lf 7315267629) (lf 44535523139599) (lf 134155989614776)) (node (node (lf 47830433718291) (lf 16241279011) (lf 47830433718291) (lf 47830433718291)) (lf 4094074931) (lf 12617996333166656798742) (lf 3522833)) (node (node (lf 981886983818403986) (lf 15704342595) (lf 981886983818403986) (lf 981886983818403986)) (lf 11585104749883086422042) (lf 1135028616763703500) (lf 3178821)) (node (lf 1417385) (lf 1679561) (lf 130307900334251) (lf 3244397))) (node (node (node (lf 43432789811215) (lf 10469810204) (lf 43432789811215) (lf 43432789811215)) (lf 25841409253391) (lf 62128917192721) (lf 68727732019261)) (node (node (lf 118209782161559) (lf 11677859886) (lf 118209782161559) (lf 118209782161559)) (lf 31339772698647) (lf 119311441764505) (lf 3490079)) (node (node (lf 8117288054694580748428) (lf 15369683030) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 68723570860077) (lf 53332555800609) (lf 3457359)) (node (lf 88859811084653856798556166) (lf 98530627489893313900199942) (lf 110016824868412175078228012) (lf 3309941))) (node (node (node (lf 82209907429036952849072140) (lf 14630469662) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 62126769446953) (lf 133605092925651) (lf 139104060407996)) (node (node (lf 7969822186296669536392) (lf 138550679928886) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953542169) (lf 67626072629275) (lf 3457327)) (node (node (lf 18144022470681) (lf 835680) (lf 18144022470681) (lf 18144022470681)) (lf 139101174472885) (lf 827491) (lf 3359067)) (node (lf 15637815465) (lf 13490512009) (lf 64329148424243) (lf 3473791))))) (node (node (node (node (node (lf 1335431) (lf 245776) (lf 1335431) (lf 1335431)) (lf 32438747504683) (lf 50033081294923) (lf 13651140117479000129586)) (node (node (lf 3422740499) (lf 15704342558) (lf 3422740499) (lf 3422740499)) (lf 105564995961004) (lf 133605092909203) (lf 1007711)) (node (node (lf 17044376608779) (lf 119859250413626) (lf 17044376608779) (lf 17044376608779)) (lf 12953526455) (lf 121510733439179) (lf 3277107)) (node (node (lf 35736342749209) (lf 835685) (lf 35736342749209) (lf 35736342749209)) (lf 139100905906333) (lf 1908965) (lf 3342685))) (node (node (node (lf 92919001325703) (lf 85772107743256) (lf 92919001325703) (lf 92919001325703)) (lf 129205167022219) (lf 7315497035) (lf 16443662549)) (node (node (lf 15944596496403) (lf 14630469667) (lf 15944596496403) (lf 15944596496403)) (lf 102816619585683) (lf 14295916693) (lf 3350935)) (node (node (lf 85232590831888008332066826) (lf 12885737536) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 33539064422427) (lf 53332555702301) (lf 3522875)) (node (node (lf 352291) (lf 138554169589866) (lf 352291) (lf 352291)) (lf 11806492703664302850080) (lf 128108407095464) (lf 3506535))) (node (node (node (lf 10403045515) (lf 133051108442136) (lf 10403045515) (lf 10403045515)) (lf 11611234445) (lf 12322848423588720590862) (lf 8389615707)) (node (node (lf 30238650327059) (lf 102266258800686) (lf 30238650327059) (lf 30238650327059)) (lf 4094074901) (lf 972895731106496662) (lf 3244315)) (node (node (lf 51129237069837) (lf 786510) (lf 51129237069837) (lf 51129237069837)) (lf 103916399583387) (lf 6510338139) (lf 3342661)) (node (lf 1876149) (lf 1876181) (lf 129758144315562) (lf 3408241))) (node (node (node (lf 25840603750407) (lf 133051376877596) (lf 25840603750407) (lf 25840603750407)) (lf 792729753094504590) (lf 47834460741651) (lf 114852675792889672658419804)) (node (node (lf 963870385950048390) (lf 12214362166) (lf 963870385950048390) (lf 963870385950048390)) (lf 1396146674501730326) (lf 14564270233) (lf 3260709)) (node (node (lf 18144022454295) (lf 138552827412566) (lf 18144022454295) (lf 18144022454295)) (lf 68723839311917) (lf 106390194929471084095537184) (lf 3277139)) (node (lf 3825541159) (lf 1646665) (lf 1067481769849749676) (lf 3219847)))) (node (node (node (node (lf 89070240874630) (lf 12482723856) (lf 89070240874630) (lf 89070240874630)) (lf 58827831894059) (lf 58829174300683) (lf 134706483716275)) (node (node (lf 5570453523) (lf 11677319203) (lf 5570453523) (lf 5570453523)) (lf 63225610018867) (lf 1089988771796639890) (lf 8658067521)) (node (node (lf 50029725442067) (lf 12483084346) (lf 50029725442067) (lf 50029725442067)) (lf 106115288703129) (lf 120960977617050) (lf 3408183)) (node (node (lf 53330676293663) (lf 917605) (lf 53330676293663) (lf 53330676293663)) (lf 1581231) (lf 57731273482279) (lf 3440993))) (node (node (node (lf 1138699) (lf 100065759117336) (lf 1138699) (lf 1138699)) (lf 1417261) (lf 7315628109) (lf 16980549813)) (node (node (lf 99516339658901) (lf 1876003) (lf 99516339658901) (lf 99516339658901)) (lf 6863008549520194945170) (lf 9003002018649834406036) (lf 3547567)) (node (node (lf 102814874558603) (lf 138551351017536) (lf 102814874558603) (lf 102814874558603)) (lf 67623924949035) (lf 139103053766869) (lf 3350935)) (node (lf 1400995) (lf 581699) (lf 67627146567755) (lf 3309929))) (node (node (node (lf 7453250302387237781643) (lf 100066027552796) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15906349229) (lf 53331750412361) (lf 8255332411)) (node (node (lf 47830836371463) (lf 117659421818926) (lf 47830836371463) (lf 47830836371463)) (lf 16443154611) (lf 53332287348821) (lf 3391773)) (node (node (lf 88521223397525) (lf 15704342606) (lf 88521223397525) (lf 88521223397525)) (lf 846779546229620890) (lf 6376087639) (lf 3162443)) (node (lf 56628003282983) (lf 56630151028807) (lf 68727060930667) (lf 3539313))) (node (node (node (lf 81604190059559036492267526) (lf 11677319198) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 35737416622121) (lf 50033618214931) (lf 139104664527069)) (node (node (lf 84628054252200188107210760) (lf 12214599734) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 828762948696850582) (lf 67626206978131) (lf 3162411)) (node (node (lf 52228882915351) (lf 14630568026) (lf 52228882915351) (lf 52228882915351)) (lf 95509714830349899516968988) (lf 63229100089443) (lf 3408215)) (node (lf 7046832169) (lf 5973352521) (lf 62129722499121) (lf 3391869)))) (node (node (node (node (lf 1543626759) (lf 14630469648) (lf 1543626759) (lf 1543626759)) (lf 90068884478223274941366282) (lf 129207314784459) (lf 134156727763122)) (node (node (lf 14161191059) (lf 12482723875) (lf 14161191059) (lf 14161191059)) (lf 63225878470707) (lf 7852433491) (lf 3162371)) (node (node (lf 32437673615379) (lf 138550948364346) (lf 32437673615379) (lf 32437673615379)) (lf 12953526441) (lf 1810525) (lf 3522871)) (node (node (lf 53330676293661) (lf 16912449637) (lf 53330676293661) (lf 53330676293661)) (lf 1581121) (lf 1612345848116068390) (lf 3539297))) (node (node (node (lf 1812062219) (lf 117657945423896) (lf 1812062219) (lf 1812062219)) (lf 7315234859) (lf 15906611405) (lf 16376463576)) (node (node (lf 1237015) (lf 15704809578) (lf 1237015) (lf 1237015)) (lf 8929061901273685835922) (lf 47834326425623) (lf 3293455)) (node (node (lf 120409073868939) (lf 786499) (lf 120409073868939) (lf 120409073868939)) (lf 11585104750433446281258) (lf 139103053766813) (lf 3506497)) (node (lf 1384611) (lf 630857) (lf 13355992207901063725098) (lf 3457387))) (node (node (node (lf 1171471) (lf 117658213859356) (lf 1171471) (lf 1171471)) (lf 26941189349415) (lf 62127843434513) (lf 114248065300118170422165562)) (node (node (lf 118207768879251) (lf 15369355310) (lf 118207768879251) (lf 118207768879251)) (lf 1499191) (lf 53332287234073) (lf 3408159)) (node (node (lf 103914386137229) (lf 119861129461846) (lf 103914386137229) (lf 103914386137229)) (lf 35738222026781) (lf 6376054815) (lf 3359055)) (node (lf 56628003266567) (lf 47834057990151) (lf 68727060930605) (lf 3539315))) (node (node (node (lf 26940249612303) (lf 548894) (lf 26940249612303) (lf 26940249612303)) (lf 62125695688721) (lf 102158438002440724053245970) (lf 139104597410012)) (node (node (lf 6789122479188201341064) (lf 128655075131446) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35737953558569) (lf 67626206978075) (lf 3359023)) (node (node (lf 10551960966121102950414) (lf 138553095848026) (lf 10551960966121102950414) (lf 10551960966121102950414)) (lf 139100906021037) (lf 128658163130530) (lf 3539287)) (node (lf 15637749927) (lf 99135754527527676485877768) (lf 13577380161131920359472) (lf 3383707)))) (node (node (node (node (lf 4764917767) (lf 15704342544) (lf 4764917767) (lf 4764917767)) (lf 129205167038635) (lf 128656552321162) (lf 68727329415221)) (node (node (lf 12013756563) (lf 639011) (lf 12013756563) (lf 12013756563)) (lf 92487031301390908245950482) (lf 7852499029) (lf 3260675)) (node (node (lf 50031738740763) (lf 119859653066816) (lf 50031738740763) (lf 50031738740763)) (lf 1531963) (lf 53332555816989) (lf 3359035)) (node (node (lf 53330676293649) (lf 16241279078) (lf 53330676293649) (lf 53330676293649)) (lf 35737953509409) (lf 62129454243881) (lf 3342691))) (node (node (node (lf 5033385995) (lf 15369175064) (lf 5033385995) (lf 5033385995)) (lf 4094009357) (lf 44535523106831) (lf 15571026104)) (node (node (lf 17044108140551) (lf 16241680498) (lf 17044108140551) (lf 17044108140551)) (lf 7852171315) (lf 12617996332616565440534) (lf 3162391)) (node (node (lf 981886983818403978) (lf 917571) (lf 981886983818403978) (lf 981886983818403978)) (lf 12685107379) (lf 995415378645057692) (lf 3195205)) (node (lf 1482921) (lf 1745097) (lf 130307900137643) (lf 3309933))) (node (node (node (lf 43433863553039) (lf 15369207836) (lf 43433863553039) (lf 43433863553039)) (lf 1360113478899417126) (lf 101553901283135817486237712) (lf 68727731888189)) (node (node (lf 118209782145171) (lf 133052584837166) (lf 118209782145171) (lf 118209782145171)) (lf 30239992635415) (lf 14564384969) (lf 3522847)) (node (node (lf 8117414157133615939732) (lf 14362132566) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570860061) (lf 53332555735073) (lf 3490127)) (node (lf 819747502366670982) (lf 98531217785703672605851654) (lf 110016824881924623227781164) (lf 3342709))) (node (node (node (lf 82209907429036952849072136) (lf 786462) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 62126769446929) (lf 133605361361107) (lf 1139544861982818492)) (node (node (lf 7969822190145161576584) (lf 105565599039546) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35737953443865) (lf 104576584825608357357961290) (lf 3506479)) (node (node (lf 18144022470673) (lf 15704342624) (lf 18144022470673) (lf 18144022470673)) (lf 106115557073053) (lf 860261) (lf 3391835)) (node (lf 15637881001) (lf 15638143177) (lf 67627683438643) (lf 3506559))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26be40c827711a5 0x23224d8c5810bb9 0x20424d9c27704fe 0x26ce4d9880b04ea) (w 0x26d6229854b0885 0x26de1d783b50b25 0x26e60d281ab0b29 0x1e824ddc05b04c1)) (q (w 0x26fe39889bd8fee 0x1cc44e0c7f70da9 0x1bea4e2c1731387 0x27263d189c78fc6) (w 0x1ce24e5c7f70e61 0x1f8c36c47398d5e 0x1ab439b49cd8f46 0xf224e7c6dd074e))) (q (q (w 0x1fdc37b49d189c2 0x27563f1878e93a7 0x275e0c7854d0ad5 0x27664b7811f121d) (w 0x5dc4edc9c10f15 0x1ac43fa868893bb 0x277e3fb878a8d63 0x27863c587f70fe9)) (q (w 0x27962b589e38d12 0x201a38fc7f70e3d 0x1e924f3c88908ba 0x27ae2cc89e98d56) (w 0x1f1237bc9cb0ded 0x27be3fa89ed8fee 0x1b7a4f8c4fb0d11 0x1f843de49f38d5e)))) (q (q (q (w 0x17761dd85dd0e82 0x1f3435dc7950d75 0x27de0ea825e93eb 0x21924fcc275074d) (w 0x1a224fdc9730a3e 0x1abc40049fd8ffe 0x1b6a4ffc6df0d12 0x2192500c6fd0f96)) (q (w 0x36c2644a0386ae 0x19443298906940b 0x151c2a48956940f 0x25642a789689413) (w 0x47c0ba4a099412 0x283610782609417 0x283e0c7818b1031 0x28460d882ad001d))) (q (q (w 0xa7c37087e50e09 0xd641d04705836a 0x27b64f687a09427 0x99450aca0102e9) (w 0x6240608176942f 0x286e16582ae9433 0x287612282490cf1 0x18fa50fc38302c1)) (q (w 0x189430b4a2189c6 0xe944e181769447 0x24bc1b88916944b 0xe0c1bc88fe944f) (w 0xe3c4374a27944e 0xc2618480f69453 0x1cdc515c7950f25 0x1d72517c569145b))))) (q (q (q (q (w 0x1e543af4a318f96 0x1c42519c6ff0ebf 0x276c2b44a358d52 0x5c62a68171146f) (w 0x28e63f787f10e65 0x28ee0968131001d 0x1e2c3bec7f70ef9 0x241c3238916947b)) (q (w 0x29063568724947f 0x1b5c390c7f10e41 0x290652087809487 0x291647f86951211) (w 0x241a523c68f1309 0x3a524c8991476 0x4ac09788a99152 0x3a524ca490266))) (q (q (w 0x22740074a4b9186 0x22b6456800e913b 0x1d1a44cc899001d 0x293637583bb0d4e) (w 0x2742527c7fb0d11 0x120c26044dd89ba 0x294635586fc93a3 0x2562529c73504c6)) (q (w 0x4f252ac54b0aaa 0x250a09ec13f0012 0x4fe52a88790aae 0x1cc452ac7f70e19) (w 0xce252cc2e714af 0x1ab438a4a5b8516 0x297e36e82e714bb 0x29862c4858b0ced)))) (q (q (q (w 0x1b64531c7e30ee1 0x1db2533c4bd14cb 0x28d436c4a698fee 0x1b7452e82e894d7) (w 0x225644a800e94bb 0x1a2437e87cb0ff9 0x1c02536c2630dfb 0x14cc1e447018d5e)) (q (w 0x29c6534878a94df 0x1b72539c7f10fdd 0x138c31d46dd8d5a 0x1c643f386e294eb) (w 0x1e4c2b44a77836a 0x1a8438346ad8d5a 0x722350c6e70542 0xeea452c95d114a))) (q (q (w 0x162c33c4a798e7a 0x230c0e44a7b8b12 0x1a9c37548c39332 0xb0c3a386a7836a) (w 0x27428742c38776 0x29f6312863a8dd7 0x29fe2c2858b0c29 0xe92540c9d30f15)) (q (w 0x12142624a83945a 0x2a1e11185c6950b 0xba419c87210e1d 0x2a2e31286149513) (w 0x15a2546ca530749 0x1fdc3ab4a8f8a92 0x1dfa549c78b1523 0x1dbe3b78a958fe2)))))) (q (q (q (q (q (w 0x18da54bc7a30b2d 0x28c436d4a998c4a 0x1aa63548a969537 0x1c4254bc9e90ee5) (w 0x299c0bb4711938e 0x244432a8970938f 0x15644374a07940e 0xd5c4344a9d919a)) (q (w 0x272c3fa4a9f86b2 0x21824e5c689074a 0x2452550c90f06ae 0x5da551c86706ae) (w 0x224400749cf939e 0x2286450800e954b 0x25fa553c56f110d 0x162c3094aa98ade))) (q (q (w 0x28040bb4aab8b0a 0x1e543ff4aad84c6 0x2ac64ff8176955f 0x2ace2c3858b0c71) (w 0x171a55ac6ab0f91 0x1eca55bc245049e 0x9cc1d347b38fee 0x1f4e3f187d29573)) (q (w 0xe8a55dc47b0985 0x7544b74abd9472 0x13742614abf91da 0x1c4638882649583) (w 0x1b84561c7e50d2d 0x844562c1b50002 0x152c43c4ac78412 0x1fc43e84ac98a9a)))) (q (q (q (w 0x2b3610782649597 0xe92200c4010059 0x2567c2610dee 0x1be234bc6990d2e) (w 0x1abc39346998fe2 0x1c9e0ea85988d5f 0x15e60d985850af1 0x1c4a568c71f0fd9)) (q (w 0x12c2e54ad38d56 0x163c1714ad58092 0x21fc2ac894695af 0x1aae355873495b3) (w 0x19da564cac915b1 0x1aac3e44ad98c36 0x1f262978a6e8d57 0x121428a4a6f8a1a))) (q (q (w 0x295c1724adb826a 0x130a56fc3a315bb 0x1f42261c4dd01ae 0x173456c46998d32) (w 0x16c40c47d18c0a 0x4d42874ad990fe 0x1ede3e587b695c3 0x2b8e33e82d50ced)) (q (w 0xce2569cad30f49 0x1fc43da4ae5852e 0x19f2573c70f0f6b 0x1abc19b4ae98b9a) (w 0x1d963f2876495d7 0x1f943a74aed8e7a 0x2bbe13485f48e9f 0x2bc646e82731041))))) (q (q (q (q (w 0x2bc2579c25504ea 0x173c3364af19366 0x2bde241851495eb 0x1e8a57cc5cf0be9) (w 0x12a41e44afb8fc6 0x2bfe30d863695fb 0x107a580c433083d 0xb4c3184b038096)) (q (w 0xe22582c6370c7e 0x6f41434b07859a 0x15bc49442878512 0x1f442d94289924e) (w 0x165c56982e68fa3 0x2c262cd8afe95a7 0x169a585c2cb0639 0x2c3631b863b03fe))) (q (q (w 0x1cf2587ca3505c9 0x2b0e1dd80011586 0x2c4614682951589 0x2c4e028837f02b5) (w 0x18e20dbc1b7001d 0x29340da4b158b36 0x23342aa88ce949b 0x2c663578338962f)) (q (w 0x2c6e467854f11a1 0x2c7646282f91059 0x24ba2bbc5850aed 0x159a58fc68d0d2a) (w 0xf0c2a14a839506 0x11742b545418a82 0x2c863ca87cc8a87 0x1442591c4830989)))) (q (q (q (w 0x2812592c533082e 0x12b43094a0589ba 0x2ca63418ade964f 0x1a1c34184d30acd) (w 0x169426f86369657 0x18dc0ff863a965b 0x132c1fc84c4965f 0x2cce02d880c9663)) (q (w 0x6d259ac67b11c1 0x299425d46a18d42 0x143a59bc68702e6 0x5ca59cc5150862) (w 0xcea59dc5570186 0x1fc436b4b3d86be 0x2d0634a8980967f 0x1fe25a1c9e30acd))) (q (q (w 0x1a2427f8b45952a 0x151c346851d168f 0x101c2068ac29693 0x2d3612786769697) (w 0x2c0e2878b030a19 0x29ae1728a6b02ed 0x182a5a7c6930d11 0x16ca5a8c5b9065a)) (q (w 0x15aa5a9c6450b9e 0x5ca5aac4bd14e2 0x2cfc3bf4b57823e 0x47c2818b570eff) (w 0x11bc2318ac2967f 0x164c2cf81da96b3 0x276c2b54b5b8b32 0x2d7602e845502ea))))))) (q (q (q (q (q (q (w 0x299a5afc10902e5 0x2d8659d80c309a6 0x2d8e1e4847b0839 0x2d96323851d0a05) (w 0x2d9e2808a3d0acd 0x104c352872f0ea9 0x17842e144138002 0x2c86590879296d3)) (q (w 0x17c25b5c2a90c29 0x110a5b6c59d08b6 0x159a5b7c56b1526 0x12ea4eac77113aa) (w 0x1b7c3b6817313e2 0x1e5439d87f70ffe 0x3443c987970f16 0x27c634888dc8fff))) (q (q (w 0x5ca5b8c4530be1 0x2372533c0d114ce 0x2dd62b58b7388a6 0x1a243fa87f70f16) (w 0x2de60c1884c96ef 0x2dee3ce85750b25 0x20b24f8c9f111a5 0x189c3094b7d8312)) (q (w 0x1dd25c0c5bb16ff 0x12f4557c689155e 0x19544ff8b569707 0x2dde32a8b76970b) (w 0x131a5c3c7f90d11 0x14a45a14b8987c6 0x21bc5c288c69717 0x2e3e1bc884c971b)))) (q (q (q (w 0x2e4628e851f11c2 0x2d0a59ac51d166a 0x145c59a4b938a3a 0x1ffe3ff8566966b) (w 0x1a243f787f10ff1 0x1d1c1dd4b958cce 0x4cc5bc81728e8f 0x1fb43344b798206)) (q (w 0x2e660de85a6972f 0x21bc2a981891719 0x2e4e3238b92971b 0x19b2386c9df0e19) (w 0x2cd43ff4b9b9472 0x3144378b8d0312 0x2e7626d84c08fff 0x1ffc41684e51619))) (q (q (w 0x133458647ff91ae 0x1ffe46b87ff173f 0x2e86062819d16a9 0x231431385510ffd) (w 0x624272882c9747 0x235c4378b77161a 0x18f25bbc8c70aa2 0x2e6618685e91732)) (q (w 0x2dde46b8b9f16ed 0x234c3138ba30552 0x164a5d1c6270c2e 0x1dd24f6c5f113da) (w 0x3445c147758f2a 0x2e9635788009707 0x233a5d3c689067a 0x23341f18b9d1746))))) (q (q (q (q (w 0xf8c2604b9d91a2 0xce4568866c9747 0x4dc463864906be 0x40c145809f001e) (w 0x185c4488a3b109a 0x145c29784ad11c2 0x17345ce85150a1a 0x1cec38b435f9702)) (q (w 0x1a2417288010e2f 0x130401184c49477 0x2332568c4db0047 0x185c15488d316ee) (w 0x21ba5bbc8d10c4e 0x191c46683d51706 0x233c58d8b77118a 0x23641af88d115a2))) (q (q (w 0x1ffe3ff88c496ef 0x189c4168b990c4e 0x19641e188d709a6 0x13341af8ad1119e) (w 0x2b4458d8b7711a6 0x234a5bbc8d106be 0x30c5c647ff8ffe 0x2c34272882d10de)) (q (w 0x234c3ff82a911ae 0x18ac56888cf0c2e 0x23845688b1b06be 0xd7e468835f16ee) (w 0x21ba3ffc8d71619 0x2314568c2e501a2 0x12a425687fe96ef 0xd7e5c0835f0a1a)))) (q (q (q (w 0x1ffe2f88b210ac5 0x234a5c0c71705d1 0x27c41af4b8d8d22 0x2e66266863e86bf) (w 0x114c2f885630b36 0x2d3c4648317119a 0x2e760118ba2969f 0x23342298563099a)) (q (w 0x1de03b880a9747 0x114c22385690bea 0x2e8c46788cd07aa 0x1fc43c687590f8e) (w 0x184c30d86670fde 0x1d6646c88e10d16 0x158a514ca291191 0x1fd43fb878b173e))) (q (q (w 0x237434588d70d12 0x23744668453173f 0x14742a386470c1e 0x185c30d8b949747) (w 0x1a2c2e687591746 0x14742a3864711ba 0xd7c1e485e111c2 0x114c2fa475991ae)) (q (w 0x1d663ac88d29747 0x10cc3ac850d11a1 0x235c1af83c9086e 0x1e343e38b4e86bf) (w 0x7243f787f10ff2 0x224430d86290cce 0x114c5cf869111ae 0x1d6646e85cd119a)))))) (q (q (q (q (q (w 0x15a43c6c18f10dd 0x1fe6186882c8fdf 0x2384323851d0eb1 0x2d3e2a385e10bca) (w 0xf2425084a51619 0x234c1af88d7169e 0x2d263238b48969f 0x15ac2fa8077088d)) (q (w 0x1f8c3c587c50eb6 0x12e43b687710fee 0x1d6203bc4530a92 0x8a4099884d0a52) (w 0x224430685cb0092 0x179421b85110a92 0xf242f088e10866 0x120c46788d708fe))) (q (q (w 0x234c1af8b4f11a2 0x1d6606881728bcb 0x1dc26685e51619 0x238434688cd07aa) (w 0x233c46c88dd0bc2 0x173423088d30906 0x2d3c468847f0792 0x2d6a2f2c8d706be)) (q (w 0x1cec3d386df0eb2 0x15a43c987970f2a 0x213400885290306 0x4dc099800f10de) (w 0x15d42f28649118e 0x1d143c4879d0dda 0x1dc26884cf0776 0x232c466845307aa)))) (q (q (q (w 0x17e446a8891111e 0x122423085cd0b52 0x120c467854911b2 0x144408188dd0842) (w 0x238434684370866 0x234423f83c90bc2 0x234c46b835f169e 0x1de4f786888023)) (q (w 0xeec3cc87e50e79 0x1e3c53184ba86bf 0x18a415186148bcb 0x1b7e3fc88c48547) (w 0x158a39ec7410775 0x1474323874193c6 0x19da3fcc4530a8e 0x2df443749e38c4a))) (q (q (w 0x224400780d713df 0x23743fc88cc9123 0x2d0a3fccb9d099a 0x213446381930caa) (w 0x185c28b853b067e 0x238431289e30cf2 0x1334271882d0ff2 0xf240088547173a)) (q (w 0x192459e47f991ae 0x171c102834d118e 0x158c3c987950e4a 0x2a745ce8453099a) (w 0x1f2442688e1119a 0x40c28685170a6a 0x1fe44688b39082e 0x237446b83c90022))))) (q (q (q (q (w 0x47c19e47f991a6 0x2d2c06584be967b 0x15d42cc81d916b2 0xeec3a287890f3a) (w 0x26d426884cf081a 0x1dc43d1875d0ac6 0x1fdc3f187cb0f16 0x15243fa87fb0ffa)) (q (w 0x1a245a7c45307aa 0x235444788cb119a 0x235c1e484210b52 0x152446288d911ba) (w 0x2df6323851d119e 0x1e2c547818310dd 0x2a3a5cfc7f50fee 0x2de40c186d513be))) (q (q (w 0x1924463886f01a2 0x23342298b9f0d12 0x143428b8535109a 0x2df44688b39082e) (w 0x237446b83c90a92 0x17e446988c5119e 0x1b5646e8b8d0ff2 0x1db44da84f90971)) (q (w 0x158c3c587f70eae 0x2d3c1ea84530d12 0x234458d88d3119a 0x2c3428b87c9099a) (w 0x1b54470862513c6 0x235444788cb118a 0xf2421085a90bf2 0x2e343fc88cf11ae)))) (q (q (q (w 0x13e646c801111ba 0x15d45ad80190b31 0x1d143c4879d0dda 0x111c26884cf0776) (w 0x1e2c3d1875d0ac6 0x1ff43fb87e30f96 0x223c46587f50ff6 0x114c1ea854911aa)) (q (w 0x16743c48b7a8dab 0x5c0008b590d46 0x12e425e840d08de 0x1d5c3b689b5088e) (w 0x1e2c3ca87f70f4e 0xf542a485630f26 0x7dc2d3475788a6 0x233436a868883ef))) (q (q (w 0x2e3421085a90bf2 0x152416b88d911ba 0x1d76323851d119e 0xe443448649118d) (w 0x143428b88cd0daa 0x15243ae88d1082e 0xf2421085a90bf2 0x2e343fc88cf11ae)) (q (w 0x13e416b88d911ba 0x1b5630d866a89f3 0x233227cc4f911a5 0x133446888d30eae) (w 0x278c58685170f92 0x232c27c88e10c4a 0x16a42fc88d5111e 0x235c1e4842111b2)))))))) (q (q (q (q (q (q (q (w 0x23745c687f9119e 0x15b42c944f98022 0x1d7608f85028eaf 0x1db625e8a710ac5) (w 0x14323a2c7450775 0x154c3444793882e 0x15b430947a38c8e 0x1fde11e85dc8feb)) (q (w 0x2d0c0c4819d1451 0x28a654985688ff3 0x231a538c05d088a 0x2a3e08f810b171e) (w 0x2e72576caed0775 0x14743fc4b4f89b6 0x278c41688e10c8e 0x2c3426684a909ca))) (q (q (w 0x2c6c31388d713e2 0x1e023fcc01109d6 0x1fe446947818f2a 0x14523fcc4f9169e) (w 0x30c4374b1b826e 0x1fec3f18771097a 0xd2c46386490d12 0x12a4272850f105a)) (q (w 0x1c4c568434b899a 0x164c46287a50f96 0x18ec2cd82f105d6 0xd2e145834b0c6e) (w 0x234a3b8c52f13c5 0xf5458b834b0d1a 0x23645a788cf119a 0x1e965d286888697)))) (q (q (q (w 0x23443b8834b11c1 0x15b430b80110ff2 0xd2e27c86270c26 0x232227cc1891685) (w 0x34417247718702 0x1fee085886e8ff3 0x17142e1804d0839 0x1e963d2833895a3)) (q (w 0x15a23d0c9df0f41 0x1e8e28e87a313c2 0x277e3448b450a01 0x26d24f0c3d50885) (w 0x1740ba4b1787aa 0x2d6617c83a6968b 0x15da5adc3070c75 0x6c415a45778366))) (q (q (w 0x7860d681e0856b 0xaca318c58b0c61 0x6bc11442b38362 0x8ae0d7822a8453) (w 0x77a116c1af0459 0x6c415b41ad835a 0xac60d882b083bf 0x179a157c1b1055d)) (q (w 0x161c2d342b78b12 0x179e2c485e88b4f 0x2bc22f4c1b11435 0x1a4c5a04a1b872e) (w 0x85e0d3821695e3 0x10524ebc69513ad 0xec420844158762 0x8660d382188823))))) (q (q (q (q (w 0x168a2d0c57f0b41 0x160c31145a38afe 0x18862c186208c47 0xa7a150c1a90541) (w 0x6a414e429f8352 0x76e0d281da853b 0x176a2efc5810bbd 0xecc23c45db8b02)) (q (w 0x11d61d9847488f3 0x85223bc3b308ed 0x6940ee4215834e 0xf7e1d783de83bb) (w 0x15ca1eec3af07b9 0x6ac2b845738356 0x15d60d585748ae3 0x2d5a50cc54d1431))) (q (q (w 0x151c5b24b418aa6 0x150e348854296af 0x2cfa382c1a90e09 0xec42094b3f8caa) (w 0x2b1e0d38ac68827 0x2d2a5aac54916a9 0x1a545414b4b8762 0x2d962a58b6e9507)) (q (w 0x2e4a5aec55916b9 0x15345b04b6f8a8e 0x15262a4876c96c3 0x2d9a3b6c6910ffd) (w 0x15343d147ff8a8e 0x2d9e2698ba08f47 0x2351c6a30001 0x1a6c00046a58d4a)))) (q (q (q (w 0x1a7634e80008d37 0x6d2000c69f0001 0x1b8c0da469f8dc2 0x1b8e37281b48dc3) (w 0x6d2372c6e70369 0x1cfc1dd41b58dd2 0xeee3a183ba8dcf 0x195a1fbc74d07ed)) (q (w 0x1fac32b46e98fd2 0x1cfe40086888caf 0x1b3a344c7fd0d11 0x1f8c36046cf8fe2) (w 0x1ae63e586b88d83 0x1b42361c7950d85 0x1cec35e46d18f2a 0x1b1639d86c48d7b))) (q (q (w 0x1e62369c73b0da5 0x1f943a4473b8fca 0x1afe3f286be8e87 0x1d42377c7e50ddd) (w 0x1f9c34d47498fce 0x1b863f386e08d37 0x1e6a373c7e70dcd 0x1f843d6474d8fc2)) (q (w 0x1a763f0869c8ea3 0x1cf2371c7e10dc5 0x1f0c000473d8fc2 0x1b963e186e48003) (w 0x1aca1ddc7c30775 0x1e2435b46b38f12 0x1b2e3c486ca8d6f 0x1dea3b4c7890ed1)))))) (q (q (q (q (q (w 0x1e24351477b8f12 0x1d163c487448d47 0x1c2a37ac72f0de9 0x1cbc352470b8e5e) (w 0x6ee0dd800e8d4b 0x3a0d9c1b3001d 0x6c400741af835e 0x6e60dc800e8363)) (q (w 0x3a397c86d001d 0x22fc00747899166 0x1e6645d800e8f2b 0x3a3cdc8b7001d) (w 0x1c0e4400f9012 0x2e00581c8800f 0x15ca006c00d0391 0xed42b841c9876a))) (q (q (w 0x15ce1da85748ae3 0x15c20e4c57d0391 0x15f42b945718afa 0x15d63478a128ae7) (w 0x2cfa3acc5570eb1 0x6345ae47ad8aa6 0x1f2e3468b6e8f87 0x2e0a3f0c18916c1)) (q (w 0x1a343d147e38aae 0x1f9654b85928f47 0xce23f3c40b13c1 0xbb42f447e98e42) (w 0x2c00381b08fd7 0x1ff61ab83a28fe3 0x1cc2400c1151099 0x1dc2fa48098d62)))) (q (q (q (w 0x22ce35585f490db 0x1b5a45bc6a30e11 0x1c5c17247e98fd2 0x22fe2518b269177) (w 0x1a224f0ca9b02e9 0x236c46e8b530f6e 0x19ec12782b69427 0x2cfe1b386a6964f)) (q (w 0x2d761eb83cd1585 0x1fd25b0ca95170d 0x2ad42fa47f588c2 0x2de6051848c96df) (w 0xe925bdc56d0c31 0x20241d348b39166 0x2e0e352876a96fb 0x2c00680071549))) (q (q (w 0x2e3e2308616971b 0x27842224b938516 0x2dea4f0c05d08ae 0x29325bdc28b08c2) (w 0xdcc33e4b9f8416 0x2e962e7886c9743 0x30c59d8b3713fd 0x27f436e81729753)) (q (w 0x2eb61e584429757 0x19aa5d7c7390745 0xc5c5c64bb18fda 0xe8a5d9c8d70622) (w 0x17f433548099012 0x2bbe2e68aee8bfb 0x19ea5dac5cd0b85 0xde433d44a5894a))))) (q (q (q (q (w 0x2eb65d684c0976f 0x13225dcc2490bcd 0x186c3024bbb816e 0x1ebe3a287ae977b) (w 0x9042ed87450f7d 0x8c04c8aa48bb7 0x12c55247bf898a 0x8c286850f0132)) (q (w 0x2f0623d8bbf898a 0x175e2eb85d51499 0x17c203bc0770be1 0xb445c64bc38b9e) (w 0x18ec33b867b0bc6 0x2f1646b862d165e 0x18b4593cb270ced 0x1b7e3ac86de978f))) (q (q (w 0x14325e4c62d0ced 0x12fc2218461080a 0x293c4fe8a630ebe 0x2f3623084c49797) (w 0x2f3e1d386ab0bed 0x14125e8c3d50b25 0x21bc08f89d7147a 0xe441c688c71192)) (q (w 0x2e3646b8b8c947b 0x19f223bcaed08ed 0x2d1a576c5171722 0x10ec2b14b478816) (w 0x2a5451584b909fe 0x293c5c389fd14c6 0x2f4e0348ac29723 0xf223a0c4530e81)))) (q (q (q (w 0x19f45eac5390a76 0x63c42688c90706 0x15a443788d70306 0x3fa5ebc9fd1456) (w 0x1a9c3e04bd98402 0x2f765a8850497b7 0xe8a5efc19d1059 0x2742484be1833a)) (q (w 0x15a25f1c4c90982 0x15c43034be596e6 0x140c01b844897cf 0x166400e8b4b0d2e) (w 0x29e43ce8573097a 0x28ac2b1844b0e8a 0x298c57d8a950ebe 0x11bc5278b8713fa))) (q (q (w 0x23641ea8b9108c6 0x12f400b844897d3 0x11f430943d787ae 0x13b44da4beb8c56) (w 0x109422144ed8972 0x5c3524bed8852 0x2fbe22384430076 0x12e425e808908f1)) (q (w 0x11e45f7876a97e3 0x2fce25c84bd0112 0xeea5fac44f079a 0x11843b3834b07ce) (w 0x232c46a84b917e2 0xe145c64bf791be 0x1cf43c2852c97f3 0x181404784748f0b))))))) (q (q (q (q (q (q (w 0x13743df4bfb8c0e 0x1434287841b082e 0xdec0054bfd91ae 0x110c01d841497ff) (w 0x1f0c4054c01888e 0x120c287810310de 0x36c4f74c038a2e 0x121455248919122)) (q (w 0x105c46b8bfd140a 0x10bc3fb49ef8836 0x16ca3fbc5f10bee 0x2efa5fec42f084a) (w 0x1a9c3d84bbf8906 0x2bdc0988544980b 0x30265d78796980f 0x106c1de83bf180d))) (q (q (w 0x8a2603c4830696 0x4c457b4c0b848a 0x4dc20d8510981b 0x30465f78754981f) (w 0x8b22f2c5e50acd 0x2b0a609c249009a 0x13cc2b14c1580c6 0x298c518878f0886)) (q (w 0x5ca60bc4b90ee6 0x1cc41d34c19946e 0x36c06b8aa49837 0x1444050848e983b) (w 0x30861ac89ca983f 0x12e2611c3d50971 0x87c2f34c2588c2 0x17c2613c5cb0b86)))) (q (q (q (w 0x2f32614c44d0baa 0x11843044c2b816e 0x1442617c50f185b 0x107c2884c31880a) (w 0x123c00480a11867 0x193c3584c359606 0x40404880b4986f 0x14c41e4409181fe)) (q (w 0x10dc5dc45318a6a 0x85a61cc5c30b96 0x29e261dc6e30de2 0x30fe6008c3d8e9e) (w 0x2c5c26883d5084a 0x1322620c49908a6 0x1ab44fe4c4387c2 0x1682622c4530d5b))) (q (q (w 0x10143e84c478f5e 0x1f46287851108c2 0x18fc46483191059 0x15a426681970326) (w 0x114c4fe8a2b0e82 0x28ac28b8be49893 0x32425f4be593fa 0x112c60a4c4b88e2)) (q (w 0x110c2248465089e 0xf541eb8c4b0972 0x137c26d83c887af 0x15ac6208568982b) (w 0xf545e5844702d6 0x28ac3448a310b52 0x1a5a0b5c45313fa 0x231453c86090532))))) (q (q (q (q (w 0x15a407084d50cc2 0x12144488aa50ad6 0x1304264882d08c2 0xf641e7806313de) (w 0x106c4da84450796 0x30a42e685c3080a 0x2f04582859b0be2 0x223c46588d511ae)) (q (w 0x198622988e111be 0x133441681890ad5 0x5ac467866109c6 0x23642bc88dd08a6) (w 0x1f4c5188ab51456 0x2354527868913fa 0x234443788d31196 0x2a9602482288cc3))) (q (q (w 0x2f2e29084cf0ac5 0x139c626c4e50791 0x133c0318bd2989f 0xf5462583d70892) (w 0x2a921ebc44b089e 0x141c5d6434d869a 0x6344054aa5880a 0x114c4fe8a2b0ad2)) (q (w 0x198428b88d311ba 0x307c286466190de 0x2f4e1688b8c975b 0x307e2f18ab70cf9) (w 0x18fc317831b1719 0x20b43fb859b0c6e 0x15ac24c84d309a2 0x196446588d50ad2)))) (q (q (q (w 0x19f42f083c898a3 0xe0c27384e518a7 0x60c0c4884d105a 0x28ac4eb856b1192) (w 0x133446b845313fa 0x16345de863698ab 0x15a426a87f70b36 0x20b423088910ad6)) (q (w 0xf3c4f784c10992 0x101420d84430796 0x114c2d488cb11aa 0x307c1a685ca93df) (w 0x233c4f7834d8a22 0x196446588d502d6 0x2ad45188a4f0fa6 0x23744fe8a2b0d12))) (q (q (w 0xc6431f416b91a2 0x237462a816a93df 0x234c46f88d90af2 0x2f920b5c66110de) (w 0x2f9629b884d0306 0x234c468866102d6 0xd641d1416b90de 0x307e0f78c468cc3)) (q (w 0xe92623c12d0a1d 0x18c34b4c5586b2 0x315e5588bab0116 0x85430f82910c0d) (w 0x223c46a86f50d4e 0x148430e86668deb 0x8c42cf86f50e8e 0x2db42da85f10bea)))))) (q (q (q (q (q (w 0x114c2e7840f0812 0x232c46a88dd1426 0x1ac43f687c50ade 0x2e1c3da8a4f0fa6) (w 0x1bd647088d911b6 0x5ac4698a1391be 0x1d7c1eb844298b3 0x1b7a1ebc3d50eea)) (q (w 0x101428981031676 0x186c302846107ae 0x164c2cd863f0c6e 0x223c46588d507aa) (w 0x2c242c946df8dba 0x132423083cb0c0a 0x40c5d580b7098a 0x27f436f88cf0fa2))) (q (q (w 0x1ed452787d315f6 0xeb236fc56f170e 0xe0c18c867d15de 0x63c426882d1192) (w 0x1b7c0bd81830312 0x1f1446e845311b2 0x21bc46988df0d62 0x234462c816b11b6)) (q (w 0x1f461c1867c8dbf 0x2bbe31783050c71 0x740ed86a30dd9 0x1f8c25e840f03d2) (w 0xf5c2c985991896 0x223c46588d507aa 0x2dd20edc7750ade 0x233c271882d0312)))) (q (q (q (w 0x293c3c58afb03b6 0x133446c86b113fa 0x21bc46988df0dbe 0x284a0edc16b11b6) (w 0x23440b581db17ca 0x2da20b5c86f11a6 0xddc33e41db882e 0xdd433d41e98bc6)) (q (w 0x1e4462846df8c5e 0x2c5c1eb8a310f9a 0x114c44788cb11aa 0x20b45b388c487af) (w 0x2ecc18d830b1192 0xf5c2028bac9427 0x233c46d88df178a 0x202e02e880a87af))) (q (q (w 0x7a446c83d711b9 0x23221ebc8d311b6 0xf5c0c78b098716 0xf5e47088c711a6) (w 0x178433e83470b91 0xaca1a3c417164a 0x2d9e287834f090a 0x16fc5b3850b0f7d)) (q (w 0x231c32588db181e 0x238433888df0c9e 0x17125b3c8df0c86 0xd345b3867d0682) (w 0x193c463864311c2 0xc2c46f864b11b6 0xd1c1e485a50c7e 0x2e341eb8bc1165e))))) (q (q (q (q (w 0x15e446b81e90dbe 0x193c463864b11b6 0xd0646f864311c2 0xd1e2cd85f111b9) (w 0x87c1a6ca131719 0x18fc317866f0b92 0x300421383470c6e 0x18c03486a50eaa)) (q (w 0x110c2238c4b080a 0x236444788cb07aa 0x2ad43c58a691522 0x21340c185690f22) (w 0x236c4688b730a6e 0x202c0bb43d78a2e 0x284e1fd84c9016e 0x20b4462880b1431))) (q (q (w 0x87c5c6831b0616 0x18fc317866f0b92 0x233c5528a130c6e 0x1e2c4f98a9107ae) (w 0x21340c185690f2e 0x145c3e4853716e6 0x234446b85790682 0x193c463886f11a6)) (q (w 0x190c470864b11b6 0x2d521a0c8df02d6 0x31321ebc1890186 0xf5c41684e703b6) (w 0x15e41ea88dd08a6 0x133446b88cf11b2 0x284e2bc81da9017 0x202e46b880b182a)))) (q (q (q (w 0xd02552c3d511b1 0x192c47088db1016 0x234c437816b0c86 0x1d520b5c8d111be) (w 0x18c03483418d4a 0xf5462584471802 0x2d9e2bc85c89017 0x2da652787d30c09)) (q (w 0x2d5c2f884051769 0x231c31f811f0b36 0x20b4464838b0632 0x114c2b48189031e) (w 0x1f143c0857911ba 0x21bc35889fd0f16 0x193446988e10a3a 0x165a5bac16b11be))) (q (q (w 0xc1431d4bb58b36 0x2f1616a86309783 0x2f962f183870cf9 0x2fe633d8b2f17f1) (w 0x18fc577830b1719 0x17342f185f10b36 0xaf456b8606989b 0x67413c83a3036a)) (q (w 0xc6c18b882d1192 0x1d142cd863f05e2 0x2db42fa85f1118a 0x232c46a85cd189a) (w 0x2b5e46e81e3111e 0x13d437782170675 0x26c44da87bb081a 0x166c3fb85f1079e))))))))) (q (q (q (q (q (q (q (q (w 0xe9417882790c7e 0x146c46588d50746 0x23243c684530a32 0x19f446383510706) (w 0x23742298ad715da 0x2fe430d862f171a 0x146428f884d17ca 0x234c2d485170a36)) (q (w 0x1f143988b750cb2 0x28d44fe875f0d62 0x2e1c3908a4f0fa6 0x236446f816b0c9a) (w 0x232418d8bde881b 0x2b5e5d98b8d0fef 0x166c31b863f0c5e 0x2fe62e685e30be2))) (q (q (w 0x193422985a517ad 0x23225ebc8df02d6 0x2ecc3fb4bdf97be 0x15a45c68bd70c7e) (w 0x1934358878b08a6 0x1fde31788df02d6 0x15e42d383bd15a1 0x2f9429d8ad097af)) (q (w 0x6f45eb8c49109a 0x1e2c2b48bf90fee 0x13ac2bc88dd08a6 0x193435887c5081a) (w 0x234c5ba88df02d6 0x18dc5978bd68fef 0x114c2b48bf90fee 0x1e2c3e2840d11ba)))) (q (q (q (w 0x13ac4698b750d62 0x103646f816b0c9a 0x18c62d381bf0c61 0x17223fbc0c51189) (w 0x173c46e4b75880a 0x237c32686f497af 0x1bd6469816b081a 0x2fe61c283871719)) (q (w 0x2f7410984730d49 0x14645768747118e 0x223c46588d50a36 0x19342d985cd0b72) (w 0x21bc08f821497bb 0x11cc01e86a30de6 0x8dc5ee8b470a06 0x16e42d983d9079e))) (q (q (w 0x1ed446c856f0b26 0x2e1c3c08afb0fa6 0x223c46589fd149e 0x236c20588df0c9a) (w 0x1bd4469816b081a 0x2f844644c498b36 0x23141868307105a 0xbc43038321052e)) (q (w 0x231c31b863f0c36 0x16cc2dc85cd15da 0x1f4c3da88d90ade 0x1ac45278b870e62) (w 0x236c20588df0c9a 0x1bd4469816b081a 0x1fec0924aed9892 0x1bcc1a786cb151e))))) (q (q (q (q (w 0xa2c19688c7042a 0xf431b861b0c0e 0x16e40818205046e 0x1ed423985030b66) (w 0x2e1c5a387810fa6 0x23642b789fd149e 0x193437a8c4915da 0x103446d840b11be)) (q (w 0x1d0446e412582d6 0x1334239c51d081b 0x5ac32688d3024a 0x11b461146cb91be) (w 0x23243e8884c8deb 0x158c0ce81930a2e 0x23842f08b730ad6 0x1ac43c588d30d96))) (q (q (w 0x138c41688d7182a 0x27f43ba86f5119e 0x5ac26688d90c9a 0x234a3fdc12511be) (w 0x5ac266864d081a 0x2f72092c12511be 0x15bc20583d9079e 0x113c00c8bdc951f)) (q (w 0x2a3c22184490b32 0x15bc36588e1024a 0x1ed43fd88db0816 0x1d7c3c08afb0fa6) (w 0x23644fe8a4f170e 0x237c0b5864d11a6 0x193455786f4824b 0xd2c1fd84c682d7)))) (q (q (q (w 0x1bd61fd84c08d97 0x18a45e047fb8696 0x2abe55e866a951f 0x2abc1ac8391118d) (w 0xc34464882d033a 0x1fea183c2f1060e 0x122430c47fb8906 0x2af63e489e2955f)) (q (w 0x2132008c8d70022 0x145c28f867b17f2 0x28f62298a3c95db 0x19e25e0cb210ad1) (w 0x65c4644bdd8b9a 0x2fe45c6884d0702 0x3040b94bf985a2 0x10dc219850c9847))) (q (q (w 0x313629989e29893 0x3052628c0b70995 0x2e7262cc4831892 0x1f2262dc4c107f6) (w 0x235c5df84830dea 0x234c32384728deb 0xf9c5f44473899a 0x232c46a85a90696)) (q (w 0x118409285f9111e 0x2e4626688d31722 0x236c3228c030819 0x234c24184df0696) (w 0x49423988d1099a 0x2f0e2298bc2881b 0x15dc1ea8c250c25 0x2f0c46e4be991b2)))))) (q (q (q (q (q (w 0x1dd42908bf29807 0xf544fe87410ebe 0xf5c4374c2588a6 0x13341a584e7105a) (w 0x30045b68c3c98bb 0x158c5e584250cb6 0x28c455a878f162e 0x118425c877314c6)) (q (w 0x23542298c2518ba 0x234c2fc888f1196 0xf542d48473099a 0x1034467812511b2) (w 0x18a415286168f1f 0x1e3e3c788dc987b 0x17d42928bf5183d 0x2f0c61287411796))) (q (q (w 0x1f143c584530b9e 0x27f43ba875f0d62 0x2f2c5f94bf58c8a 0x236c5fa88dc983f) (w 0x11cc20688cf0f1e 0x223c46588d511c2 0x133446981250bf2 0xe8c1c88b1c881b)) (q (w 0x195446383731192 0x159c3cb8b430e72 0x14ec1a8884d0326 0x278c33c88d10a2e) (w 0x138c2f08011105a 0x234c46b8c1509be 0x4942068625099a 0x1d7c3ba84ec88e7)))) (q (q (q (w 0x133446989fd1722 0x11cc46788d907aa 0x20b415487f689db 0x11841a5861709ce) (w 0x305c46384ef0a92 0x23723c7c4cd0caa 0x23641ea878f09da 0x103431288d316e6)) (q (w 0x13b623988cf024a 0x2fcc3aa83b91801 0x2f45488a6917de 0x2f62b185490f16) (w 0x19ec2f182d10699 0xf5405e851713c6 0x2dcc416863911b2 0x234400884e707fe))) (q (q (w 0x16a423988cf09da 0x234c2fc888f1196 0x4942068625099a 0x237451e82ae8023) (w 0x2d1c59a8aed037e 0x184c30a8461090e 0x189426688d30aee 0x102c3288125081a)) (q (w 0x233a05ec01111b6 0x27f43ba80bd17d2 0x103431284cd0ca2 0x2f600888db024a) (w 0xd3660a8c591899 0xbc414582a916ed 0x16bc4da88dc88e7 0x11cc31c859b0b26))))) (q (q (q (q (w 0x27a45278653118e 0x1dcc53187171462 0x185423084b90eee 0x23642bb83d50c26) (w 0x2f4468834d119e 0x1034312801111b6 0x234c09288d7099a 0xbb451d88c48023)) (q (w 0x185c365828b016e 0x2f609282f10022 0x2e345d9831317bd 0x231c0b0880085db) (w 0x171c55b821f048e 0x101417682478206 0x2f4230850109fe 0x236c29e85cd02f6))) (q (q (w 0xef41df83470ad2 0x23742d384531786 0x233c469851d09d6 0x1e0435887c50f16) (w 0x166c470864713fa 0x2f60088b2f0c76 0xe740bd83ad1191 0x114c2fb856904d2)) (q (w 0x18d433588dd06a2 0x147405e83478c36 0x1fb43e2878b11a6 0x23842cd86470d62) (w 0x13fc20285c2817b 0x27f43c084610c1a 0x199c2e788db0b9a 0x191c35887ed0c36)))) (q (q (q (w 0x103609288d30a3a 0x11dc04780891475 0x91c56b44738926 0x11cc28084ff080a) (w 0xd2c1de83e70a7a 0x5ec18388c5081a 0x173c2ea856911b6 0x232c46a84530e82)) (q (w 0x27f43c084eb0bf2 0x18fc17886290c4e 0x18dc30d86670b9a 0x1e2c0928011017a) (w 0x1ac43f688d30a3a 0x2f646e88e10c8e 0x134426784070e89 0x1e7423084b909fe))) (q (q (w 0x17e42d485730c26 0x6456142478ada 0x11bc227844b006e 0x1f9c5ab844908c6) (w 0x1d7c28e840b168e 0xf5432389fd0f02 0x236c1a38246881b 0xf542c98597081a)) (q (w 0x1fb43ba878115f6 0x293c46c878b0f8a 0x23542cd86b113fa 0x191c092888f1196) (w 0x18da123c8d30a3a 0x167c2eb43478022 0x15cc464859306c6 0x1d14416879d0632))))))) (q (q (q (q (q (q (w 0x17545e584d109a6 0x18fc46e84530e82 0x17e444788cb11aa 0x293c57d878b0022) (w 0x23641ea85a90cd6 0xd1c30d8667024a 0x147435887ed048e 0x236a206c64711a6)) (q (w 0x199c206846397ae 0x1ac43f683470c36 0x91c469851d0c8e 0x316a05ec8e1017a) (w 0x315c53c42478906 0x112c43784d503b2 0x15a441682e505ce 0xf9c46c88c50ace))) (q (q (w 0xd2c1838891183a 0x223c46588d5180e 0x2efc5278a3511c2 0x186c24184c5016e) (w 0x91c31f82f10c6e 0x1e2c00880bd11a2 0x118c09288d30d62 0x91c31b861b0cce)) (q (w 0x2f446888e10022 0x91e35887ed024a 0x1cf43a98aa51801 0x1d046148bcb09a2) (w 0x23542d488dd08a6 0x2f447088d31196 0x1d7c35887c50f16 0x166c12388cf13fa)))) (q (q (q (w 0xc1c60188da860f 0x1f1447088d30b36 0x175461f43078d62 0x134431b861b0cce) (w 0x235422987411796 0x238400888d31196 0x1ac43f6878b017a 0x2a942d489fd0ebe)) (q (w 0x237412388cf060e 0x173c57f8666848f 0x1ac43f688e10022 0x237412388db060e) (w 0x23646208c24848f 0x223c46588d51786 0x1f1447088d30bf2 0x233c4fe875f0d62))) (q (q (w 0x23441238517177e 0x166c0088125017a 0x134439e430791ba 0x2a946008bf70ea6) (w 0x17e446588d50b52 0x8e41b186a6868f 0x186c18c86691192 0x7bc41686370c7e)) (q (w 0xfcc2fa84d30e8e 0x236c5e185cf17ea 0x232c46a8453068e 0x1fb43e285f9111e) (w 0x27f43ba875f0d62 0x234c47085250a42 0x91c28b8bbf119e 0x4409280bd11a2))))) (q (q (q (q (w 0x3042123c8dd060e 0x2fdc60084b908ce 0x1e2c2ea8a9114d2 0x232c2b185490eda) (w 0xc1e22988db111e 0x640cf818f00dd 0x1e742cb85690d6e 0x1f342b989bd1456)) (q (w 0x175461489ed0f8a 0x2c5c223803b187e 0x134422988cb11aa 0x1be1ea8307099e) (w 0x164c614835f0ae5 0x1d6c5488afb0f8a 0xd1c0378b08868f 0xf5418384d1099e))) (q (q (w 0x17e446588d511b2 0x1fec467859b11c2 0x307a037c8db11a2 0x2a445348a2b1882) (w 0xf542f887c50f9a 0x114c03788d90cb6 0x166c3fd88cf11ba 0x17e444788cb11aa)) (q (w 0x231c32288db11a2 0x26d2037c8e10c92 0x101446e84531452 0x1efc1e5889115ee) (w 0x120c60384c1098a 0x1052183c8d3177e 0x5c1dc84670682 0x111c5f984b90076)))) (q (q (q (w 0x1e2c5488a69136a 0xd0622985630a92 0x17d431f83191365 0x1e342b48791156a) (w 0x114c46a8c3f0baa 0x27bc46484cf09a2 0x2a941a084d3105a 0x233c465888f0bf2)) (q (w 0x238432288db060e 0x2f4123806f11a2 0xd1e092801111a6 0xd1c51887910fdd) (w 0x134c41689ef1192 0x223c46584530682 0xc1c4678aa50bf2 0x238432288db11a2))) (q (q (w 0x4405e824700de 0xc1e46e812511a6 0x2ad461f8b6d11b1 0x114c46588d51462) (w 0xe8c178863e8683 0x157441689ef1192 0x1cd43b98bf709a6 0x196c32f85f90682)) (q (w 0x233c55285250a42 0x23441838517177e 0x1bc470864511b6 0x234c00880bd048e) (w 0x2f72037c8dd024a 0x1f142b485f117f2 0xde429f40bd8f16 0x91e31289e30cf2)))))) (q (q (q (q (q (w 0x178c2f882ed1781 0xef41df82470b9a 0x195446d88c7161a 0x234c46b88d10ca2) (w 0x18dc2cd863b165e 0x1dc45c642ed8c4a 0xd445fc82d10746 0x1e5c2e687390cf2)) (q (w 0xc1e17885630eda 0xd445fc8a2f0745 0x65c5e0434185e2 0x14dc2e6884d0be2) (w 0x23241a0867b0cf2 0xc1c269882d0632 0x1ac417686f5119e 0x2cbc4698453017a))) (q (q (w 0x189431b859b0c76 0x237403781250022 0x19ec1278bd2817b 0x18ec05e851713c6) (w 0x440378625165e 0x2de430a4011824a 0x1cec34f406f8c26 0x49600180e2817b)) (q (w 0x8a2176c3b707bd 0x79452643078492 0xd1e37087028683 0xd2e1df862d1619) (w 0x181430582bf0c45 0xede2f1867886bf 0xf221efcbc70791 0x18f2206c7c91792)))) (q (q (q (w 0x1442231c61b05e2 0xefc29f446f8a62 0x9e413e86a688e7 0x16be068817689db) (w 0x17563a287dd0c41 0x13ee25d84fb02e5 0x175231ac43115f9 0x19b433382c90936)) (q (w 0x1b2e0688b408d6f 0xa72370c2cd055d 0x2c842b5429d8e0e 0x16e2381c5f10deb) (w 0x122462347078426 0x1dc63ba87d48edb 0x17da3c6c31b0c7d 0x11b425d478f9642))) (q (q (w 0x1f5623684b88f7f 0x23323f3ca410675 0x18bc31d40118022 0x1fde0608a6a8fdf) (w 0xb9a3fdc6af0675 0x27c400848018e2e 0x6fc0e182848023 0x10d621a8054850b)) (q (w 0x862416c1150a01 0x23da426c69f0dde 0x1274161486f8ca2 0x52c0f5823b085a) (w 0x14a454142c3829a 0x28bc62a488f86d2 0x2e6c62a48918a3a 0x232632488e2918f))))) (q (q (q (q (w 0x98246ac64515e9 0x46c35248d78dee 0xb1433548d9822e 0x1a7a46dc3630746) (w 0x1d7246ec26b04de 0xbf41d1475d8caa 0x2c44a48e186a6 0x27b600388f3001a)) (q (w 0x12ae25584a10c25 0x19ea4f8c4a10919 0xec2094a29859a 0x1444050850c8827) (w 0x271e06189c6945f 0x308251eca930889 0x23cc4f64a4d8c92 0x2a9634a89fc93db))) (q (q (w 0x2aba56bc3ff0791 0x1852576c8951422 0x2d4a57ac2a50c52 0x154c0ba47f58fea) (w 0x109c2f84aff8216 0x1e9c3af844d0886 0x20ea584c9bd0f8a 0x143a58ec2f909c6)) (q (w 0x18c45864b358f92 0x186c31e4631960a 0x2d5e16782b2960b 0x143a5b9cb531309) (w 0x2b7a5bbc3c90952 0xe9a342c68505f2 0x26c0d84a5994b2 0x184c16782ae95bf)))) (q (q (q (w 0x174c3344b798c32 0x2e461fc83e2971b 0x12145cdc4cb098a 0x2efe24186189767) (w 0x120c30982cf0c31 0x2f1e1198ac49783 0x120c5e082af0c31 0x2dde59c8b769783)) (q (w 0x25fa52cc2f914b1 0x2c744774bc9841e 0x2f265e48908963b 0xc1e2e583070b85) (w 0x2dde2628b3116ed 0x2b125e5c45d1029 0x14fa5e9c1d7039e 0x2f5e33d8679086e))) (q (q (w 0x1a7a5eec277101d 0x2b2c3044bdf8dde 0x2fd6380825e97d3 0x2d625fbc29705c5) (w 0x1bdc12f4b5984ea 0xed42be8ac48def 0xffc1fd84c897f3 0x1cc452a82e29807)) (q (w 0x2f163398bc4980f 0x105c28884370b91 0x305e0ea897c9823 0xefc29784a51669) (w 0xa341ad8336894b 0x43c053814a8a5f 0x17142f187f0814f 0x17a416585870692)))))))) (q (q (q (q (q (q (q (w 0x43e31d8b2f0c6e 0x16242838c1500dd 0xcfc2e285cb0cf6 0x189430986150692) (w 0x71c56b86388693 0x43c1a482af0bd2 0x189430a86130146 0x17241a182ae821f)) (q (w 0x19dc33c8431059a 0xddc33c43438bc2 0xb2c2c387f10bc6 0x18ec59786370bd2) (w 0xd24255810e8693 0x185430980a30686 0x10cc2e5410f8c4a 0x1b440343438b8a))) (q (q (w 0x16c409434980be 0xd261a4887915af 0x17da54eca9d0021 0x114c3814c1d88ae) (w 0x1b455847038d22 0x30863e5891e983f 0x15aa60bcc1711dd 0x28f63488453147a)) (q (w 0x2042612c0d10975 0x30a64908875031a 0x240c43c810910a9 0x222408488649883) (w 0x14a42b34c479226 0x315e06089ce989b 0x316631b85871619 0x29aa62eca0f1851)))) (q (q (q (w 0x2b245354c5f81a2 0x318634585f094d7 0x1122631c4530889 0x31964a8899d07aa) (w 0x17cc22982751235 0x65c4254c678be2 0x2dc262ecc5d10ea 0x1aa43ad4b718d22)) (q (w 0x2bae575873e8d53 0x21d2634c64906b2 0x1bca635c91b00da 0x85610a8c6d8d46) (w 0x265400580070f29 0x2c003889898df 0x1242638c00d121a 0x1cba639c5090946))) (q (q (w 0x3444180070016 0x3444e4c759106 0x227649280070016 0x247263bc4cd01f1) (w 0x165263cc92707aa 0x128c2464c7b937a 0x31fe01480f898fb 0x19ec33c8437056d)) (q (w 0x320e2f185c49903 0x11744a84c858436 0x2a442224c8788aa 0x322e3cf81c89913) (w 0x2e6a646c40b0885 0x2ce420f4c8f890e 0x189433c441f8a2a 0x27564ea87be9923))))) (q (q (q (q (w 0x23d2649c56f11e9 0x186c5c74c9587aa 0x15262698548971f 0x325e262802301c5) (w 0x144264ccc070741 0x15a264dc41b0262 0x193443e4c9d88a6 0x12c09c4c9f9116)) (q (w 0x20b632a882c9943 0x328e31783750cf1 0x140a652c30b0c7d 0x4cc2874ca78816) (w 0x2f8c00283e29953 0x173c03b4be38922 0x14cc33b40778d16 0x32b610785b49957))) (q (q (w 0x98a657c51d10f9 0x19243444cb19466 0x32d628b867c9967 0x32de43986491119) (w 0x291e58f8a471241 0x67434a82f916f9 0x15bc4f58688963f 0x28c15a49eb8c96)) (q (w 0x250a15ac2cf0c22 0x152308c83509a6 0x1dc430540558872 0x21b23b8c46d0f7e) (w 0x308a436c69304fe 0x13a431b4b7d82fa 0xf042c583c70b0e 0x32e61c888729847)))) (q (q (q (w 0x21fa65dc3fd0059 0x283e5078807033e 0x23a265ec5e10cf9 0x2f1265fc8f908a6) (w 0x2846394bc5895a 0x10d6022843498e7 0x30a20fbc58703ed 0x1a3c62a4a0f941e)) (q (w 0x1d762a9875c9853 0x1fc257cc68b15f1 0x192429747f1801a 0x235634588d48a5f) (w 0x1efa612c5571849 0x15645a247bf8a9e 0x154e2a98a0a968b 0x16ba505c5571895))) (q (q (w 0x153455245af8aae 0x1c0e2a58702954b 0x32725fcc1ab17f1 0x194c6564c4b8d22) (w 0x2f8634a8be098ab 0xd2a23bc3b308ed 0x160c2ea434b878e 0x2f0e3488bc28bab)) (q (w 0x5aa1ebc4d307ad 0x69c10a416b8aa2 0x12961e384a4842b 0x1d02447c197111d) (w 0x19445a347418d22 0x27862ac89e0968f 0x22422ebc5810bad 0x1a3c46d48918a8e)))))) (q (q (q (q (q (w 0x319e3488c6691b7 0x271a5e9c1a517a5 0x193c5a849c78aae 0x2ea62ab8ba896a3) (w 0x1d2405c5591015 0x2db2039c0730006 0x153c3ea40758d22 0x2db62a58c628fab)) (q (w 0x28f2625c54b1895 0x1a4c5ac4a3d8a96 0x1d062a5874096b3 0x22425a3c551168d) (w 0x1a3c52648918d2a 0x318e3478c68949b 0x1c203bc64500ed 0x21a2038c69d0d6a))) (q (q (w 0x31c235ac9850306 0x145c2874c69921a 0x32762b7859498e3 0x32b64aa84551049) (w 0x2b42660c3d50b2d 0xf544d04ad18b12 0xf8c2644cc392aa 0x170c0268228998b)) (q (w 0x30142d04cc78b8a 0xb5616a86388b43 0x332640c8457128d 0x332e2e283430bcd) (w 0x1812666c40b0b71 0x27d403f4ccf88da 0x2c00681b293eb 0x254a668c585000e)))) (q (q (q (w 0x23a222bc82308ae 0x1b943954cd380ba 0x335625686308e57 0x184a140c3470501) (w 0x120c01143478906 0x41c08286a499af 0x336e05f86a499b3 0x171266ec1330a21)) (q (w 0x6544034cdf8af2 0x338e20d8b1a99c3 0x201a36ac6d50c75 0x13b43a34ce58336) (w 0x132c1fc8afc99cf 0x9fc40343f9898a 0x18b4254863a99d3 0x10ee21d887899d7))) (q (q (w 0x21e2676c277100d 0x101428a4cef87aa 0x31c62308c7099e3 0x2e3e2808b8f0cd5) (w 0x2fca670cce11095 0x1ac45d84bf387aa 0xa5c1724bb18c8e 0xc141858cd099e7)) (q (w 0x33de18e863a99eb 0x1e6a5a6cb4d0cf5 0x2634006800b000e 0x154c32a89fe99f3) (w 0x1c0d74cfb80ba 0x1c4504cfd801a 0x33fe4a5800d0016 0x34064a681d511d1))))) (q (q (q (q (w 0x2162681c9c904c5 0x1a6412f4d058212 0x189431c46998c0e 0x341608f8d049a0f) (w 0x75462a8ae705c5 0x1eba573c2970ade 0x7bc2d18427092e 0x16e4305860707da)) (q (w 0x2b9c12f85950b32 0x2944325856f041e 0x2b2c38987b713d2 0x75414b82e30e1e) (w 0x2b9e1b986788f5f 0x2442684c0a3083d 0x20da685c64f0c96 0x2b4a686c0d10182))) (q (q (w 0x83c47b4ad383aa 0x1c4564d0f91c6 0x212a688c00b001a 0x2412689c115023e) (w 0x345641888730186 0x343441780c311d5 0x75406088409a1b 0x6140c488189a2f)) (q (w 0x34464bd8d109a33 0x2c00680070f11 0x346374d1b9312 0x34760ea8aac98df) (w 0x28ce1308a330889 0x16de2e684050b6d 0x2dda5facbf50e7d 0xffc4e84d1f8906)))) (q (q (q (w 0x18d462d4d2187f6 0x120c2878af71a42 0x312c03689dc9a47 0x32ce3458cb293bb) (w 0x34961ea806d0891 0x2f1a693c0d105cd 0x34a6131825f0072 0xb8c695c2f10759)) (q (w 0x293c0ba8a3502f6 0x34b61a88329064e 0x320a697c10916f9 0x9d41d24d31843e) (w 0xbe40c383a29a67 0x34de14a82e89a6b 0xf410b4d39810a 0x179a69dc3370672))) (q (q (w 0xb140da44398872 0x6ba2f3c58303ce 0x2ab269ec0d701b6 0x1a2c4c04d3f80da) (w 0x273a6a1c9851a83 0x98a6a2c27300b6 0x14dc33d4d47839a 0x259c4ab88571a93)) (q (w 0x4fc08487a49a97 0x161c31b4d4d90f6 0x26cc4954d4f8b16 0x7544cd49b395e6) (w 0x35461318a0d11ee 0x33fa6a9c5cf18a9 0x2d626aac3130636 0x111a6abc2f915ba))))))) (q (q (q (q (q (q (w 0x1f9c2814d5987aa 0x2f2c2fa47e78caa 0x357632186b09ab7 0x1d126afc73917c1) (w 0xd8c59f4d618a42 0x358e0c7887a967f 0x25926b2c4ed0fbd 0xe410c4d5d9aba)) (q (w 0x148416285d49acf 0x235433483a30a4a 0x1d1a6b4c5cf0c8a 0x17526b5c5250a42) (w 0x2e545a184590936 0xd8c2768d6b0d5a 0x1f143f680751ad2 0x173c32286b10e62))) (q (q (w 0xb146b286209ad3 0x35b613f88149acb 0x98a6b7c41b0b95 0x35826b3c25f1ace) (w 0x2b243584d618a4a 0x35ce3ce81c89ae3 0x17cc22c82371361 0x2db44a14d758bee)) (q (w 0x1b44a14d77880a 0x250a6bdc87b1af3 0x7544af4d7d9896 0x177621785dc9aff) (w 0x2e926c0c7b70b69 0x46c34b4ba58c8a 0x36165e589e49b07 0x19242e78d811965)))) (q (q (q (w 0x1fee3fd873e9b0f 0x257c5268d6912c5 0x1a3c451895b1266 0x20226b4c18f0a9a) (w 0x318a404c54d031e 0x20244ac4d899592 0x362e1ac868f0c92 0x63c6c24d8d90f6)) (q (w 0x1a3c2668ac912b2 0x15cc1f585929b0b 0x17bc3cf8d6b13ae 0x2934334866b09da) (w 0x63c3c587ed13d2 0x2b244ac86b10d12 0x1924451895b1266 0x186c2cd83590d1e))) (q (q (w 0xbcc6c2863b0c7e 0x257c4b18d8d05e2 0x23ac2fc887b0c92 0x5bc19c4d85923a) (w 0x295438f8d5d19e6 0xa5c1ac868f0c92 0x59c51d416f92ca 0x1bc469d4d5d8f4a)) (q (w 0x1abc52682310dc6 0x256439f8c63031e 0x1924451895b1592 0xe8a69dc3590d1e) (w 0x5bc398813f1aba 0x21ec1ac868f0c92 0x5be4758965052e 0x5bc17b82f31a75))))) (q (q (q (q (w 0x259414b887b04aa 0x5be48e8d8511d6 0x17e448e8d6912b1 0x11d269dc16f10f6) (w 0x182c372861d0ece 0x82c08b811f0c0e 0x2e1c63187a51596 0x2b241ac868f0c92)) (q (w 0x15bc6c582f705e6 0x2474451895b12be 0x23ac4b2829710f6 0x1cc40b383a28c3b) (w 0x59e35887a51476 0x24140b78d3b0c39 0x18760c7895882df 0x318e3d282db1755))) (q (q (w 0x255c504811f0f49 0x9fc60e4d3b90f6 0x29cc54a8b8e983b 0x35761bf88a4971f) (w 0x35720b7c38f02dd 0xc4431d4d5d86f6 0x2b7469a4d698c52 0x23ac41b8d0d05f2)) (q (w 0x3616066869695bb 0x153408f851d1831 0xe1c4524d8b8d1a 0x189433d4d8d870a) (w 0x7f40fc8d069b1f 0x36464b381f99b1a 0x17d42b485cd1969 0x1cd439b8ab51456)))) (q (q (q (w 0x19ec21b8c4e996b 0xbc4312863b1922 0x258c22e8cb5074e 0x259c4ae82691b22) (w 0x364648e869502de 0x20526c9c5cd13c5 0x14dc50489591b22 0x5bc4b381f91b1e)) (q (w 0x36466c7896683f3 0x1ac2673c45919cd 0x36564e081730662 0x365e191832b1475) (w 0x2eac36c8325161d 0x2f82192cd9702e6 0x2b244ac8d2f1386 0x258a587c35705f2))) (q (q (w 0x194c2d94d998d26 0x15b420285bb12c2 0x14444ab4d9b8b9a 0x3da6cec103023e) (w 0x5440a9802b03ea 0x144423f83c904ce 0x25844ab85e10b7a 0x15c35886530caa)) (q (w 0x36740b98175016e 0x1cc44e087b31b36 0x2b244ac86950746 0x19dc6c6835112ba) (w 0x247431286170c2a 0x17842bb41f590f6 0x18ec4f18c4f1b3f 0x7d417886251516)))))) (q (q (q (q (q (w 0x31dc3ff41f592ba 0x11842468695013a 0x185c4ac8655023e 0x5540ac89570056) (w 0x14dc29c8bd50ce6 0x25746c681f50a2e 0x2d820aac87b123a 0x118451141f58caa)) (q (w 0x28240fa848d8a02 0x21ec4ab811f0caa 0x277a0fac91d0d2a 0x324263bc61708c2) (w 0x47c34a8c770cde 0x255c50489590caa 0x5546c785170a6e 0x21ec48e890503f2))) (q (q (w 0x19da0aac16f12ce 0x367431286151b36 0x1cc44e087b302e6 0xd446c741f99592) (w 0x256434a81f91a6a 0x7e647588371a1a 0x2b7469a8d950e61 0x20dc17c8d0d064a)) (q (w 0x7e44b3432591d6 0x7e6482816f10f6 0x2d0436b8a950919 0x255c5048655023e) (w 0x34340fc85170a6e 0x21ec48e890502aa 0x258a0aac16f12ce 0x1cd42e68ab51ab6)))) (q (q (q (w 0x1a541c483a515c6 0x5bc4b389591b1e 0x241442b891d06ae 0x7e46b6896283f3) (w 0x24746c78677049e 0x259c312816f12ce 0x2b0a0fcc15502de 0x334018849d085a)) (q (w 0x52c2b48567018e 0x28ac5af8175029a 0x1ccc39b89c10d9e 0x18ea216c1090e62) (w 0x10b41d182f109ce 0x1a540fa87c907ce 0x256c4998ac912b2 0x21ec47588a312ba))) (q (q (w 0x189428b891d06ae 0x215c0b7896703f2 0x20da0fac90502aa 0x55442b81f5161e) (w 0x21ec48e88eb120a 0x256434a89ca82ab 0x2594327891d1592 0x125c31141f584d2)) (q (w 0x33401c869683f3 0x2d042a98ba7018e 0x1174436442d823e 0x19f42e68963102a) (w 0x193c4b38ac912b2 0x7d448e835112ca 0x76406682e883eb 0x8c434f895f0d2e))))) (q (w 0xbcc08b811b066e 0x59c3d287210e2e 0x24cc5c3873f1396 0xa5c32788a312b6) (w 0x59e6cc81e312ca 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,80273610948624),(8,11677712430),(17,118761685926023),(42,130303671771274),(55,9003105606939157643476),(56,1582191371073917348503010435743750),(57,1425551),(58,13577312604388663763017),(59,4612194984016132948048),(72,534854176828936409132123234440),(83,703177750965524787600633831443),(94,13097638680886774136866),(135,1139544312159944886),(146,819738705199775883),(158,119859250954395),(159,1753183),(170,4929155430059472405827459687825440),(179,329428891456315660870968218664107054989343),(181,38689869442725882091987023),(183,7896044233145682206806),(184,2596388617443280652359075392307214),(214,100066833784966),(215,94018043199622),(216,98416089710726),(217,124804368777350),(218,14905419600110310195234),(219,92918531571846),(220,95117554827398),(221,99515601338502),(228,194621209362531),(237,1139539913509396685),(238,10847144907794660253702),(239,1089973376620322962),(240,100067236438150),(244,1139539913106481325),(250,4908887882385605506228465277820960),(251,15638003879),(252,1675407238955163700),(266,163425616307353245215308726278),(267,10994736874783114616842),(268,10994736881380184383498),(276,837765199746654346),(277,1053944579064430763),(278,1053937981860438154),(291,76473524271214491197866171),(320,2028399432408039214169089823227920),(322,12148154542),(323,12886352046),(324,1053947873639292992),(334,14757656497436332810258),(335,11289920813158069854226),(336,11289920815357093109778),(337,133605830877365),(343,837769598330101906),(344,1089973376620331187),(345,1089971177462849682),(346,134704335896755),(347,130307833036972),(353,212523165492200682788326650029407069528578917757329434),(362,127556033904821),(374,12027736546106740891654),(387,8670987639222433071242),(388,55314591967526261657600136),(402,35560540662166825241552500128594788383),(416,16617053857906804222948496783695994914),(417,129207784546474),(419,1099011914909573335),(420,385039),(421,16980312277),(422,9335147001365508333783),(431,921139219441979310386612699218),(475,1139544861915447469),(477,14794739153262386675778),(491,38689205287875585987829785),(494,12027664488512367419398),(495,9335106468968929001672),(507,124523196739434889154707464),(508,8412710711340798935190),(512,119308287025286),(518,9335115476168116633800),(520,12175256455500821782538),(521,262466865186225991416331493382),(522,12175328519691929477130),(527,1053962723422060682),(534,35535947738415811575164368143297147922436763942943),(538,13624508557),(540,138554371309709),(541,44535254671390),(555,133048558297169),(561,127557845295161),(567,8412701696994047139994),(569,995415378108162204),(570,12470404365078758055954),(571,282280555275775397087943393298),(572,12470512453668838203410),(594,1139531116543705242),(597,133605831155925),(609,68916704763853643288092819),(622,1026940026482163865),(630,123616834470152191827386402),(636,316949525873647335812070891545),(637,56830297893513460723047278164893229078),(663,11585118260682304167978),(664,1026942225773822109),(672,138553297944732),(673,106389641527148872540094481),(676,316941969902775771846964092950),(681,10551947470165694996494),(696,194620672491619),(697,194621209395299),(698,11806479192865622130736),(699,1917155),(700,1982691),(720,259998239548003133278107533346),(721,1621357445551554600),(723,15638003880),(727,10551929453568162258958),(731,13356510174086020554794),(746,35365286459720864111280180),(747,2535581007851665260734022372622370),(749,2271899778577775247328590166507581),(750,2515288693821595332952751874785324),(751,13429788193594314162220),(754,2596388618048186536256528225402902),(755,14905496164052754554914),(756,837771247731761298),(766,7707632599821125204926016757661747),(776,963853889651286094),(782,963817603619627039),(784,1675403390463148084),(785,1675407238955171892),(792,9298249009618260492488),(794,1026942225639629000),(811,123315008947227889232461882),(816,96718788498638895130804256),(834,235228254722648004269512531990),(836,233105056022622),(843,14351864145614343323654),(844,2474741208494851100910749900685350),(845,14499438098204019736582),(846,14647012050793696149510),(847,14315123789751604543522),(848,2312442300355490579888528234397714),(849,14942159955973048975366),(850,15089733908562725388294),(851,15089887040847405711394),(852,1508763056686546982),(853,3023169),(854,38690127670122965797306400),(855,3547451),(856,227057742069854),(857,3318025),(858,1134992876326101023),(859,4237315833064344087779009381475393138711920706),(860,3481873),(861,3514641),(862,3547409),(863,3186967),(864,3449113),(865,3514649),(866,3547417),(869,86441553801713007995387935),(871,3416349),(872,3514653),(873,3547421),(874,940899718640126547503851733052),(878,3514655),(879,139102986395829),(880,851282596369686674),(881,14647165183078376472610),(882,14794739135668052885538),(883,14499591248083033849922),(884,119688231488384001708343354),(885,990912324880752787),(887,3186987),(890,111528129662833257819537440),(891,1445681871819456550),(894,166584602542174),(896,3547439),(897,34156139369260888915304480),(898,282280554095039643588122443794),(899,109412288162616966606446603),(901,3350835),(902,2892087),(904,1400645325454360590),(907,3547447),(911,3383611),(912,3416379),(915,13208332681418425950255),(917,11695686131284848214050),(919,80273610948638),(924,3547457),(925,3187043),(926,14647165200672710262850),(927,237503102533726),(928,4501514514075512143951),(929,3187015),(930,14942313105852063088706),(931,15052993570294320398402),(932,3219787),(934,3252579),(935,3187019),(936,3252585),(939,1612413468148555846),(940,10551929453568162258970),(942,12765561280205473407007),(943,3514703),(946,3187027),(948,3318099),(950,1094495670428213395),(951,2842967),(952,2474738727476690407505014072688662),(954,3514711),(957,3318105),(958,3383643),(959,2842911),(960,3514715),(962,2515266406971510306941989988876316),(964,80273610948710),(966,127557845721241),(967,13023977838920633810992),(969,1058466873409683661),(970,1089951383434608754),(972,80273610948720),(973,1053922586415644778),(976,2941281),(977,4612122917624390877215),(978,38690127656593473002684442),(982,27808651491856696322809878),(983,19109924334234076596652248870003597359),(985,3383659),(986,3416427),(987,3481963),(991,12618090910408166268950),(993,38689205292378633242099729),(996,1139536064883155144),(997,563003285842886688),(1000,1139540462862344349),(1001,3449203),(1002,12618090910408166268998),(1008,3579060201952221806617),(1009,38690127629586719383674911),(1010,1544791853705740358),(1011,232760536037143348928926007322),(1012,10588980570453130493978),(1013,837771247530205330),(1015,139102717935797),(1016,1026919683100868776),(1018,896342341883292443312474710090),(1019,232749654376493142173167067150),(1020,11437373169657520209951),(1021,38690127656593473002618906),(1022,96718788228419618752167965),(1023,2596450515956845183492593700569114),(1024,1950089428668301334),(1028,38690127670107020731023391),(1029,31243321878943707634555287773012210295862385197087),(1046,104575551798932480008347677),(1062,2150183023526277184971203076702218),(1079,1053942376617959478),(1095,37782510954694209209499677),(1096,309514329630138468605683433504),(1098,819735405792378934),(1100,837749804301860922),(1102,864790096045736000),(1104,80273610948686),(1106,963869287847886934),(1108,981864992377716826),(1110,80273610948704),(1113,316946806196318507277968867360),(1115,11326598117525976858630),(1117,1950089428668399638),(1119,133605831188693),(1121,1135006073687965820),(1123,21270183535849124402519964961644871712),(1124,837769594638655542),(1130,14020088508102268911676),(1131,1445681871819456526),(1132,123615100291544634567647238),(1133,940931148534693687421135396896),(1134,117269494144196338226946082),(1136,96718788228419618550841369),(1239,95665095704625),(1240,13429788191944845393964),(1241,105564793610287),(1242,12322934001327489499206),(1243,196819561537603),(1244,196819561537571),(1245,11142049619144025038865),(1246,3383655),(1247,2941249),(1248,3383583),(1249,2629919),(1250,11843233051280771596310),(1251,26599578080260235488075790),(1252,2941231),(1253,38690127656596221848846368),(1254,2941215),(1255,2596381181641910286021285139103758),(1256,1094495120471548102),(1257,3383599),(1258,21269980649851854681295169527417667606),(1259,12986944725439260139551),(1260,981886980193509403),(1261,2892063),(1262,2292152473993411439342929221771286),(1263,38690127656611067336474650),(1264,34155069322960886986653713),(1265,139104530301148),(1266,38690127670122965528870944),(1267,6510223390),(1268,3481959),(1269,38689869460746878073749542),(1270,819754099772031030),(1271,127557845917849),(1272,981904030141407378),(1273,3547423),(1274,111526358554691710335696904),(1275,11142297321521979711530),(1276,96718788444595699400957984),(1277,981870488190722141),(1278,235304079278174),(1279,157788509519966),(1280,2482463),(1281,702623118883528763),(1282,8412683683694915035271),(1283,128657491705979),(1285,12618090908207934595091),(1286,11142315338119512449038),(1287,1572897),(1288,1094477525801844870),(1289,1139543762404073677),(1290,11179150264627227738126),(1291,232746933813729620145547198478),(1292,10551974489564368805902),(1293,11677474865),(1294,139104596893867),(1295,76472675527300427052957836),(1296,127557778735257),(1297,139104530088114),(1298,2596381181642057859973874815516686),(1299,851266649557827642),(1300,1139544860908757171),(1301,3514721),(1302,2892097),(1303,120960977551507),(1304,3481935),(1305,232756908816962640674497576974),(1306,3449143),(1307,86745150360733360006496288),(1308,3121473),(1309,38690127656591273710993430),(1310,34155733468823776722681870),(1311,1135026965348048954),(1312,2842939),(1313,2580767),(1314,105565599572026),(1315,16913006721),(1316,707150362641645626),(1317,1134987379708313724),(1318,4612109392530448449568),(1319,230906032767070),(1320,3481903),(1321,1445681871819423758),(1322,3383607),(1323,2629943),(1324,316932297130984129881297854486),(1325,11585361489697134043162),(1326,1292563332980850710),(1327,1292563883072208918),(1328,16980418780),(1329,3449175),(1330,2810143),(1331,232759326963731764560974307354),(1332,3383639),(1333,16926990841650492131688462),(1334,38690127656586875127513102),(1335,9335079442422691348680),(1336,21269615559050743809829540848082346001),(1337,3416445),(1338,134154848501913),(1339,11548112178695171801122),(1340,14315123807345938333762),(1341,16980418748),(1342,139104530137272),(1343,16309330098),(1344,2892079),(1345,240188780772721979183956623392),(1346,986407080079573139),(1347,1062978718233223343),(1348,302075505649890532680580415510),(1349,139104530219186),(1350,316932297315451575566598406158),(1351,133605159788725),(1352,3383631),(1353,2892111),(1354,3416411),(1355,2941271),(1356,139104530268376),(1357,2744607),(1358,1425454),(1359,1134992872366907451),(1360,837755299443515453),(1361,8929061886975671803965),(1362,1927607717233958943),(1363,1053905541636317214),(1364,1053905541636317280),(1365,16309330130),(1366,232747236229651964539936358414),(1367,1094498968963268755),(1368,38690127656578077960617998),(1369,1876152),(1370,3481969),(1371,129206173802669),(1372,96718788228417968880746513),(1373,8080646800016091431062),(1374,9335147005764158841032),(1375,981884780365078567),(1376,68916704763853643288092822),(1377,2028448957264014187361744988487686),(1378,2028404384168011861222355525255174),(1379,2170465435547780508135207559380998),(1380,95),(1381,3416435),(1382,11142315338119445266446),(1383,316932297315451575566866841614),(1384,1058471821681836236),(1385,31435871654542306642878486),(1386,129207784136843),(1387,42884107853839),(1388,6442835983),(1389,986406529451647123),(1391,98416425255046),(1392,990912328639144083),(1393,139104060407989),(1394,94905178363249321801343002),(1395,1139544861982597307),(1396,139102986403949),(1397,38690127656593473002684458),(1398,601707171482019217629267410998),(1399,139103791669429),(1400,1056833),(1401,4362477615),(1402,133605830910133),(1403,1094495120404332698),(1404,13577366650333239574576),(1405,3449191),(1406,1026942225639637192),(1407,10551947455322220896270),(1408,130307833028746),(1409,1053963273782313164),(1410,127557845844085),(1411,7084401006900636123292),(1412,888879638002563292213115723846),(1413,7084382990303103352984),(1414,134155721179336),(1416,16616688732438838669006218255830958086),(1417,58337054090517623562469515),(1418,16376070249),(1419,100949475365906288218857546),(1420,15975429839976319565850),(1421,986403780672577675),(1422,8006855301971831169081),(1423,36875816589970592273661977),(1424,3023201),(1425,1094495120471548054),(1426,1139539913039519898),(1427,1139544861848600780),(1428,304552896922633806013477945366),(1429,106390010462029247152390169),(1430,134154848641193),(1431,16376332457),(1432,118211594494102),(1433,819684822149750799),(1434,9335079442422691332250),(1435,304559849242337851056201089046),(1436,120410617782426),(1437,10551929440923711389721),(1438,94905178255162380384550943),(1439,123617277192009961460531234),(1440,10551947470165694996502),(1441,38690127670122965797371936),(1442,10551893412126692425745),(1443,4722848418613416312911),(1444,563003285842837578),(1445,2028466290842674116885172300431366),(1446,139104597278893),(1447,118211795894472),(1448,7505387856700126030729720984199195),(1449,13356005721448725102666),(1450,316941969755201819257287737366),(1451,1103514961828012178),(1452,96718234826095207838384153),(1453,134154915684535),(1454,16617114724944771795730637837180223498),(1455,86441664356061815668711446),(1456,190773858353246),(1457,68916704768357243251392650),(1458,316941969755170293510409076768),(1459,1090000867967975594),(1460,38690127755702903992205394),(1461,1099011914909311159),(1462,12322934001327489499150),(1463,15680308985535077679152),(1464,13577312604388730871887),(1465,109417084343102678267330634),(1466,1062978719843696715),(1467,8412701704141543784598),(1468,8966135548799832473746),(1469,133597307232307),(1470,86441664338046867269173273),(1471,133605831123154),(1472,1950088878576943126),(1473,12507189738243388162054),(1474,38689094625413994817773590),(1475,228707009511518),(1476,7969961829224554872966),(1477,316950433490362762367823249437),(1478,940873120095352198417707663405),(1479,567631366935083183760035983048725752152090),(1480,14564253830),(1481,134156726722611),(1482,38690238463189494440640604),(1483,124524082349806706056069180),(1484,15570763865),(1485,118211594076294),(1486,118761685926088),(1487,145657470096019569166547312004427082432546),(1488,1139540462862344379),(1489,111225898279994891749154864),(1490,38690238422652149052342320),(1491,38690127656592922642825242),(1492,316939249635191653805192331289),(1493,38690127656578077960650774),(1494,8929215044004330766538),(1495,15975456864322930016288),(1496,38690238436155800974745660),(1497,986406525961658502),(1498,1612416766616059942),(1499,1139544860908806301),(1500,138554371571883),(1501,118761685827607),(1502,13651694063531701583954),(1503,1094498968963571890),(1504,73450582456316567458594962),(1505,111225787599529900205940815),(1506,134706416558269),(1507,16616688737389691836617105506075492358),(1508,1053944573828915243),(1509,963832449174519889),(1510,118761685434451),(1511,316946806048744554688024018976),(1512,13208337187768711700559),(1513,2089335797133173826439968242941962),(1514,1139536064882999453),(1515,9335151499467107565724),(1516,70427898814747242860322966),(1517,13466573562360965169186),(1518,837731656990597167),(1519,11031603344631304355874),(1520,11806353092076122865689),(1521,73148055839996933675049160),(1522,1139539913106366621),(1523,916182623507745332878251966514),(1524,15385134060407697850418),(1525,1139544311555875029),(1526,12322848430735546228806),(1527,67963555842068352477073370509482319890),(1528,6937420966373282454330931436748870),(1529,31243321877582079523831428445331070963849705832482),(1530,38690127656586875127545894),(1531,11437499272096421175334),(1532,29922832695026112912244742),(1533,7505328437694192634765444486185044),(1534,13355992207350704087117),(1535,68915893012521213693763723),(1536,6775141880085588885621298107613254),(1537,128107534688406),(1538,13318999609771288756258),(1539,1445686270402904102),(1540,13023977812529401757728),(1541,851282595832750218),(1542,8966104026352293486731),(1543,1058466873409495179),(1544,8670987648569556943002),(1545,1067481768171782315),(1546,125358889951436),(1547,100062000963623),(1548,2596388618048186500197491214073878),(1549,15200693613226860347424),(1550,111225898279992691517825041),(1551,316949525762899292632633303062),(1552,65893541281724880130670624),(1553,15369683096),(1554,12617969311018801094687),(1555,9298217483320551882939),(1556,11806479192865622065184),(1557,118761684885527),(1558,13651540941144438235186),(1559,916142128071627733735354294322),(1560,120960977158219),(1561,8634067138824306376842),(1562,73148646153823890047664332),(1563,1860057022566481979),(1564,1135036313882042570),(1565,2150183021712667094620374800023562),(1566,133604757168309),(1567,3724368744495445259213762556098501381221564482),(1568,102265051004955),(1569,972895730502123655),(1570,316949526463956658069439111200),(1571,102265051283483),(1572,130306826453197),(1573,12987016787981905813536),(1574,871548477895258300936769241117),(1575,125358889861273),(1576,118211594469399),(1577,76473229087281614337671356),(1578,13355929156955920621615),(1579,21269554640010529321412843035869519886),(1580,16376332488),(1581,128107601912018),(1582,105563586043937),(1583,232759023588511171590498803726),(1584,13577366650333306880080),(1585,21270122619281162920170881763003064346),(1586,12322929496079131557902),(1587,111228259463236327041671215),(1588,837768498281513018),(1589,105557411618831),(1590,11031450212346624032774),(1591,8929251051358054056050),(1592,120406858768467),(1593,133055739748507),(1594,98967590600734),(1596,963875878675734592),(1597,1860043827621675046),(1598,995415378779332754),(1599,65289410570967669760229511),(1600,1139544861848338604),(1601,1139539913509019818),(1602,1139539913509036205),(1603,6510223377),(1604,15237433987234829778958),(1605,224308023312483),(1606,100949253964441708053258310),(1607,1094492917018550406),(1608,139104530301116),(1609,819718361281486902),(1610,819702966239420470),(1611,7969961829223346929810),(1612,316932297315487608762469318694),(1613,1058466873409249419),(1614,13208386729564038815782),(1615,133055537700894),(1616,914332989407846546),(1617,139104060137653),(1618,127557845835945),(1619,856691383371008017142481805338),(1620,990912328639144093),(1621,1139544861982810317),(1622,138546787393617),(1623,981853444753825822),(1624,1508732266602610702),(1625,1909594969065898043),(1626,53340405246003617839814229948614705184),(1627,138550948356126),(1628,12281397278),(1629,109412682375302),(1630,1139539913106628796),(1631,100062068351030),(1632,13208337187767973437478),(1633,138546787311687),(1634,972895730435014790),(1635,8707921672960638042284),(1636,7584088145),(1637,1135036313881641130),(1638,109412288162616967747461162),(1639,111830139842387969061904471),(1640,124806650757288),(1641,819684821075894287),(1642,76171366630314224668836040),(1643,1094495120471548039),(1644,123615100178952994481725446),(1645,1012654900665982928595003260938),(1646,990912328102273181),(1647,133056746578090),(1648,85768416796702),(1649,1058466323049701515),(1650,53328528785433),(1651,153824247165813226898073070772647151149090),(1652,62126769446942),(1653,139103053717688),(1654,62125695688734),(1655,56630687883294),(1656,120410617364555),(1657,11437499272096421175318),(1658,124806986391724),(1659,73752444854723418277609624),(1660,1053941280395296874),(1661,316941063171481532383222816785),(1662,8412526040113959207050),(1663,98967590600782),(1664,100060793004071),(1665,1616818657659502606),(1666,981870484633411611),(1667,139104530268344),(1668,8634062613231090950282),(1669,128655343706227),(1670,963870386016215063),(1671,8633913996085943459883),(1672,98967590600800),(1673,85768014356507),(1674,963872585039691799),(1675,5608057922228349820951),(1676,2214846489),(1677,98967590600806),(1678,2089320938528008823977251939991566),(1679,8966144560948835467414),(1680,1094502817254269129),(1681,8966167083895043580058),(1682,826975079550868842794516340767),(1683,11437373169657520111647),(1684,3367548648892260790728930442054176270729756678),(1685,869298093987987513),(1686,26126494028781603734994810775534096700255538241550),(1687,86441664356074460052430873),(1688,1139539913509134509),(1689,96718788444595699669393440),(1690,96718788228420168440864793),(1691,11437247068317056942099),(1692,11437247068317056983059),(1693,539806539382691151824076365874),(1694,968367938397724810),(1695,232756605441688001758707834902),(1696,8658067552),(1697,16912490592),(1698,2596381181641910281517685511733265),(1699,11142081144891508072462),(1700,1139544860841705629),(1701,73752371049700833052246044),(1702,529877026941763322332808888349),(1703,1876184),(1704,91282533276818569756532750),(1705,109412398870107956040917039),(1706,101716369547342),(1707,279794095952431733781381193750),(1708,100949106390486919353589774),(1709,911188551168264713994278453296),(1710,7896075762190894997590),(1711,15975317252734481530905),(1712,122408351372412926619615298),(1713,963823652343128097),(1714,2373324208112046637570628149190690),(1715,747805852612901954708832616486),(1716,133605159870645),(1717,123315045737123898500644930),(1719,1058470171944239243),(1720,27717009530),(1721,222109000056931),(1722,61151870920151990288516444850930188331),(1723,100953202058577937049501710),(1724,963817602411651087),(1725,117653515919375),(1726,106393367841511005443768352),(1727,963817602948653095),(1728,15680281961188467425322),(1729,963137300016918435382201303046),(1730,963137299869344482792256454666),(1731,37783101309056862575353898),(1732,562985691509047338),(1733,309514329630138465305336471574),(1734,9335016375532414804054),(1735,139104530170044),(1736,8966108529401225248854),(1737,139104530169965),(1739,316941062064586814320378339350),(1740,117656401920065),(1742,66498816195042559985442843),(1743,139104127574221)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568226,get4 s2568226 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568226 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x59e0b38d8d0cf5 0x1e945658103185d 0x12363278d3b170e 0x186c4758965052e) (w 0x2b2443d81671b32 0x23ac0b78967123a 0x72c1714167920a 0x15c10282f704ce)) (q (w 0x10b42a98ba70d3e 0x1c5c4fe86dd023e 0xbdc5fb442d8e7e 0xe41338bf90396) (w 0x31c066820500ae 0x40c5d58ba702ea 0x118421689570a1e 0x1b7438b86070c12))) (q (q (w 0x2e1c4fe873f1596 0x193c451895b1266 0x186c6cc8965052e 0xd441aa83530cf6) (w 0x241456481f502ce 0x24740b7896711d6 0x35320fac15510f6 0x23ac4b282970c9e)) (q (w 0x3664216c91d06ae 0x55448e81f510ae 0x367c30941f5920a 0xabc59780a3189e) (w 0x278c33d83851b1a 0x259c4ae81670c4a 0x2c1a0b3c16f03ea 0x18944f1867b049e)))) (q (q (q (w 0x259c0b38857085a 0x3664482816f03ea 0x1543404167923a 0x2540e182cf02c6) (w 0x77c1588009013e 0x58c128805483bf 0x2de4004809f012a 0x19ec33e860f056a)) (q (w 0xd441ab885703be 0x259c48281f502ce 0x259202ac91d02de 0x2414145829702aa) (w 0x1a14192415591d6 0x366441b88eb1a1a 0x186c616416390f6 0x58c1a88d9082cf))) (q (q (w 0x5bc0aa8055123a 0x366451d4163920a 0x58c4b2864f027e 0x15441b8d0d05f2) (w 0x21ec48e88eb120a 0x108c561405582aa 0x33401d813f8926 0x14042b38569018e)) (q (w 0x28ac5a085530eba 0xce439286dd0f02 0x256432a811f0d2a 0x14dc5ea895707ce) (w 0x25744ad89331592 0x58e28b887b1146 0x85c06380cd18d9 0x194c11a803516be))))) (q (q (q (q (w 0xce419a814d0d0e 0x1ccc4e0871f0d9e 0x2c6201ac1090e62 0x159c4ab87970caa) (w 0x313c56489590a66 0x2574312863b099a 0xc434b41df8a2e 0x2d7c0ba80c7019a)) (q (w 0x53411d869f0212 0xce439286d10dba 0xbcc0ef89650c9e 0xe941d182f105ee) (w 0x23ac451895b1266 0x36640848517123a 0x24cc0b18857006a 0x247412a88eb1146))) (q (q (w 0xc6564851710f6 0x31c0668039027d 0x1d7428085670ad2 0x28ac0b98175067a) (w 0x1cdc4e0871f0efa 0xd608f86550e62 0xec19e8a410eb9 0x31c06686970072)) (q (w 0x47c32a817302ea 0x159c23484d8827f 0x270454a878b0a02 0x29f44b2813f0dae) (w 0x139c34f81b50ef6 0x256c49982f105ee 0xf9c07488eb1146 0x247434a811f0caa)))) (q (q (q (w 0x1a7c13d8814829b 0x228c4ad8933027e 0x9ec205845e827f 0x6d42768763042e) (w 0x1d143a386e70de6 0x15a402084930846 0xcf43ae85010ace 0x27043908a950f16)) (q (w 0x5341d3813f0dae 0x195408f8695006a 0x2f544ab83e712b2 0xd5c1a988570a6e) (w 0x256c499803106aa 0x95447588a312ba 0x2b2428b887b123a 0xd5424983408063))) (q (q (w 0x108c28082e10ace 0x1e2c69a88e1074e 0xd460c8a95146a 0x1a5436b86d91382) (w 0x195408f8b410f5a 0x2f544ab83e712b2 0x25744ad89330a6e 0xd617c85171146)) (q (w 0x4246978b290fd1 0xbe401a885706ae 0x2b2401888371a1a 0x23ac482815500aa) (w 0x21ec48e816f12ce 0xc648e887b0c3a 0x259201ac64f15c9 0x27fc5a240558c9e)))))) (q (q (q (q (q (w 0xc61c78030827f 0x32420a6c3811149 0x193c4b089650bc6 0x3340bb41558ca6) (w 0x45c08d869700ce 0x2a9463188dd0dba 0x58e0c788091396 0x58e0b182f31011)) (q (w 0x256c4998ac912b2 0x192446788eb1146 0x259c48e83590d1e 0x5be018890510f6) (w 0x9942cc820f0ae5 0x1afc06a8017003e 0xa3414a88dd0e76 0x75417182e717ee))) (q (q (w 0x16641f685a281ab 0x34e43d241df8b2a 0x7d639f8717052a 0x6d42b8861f0c0d) (w 0x21435286a30f3e 0x2fdc67981d3039a 0xba211ac2970c92 0x99211dc26502da)) (q (w 0xc44678d791afe 0x1a34324873f0e02 0x9ee482896711d6 0x3572170c1171b05) (w 0x2c441d6885703c6 0x5d4066817b0306 0x256c499832d02f2 0xc964ac8ac91146)))) (q (q (q (w 0x19a42ca85ed03bd 0x1a7c3ce82c50ae6 0x7ac34b86a30f56 0xc9417482e3019a) (w 0x98c41b82690632 0x228c4ad89331432 0x1b74103820d041e 0x1cfc38b870113fa)) (q (w 0x293c57d86b10fda 0x1a3456481d503ea 0x257c6bc864912b2 0x351a192c5f911d6) (w 0x1a5c1d6869f04d2 0x31c066817b0632 0x28640bc8175106e 0x35e4451895b1266))) (q (q (w 0xcd61a8835b064e 0x1cfc36e8701064a 0x5bc32488eb13fa 0x81c10689670d1a) (w 0x2414564895904f6 0x1a7a13dc031119e 0x74c0e6832585c2 0xcdc297823b06ba)) (q (w 0x1abc38b8701174e 0x12321a0c6490e7e 0x1a7c162866b0a2e 0x98c0f580cd05c2) (w 0x1c5c3808bf705d2 0xd0410386b10fda 0x24cc4ad88a3052e 0x192439f86af006a))))) (q (q (q (q (w 0x179c5f3442d90f6 0x8d446c86a30f3e 0x35e421681d503a6 0x1abc38b8035022e) (w 0x192452787d30e7e 0xd041078207041a 0x228c43d868d052e 0x81c19a893312b6)) (q (w 0x1b743808341041a 0x259414b89fd0e7e 0x2b244ac868d04f6 0x23ac451895b1266) (w 0x259c3248031119e 0x5be43d816f120a 0x99211ac0c71b09 0x15cc2ca427b94a2))) (q (q (w 0x10b61078aea866b 0x1a541d08be101a9 0x2584145842c81ab 0x16542b6810f1516) (w 0x75431286390b36 0x117e4758a4f15f6 0x98c234c27512c5 0x81c0da86a3002e)) (q (w 0xa5c19b82e9041a 0xbdc179845f12ca 0x1c5c57d80d505e2 0x7d439087390e02) (w 0x2e1c0b1873f149e 0x2b24451895b1266 0x23ac0ea89590d2a 0x250c0368a1681ab)))) (q (q (q (w 0xc4467887b031e 0xcbc48e89591592 0x35447581d50662 0xc4467816f123a) (w 0x178455e4163920a 0x29f441b84e7189e 0x11a464c82f105f2 0x25844ab896502c6)) (q (w 0x35432986550c9e 0x23ac482895d03aa 0x1a540b78031119e 0x182a06ac959123a) (w 0x15c40b1c60703f2 0x1a7c353873b0fbe 0x35606a895e83eb 0x9d46278b1f106d))) (q (q (w 0x16542cd89630c6e 0x14ec29b806f0ada 0x25743128d8f0a72 0x7e60ea89591592) (w 0x352c24d849f0ffd 0x224304861b0c46 0x83419380170d46 0x1a9c12f82630fbe)) (q (w 0xbdc1cd8399036a 0x259414b8bf705d2 0x1c0438b8afb03f2 0x2e1c39f8a4f1596) (w 0x228c4ad893303aa 0x256434a8ac90cb2 0x215c1a9835506a2 0x25920fcc95f06ae))))))) (q (q (q (q (q (q (w 0x19543278d4b0c4a 0x3541a8835703f2 0x233c4758905123a 0x3560b786590062) (w 0x5320fcc16d10f5 0x178c2bb414d86fa 0x22941458c911516 0xc4418b82e3029a)) (q (w 0x1c5c0ea845f05e2 0x2052197c8eb0e7e 0xba40fc826304ee 0xcbc4b28297006a) (w 0x1cfc39087010e2e 0x1a4447581d5170e 0x22fc1ef432f92c6 0x257a198c3bf0786))) (q (q (w 0x233c5648905065e 0x256406a816f0062 0x19c03086a2865f 0x5340aa88a488bf) (w 0x250a0a6c311062e 0x26f42e687c516e2 0x166c1ff8595157a 0x7540a68a7d1a0e)) (q (w 0x2594087856d12be 0x1954327896112ae 0x25744b1832f0ca6 0xc446788eb120a) (w 0xcbe06a895902de 0x8e4234c20704bd 0x2e9c0fc8264891b 0xc4418b88a483f3)))) (q (q (q (w 0x15b42ca859b1a0e 0xaba24ec10f0bc6 0x184c0e1860f8146 0x12742bb82b71516) (w 0x10dc3488a4f15f6 0x18946488d8f12c6 0x3544ac8ac902de 0x23ac0ea832f06a2)) (q (w 0x7e215bc031119e 0xf720fcc73f0e02 0x114c22d87bb0e86 0x1a442cb85f71aea) (w 0x1c6c05d8302893b 0x12742cf86e51a52 0xb040ea8263002e 0x964696887a893b))) (q (q (w 0x7e4107849d04d2 0x1f142468bf705d2 0x1b74380871715f6 0x27f439f8a4f0d62) (w 0x259414b89630d22 0x256c49981d5056e 0x233c47589051146 0x2b240b786590062)) (q (w 0xcbc06a839712b2 0xffc3e4403192be 0x5346c78a7d1a0e 0x1954327895712ca) (w 0x35419783510062 0xc60b7890512ba 0x1a7a06acd0d10f5 0x1224157414d846a))))) (q (q (q (q (w 0x2804130416f8c26 0x147408f8b8e83f3 0x192408f8a5b0c92 0xc1418588a4856f) (w 0x1b9c3bc84d8865f 0x12761ca8030891b 0x936121824d0b8d 0x35dc62585171b39)) (q (w 0x27045488a2b02ea 0x9d41d287310e6e 0x233c4a1806d12c6 0xd6443d818f093a) (w 0x2b244ac869512ce 0x83c19b449d920a 0xf3c22784428c3b 0x188e3aa8747082a))) (q (q (w 0x1a060188395119d 0x2472342c2751499 0xb4433c449d893a 0xffc5ea468785a6) (w 0x1afe53e8d071b1e 0x177a368c1cb0b2d 0x109c2ef471b97b6 0x1d0e1788c088e4b)) (q (w 0x2a0c2f985171b25 0x29f468384cd0b36 0x145c6be47638d2a 0x1d8c19785e313c6) (w 0xc45648c3712ca 0x1cd455a873112c6 0xd441d287371456 0x9d44ac8695120a)))) (q (q (q (w 0x1274340891d12c6 0x2ad43b189648ef7 0xe943988735186e 0x17346ad47638d2a) (w 0x15e461b87c5198e 0xd5c42b86bf12ca 0x24144ae832f0ec6 0xc44ac86951592)) (q (w 0x145c5e586ac865f 0xcbc2f181550cfa 0x256434a8ac9120a 0x1dec4b1827504aa) (w 0x556340891d093a 0xcbe4b086531395 0x241413a869506a2 0xa6c3ef81628ec7))) (q (q (w 0x79c01d8bd30d4e 0xe9c2dc8a0d04be 0x1cc43da8acb14a2 0x15bc61b8b870d12) (w 0x228c4ad893312ca 0x1ba3bdc20f0ca6 0x18941988d8f0a6e 0xd5c1a988570ef6)) (q (w 0x257c2bb832f06aa 0x258c13a865912ba 0x258c0aa876312c2 0x1a5456489050d02) (w 0x358c24e891d12b2 0x77a0aac91d12b2 0xcc6353832f8f62 0x25c224ec06d0aa5)))))) (q (q (q (q (q (w 0x24ba340c6450c8e 0x190c4ba47639842 0x1eae45b82a08ef7 0x20823d6c05d0b5d) (w 0x25407e47e988a6 0x1a743638128812b 0x5dc50082648253 0x1ffe3228b428d8f)) (q (w 0x20261d783b3097d 0x1eae0d4808b0f55 0x2cda395c72b06d9 0x191c33544ef89de) (w 0x191c3bd48378a3a 0x191432189a48ef7 0x21b61b4885490af 0x1a7a45bc3d50e4d))) (q (q (w 0x1a409449ff85e6 0x169431f4a0180c6 0x2d5250bc3c91413 0xf361e684d1089e) (w 0x21d40088c6b1561 0x1a3434889aa9483 0x2b76201802c94b7 0x1fa664387e91025)) (q (w 0x1eb641287ad12a9 0x1dec4bb864d1359 0x1c3638682e48ef7 0x2ca2572c64511f9) (w 0x2512575c2f9018a 0xffc2744b0788aa 0x2c3e31d86390952 0x21c258cc51d1761)))) (q (q (q (w 0x3144144b339666 0x5da5c7c4b11a1a 0x2f2e0618bb180da 0x33f25e9c2751395) (w 0xc4c31d4bdb8016 0x1ba604c62f17cf 0x12cc2804c218c4a 0x19444d244b38f02)) (q (w 0x7545364c2d8c9a 0x27f42598baa94db 0x13c425d44b39686 0x27f45a18bab0eea) (w 0x30be555899489e3 0x254a631c65112fd 0x31ba636c94f0c96 0x2dbc36d4c6f932a))) (q (q (w 0x1342df8b0096df 0xf242d28cfe809b 0x2e8e13a8ba29603 0x312a63bc64b1319) (w 0x2dc2643cba31642 0x312a590cc4b1642 0x223264cc4530f1e 0xda44d54caf995e)) (q (w 0x42c4b94cfd90ca 0x28b44fc4d2d90ca 0x1a5c3dd4a2d9896 0x34ee22a87a29a73) (w 0xb0411981e70e55 0x1a54348892a9a8f 0x149c29187469a97 0x149e4f98afe8a47))))) (q (q (q (q (w 0x12ce08f86550965 0x35626a6cd030b2d 0x2152658c1d51962 0x25da6adc945022a) (w 0x9642a94d5d8c92 0x27f452687fb0dba 0x358e32a811f06b2 0x35b64ab80d111d9)) (q (w 0x7c634b81f10d3d 0x199c335842b0bb5 0x199e52b8d268bb7 0xe9a277c4f709dd) (w 0x295e0c786950cce 0x1e2c4f98a6909f5 0x13bc2b344fb8f2e 0x108c28144ef89f6))) (q (q (w 0x146c5c386ad152a 0x25c432589748847 0x2cfc6b544fb985a 0xc0028140985b) (w 0x26ac32489129aeb 0x35e608f88e29aef 0x35726bec64f12a5 0xe1c6484d5d8caa)) (q (w 0xfc42ea4d7f8bc6 0x1c4638882e89b07 0x2f4a6b1c68f1ac5 0xa5c3d24bd38d26) (w 0x363662588f89b0b 0x20126c8c64b1115 0x18ea6c9c197033e 0x2fca6cac3130c52)))) (q (q (q (w 0x33025f9ca9114d2 0x19144d14cc183aa 0x19444d34d999356 0x25ca340c68112ee) (w 0x16626cdc9a30ca2 0x191c4b94d9d87aa 0x1cec46e4d9f9356 0x368e01c86a29b43)) (q (w 0x36964a785cf12a1 0xe161c3838518d1 0x1e626d3c5370cf9 0x36a60058007001a) (w 0x182a6d5c19710a9 0x25c26d6c29708da 0x1a8a6d7c9a70a3a 0x285a090c1210246))) (q (q (w 0xddc3f841238696 0x29de53b8302942f 0x2b0a6d8c6290c71 0x83c59e446588ca) (w 0x36ce1fe80fe967b 0x2f6a6dac64f11fd 0x75464e4db78486 0x31a43298cf89b73)) (q (w 0x245432989a49b77 0x192c4b04dbd9a16 0x192c4d34dbf92ca 0x240c329894e9b83) (w 0xe041be8cd09b87 0x221c32988729b8b 0x60c0c688049b8f 0x33b66768888900b)))))))) (q (q (q (q (q (q (q (w 0x1c044f9826302ea 0x372e32489109b93 0x245a6e6c18d101d 0x22326e7c6530c8a) (w 0x83c4d146b58d6a 0x19144464dd19226 0x9dc4124dd3910e 0x20164028ce09bab)) (q (w 0x3386481806d10e5 0x204a5eecbdd1225 0x36126ebc95104ee 0x193c4454d858c9e) (w 0x28fe6ae8a3e9bb3 0x9ea6aec18316bd 0x21f213dc6db03aa 0x331a6edc8730caa))) (q (q (w 0x19244614ddd8b12 0x19244d64ddf98d2 0x190c48a4de18c9e 0x25ba6f1cde1122e) (w 0x5fc42d4de58c8e 0x37a60c68d8a9bcf 0x24aa6f5cb0f0cf5 0x24526f6c845033a)) (q (w 0x20ca6f7c64d0caa 0x25d26f8c18f0312 0x37ce6f789070c9e 0x37d60c7819d1051) (w 0x37de41c86551061 0x37e641c864d108d 0x37ee476865511c5 0x30c27884d309dd)))) (q (q (q (w 0x1c45444ef89a6 0x200a278c00d0016 0x209a401c18d0312 0x212a454c1890306) (w 0x22a645488290326 0x26726d4c9911b51 0x36444434dfd87aa 0x329e3288ca69b23)) (q (w 0x37fe489849d12e5 0x20a2278c96d09e1 0x205a401c80319ca 0x98a672c94500be) (w 0x25cc40b8ce504ee 0x38066d2895499cb 0x380e41a819310a9 0x3816422819310c9))) (q (q (w 0x2a2a6e5cdcf1b95 0x16942744e078fe2 0x13a66838a7d0956 0x38264d186531225) (w 0x382e03683d5138d 0x370642b8dc11359 0x372e6e78dcb134d 0x25da706c45313c9)) (q (w 0x203a707c917023e 0x5cc02d8817023e 0xdfc5ff4e1182ee 0x254c22a882297ff) (w 0x38560368a3c9c27 0x1c04132803d02e9 0x1844fe873f0dba 0x1e2c22a8c889c2f))))) (q (q (q (q (w 0x386611385ca9913 0x25121dbc381076d 0x6d270dc9030caa 0x344c19c4e1d84da) (w 0x388608589069c3f 0x1544824e2390a2 0x38962e78b9480ab 0x259a50aca1504c1)) (q (w 0x30e45d649678c86 0x258a713c3c3082e 0x2412714c84509a6 0x10e2482c83109a6) (w 0x9544d9443984a2 0x348e2c38d229367 0x2e3a2f3c1a50bcd 0xde41c24b8f85ae))) (q (q (w 0x35662aa8d58870b 0x3072646c5511919 0x15346ae4c1d8d26 0x34962aa8d249abb) (w 0x27e269fc5591a7d 0x194c30e49f98d26 0x16862bf85a08c3b 0x10b262fc55718bd)) (q (w 0x16042ee442d8ca6 0x2f2e2aa8bca8bbb 0x35122abc55714cd 0x19346d64a678316) (w 0x2cf63288b3c9a8b 0x306238dc5810e35 0x152c4ee454d8a9a 0x2c460d48b1093bb)))) (q (q (q (w 0x28b258cc68d1631 0x156460f4a2d8d2a 0x27562a389d49833 0x1ffa09fc559027d) (w 0x151c15b45598d1a 0x1ffe3488cb4856f 0x20da2aac55517e5 0x154465348378d1a)) (q (w 0x307e3488c9897e7 0x1dc25d1c6931745 0x1a2c5d2454f8a9e 0x151e2a38b188ee3) (w 0x33ea58cc693190d 0x1a3415b45518aa2 0x152e2a58622856f 0x30ca311c4550889))) (q (q (w 0x107c24784a30786 0x30ce1248bda974b 0x2212643c5cf12fd 0xf544814c9999de) (w 0x193c4074ca7921e 0x193c4184cb59046 0x194c4184cef908e 0x195440b4cfb9086)) (q (w 0x30c5af4dad901e 0x38b65188d589c57 0x38be444817d10c9 0x24ca718c17d16bd) (w 0x93c66548099012 0xa76000829c9c67 0x201440c8de710fd 0x379e7178844900b)))))) (q (q (q (q (q (w 0x2eea717c6431355 0x2e4c4164e358796 0x38de38f877d0672 0x283271cc4830a19) (w 0x13345e64e3b8e02 0x243c32a896e979b 0x16243f886149c7b 0x38fe1db867919a2)) (q (w 0x31ba6eccdd910e5 0x243a720cc690c9e 0x260a721c99f0c9e 0x244a722c9090c9e) (w 0x39264d48e478c9e 0x392e484865312fd 0x3562542c0df1509 0x37d443a4e4d88a6))) (q (q (w 0x66c4084df19be2 0x23fc0ce88309c9f 0x22d449e85d69ca3 0x254c32689449ca7) (w 0x31de63b89949cab 0x179237bc6f70749 0x145428884610a2e 0x1bd637a85f68bcb)) (q (w 0x20ca6becd7d1205 0x8946b74e4f9c9e 0x395e23e8616844b 0x3966494864b1259) (w 0x396e47f8655123d 0x397648d818f10f1 0x221272fc5370a1d 0x3da730c927031e)))) (q (q (q (w 0x25ca200c0fb0802 0x368a731c9130caa 0x2aba6d1c1b5002e 0x2f342804aaf8556) (w 0x2dc4fe87811686 0x6ac3054bcd9756 0xb3c5144e658352 0x31e663c891a9453)) (q (w 0x399e421864b108d 0x39a64cf864b1335 0x329e6618649194d 0x39ae497852910a5) (w 0xe22583cb07102d 0x28430c4e6d85a2 0x19244aa4e6f813e 0x32dc670806d1ce3))) (q (q (w 0x220c0c789249ce7 0x119623884649ceb 0x37762c281c51bb9 0x1432315c62b1cad) (w 0x37c5d94e578832 0x106409b85109767 0x27e413a8a529cef 0x39ee2428ae09cf3)) (q (w 0x1ee2581ce571605 0x2e3c06a47b99176 0x22ee66a8b0c81ab 0x1a5a5c7c5cf1ca5) (w 0x1852086c10d0222 0x44631d8b2f1616 0x71c0e0831d1565 0x20c40c888509617))))) (q (q (q (q (w 0x249c68e88e499ab 0x3476564887518d6 0x21f443c8b47110d 0x2b2408f85009ca7) (w 0x1dfe5a0877f1caf 0x21fa5e6c11f1799 0x200e401883b1a32 0x24a268cce5d128d)) (q (w 0x247a72ec97f031e 0x21c3824e7d831e 0x39f673e887c8e0b 0x209273fce5d110d) (w 0x634410419f833e 0x221c0c6881e9d03 0x3a160c688249d07 0x214c419817d10e9))) (q (q (w 0x209e0c388269d0f 0x2b2469a80c11389 0x2b462c28ad0938b 0x3a261de83bf0a79) (w 0x18742dc8b7b09fd 0x1df438f840b041e 0x15a238fcac90f66 0x2b2422a805f1912)) (q (w 0x2dee2308b468f67 0x37d441d81991031 0x1f9e20587e68333 0x2b240ea86fd04c9) (w 0x322673e89688dfb 0x2b2422a8a371689 0x1b5617886d4946f 0x17a4002809b1711)))) (q (q (q (w 0x12b430b8b5b0c76 0x121c1574b898946 0x151c30d8b0c9beb 0x21d443f888306b2) (w 0x28fc28b84611cae 0x3a245ce8e89063e 0xc7c51f8b87152a 0x37443f345479592)) (q (w 0x1f9e564831f1346 0x24aa586c09b0fd5 0x151e2a3868b0d1e 0x277215bc721056d) (w 0x37d2745c1890182 0x18ec30986150622 0x2d8472b4b5b96b6 0x170c5648e5316c3))) (q (q (w 0x31645ce84610c1a 0x2e241e484370862 0xc7c51f85171d12 0x35022a3c5471a9e) (w 0x1ab22a3c5470d1a 0x39f456489730d16 0x114c18f8a3f0a2e 0x151c4b9894512d2)) (q (w 0x30e471289709beb 0x28fc28b8b9d0c1a 0x186c2a389730d16 0x2e2429e843118b2) (w 0x2b2418f8df51d12 0x3a1451b88248a8f 0x26144468a5b023e 0x145c2a3895512ee))))))) (q (q (q (q (q (q (w 0x209e0c088268a8f 0x15425c4cc871301 0x350443f88191006 0x151c2718969128e) (w 0x20d427c88788aa3 0x62444444f99592 0x2b245a18741108a 0x138c34684f9190f)) (q (w 0x154451f8517099a 0x2d4a27cc31f0a8e 0x127443f45518816 0x145c6434d4192d2) (w 0x296c4aa8985099a 0x151c27c84e3130a 0x281227cc31f147e 0x60443f454787c2))) (q (q (w 0x317662e892110b6 0x37d65648a5f02e5 0x394e05680d701f1 0x2f32239c3bd08e5) (w 0x279c5e6cac90caa 0x3a1656486550d5a 0x395a621c0e11885 0x9d41d04e578caa)) (q (w 0x11cc3128c589d1b 0x1faa748c4f91d1f 0x15dc62d8615090e 0xc7c7488bd51806) (w 0x189431b8d4f14fa 0x11cc62c47eb89f2 0x1a4c6648bce9d23 0x2482749c9211302)))) (q (q (q (w 0x1dfa727c1991c9e 0x1dfe4b4887f0caa 0x23b2742cd4b1d09 0x1ce41ca83a31b2e) (w 0x312c008854d0f2e 0x25cc43e8a2d08a6 0x352c7428945123e 0x2b2405b82f10efe)) (q (w 0x19543498b608eff 0x25a4490898110fe 0x35fc6684b619592 0x37c4189830d021e) (w 0x2f54601877f16c2 0x1fac62d84611d1e 0x2cbc6a78a7d0a2e 0x1dfe27c86250c6e))) (q (q (w 0x1fae4fc86ab18cd 0x387a521ca430679 0xedc2bb4b618caa 0x2cbc5ad831119a2) (w 0xc7c3bf862514fa 0x36ac48d477f89f2 0x280e501892a96b7 0xa2c6cbc5771515)) (q (w 0x2fcc3c186af0672 0x251c4bf885b022a 0xcea5f9c31f140e 0x1e2c357871f1ab6) (w 0x37b238fc20f0f2e 0x158c5ad8dab88a6 0x37b65648d4b0ace 0x344c5b08b930a01))))) (q (q (q (q (w 0x1e2c3be87970d5e 0x1df66f685019592 0xc7c50384e3099a 0x12a45eb835117e6) (w 0x145c27c877f0c4a 0x380c38f85669be3 0x2b2418f8a07129e 0x387e08a8e369c07)) (q (w 0x281c3c5871f10c6 0x381238fcac9063e 0x380c2b3856308a6 0x4543f34e039592) (w 0x380c348895110ca 0xe3c008471f8e3e 0x2fcc6f8871f0fcf 0xd4427184cd0a2e))) (q (q (w 0x13e431284a917ae 0x25ca38fcac90efe 0x1c7c4a289690e82 0x281c3bf84cd0a2e) (w 0x357c3c1471f863e 0xd441c184ff124a 0x29ec23082f10816 0x2aac559898d107e)) (q (w 0x2f544bd896d1296 0xc7c28b8a070e3e 0x1dfc26f84e309f2 0x16741fb44ff9592) (w 0x3ac3a38451079e 0x2bc41d283a309da 0x52c05480ab1302 0x64471b87310d9a)))) (q (q (q (w 0x216c4be8921022a 0x24dc45589471076 0x138c31284cd12f2 0x3ae564865506a2) (w 0x19546ad8e3710a9 0x195470f41159592 0x1df407543cf9592 0xd442718625099a)) (q (w 0x2e4c72b40eb8caa 0x1b5c3908a9516c2 0x4443f817d1a82 0xe3c564885b128e) (w 0x21921fbc6251076 0x195408a83cf0e82 0x2a5423b8e56822b 0x52c05386d70156))) (q (q (w 0x21944228dff089e 0x1a444f38951131e 0x22a468985670aca 0x17e408a86cd0f16) (w 0xfdc3f38ac9063e 0x189426684b101d6 0x2ae564835109c6 0x2f8417c839511d9)) (q (w 0x1e5c13a87390022 0x247c6f68a8312e6 0x21640c98351099a 0x2ac4b484e31072) (w 0x12a45eb853f0842 0x1dfc28b84f90c4a 0x4340a540eb9592 0x1b8c60080a907b2)))))) (q (q (q (q (q (w 0x26c43dd87bd0e9e 0x166c5b88c1f047a 0x341c3698a91156a 0xc5c3cb878b0f22) (w 0x13c42298c4b03c6 0x3ac1db837d12e6 0x20e442c896f0326 0x25ac453894512d2)) (q (w 0x10841a880ab126a 0x196428b853f17ae 0x138c27c86250952 0x2b2427f85a90efe) (w 0x14ec5688bd48157 0x1dfc26f84ff0156 0x64442540ab89f2 0x3ae74388271052))) (q (q (w 0x1fd2086c86d12a9 0x38945a387b50c36 0x456564840b170e 0xf3e443888910f2) (w 0xfde4bb868f123d 0x2a32228ca391a65 0x754406447783aa 0x1bf447244f9903a)) (q (w 0x29c227fcc6b124e 0x21ca29fcac908aa 0x1b3647f8909031e 0x5d406380cd0251) (w 0x39f40368e171832 0x7544fe86dd10fa 0x2b2445389350286 0x1d3e22989a28e3f)))) (q (q (q (w 0x23523becb891309 0x1b462b445188a2 0x2c7443f883b04ea 0x2b2449088ef1302) (w 0x248443f883b030e 0x1e0e5158c4a8eff 0x45229fc18d0a7d 0x1a2c48189110a2e)) (q (w 0x2d0a3f3c9171226 0x1f1403a86b71a32 0x25345c386b114e6 0x24c44aa8da512a2) (w 0x2b2452389471292 0x397422987a28feb 0x260429f88208f47 0x4562058115079e))) (q (q (w 0x25fc4d187a3110d 0x63c6224115822a 0x24bc4d58985111a 0x291c08a8ac9148e) (w 0x22fc29e84210fea 0x145c2fc86810aee 0x1a0405587e70716 0x29cc2ce86b6822b)) (q (w 0x24d45c3874100ee 0x114c2e7868b12d6 0x14f44b484211592 0x22fc34085f90a2e) (w 0x25cc4b88977128a 0x4562bb811512de 0xf3e21b8431150d 0x1e8e25184a91739))))) (q (q (q (q (w 0x1f9e0ea8d171109 0xf161e283c70a79 0x145c48986cd1895 0x1ac43c589091206) (w 0x2b2452380ab147e 0x340413a8bf48d63 0x23e23facac912a2 0x1dfa413c99d03aa)) (q (w 0x183462c477f990e 0x138c3bf486d973a 0x13fc3fa886d099a 0x145c2e185c7040a) (w 0x13fe5648011148e 0x1bfc515819f1895 0x21b42e4820504be 0x28b20cfc27512aa))) (q (q (w 0x67a3bfc19d05f2 0x7543bf884909c6 0x24bc4d0898511fa 0x13fc3238d9f12aa) (w 0x4421884370a2e 0x1e8c29e86b1079e 0x67e56481151d12 0x1d04266886d1871)) (q (w 0x240c51f89091226 0x14f421880ab0a2e 0x13fe08a8e890f46 0x13fa358ca5b1a85) (w 0x33da0cfc19f0716 0x128c2568c3d165e 0x30542568c588947 0xf161e28e890a7a)))) (q (q (q (w 0x98427fca811895 0x21cc6708205031e 0x240c28b886d0b92 0x244c1ca801104ea) (w 0x13343a0477f9592 0x244c47f85170efe 0xf1421b84311206 0x3a240558a3f1212)) (q (w 0x67c1c8819f022a 0x2a320cfc19f071a 0x39f40368b190cba 0x25cc48f827510fa) (w 0xf3c46881d50e3e 0x14f21e2c9070a2e 0x25a44b783c50f46 0x4542a083f71d12))) (q (q (w 0x23b40558977128a 0x67c483838b033e 0x2ac48383910156 0x2dec3094115833e) (w 0x357a0cfc9110aee 0x20c43cb835105f2 0x12a4271856717ae 0x21440cb8517099a)) (q (w 0x67a1e2cac91212 0x145c31289130d22 0x24244818907022a 0xf1462c419f8156) (w 0x291447f862508e6 0x39445908912878b 0x1a1c189859b0b9a 0x2cb46688a7d0c6e))))))))) (q (q (q (q (q (q (q (q (w 0x14ec5ea8d7f182a 0x238c4868517078a 0xf1608786251212 0x1b8c08980a90295) (w 0x7643dd87bd0d2e 0x1c0c2ca823d1362 0xc5c683859b183e 0x1b4c4de80a703c6)) (q (w 0x1e2c1a88dc50326 0x2f5c41884210f2e 0x12a42718c150ac6 0x11cc4288c59099a) (w 0x225c48686590a2e 0x1894480890b120e 0x114c348890f0ada 0x29e56489091226))) (q (q (w 0x2cb435f83111c7d 0xf140538bd50706 0x67c2d48625021e 0x2ac486890311c6) (w 0x297c5d840a7822a 0x9fc4e740a99592 0x251a089cac900ba 0x65c4c0414b96b6)) (q (w 0x1d343de419f90ca 0x23b21e2c5731362 0x2b244ef43cf90de 0x108625484a287ef) (w 0x2f5c2bb833f1515 0x45431280a70842 0x2a2c50b8bd68843 0x189405385770f46)))) (q (q (q (w 0x381a251c473022a 0xc4c251453d99a2 0x138c6a78a7d165e 0x108608a86250842) (w 0x75457881991519 0x26cc477892112fa 0x214c29388748947 0x37b45418797123e)) (q (w 0x31744d983490946 0x334459784cd09c6 0x2f5c1a8837506ee 0xe4c00884730f46) (w 0x43c31280a70a2e 0x108656481150842 0x29ec21b8c151d21 0x29c210837315ce))) (q (q (w 0x56a210c1150c4a 0x3cc07a81b1025e 0x4441568c030a8e 0x32042bb82511516) (w 0x29ec60a86370d7e 0x222207ac62506f2 0x1a543f487eb02e2 0x26cc1a48d1d1d26)) (q (w 0x40c60180b7141e 0xe4c1528011069e 0x43c2f185bd19a2 0x2cb42e6851701ea) (w 0x18dc2cd86bf05e2 0x2f54312853b182a 0xe2c564837914f6 0x108429d8539048e))))) (q (q (q (q (w 0x203a008c115014e 0x242452288730a7e 0x241c28b89110816 0x31a2053c0ab1206) (w 0x2f5460a8b2d151e 0x2434312853b1afe 0x42c51b880e81eb 0x242452288731b26)) (q (w 0x23fc05380f510a2 0x2ac28b89071206 0xe441c681150022 0x72c13340118022) (w 0xb9c1348057014f 0x27cc38b83a702ee 0x5ca055cac90e72 0x2b240bb40f59592))) (q (q (w 0x44656484b88217 0x159a08acac90ad5 0x2b240ba41719592 0x5d6564817882e7) (w 0x15a20bbcac90a05 0x2b242b241799592 0x91e56485628397 0x12fa152cac90979)) (q (w 0x2b2425d44219592 0x12e656485048947 0x111a222cac90889 0x2b2422144479592) (w 0x112656484488887 0x2ac225dcac91449 0x2b2455644bd9592 0x140e56489ce897f)))) (q (q (q (w 0x2a0a282cac91685 0x2b242a145279592 0x15065648b5e8a77 0x1cfa2a1cac91475) (w 0x2b2452745639592 0x159e5648b868acb 0x1a222b4cac913f9 0x2b24600456b9592)) (q (w 0x1b4e5648bee8d13 0x2fc238fcac9174d 0x2b245d5473f9592 0x1dfe5648bec8e83) (w 0x30da3d1cac9187d 0x2b2463247f59592 0x21be5648a4c90db 0x2c22454cac913c9))) (q (q (w 0x2b2444748bf9592 0x20b6564882c911f 0x27aa03bcac900ed 0x2b245b448d19592) (w 0x273e5648b1e924b 0x2df2356cac90d59 0x2b2451949df9592 0x27ae5648b9493cb)) (q (w 0x34ba3d2cac90f49 0x2b2465949fd9592 0x28965648d86942f 0x1dc2216cac90859) (w 0x2b2434247719592 0x272e56489ca8d0b 0x1ffa1a0cac90681 0x2b242ac47ff9592)))))) (q (q (q (q (q (w 0x28ce5648bf48ab3 0x29b2259cac90965 0x2b246584a399592 0x29065648a409477) (w 0x1fea211cac90845 0x2b2453347fb9592 0x291e5648d62948b 0x13ba526cac91b91)) (q (w 0x2b243fb44ef9592 0x293e5648bd28fef 0x285252dcac91b09 0x2b247124a159592) (w 0x1b1e56486c694bf 0x38c2311cac90c45 0x2b247154a679592 0x29c65648c4c94db))) (q (q (w 0x2e2a540cac91c21 0x2b244044a839592 0x1bd656486f49013 0x2e12543cac91c19) (w 0x2b245d84a8f9592 0x179656485e4952b 0x1ea2555c6911351 0x1dd41524aad9702)) (q (w 0x343406a88709563 0x1f963f2811081ab 0x271a564c2eb0bd1 0x299421049c780da) (w 0x221462f88f494cb 0x75469f4ad192be 0x2c2602e810a95cf 0x111a58fc05b0215)))) (q (q (q (w 0x9fc4114b439c6a 0x2d7e4ed817896b7 0x2d8602e827f0975 0x135e26a84d70e8d) (w 0x111a169c2d30639 0x44c4114b698796 0x270c0b9411385f2 0x2df6201863e96f7)) (q (w 0x1f140bc842f0be9 0x111a5c2c4590f16 0xe4415a4b8780da 0x5e215ac63b05de) (w 0x208a177c44b0a36 0x2a6c5b64b8988ba 0x2e4e60185a69717 0x2e5639b8a2b02e1))) (q (q (w 0x5ca3ffc7ff074d 0xfc3524ba78212 0x2eae0bc84451ad6 0x4520fcc1f90215) (w 0x2a5422989c10f16 0x12540468ac29763 0x8fc00a81f097a7 0x1fc0b980850066)) (q (w 0xb0402d810b00fa 0x740f38bc6802b 0x98c1308085007a 0x27cc380810b02e6) (w 0xf435240338582 0x98c1308085003a 0x27044e98a9502e6 0x2a4c0bc401d80da))))) (q (q (q (q (w 0x8fe0f985a083e3 0x1ce41d380330749 0x3b404180f48067 0x7dc15a40838172) (w 0x1324262863f07f6 0xe820fbc4e3061a 0x1a8c0da82f306a6 0x7340e98207041a)) (q (w 0x1ce4380826304c2 0xc541878c6e87f7 0x222c0c688228b43 0x2f864f98562978f) (w 0x29cc2b34bed82ea 0x2f1e5e3898297df 0x267a5f8c9e11045 0x105c60a4bf387aa))) (q (q (w 0xe9c6a383a497eb 0x2704528873104c6 0x1b40b98a150db6 0x24b2600c68304ea) (w 0x178460a4c038716 0xe445ab867a983f 0x1dec1bc8227069e 0x2464d8df3025e)) (q (w 0x14ae3c3852a96af 0xf2261bc20f0e3d 0x1f24286847b03b6 0x114c4c14c3d932a) (w 0x13f42888974987f 0x2d9c1028a150206 0x10145e385ab134a 0x34e44d845ab8b9a)))) (q (q (q (w 0x10411b85ad010a 0x294436e826102e6 0x30642b58569003e 0x22f44a084270b56) (w 0xccc32b4041978e 0x9840b985b109fa 0x1c044f98d71003a 0x1042fa87cf0f8a)) (q (w 0x111c5e388bd1282 0x2a4c2234041888a 0x34ca2d5c453022a 0x1a7437445ad86d2) (w 0x2140838109003e 0x27cc5488173170e 0x114c3cb878b0d5a 0x25044a9806d1896))) (q (q (w 0x196428b8bc7117a 0x7e2d484eb1116 0x2f1c00f89dd12a5 0x208a00fc88b0a2e) (w 0x28d4693465784e6 0x9dc4dd46e98db2 0x118453484a29377 0x1dcc51884469527)) (q (w 0x4d404e841e988b 0x2b562bc8ad4989b 0x315e326846d07ed 0x2482632ca6502e9) (w 0x12e2578caf11a96 0xb4433d4c8788da 0x1072658c62f0c76 0x27cc0b9441d8862))))))) (q (q (q (q (q (q (w 0x2a6c3ac4cb38ec2 0x143c20281030886 0xc4c5ed4cf78a1a 0xa5c4894d0d8636) (w 0x75414b86989a27 0x31447246998d06 0x8dc19d4d2f9066 0x61c5e54d398482)) (q (w 0x350614b82e89797 0x1112245cbe30915 0x35c460d4be39966 0x32ce02d81729837) (w 0x35444878a3911c5 0x351e3e4867a9a87 0x216a6a5c46d0841 0x2bc449089090ffa))) (q (q (w 0x356e28b81789aa3 0xe4c2e687eb1199 0xddc33c8d19128e 0xbc42cd81ff19fe) (w 0x29f454c862515ea 0x246c2bb8c6d1b86 0x141c2e447eb92a2 0x386c2f18a1d169a)) (q (w 0xc140ff82a919fe 0x18943098615021e 0x21e2154ca7d1532 0x1bec51a82e70182) (w 0x2334680827504be 0x193c48182050446 0x35542e2883511d2 0x329431f895305e2)))) (q (q (q (w 0x254448d8cff0b4a 0x76c4a5840d1946 0x19344a2864f1206 0x17263f582a912a6) (w 0x240c2e4821f0b89 0x1fac15489530c9e 0x3040c38a588b93 0x35545048cfe943b)) (q (w 0x9d450e88351812 0x23a446683c91a02 0x21e41c883930696 0x240c0ed89511296) (w 0x254c32689450c9e 0x246c57885e30552 0x31ea154c7eb0b92 0x17cc67a87c51a02))) (q (q (w 0x15b44a685cd0bc6 0x340418686108b93 0x34844a3859502e2 0x386c0a589bd1456) (w 0xddc6bf87310e6e 0xd4428b8cd10742 0x172464889e30d0e 0x253448d8af104ea)) (q (w 0x166c17885790ada 0xa2c3fc45c983fe 0x185c4a188e910f2 0x141c52a8d21072a) (w 0xddc55b87311c36 0x1a1c1a88cd10742 0xbc43128c9113c6 0x52c1d343a183fe))))) (q (q (q (q (w 0x386c39c8d8f0a6e 0x33441c987cf05a2 0xe842e685e30be6 0x166c178891b15e2) (w 0x9fc40941ff83fe 0x31642e488cd03fe 0x15e453e8a990c4a 0x254448d87eb0552)) (q (w 0xaa60c389c483ff 0x2f3a1d0cde51341 0x2ad42b545c984ea 0x23363ba84208fd7) (w 0x16e24a1cbe90acd 0x5d24e2c1a70356 0x2ebc2b14a0980da 0x25640c6887a95eb))) (q (q (w 0x3641844b4d902a 0xbc45164309804e 0xb5616882d4975f 0x36c25ccc2f11731) (w 0xb4c31f4be98622 0x1edc2b542d38c6e 0x1a2c6b88b9698f7 0xb9a5cbc6450b9e)) (q (w 0x11744ac4d5584b6 0x27e403688d692b3 0x9d450e48d784ea 0x35ee6bd88ce9ac7) (w 0x8d26c2cc4f14f9 0x256400a4d87820e 0x2bc448e8e79151a 0x256c018887b0716)))) (q (q (q (w 0x1aec5a689331146 0x9dc13186ff0dba 0x233c47581d5102a 0xaca00ac95f1af6) (w 0x11740bc48158146 0x233e04386a09147 0xe8c17182e7057a 0x9f413c87390e2e)) (q (w 0x1a82475cc1b0ac6 0x114c08a4933857a 0xc41c9801492b3 0x70c3178c80802b) (w 0x190662786408063 0x15a24afc2d903bd 0x19146b84c818ebe 0x5600a89629af7))) (q (q (w 0x11b46c9c40b0971 0x23ec47688e911ee 0x2fbe5f7866c9b63 0x2b0a6e2c18d10e1) (w 0x1d7404484930076 0x5c3c08423105a 0x1d042b486dd02e6 0x1ab428283ef0212)) (q (w 0x24b4326891e9587 0x133c26887469b93 0x1a3429486ac9bcb 0x2ac655885689bdb) (w 0x1b4c3aa4df187aa 0x4441dc84670d12 0x194c5488a690aaa 0x454454878b0caa)))))) (q (q (q (q (q (w 0xb1c56243b987aa 0x3b40f680130472 0x42c07783a70106 0xd643248bee8027) (w 0x45435c87908107 0x328428740ef80fa 0x3a044c041ed8a1a 0x119e0c087fc858f)) (q (w 0x15561ba83771b51 0x4ae095812f0f31 0x1e62009c0130745 0x159a35cc0df01c2) (w 0x31ec2dc4ac595e2 0x25cc08f891297df 0x2e065c0856298f7 0x97a38fc2970e3d))) (q (q (w 0x1a2c2b44ca184ea 0x108424984789bff 0x127c3104e03854a 0x1fb41ac80830cd2) (w 0x1aac5d14e059ae2 0x28ac62589828d57 0x381e28b8d330e6e 0x383633e82450b89)) (q (w 0x2f1c5e684b312c9 0x14dc4c189751116 0x24545518359135a 0x272c28b839715e2) (w 0x2f361cb8af1178e 0x19f42e684570be9 0x272c4d687c506a2 0x24545e3886f1ae2)))) (q (q (q (w 0x2d6c5e6839715e2 0xd541928172979b 0x27cc06682f305ee 0x158c25e8c1b1396) (w 0x1a7a708c39715e2 0x5b411a833906a6 0x150c17089fe9c2f 0x1abc5888e170e82)) (q (w 0x27fe1cb8af10ac6 0xd5417b806300d2 0x1cc41d283a71c22 0x38461cb8af11ae2) (w 0x7ac17183210745 0x385e1cb8af103ca 0x267a5e6cbcd1351 0x83c445806d0dfa))) (q (q (w 0x387c55589829c3f 0xe3c54e838d11f6 0xf242d08db29c3f 0x14dc5f281a10992) (w 0x2ddc43384dd08f6 0x25d40818109164a 0x211c4b2849d02e6 0x2dc06080d113e6)) (q (w 0x260c5558c190ac6 0xe3447d8bc7132a 0xe3c54e888b00da 0x2eaa24ece1f134a) (w 0x384c5c3811507d6 0x1e2c4f9875f02e6 0x158c2b480c7019a 0x25043468c191ae2))))) (q (q (q (q (w 0x23ec5e388bd1326 0x2a74445806d071a 0x260c24e89ad071e 0x2dc07f8846893b) (w 0x31bc6ae89fd0402 0xe041be863f10ce 0x23ec44583a90706 0x3046aa45a1871a)) (q (w 0x18fc42382f11432 0x17c42fa859b13de 0x2aac1c688fb1116 0x17345c4838f153a) (w 0xeac2d045f18cfa 0x12744a945a18be2 0x127648a8bcd125a 0x1a0c50a832b159d))) (q (q (w 0x2aae5bd83a48be3 0x1b42f883290666 0x7c43343298d06 0x2dbc0b9401f8a6e) (w 0x14422f8c05b08ba 0xc1a56ac41b15aa 0x12746de838f0af2 0x1c5c3e285a0860f)) (q (w 0x1d8454884cd13e6 0xc1c20284451c2a 0x37cc00f8bc715aa 0x237c6ec806d0d06) (w 0x36f448a8de1071e 0x254c4d48453093a 0x53407a401f9306 0xd4c17b814d80c6)))) (q (q (q (w 0xe9c222832b06aa 0x1ce44f98a91074a 0x1a0c2fa87cf0f8a 0xb9c26f8bba860f) (w 0x164420683cb12ca 0x2a444cf844307aa 0x2f3c1d3873114aa 0x39022c8cbc7132a)) (q (w 0x10343f7863f0b4a 0xbc417c8847189e 0x17342e2821b0b22 0x264c4a088bd060e) (w 0x76c4d48683132a 0x23ec6f08dbd1be6 0x24b419488df072a 0x2f1c24e8dd9003e))) (q (q (w 0x18c11a4307922a 0xbdc0a681728b23 0xe9c195835506a6 0x1f3c39c89f3074a) (w 0x10142e185cd0bea 0xe5447d8457060e 0x250445e832911be 0x37643418bc71326)) (q (w 0x36f44d4801f125a 0x2d6c4a98915093a 0x15e44d4801f125a 0xc1e04c86ea829b) (w 0x3a2a194cb690991 0x1aac699432b8a2e 0x127629b8cdc88af 0x32d22d0c02901f9)))))))) (q (q (q (q (q (q (q (w 0x14dc62946ab93c2 0x18b433d46eb921a 0x37cc29b8dbd0dd6 0x2cba375c14d0c9e) (w 0x37cc72f89158942 0x1a0c3e18cb492a7 0x12bc2668e451206 0x376408185370a16)) (q (w 0x14323e1cdf312a6 0x254c0a987c3122a 0xe146f985370ce2 0x24346f983c3081a) (w 0x1bae0a6864f0dd6 0x36f43758a130791 0x534327890d1be6 0x8a42858b668dd7))) (q (q (w 0x238c07083950996 0x151c1f08cef0552 0x24346de8df30d06 0x244a114c103077a) (w 0x225c48586591802 0x1fa467b47c39206 0xe5448788e307aa 0x63c6f987c3153a)) (q (w 0x123c4818dd91c8a 0x40c1df822900aa 0x50c524812d1bb2 0x36f43758be51bde) (w 0x289c1a88df30a6e 0x8a60a6864f0cb2 0x39140c786ab1225 0x240c2028659144e)))) (q (q (q (w 0x37cc29b82290a22 0x3f2355c14d0c9e 0x2884247809d012e 0xef40158c4f0636) (w 0x42a04bc5a5077e 0x2ca44e082991402 0x34d406082f90e62 0x2760c3864f0d06)) (q (w 0x244c0408a011479 0x133426f8e45091e 0x61c04e88e3194a 0x37bc2d2809719de) (w 0x193c44b8901121a 0x1bac0a186ab077e 0xe1432c8a2706a2 0x144448184051cbe))) (q (q (w 0x193c6f985370452 0x14dc33e8dd9029a 0x36c07e409d9be6 0x28d414782e48453) (w 0x3d415486d90e56 0x1aae060864f0d06 0x68e31f83170345 0x1541eb83d5121d)) (q (w 0x39042d281a28f87 0x37cc29b8be50c5e 0x1f0a0d1cdbd0dd6 0x114c0d1891589be) (w 0x1bac4898e450d06 0x68e677814d0c9e 0x397c0af84850165 0x1ffc13c86ab0206))))) (q (q (q (q (w 0x18fc178831711fe 0x14dc32c81430d06 0x6240f188971216 0x1f0c3278ca511c6) (w 0x14dc5f28e410d06 0x36f448984531be6 0x68c48a8cef0c9e 0x240c22985a50d06)) (q (w 0x2f943178e411c8a 0x19c46f98537077e 0x36f404e89130dd6 0x3764677814d0c9e) (w 0x2cc627878c8167 0x24343178e410b4a 0x14dc3758be5077a 0x5343278dbd1be6))) (q (q (w 0x2cc6a48df28167 0x1aae1de85468347 0xe8c13c82f3047d 0x1cc458b8b71074a) (w 0x27044818ab51462 0x2eb43ac84050db6 0xc2447186ab00aa 0x40c524815302a2)) (q (w 0x225c4868def0d06 0xe141a883e7077e 0x37cc29b8e45031e 0x397a0a8c659144e) (w 0x68c1c28151012e 0x1734375890d1be6 0x534327809d1226 0x240c5b08cb4813b)))) (q (q (q (w 0xe140c38b2d1a2a 0x19643418351144e 0x53432789130dd6 0x19ec04e8cef0166) (w 0x37640598df30a6e 0x31bc32684f0813b 0x5e427984448167 0x8144f241518d06)) (q (w 0x312c01987968347 0xc26036868304ea 0x2a440b984fd16d9 0x312c3cb878b13e6) (w 0x3954036864d1352 0xbe4060850289e7 0xcc3b0804089fb 0x250445e868300da))) (q (q (w 0x37ca020cbc71326 0xd4457446eb8726 0x25d428f84f28f87 0x222c0c786eb153a) (w 0x17c441149159306 0x1a0c33e85cd1352 0x63c3758a9d0cae 0x219c1bc89831116)) (q (w 0x13dc6f9877b122a 0x2a744ba84f312ea 0x260c445818f0dd6 0x13dc1c58dc889ef) (w 0x9dc41144f79be6 0x260c27989748be3 0x222c27b8a9d0a2e 0x13ce5e38df30726)))))) (q (q (q (q (q (w 0x37cc1ba83770165 0xe2c6f944f78ef6 0x1fde0c387f68caf 0x219e25d82dd1519) (w 0x205a3fbc2f90fed 0x113420a49158316 0x219e341886692a7 0xa1a4b2c9db01e9)) (q (w 0x1122143c6570dd6 0x16c25f497580da 0x28846b68817132b 0x10724cfc9150636) (w 0x7a41298b67008a 0x1902022c21f0bc6 0xc4c651862f0bc2 0x13dc02280b283d3))) (q (q (w 0x25cc6b18df903d2 0x2a740ea8c9f050e 0x195c6e486830dd6 0x13cc326896d11da) (w 0x1166f9877b09f6 0x7540368d03116d 0x35b417485ff1caa 0x11418d8a2112ae)) (q (w 0x25cc13a8d631bf2 0x195c6e48c9f0d06 0x23b43758a9d03aa 0xb9a022c4f30c9a) (w 0x94e06080b385f2 0x27cc131839f0215 0x17fc2ca87a90e02 0xa1e0ea82e905ce)))) (q (q (q (w 0x35b420ec4e30991 0x39540368287016e 0x1142cd82531bf2 0x75432b8dc9193e) (w 0x193447686eb153a 0x10746fc404589e6 0x327c05b8d6d0182 0x94e279864d11da)) (q (w 0x94c40b818b163d 0x327c02287150dba 0x1bac54e86571b92 0x2ae2022c4f30c9a) (w 0x1a0c139805b14a6 0x1934022896e84a7 0x1ea45da404589e6 0x1b448a8033133e))) (q (q (w 0x229c49a896b1caa 0x37e413a80450796 0x1bac54e81d51ac6 0x37243418973193e) (w 0x19344b788ed0cae 0x34c4278404589e6 0x37cc2718c09008a 0x37e42bc84fb0ef6)) (q (w 0x1bac54e81d51ac6 0x37243418973193e 0x19344b788ed0cae 0x34fc72a404589e6) (w 0x25bc0ea80451ada 0x19344b9827511da 0x2a7432b8dc909e6 0x193448a8c9f0dd6))))) (q (q (q (q (w 0x195c6e48c9f09e6 0x1141c88df2808b 0x34453285ae808b 0x13ce3f48178850f) (w 0x21fa27bc4530ee1 0x271a320c8890d22 0x267232bc3d50312 0x2aa44be46eb8d22)) (q (w 0x22245e1888c8ef7 0x128a48ac88710f2 0x1594531850518e2 0x255e13a8af8926b) (w 0x267e4248643108d 0x21d24e3c3d51a95 0x313c07249e184ea 0x2bc42b440e5982a))) (q (q (w 0x284e714898093cb 0xe92048c2010121 0x24ba513c92b19fa 0x21fa51ec9ab04ea) (w 0x2a6c4ba4a53995e 0x1b44424a65952a 0x2aa673a897a9537 0x2ae63f48cc91301)) (q (w 0x171256ac2751835 0x276c0854ae98446 0x21a45d3888c93b7 0x2f842a94b1f922e) (w 0x243c32489a08aa7 0x26bc4018994965b 0x19544b449959032 0x2d6e28e84b2935f)))) (q (q (q (w 0x20725b0c3f1047d 0x1a444a34b6980b6 0x2ea448e4b7b92a2 0x19f248ec8751066) (w 0x313c2d04b898866 0xe446de45a1861a 0x2eae51482b29753 0x12fa5dac1370f29)) (q (w 0x151c00a45f18be2 0xef406080d1108e 0x7547344bcd85ae 0x2f345e389a90be2) (w 0x1b463645f198ee 0x39622f8c5f1179b 0x3044d486830226 0x151c1c78c6d1cce))) (q (q (w 0x2a741de8bc718ee 0x44e16b80150be2 0x114c5d281030a99 0x1400184fb0d06) (w 0x2f1c4d4851718da 0x44c258898301a2 0x12c41de84fb186a 0x23ea089c3bf0226)) (q (w 0x310a089c1131752 0x44c4454547982a 0x44c3e483de8227 0x17c66e084fb18ee) (w 0x10140818bf11b21 0xf0c5d68c6d174a 0xc5e389a90be2 0x31dc08987c9000a))))))) (q (q (q (w 0x260a2f8cdc109f6 0x1d842d88c6d16da 0x1a0c5e68033142a 0x26944c98941117a) (w 0x396413a8d91178e 0x2a746de81030716 0x30fc02045b19352 0x31b45d08e5904ea)) (q (w 0x144423d83c90866 0x2a746c885b1166a 0x1f244d48dbd10ae 0x370427d8c770226) (w 0x1066de83930be2 0x2ed2089cb7d01f9 0x301c4fc4433826a 0x13ec2198d088b63))) (q (q (w 0x17c66de80410f2a 0x2b3c0fc8d8706d9 0x117c3948205142a 0x6d434f86e3069e) (w 0xc7c341822f06ee 0x2b1a1b6c2f305ee 0xd4443386f700ce 0xbcc1b6822d069e)) (q (w 0x215c6e0868305ee 0x26944c98941117a 0x13ec6de8433178e 0x23ec4d4827504aa) (w 0x1043ca80811752 0x45b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,80273610948624),(8,133605495619799),(9,1961808328493801414585879240304365356576652273703064879114),(10,14362787926),(14,8377647825138995449960361045000223),(15,133053860495474),(17,118761685926023),(24,139103925928117),(25,589390329183402365469699661432475378507790),(26,11585073225236054728730),(32,1089999761744814194),(34,16242131067),(38,15906463915),(42,1089988770051088470),(55,9003105606939157643476),(56,1582191371073917348503010435743750),(57,1425551),(58,13577312604388663763017),(59,563012083009781840),(65,4722929492202868973627),(72,4726336291827668145193789743661209),(74,65288783467237556555505800),(75,8929251068402430451865),(78,9335142474671975383163),(83,792729753094307879),(84,195611453197918226425913270294),(85,71948015114477512044828670906033496086),(89,11437274089914821189654),(94,13097638680886774136866),(106,117659959230487),(114,8412692690891015602310),(117,105563586494497),(119,2596388616234354904802589407297548),(122,1288047087694594070),(133,1288047087694561294),(134,1134992873239355453),(135,1139544312159944886),(136,1540279456911474758),(137,7969898764532966408340),(138,12987084341976047943712),(144,122407096840672632358789126),(145,9335079440773021106345),(146,819738705199775883),(148,1825580289944514897476308764278790),(149,842259452384034928),(158,119859250954395),(159,38690127589024083550093329),(165,105563585888289),(166,16241868914),(168,7140235161609678654624763700576270),(170,117660630597718),(177,921139219441979310386612437042),(179,13651694112460438921266),(181,38689869442725882091987023),(183,604188189753721874775044161715),(184,12987084341976316444704),(185,1288047087694594062),(186,1288046537603203086),(187,12765696388745191309338),(188,12987084341976316379168),(204,10201079841),(207,85769423691809),(209,51684530623402246461054990),(214,100066833784966),(215,94018043199622),(216,98416089710726),(217,124804368777350),(218,14905419600110310195234),(219,92918531571846),(220,95117554827398),(221,99515601338502),(228,194621209362531),(229,12986944727638820388896),(237,1139539913509396685),(238,10847144907794660253702),(239,108816532138533191453835302),(240,100067236438150),(244,76473229105300409215787161),(246,8117553796211801292946),(248,12359895043470191624224),(250,4125806662055217741960492344610865374659149858),(251,118209782161558),(252,14508844018487257410486286),(255,1139529465866444878),(266,163425616307353245215308726278),(267,10994736874783114616842),(268,10994736881380184383498),(274,1058470171944280203),(276,65289927187888124550250631),(277,1053944579064430763),(278,329432214708955759501344260332915630850079),(282,117570471175457090184601610),(285,6288294709540321106910483858055195),(287,31738066224965565326655522),(291,12987084341976316444752),(294,129206173704365),(297,304552896775019311680098394129),(317,10588894999310626013198),(320,2028399432408039214169089823227920),(322,12148154542),(323,26297162157928485549760526),(324,1053947873639292992),(334,1338782651207984607975840436797446),(335,11289920813158069854226),(336,11289920815357093109778),(337,133605830877365),(338,1540279456911376406),(340,38688024574643932124889113),(343,837769598330101906),(344,1089973376620331187),(345,1089971177462849682),(346,7969943800531253510294),(347,1032515439619671655611281924127),(353,212523165492200682788326650029407069528578917757329434),(355,7516463135),(361,8560262133286075433112),(362,15570804917),(368,117570471193471488694116358),(374,12027736546106740891654),(375,106390194929469433955590176),(387,120960977133715),(388,1371649653956799156237780691129481582612840479),(402,16616688732437931716369072554770653190),(404,100953275899617767240359950),(405,547203653097566359689537773593),(407,123323641973908741550309414),(408,59485224696296469153607600217912557602),(410,108211921663782136115421222),(416,174245343079359018887799839951105105870879),(417,129207784546474),(419,1099011914909573335),(420,385039),(421,16980312277),(422,9335147001365508333783),(431,921139219441979310386612699218),(450,1139514620849135674),(464,138553095839846),(475,1139544861915488429),(476,11693284381335993437091556119155030637781149024279),(477,14794739153262386675778),(482,37480906756652950337716268),(486,38689205287875036433350678),(487,1053962171786944566),(491,38689205287875585987829785),(494,12027664488512367419398),(495,9335106468968929001672),(507,4722915972607826870298),(508,8412710711340798935190),(509,4828285576670432177931104467669742351640838158),(512,55616786528941771532173446),(518,9335115476168116633800),(520,12175256455500821782538),(521,262466865186225991416331493382),(522,12175328519691929477130),(526,118210788794518),(527,1053962723422060682),(528,1540278906820018198),(529,38690127670121315522838554),(534,4722848401019082522671),(537,8929210522808557289586),(538,13624508557),(540,16913375373),(541,44535254671390),(545,1504246261309063238),(546,1504246261309063182),(547,1504246261309030414),(548,1504245711217672206),(552,2596457948433337581045924848066592),(555,2596428236360868463972771453853728),(559,122406174417886809864421391),(561,127557845295161),(562,19109680895795185690677187267669344262),(563,96718788228419618752159773),(564,11142099159290017587238),(567,8412701696994047139994),(569,121510666248348),(570,12470404365078758055954),(571,2596403464562765028352817558192142),(572,12470512453668838203410),(581,8929206035155674357960),(582,247614909629780805311978291224),(590,1139531115805499549),(593,1540279456911474710),(594,1139531116543705242),(597,133605831155925),(601,316941969902793790093026131999),(604,12765696388194831515674),(605,316932297315451567319791353870),(606,4722915939618451013646),(607,14508844000472858901004302),(609,68916704763853643288092819),(619,123314123386405014953541657),(622,1026940026482163865),(628,76473524226176294021570712),(630,123616834470152191827386402),(631,38689205305893830237872153),(632,981883686357368922),(633,1585337444088905760),(635,4612194984015663063088),(636,100058712563728),(637,133056612221051),(638,316932297130984126582695862286),(639,11179235868758369755168),(640,7160294778276210400456988401565755),(641,316932297167877614730114940942),(642,4722915975356673097760),(657,123314123386407213708361757),(659,29319845722916825407553568),(661,123313975794438577060413468),(663,11585118260682304167978),(664,1026942225773822109),(669,12987016787981636993041),(670,9335147001362890719400),(671,38689205310393034637303825),(672,10551803340134145040406),(673,4722915952814201389078),(675,8412683683695116607623),(676,316941969902775771846964092950),(677,4549806655356813774617112663118893514687528970),(678,316941969902744220258676195350),(679,302092129818918422061672448022),(680,109412398870107956041179215),(681,38690127643082122552664078),(682,1139514622124294256),(683,26599578080272879938953242),(684,4612167956920005230624),(689,28992077946),(690,28186771578),(691,27918336122),(692,28723642490),(693,28455207034),(696,194620672491619),(697,194621209395299),(698,11806479192865622130736),(699,1917155),(700,1982691),(712,963141229284181177200663519247),(720,564562320547349111927666278535),(721,1621357445551554600),(723,15638003880),(725,316946805790526174150630047758),(726,792320315381066004991593152541),(727,10551929453568162258958),(728,279794095989347741577211330592),(731,13356510174086020554794),(740,316946806048744554688024010784),(746,35365286459720864111280180),(747,2535581007851665260734022372622370),(749,34712091304463106807660369394347935324742397526082),(750,307042076882487431396084695084),(751,13429788193594314162220),(754,4442347877523953975019148354519062),(755,1819518574713471015),(756,837771247731761298),(760,8929278072403780395122),(766,7707632599821125204926016757661747),(775,950361788171845811),(776,963853889651286094),(782,11585037196439035723823),(784,1675403390463148084),(785,12322861933837510909966),(789,1139544310817661106),(792,9298249009618260492488),(794,1026942225639629000),(800,1056798),(811,255044967790932804961032200217),(816,96718788498638895130804256),(819,11843201539279130247199),(832,138554170359931),(834,4612194960923368480800),(835,139104060121269),(836,827043686533867342118183862342),(843,14351864145614343323654),(844,21436154476303134535663187721095340074),(845,14499438098204019736582),(846,14647012050793696149510),(847,14315123789751604543522),(848,2312442300355490579888528234397714),(849,14942159955973048975366),(850,15089733908562725388294),(851,15089887040847405711394),(852,1508763056686546982),(853,1026938926030594183),(854,4722915975356673032224),(855,3547451),(856,2064513),(857,3318025),(858,138548935098401),(859,4237315833064344087779009381475393138711920706),(860,968374535333167216),(861,3514641),(862,3547409),(863,9335147001363427688605),(864,3449113),(865,3514649),(866,3547417),(867,14206428078128464511811598),(869,86441553801713007995387935),(870,105565598990369),(871,3416349),(872,1612380482799722566),(873,8296332496021207130562548075782162),(874,940899716574077698798218870841),(878,3514655),(879,139102986395829),(880,851282596369686674),(881,14647165183078376472610),(882,14794739135668052885538),(883,14499591248083033849922),(884,10588822942266880737311),(885,8657879137),(887,3186987),(890,316946806048821128527683649568),(891,316932297315451575566866890784),(894,38690127697123120064577550),(896,3547439),(897,34156139369260888915304480),(898,282280554095039643588122443799),(899,109412288162616966606446603),(901,3350835),(902,1589801458478759958),(904,16624574905800796888285198),(907,3547447),(909,307042983687456028022492430370),(911,38690127751168515153149978),(912,3416379),(914,13429788193594314154028),(915,13208332681418425950255),(917,2515266397298923014271456770277404),(919,80273610948638),(924,3547457),(925,3187043),(926,14647165200672710262850),(927,846853145309220565352855535686),(928,4722915939618451046422),(929,13024234552343113728032),(930,14942313105852063088706),(931,15052993570294320398402),(932,3219787),(934,3252579),(935,1053900593431191631),(936,3252585),(939,1612413468148555846),(940,10551929453568162258970),(942,12765561280205473407007),(943,3514703),(945,76170370280882236046180384),(946,3187027),(948,3318099),(950,1094495670428213395),(951,2842967),(952,563012083009585200),(954,3514711),(957,128650578780256),(958,138554169466976),(959,1504253408134668358),(960,3514715),(961,15827815375333176762400),(962,2515266406971510306941989988876316),(964,80273610948710),(966,127557845721241),(967,13023977838920633810992),(969,1058466873409683661),(972,80273610948720),(973,1053922586415644778),(976,2941281),(977,454634856505781752285016908601761049657410),(978,4722915955013493080090),(981,282270278373146871828672757766),(982,86447493819953321846505503),(983,19109924334234076596652248870003597359),(985,316941969902739739749866799121),(986,3416427),(987,3481963),(988,1634837454752464918),(991,12618090910408166268950),(993,139102985756733),(996,1139536064883155144),(997,563003285842886688),(1000,1139540462862344349),(1001,3449203),(1002,12618090910408166268998),(1008,3579060201952221806617),(1009,38690127629586719383674911),(1010,31435871780660690543067206),(1011,684577383084515351),(1012,794705),(1013,24764219514),(1015,139102717935797),(1016,1026919683100868776),(1018,227057742012475),(1019,2398324455051618361358),(1020,11437373169657520209951),(1021,4722915955013493014554),(1022,96718788228419618752167965),(1023,42040648776650256785112738020697964576),(1024,1950089428668301334),(1025,1245217),(1026,1277985),(1028,188030850195478),(1029,31243321878943707634555287773012210295862385197087),(1034,1089987120515678387),(1043,100063074705447),(1046,12765561280206010277917),(1051,14020088509750865256508),(1062,2150183023526277184971203076702218),(1078,1504263854031978510),(1079,562985691509030944),(1095,4612122915974116933661),(1096,309514329630138468605683433504),(1098,819735405792378934),(1100,837749804301860922),(1102,864790096045736000),(1104,80273610948686),(1105,106390195001530327400448017),(1106,963869287847886934),(1108,4722915975356404596768),(1110,80273610948704),(1113,316946806196318507277968867360),(1115,108202661326189092844003375),(1117,9298249009618596069576),(1119,108505815185859775874834502),(1121,1135006073687965820),(1123,21270183535849124402519964961644871712),(1124,837769594638655542),(1126,1932092074401251350),(1127,2312442300355490579888528234397719),(1128,4722884455657577693222),(1130,14020088508102268911676),(1131,279798327561762288056119066655),(1132,123615100291544634567647238),(1133,940931148534693687421135396896),(1134,117269494144196338226946082),(1136,96718788228419618550841369),(1141,1427413769444808398856374965614415560134901792),(1154,7896044216647773003834),(1162,13577938674006167920670),(1166,4340911070100446964950902803529754),(1170,4722915985803577147474),(1177,2312442301262406305528384630046738),(1178,4442229027421943390088783888384022),(1185,4722915985803577016370),(1193,817074581993870206836018864138),(1195,111225787599529898595065903),(1196,106390195001530327132397600),(1199,7302553856236453104770742550421544),(1202,1589788262728417302),(1203,1135024762096869462),(1210,12322780866295170981919),(1226,430849077021854223637193941014),(1231,1135040157205880856),(1239,119855022604347),(1240,13429788191944845393964),(1241,12885303343),(1242,12322934001327489499206),(1243,196819561537603),(1244,196819561537571),(1245,11142342353119804121105),(1246,3383655),(1247,2941249),(1248,3383583),(1249,2629919),(1250,1630370142498668579),(1251,103367400792108542871592982),(1252,2941231),(1253,4722915957762339242016),(1254,2941215),(1255,4501442438886804815897),(1256,1094495120471548102),(1257,3383599),(1258,2596433184796295188168745448374294),(1259,12986944725439260139551),(1260,981886980193509403),(1261,1589788262728384526),(1262,279803768724178316658479456278),(1263,10551785325185745502233),(1264,864753254150823966),(1265,139104530301148),(1266,28724166778),(1267,6510223390),(1268,3481959),(1269,4722929499901061333084),(1270,819754099772031030),(1271,127557845917849),(1272,981904030141407378),(1273,3547423),(1274,111526358554691710335696904),(1275,11142297321521979711530),(1276,11806425149669892284448),(1277,981870488190722141),(1278,10551803352778528759833),(1279,91300373395483912796995860484942934075223104395755526),(1280,14955417426364607916704153666395979791),(1281,864776897878794299),(1282,8412683683694915035271),(1283,128657491705979),(1284,10551893420373029634070),(1285,12618090908207934595091),(1286,11142315338119512449038),(1287,1572897),(1288,1094477525801844870),(1289,117657945636953),(1290,14508844018487257410519054),(1291,233104854622267),(1292,10551974489564368805902),(1293,11677474865),(1294,38688024552122086167142425),(1295,76472675527300427052957836),(1296,127557778735257),(1297,139104530088114),(1298,4612194984015730008106),(1299,792357794553531453796044374048),(1300,139102986346675),(1301,3514721),(1302,279803768724178326555694850080),(1303,120960977551507),(1304,3481935),(1305,4722915948415617941542),(1306,3449143),(1307,316941969902739716659048824849),(1308,38690127697123120131727374),(1309,255041945181199821217651351566),(1310,1135012667535532079),(1311,138553096355963),(1312,58034859384967678117806102),(1313,10588980569902770634778),(1314,38688024556625135568863249),(1315,37782289463144991374442527),(1316,707150362641645626),(1317,1134987379708313724),(1318,15975092057907826737166),(1319,4501514496481178279968),(1320,3481903),(1321,138553095594014),(1322,3383607),(1323,240186664156269352916145717279),(1324,316932297130984129881297854486),(1325,4722884429816101527578),(1326,1292563332980850710),(1327,38690238463189494776291420),(1328,16980418780),(1329,3449175),(1330,23879015370789649801011222),(1331,10551803339584254976022),(1332,3383639),(1333,16926990841650492131688462),(1334,86441406101644783734988825),(1335,9335079442422691348680),(1336,106390195055573522660458525),(1337,3416445),(1338,134154848501913),(1339,247607352773352924822072737816),(1340,14315123807345938333762),(1341,16980418748),(1342,139104530137272),(1343,16309330098),(1344,86446239720557494717898774),(1345,38690238463179047737491485),(1346,986407080079843475),(1347,38690127742182208834232352),(1348,302075505649890532680580415510),(1349,139104530219186),(1350,316932297315451575566598406158),(1351,4722776342873476685846),(1352,3383631),(1353,1860102650487037974),(1354,10551893420373096783894),(1355,2941271),(1356,139104530268376),(1357,56080395001871),(1358,1425454),(1359,1134992872366907451),(1360,837755299443515453),(1361,8929061886975671803965),(1362,1927607717233958943),(1363,1053905541636317214),(1364,15369502753),(1365,316932297315451567319791386638),(1366,1616822506151526422),(1367,1094498968963309715),(1368,4722915970408535080982),(1369,1876152),(1370,3481969),(1371,129206173802669),(1372,81),(1373,8080646800016091431062),(1374,9335147005764158841032),(1375,981884780365078567),(1376,68916704763853643288092822),(1377,1427413767118334867879931445728785172833493021),(1378,27918860410),(1379,2170465435547780508135207559380998),(1380,102266997989522),(1381,3416435),(1382,11142315338119445266446),(1383,316932297315451575566866841614),(1384,64684246423623442796642318),(1385,31435871654542306642878486),(1386,38690127742164614500442144),(1387,42884107853839),(1388,6442835983),(1389,986406529451647123),(1390,128104380047494),(1391,98416425255046),(1392,990912328639144083),(1393,139104060407989),(1394,1135007169910759478),(1395,255039526407083772286255489046),(1396,1062978719843836079),(1397,304559546199127141609543827481),(1398,601707171482019217629267410998),(1399,139103791669429),(1400,1572993),(1401,4362477615),(1402,4722915957762339307552),(1403,1094495120404332698),(1404,13577366650333239574576),(1405,3449191),(1406,1026942225639637192),(1407,10551947455322220896270),(1408,70428341662725044251754574),(1409,1053963273782313099),(1410,127557845844085),(1411,119853277724753),(1412,10551893412126692392977),(1413,125906967773336),(1414,102266997989527),(1415,1098999819476074648),(1416,2028404386284037923462673126735878),(1417,58337054090517623562469515),(1418,16376070249),(1419,100949475365906288218857546),(1420,279807093454708262015361998880),(1421,986403780672577675),(1422,8006855301971831169081),(1423,86447494099214436525146126),(1424,34156139369260889183739936),(1425,1094495120471548054),(1426,1139539913039519898),(1427,1139544861848600780),(1428,304552896922633806013477945366),(1429,106390010462029247152390169),(1430,138550948356198),(1431,16376332457),(1432,118211594494102),(1433,100059182391311),(1434,9335079442422691332250),(1435,304559849242337851056201089046),(1436,120410617782426),(1437,10551929440923711389721),(1438,94904624852840169098043423),(1439,123617277192009961460531234),(1440,10551947470165694996502),(1441,100953275899579284265820174),(1442,10551893412126692425745),(1443,4722848418613416312911),(1444,563003285842837578),(1445,2028466290842674116885172300431366),(1446,14362001441),(1447,118211795894472),(1448,7505387856700126030729720984199195),(1449,13356005721448725102666),(1450,316941969755201819257287737366),(1451,8929282598544671334523),(1452,96718234826095207838384153),(1453,316950432567998533234344591391),(1454,16617114724944771795730637837180223498),(1455,10589007612394074669088),(1456,31738066265497961972989986),(1457,68916704768357243251392650),(1458,316941969755170293510409076768),(1459,1090000867967975594),(1460,56078247387151),(1461,1099011914909311159),(1462,12322934001327489499150),(1463,10589007621191241433136),(1464,13577312604388730871887),(1465,109417084343102678267330634),(1466,1062978719843696715),(1467,8412701704141543784598),(1468,8966135548799832473746),(1469,1056846),(1471,133605831123154),(1472,4722915952264109932566),(1473,12507189738243388162054),(1474,124524082295749764014538784),(1475,12322785372643577421855),(1476,1139531665762771132),(1477,10588940058398791647246),(1478,940873120095352198417707663405),(1479,579393721486876025016562384936),(1480,14564253830),(1481,128107534418070),(1482,11843386209406324244512),(1483,563013732679901244),(1484,15569985593),(1485,118211594076294),(1486,118761685926088),(1487,145657470096019569166547312004427082432546),(1489,111225344855148633803726895),(1491,10551803340134145040398),(1492,133056611934331),(1493,9335142493365351112850),(1494,8929215044004330766538),(1495,458071970269077539887304269856),(1496,2596428233035990418629316967653398),(1497,986406528176251014),(1499,1139544860908806301),(1500,138554371571883),(1501,118761685827607),(1502,13651694063531701583954),(1503,1094498968963571890),(1504,73450582456316567458594962),(1505,111225787599529900205940815),(1506,134706416558269),(1507,16241279009),(1508,1053944573828915243),(1509,86441406191734919298015257),(1512,13208337187768711700559),(1513,16617236416925606785221221818539524102),(1514,1139536064882999453),(1515,9335151499467107565724),(1516,70427898814747242860322966),(1517,1026919682631098536),(1518,102258474098735),(1519,11031603344631304355874),(1520,19261292666),(1521,24181431311140196295327758),(1522,1139539913106366621),(1523,134154915586201),(1524,133606233612469),(1525,1139544311555875029),(1526,4722915939068359655438),(1527,4722915980854633775146),(1529,1089933787825561671),(1530,8670996655769617359051),(1531,11437499272096421175334),(1532,29922832695026112912244742),(1533,7505328437694192634765444486185044),(1534,13355992207350704087117),(1535,8412584596254762442891),(1537,133053457252416),(1538,13318999609771288756258),(1540,139102717911193),(1541,851282595832750218),(1542,8966104026352293486731),(1543,1058466873409495179),(1544,8670987648569556943002),(1545,1067481768171782315),(1546,125358889951436),(1547,100062000963623),(1548,38690127589032329954451478),(1549,4722915957762070806560),(1550,13577312602188029632529),(1551,9335119983616638787799),(1552,9335147000265929572564),(1553,15369683096),(1554,12617969311018801094687),(1555,9298217483320551882939),(1556,11806479192865622065184),(1557,118761684885527),(1558,20771215915288153484462613428554760226),(1559,15369650290),(1560,120960977158219),(1561,1067478468093370536),(1563,38690127715139717798682650),(1564,1135036313882042570),(1565,2150183021712667094620374800023562),(1566,5132048863735617558399015934558322),(1568,102265051004955),(1569,972895730502393991),(1570,1544778657955364878),(1571,102265051283483),(1572,130306826453197),(1573,12987016787981905813536),(1574,8634062617628936134794),(1575,125358889861273),(1576,118211594469399),(1578,13355929156955920621615),(1579,4722884447410435317786),(1580,16376332488),(1581,128107601912018),(1582,12886179873),(1583,26296202859679909463449614),(1584,13577366650333306880080),(1585,128651115626587),(1586,26297162157915291007500302),(1587,111228259463236327041671215),(1588,837768498281513018),(1589,105557411618831),(1590,133056611442766),(1593,133055739748507),(1594,98967590600734),(1595,133056612311163),(1596,117660629655616),(1597,981886980864598043),(1598,995415378779332754),(1599,65289410570967669760229511),(1600,22482518138),(1601,1139539913509019818),(1602,1139539913509036205),(1603,104576584920183399508426778),(1604,119859653066785),(1605,224308023312483),(1606,12322906976431257542726),(1607,1094492917018550406),(1608,139104530301116),(1609,819718361281486902),(1610,819702966239420470),(1611,7969961829223346929810),(1612,5839052830),(1613,1058466873409249419),(1614,13208386729564038815782),(1616,11142342363015744405542),(1617,139104060137653),(1619,1135009368933851207),(1620,990912328639144093),(1621,1139544861982810317),(1622,138546787393617),(1624,139102986633397),(1625,10551749296938616569873),(1626,133053390217232),(1627,138550948356126),(1628,12281397278),(1629,109412682375302),(1630,1139539913106628796),(1631,100062068351030),(1632,108202698242195238399959087),(1633,138546787311687),(1634,972895730435014790),(1635,8707921672960638042284),(1637,1135036313881641130),(1638,109412288162616967747461162),(1639,111830139842387969061904471),(1640,124806650757288),(1641,819684821075894287),(1642,6862891440529069260833),(1643,1094495120471548039),(1644,123615100178952994481725446),(1645,1012654900665982928595003260938),(1646,990912328102273181),(1647,133056746578090),(1648,102258474082319),(1649,1058466323049701515),(1650,1360206940273500198),(1651,153824247165813226898073070772647151149090),(1652,62126769446942),(1653,139103053717688),(1654,3288719390),(1655,1089973374606598168),(1656,120410617364555),(1657,11437499272096421175318),(1658,124806986391724),(1660,1053941280395296874),(1661,1053944577587634200),(1663,98967590600782),(1664,100060793004071),(1666,981870484633411611),(1667,139104530268344),(1669,128655343706227),(1670,1026922431410167961),(1671,8633913996085943459883),(1672,98967590600800),(1673,837732760126152755),(1674,963872585039691799),(1675,5608057922228349820951),(1676,12885540897),(1677,98967590600806),(1678,58035154244601798247841814),(1679,8966144560948835467414),(1680,1094502817254269129),(1681,1094502817254269082),(1682,100949106358957323512569887),(1683,11437373169657520111647),(1684,3367548648892260790728930442054176270729756678),(1685,869298093987987513),(1686,981870488190181403),(1687,7084369463005371957271),(1688,1139539913509134509),(1689,96718788444595699669393440),(1691,11437247068317056942099),(1692,11585104777371481120794),(1693,37782510941178460310331409),(1694,968367938397724810),(1695,23878056036510077672480790),(1696,11437499272096353927190),(1697,6125867112462955829451635313467406),(1698,111829881506892948957519927),(1699,9335151504965135564988),(1702,31435871654537908059422734),(1703,1876184),(1704,96721149956649937485103136),(1705,109412398870107956040917039),(1707,279794095952431733781381193750),(1708,12322888959833724805134),(1709,12987503193784427610144),(1711,15975317252734481530905),(1712,122408351372412926619615298),(1713,316946804609785917051181981721),(1714,2373324208112046637570628149190690),(1715,747805852612901954708832616486),(1716,133605159870645),(1717,123315045737123898500644930),(1718,8043744286519219970071),(1719,1058470171944239243),(1720,27717009530),(1721,222109000056931),(1722,119859250946183),(1723,138550948356208),(1724,6863008500583537827867),(1725,227057742094443),(1726,133053390217294),(1727,1139544312159510685),(1728,15680281961188467425322),(1729,289712427452832603640900894772),(1730,9335147001364501430425),(1732,562985691509047338),(1733,309514329630138465305336471574),(1734,106392187177829944342790176),(1735,139104530170044),(1736,133056611442718),(1737,104576584884154602153959450),(1738,133605159772313),(1739,139104530284722),(1740,138554169581680),(1741,128657491189872),(1742,13208332681419566997542),(1743,138553095839856),(1744,107295856132375647535620130),(1745,16616688715104353277841031299877453839),(1746,128651249950798),(1747,1139540462795194525),(1748,98967590600816),(1749,7084234324779578548257),(1750,119859250683920),(1751,9298212975316300472413),(1752,7018312956572696138332952435539994),(1754,864793391291850816),(1755,1026919682966642856),(1756,108203104088588605979025455),(1757,8633913994994351669371),(1758,133056611958907),(1759,1089999767046414422),(1760,138554707361915),(1761,128655343706190),(1762,819708462119526417),(1763,128655343706142),(1765,138554170097787),(1766,837722860897443871),(1767,138550948356203),(1768,1053944574902657067),(1769,138554169581598),(1770,1134975283401990191),(1771,5234892847),(1772,133053390217246),(1773,119859250683934),(1774,129207985717422),(1775,9297996781647895527547),(1777,138554706968699),(1778,123314123386405015691821122),(1779,85772108431393),(1780,309514329630138465305269288977),(1781,9335151497266473664664),(1782,4612235510913610022941),(1784,38690127697141264691093526),(1786,16926990787607296603275286),(1787,981886983549706264),(1789,981886985562972214),(1790,61578490273863),(1791,235303877951601),(1792,138554169466958),(1793,846853145309220564801958363154),(1794,7545373322991911837039634005057588),(1795,40213629601963220786740203988745314336),(1796,128655343706224),(1797,255042247670909137507758366745),(1798,9335115480016877224109),(1799,9298140900131283918875),(1800,166074412009839068039427271965867809964063),(1803,6491138615640113003696900110884896),(1804,1058470170803527819),(1805,119859250683982),(1806,1000289707586574404256400736290),(1808,8043618117555973234715),(1809,8043618171433854951451),(1811,76171255918323485374070989),(1814,15680196381248863199246),(1815,138546720432240),(1817,9298226495469085237418),(1820,1094495670428688586),(1821,15975362285431414972430),(1822,119859250684006),(1824,8929061900173704495227),(1825,133053390217318),(1826,133053390217312),(1827,102262836715632),(1828,133053390217328),(1829,128655343706208),(1830,100949475365906288218857486),(1831,12886147105),(1832,7084387477404552478753),(1833,65289927079803932852248712),(1835,12765561280206010277919),(1836,1089999765570019392),(1837,981890284366291008),(1838,1053947873034772511),(1839,1139531116342124698),(1840,105559962165281),(1841,119859250684016),(1842,1666398940054568995),(1844,133056611442790),(1845,9298023790046486437952),(1846,7084401006901038776476),(1847,133605830647955),(1848,138546720129083),(1849,1135009368933523471),(1851,990912328303599755),(1852,34154552733070276633559054),(1853,990912328974688403),(1854,981890278393331745),(1855,128655746220065),(1856,61579160985631),(1857,128649974784033),(1861,279803768724178321057532600345),(1862,96718788444595699669467183)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568226 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x75411682531045 0x39a45d488fb178e 0xf7a116cd910be2 0xd3a129c7c91cee) (w 0x1e3210ec377043a 0x139c604800b0b4a 0x1a0c6c88d63108e 0x94c73481d51352)) (q (w 0x13ec6de8c77045a 0xdb65d488fb1b82 0xdb40e182b30439 0x10cc6e0822d0012) (w 0x2ea427d8dbd0082 0x2a72020cdbd1806 0x36f4020821d8726 0xefc3168d468083))) (q (q (w 0x1a0c0368032845b 0xf7e02e881e86db 0x10ce1df847b1669 0x207a2f8c3931b79) (w 0x2a746c880c1148a 0x2ea447b82f90be2 0x36f41b98e590d06 0x1ca6020864b1b82)) (q (w 0x30923c6cb950745 0x8a23cac7f90c02 0x94c73d879b016a 0xd2c2d28201178a) (w 0xde42718a2114ea 0xdd41bb8cf90636 0x9cc02d84768453 0x9fc4d142538d06)))) (q (q (q (w 0x8a46df80d10976 0x31dc27d8683103e 0x36f41b98e5906a2 0x210c5d488f71b82) (w 0x8a6020864b0e52 0x10432583df18d9 0x25fa114cd910452 0x39641148863032e)) (q (w 0x104325837306f2 0xf22114cdc11b7a 0x2dbc5a243df8a8e 0x114c40f868304fe) (w 0x17344bf89a318da 0x40c1148dc10cfa 0x192c09988630302 0x13ec6de8d910082))) (q (q (w 0x541f08ac088ef 0x2dc06080d11086 0x1d3c63644bb91ee 0x1f2463984bb0a9a) (w 0x4d409b879b0a66 0x6040818c771752 0x36f46c8813310c6 0x13ec23b897f0a2e)) (q (w 0x1a0c020864b1b82 0x2a7418489a28303 0x24f445a898b0be2 0x218c4bf81970a2e) (w 0x31b4020864b0a6e 0x11de27d8dc11b22 0x12ee1a783931825 0x144425d80a31755))))) (q (q (q (q (w 0x60423b867d0a1e 0x8a46de8dc109f6 0xe2c49441819752 0x36f4020864b0302) (w 0x606341891c8083 0x102114c5891865 0x194c49444779b2e 0x15dc5df44fb91fe)) (q (w 0x17c65958d508a8f 0x1ca61c884771b95 0x207a3a7c2751ba1 0x218a423c80f0ca6) (w 0x371a42bc8510ca6 0x63442348678306 0x392a48ecdc7108f 0x1442423cdc7108e))) (q (q (w 0x4cc29b867d0976 0x12ee423880506f2 0x39fa49ecc6312d1 0x24f425d8e7d0ca2) (w 0x12ee423838b0976 0x2612423c38b108d 0x12ec4978dd3031e 0x39746e9493d908e)) (q (w 0x211c49e86450976 0x1e6c3228a4a8977 0x7e1c5801e908f 0x29b249ec6250c25) (w 0x1a34538417d82fa 0x29160028bb2934b 0x34ca330c68f0cc1 0x1a444514a6d8d26)))) (q (q (q (w 0x8b61e3822c9147 0x153a4acc69112b1 0x1944666454f8c9a 0x16b634985ac94e3) (w 0x3132560c6911709 0x61c27e4b358012 0xf1e1e3843289fb 0x1bd2219c1db1c4d)) (q (w 0x63451b46f58d22 0x11463458450946f 0x115a5b7c1a71875 0x1a4c6b144578d2a) (w 0x25e0e0809696fb 0x94a0f4c1c703d1 0x62427742538316 0x1a2e3458a5e89df))) (q (q (w 0x2ec252fc68d1505 0xecc5e94a838d22 0x2e560228db0970b 0x289a1d9c3b308c9) (w 0x353c318446595e2 0x22ee6a788ba8c63 0x14022e4c6930b91 0x63c18445018caa)) (q (w 0x1a4e34a87fe8613 0x1a561cb8af10749 0x1ffe08589c10e62 0x16aa355c3c10d55) (w 0x1a3c04145ab8d22 0x1a3e3488a868107 0x29022d0c0d90b41 0x3740fb4a2795e2)))))) (q (q (q (q (q (w 0x16c1398aaa81bb 0x151e2a3801483ef 0x1082520c4e319ad 0xc3c0034a879986) (w 0x2b9447b4aab862a 0x191425d87ac95cb 0x2a1a3d6c72915ca 0x27cc3d64a878eee)) (q (w 0x15dc30c8461150e 0x2b9402089a701a2 0x17414347ad8e52 0x11844a7881f07aa) (w 0x1042bb899b0c32 0x2b943d686450976 0x1a0402085470e52 0x11de23b8dd30e52))) (q (q (w 0x12ee1bb837519a1 0x324205ac14f0169 0x42a21bc67b086e 0x53c07e45479716) (w 0x53e1ae8b8c81fb 0x2062394cd051c41 0x15dc27447ad80ba 0x26743248df0950f)) (q (w 0x2e2e48989ab12c6 0x2e364c286491211 0x35625d0c06d1119 0x35c2354c3d50d52) (w 0x2e964de8593194e 0x24225d4c4d316c9 0x37c0dc4bab9ca2 0x191c47e4bb181c2)))) (q (q (q (w 0x20e406088ec9767 0x4f40218164976b 0x224443a413d8282 0x50643e8873111a) (w 0x1862448c11f1b25 0x2a725e6c487055a 0x2f840b94bcf8692 0x2f8615d87aa97a7)) (q (w 0x23b447e8d3b1019 0x22225f8c8e910e2 0x93c3f842c7858e 0x30065458d8f13c6) (w 0x300e0bd816118b9 0x2b0a603c08116f1 0x19542a9451f8a3e 0x363c12789e28aa7))) (q (q (w 0x2b0e584880e849f 0x50443a8ce91111 0x304e26e8e528283 0x228a349c27f0d25) (w 0x22cc39b865b1456 0x22ce13f89cb074a 0x2552612c0c10151 0x1b44a84c338a3a)) (q (w 0x191c4c24c359112 0x35c0524c3b92d2 0x21441b48916814b 0x2ecc55f4a9f953e) (w 0x57a1d0c3a103aa 0x30cc4a2413d827a 0x4461ea81109867 0x19464b686511319))))) (q (q (q (q (w 0x11dc340833f1b1d 0x1140088a07008a 0x231e1ac88c6987f 0x8a62e182290b95) (w 0xcf41ac82971359 0x37f44a8433b8676 0x23d40688884935b 0x390418b8388989b)) (q (w 0x193c47d4c5385a2 0x71472048fb91c6 0x3762631c1c70382 0x3914677845307ae) (w 0x31b66318683189e 0xf0c20b85331759 0x378c020804518da 0x30f25f9cbf30962))) (q (q (w 0x305426f8579082e 0x1545f989a8987b 0x378c0208045187a 0x2f2c54e4bf398c6) (w 0xe3447f83951972 0x1e5c4f98bf30c9e 0x91404e83889797 0x2d9c33e8ae30092)) (q (w 0x105c2f08533164a 0x30f66f18041008a 0x13345e58bab12b1 0x313c6778c1500aa) (w 0x2fcc327838d187a 0x193c722891318c6 0x1e546ec4bcb97e6 0x1e5c3c5871714d2)))) (q (q (q (w 0x33bc5d5895905f2 0x313c02a8e451226 0x318c47f8c3d182a 0x23ec5f9864f099a) (w 0x2a0c6ec47959796 0x2d5c04e4c6d9226 0x378c02080450a6e 0x2eb460f8b66813b)) (q (w 0x143428884a10092 0x302c5b34b578836 0x302e20b85e10cfa 0x33bc062819318d9) (w 0x318c60a8c4f00aa 0x2a745e588fb099a 0x2744288795071e 0x302a5e5cbf30c9e))) (q (q (w 0x39125abc53316ae 0x1e541c78b571796 0x318c6f18041008a 0xe3c60547959afa) (w 0x14cc5928c3d0092 0x105c6f185e116ce 0x244a5e5c041008a 0x1fd47284bf388a6)) (q (w 0x2dc459087c5178e 0x391428b8d7d1c92 0xc442cd867b0b9a 0x1fbc31b82d10d0e) (w 0x18bc3ca86831812 0x314c31d4c0b9bc6 0x1034316822d0bc6 0x378c02080450792))))))) (q (q (q (q (q (q (w 0x2745e5879518c6 0x1046418e40983f 0x376261ec5791bc6 0x31b667788fb1d16) (w 0x39245c98d3d1762 0x378c6428a9d1afa 0x88602082210af2 0x31725d8c05f1969)) (q (w 0x1e2c47d8179071a 0x35643548a9103aa 0x145c11080551762 0x2a7461e82450cfa) (w 0x35f464285e308a6 0x16942bc8e431c82 0x1a0c2cd8e45183e 0x302c04e8de30082))) (q (q (w 0x65c51642219c92 0x1a0c06285488d53 0x214435488fe8a93 0x24b45518e068d53) (w 0x193c3544aa3978e 0x145c04e86831546 0x27bc63646a99c8a 0x18fc17886a9071a)) (q (w 0x145c1108e490f2a 0x86c54e8d7d1c8a 0x39042f182450cfa 0x9166f180411816) (w 0x392404e86a903d9 0x15e46428a9d1afa 0xefc1f28005091e 0x302c72085e3081a)))) (q (q (q (w 0x318c5e58de30082 0x114c2a443e5808a 0x19f467785171c8a 0x1541f2838113de) (w 0x35f41108e490f2a 0x378c6058e410bc6 0xf961e588fb0082 0x37643898a3112e9)) (q (w 0x121426280b705ce 0xf2c1f283e10372 0x318c5e5840d0f2a 0x2d9c6be841b080a) (w 0x75402285e3048a 0x1042bc8c85153a 0x23ec6058e411bc6 0x36c16943e59c86))) (q (q (w 0x121433e81b90702 0xb4e26484c10a0e 0x35f42028b171c89 0xc644fc892c9547) (w 0x3142ff8cef178e 0x2bec17382e3116e 0x1d843ad87390e2e 0xf9416980551546)) (q (w 0x390c6428a9d03aa 0x39243ca88fb0af2 0x2d9c6be841b0442 0x302c72085e3048a) (w 0xbc402280411bc6 0x23fc327892c85a7 0x19f41a88e8c87cb 0xf946f186830d52))))) (q (q (q (q (w 0x2a1462181b88bff 0x2a447218aa300aa 0xe5454e85ff0e62 0x39243ca82d3071a) (w 0x106c6318bcb081a 0x178c1228b671afa 0x1046f18c0b1c82 0x1e5431f82f1008a)) (q (w 0x117434940558442 0x9167228de3196a 0x2745e3864f19a9 0xbc41228e4885a7) (w 0xb4c04e81bd18a6 0x15418d831707ca 0x1563ca82210c7e 0x24ba04ec8c911f9))) (q (q (w 0x18d412642218c92 0x2cb465387e4848b 0x5541c6801485a7 0x1f242c2834682ab) (w 0x2acc18c838887cb 0x71c0e28c2314f6 0x189429b87c907ca 0x25b432a890c87cb)) (q (w 0x5c40ca8dac8bff 0x166c2ca87a71456 0xc5c2668d070d27 0x316471e856d03aa) (w 0x43c6fd8a9d19a2 0x1a0c1c6838f06fa 0x21644b48a070a2e 0xf9431285ff17aa)))) (q (q (q (w 0x169c16a46a980aa 0x1aa41c44795837e 0xf943ca85ff17aa 0x18d455b46a980aa) (w 0x281c32a86a918b2 0x15431283e50bfe 0x341c3a181708d53 0x31642d38197099a)) (q (w 0x1a0c0de83b71cb6 0x1d0e50380550c4a 0x38f42b681d50d25 0x37ec54e8d07099a) (w 0xe3c18b8b2f021e 0x1d0c1c48c69071a 0x1e5435488511212 0x281c28b868306a2))) (q (q (w 0x18941f285ff17aa 0x12a41a5469380aa 0x2f5434984a997ae 0x15431283e50bfe) (w 0x288c1658cd087cb 0x2a5c21042cb927a 0x5541ea80c50b26 0x37dc2b680111c36)) (q (w 0xc14189810f1bf6 0xb2c2308e3d0b36 0x14f402a8a070bc6 0x11cc1f245ff965e) (w 0x1dd406a84208d27 0x1aa61ea85930f4e 0x25f443081971641 0x15b4354899d124e)))))) (q (q (q (q (q (w 0xc1418981ff021e 0x554230853d1ad2 0x2cbc2cd8d210596 0x1543128a9914fa) (w 0x3142f243058782 0x52c4a388e9106a 0x36ac123414b8d06 0x6446a846a982e2)) (q (w 0x1aa442d89211076 0x1ddc53487390f16 0x31442041918d06 0x64408884a311ea) (w 0x141c0a5c5090296 0x2fa457782cb08c2 0xbc428b8055037e 0x145404f8ac88323))) (q (q (w 0x11840a542cb9446 0xc5c08785bb0596 0xbc40c8853d0616 0x137c1ff8155161e) (w 0x178c18284cd09ce 0xf0402a86250a2e 0x52e34985cd07ca 0x29a425180c31b8d)) (q (w 0x6462698b2b0f16 0x554165c48307f1 0xf0428b8b0d0322 0x219c1f283bd08ee) (w 0x52c3498e4b10ae 0x2c3a0c8c0551922 0xc163128d071a42 0x11843a1c5771279)))) (q (q (q (w 0xf9467d83050322 0x154648814b0d26 0xabc24487428323 0xc40c88d85061a) (w 0xef4349814b08ee 0x15464883e50782 0x302418d853c8297 0x2a620c8c3c109ce)) (q (w 0xf941e086bf0bfe 0x14dc50385e30c4a 0xc1602a8c910296 0x376c72780ab1cb5) (w 0x27a445b8a9d071e 0xf5415287770ee6 0x33d46fd8e1b018a 0x554037856d0b7a))) (q (q (w 0x37dc18284cd09be 0xbc42f18e3d0322 0x52c29b86bf140e 0x15431286831922) (w 0x1be1f283c1077e 0xa2c3988a930c2d 0x3140cc8b290746 0x14dc6fb8dfb1cb6)) (q (w 0x14f418583170712 0xd4402a86250d06 0x2ae33a868705e2 0x242442d817d10fd) (w 0x1cdc4e08a2b02e2 0x55426686830e62 0xee4152414b89be 0x246c63c817d88a6))))) (q (q (q (q (w 0x226c3c58a69124e 0x17c4495891911fe 0x1a0c0a583a31aa2 0x133417880550bf2) (w 0x20ea0a5c4df02aa 0x3ac0a588330f1a 0x55405583870702 0x1a0c26684e709be)) (q (w 0xd441f283c10a2e 0x2a72055c06f05e2 0x20ec1ca81ff145a 0xf120a5c8451066) (w 0x17242c985f3089a 0x7fc54e83d504ea 0x26044be8653072a 0x2ad45158b2b1212))) (q (q (w 0x1cc439a8737137a 0x19642fc86830746 0xc1602a8a990b36 0x7fc63c8a6902f9) (w 0x249c59584d30f16 0x246449088ff1136 0x3ac0a583051256 0x145c2fc8683063a)) (q (w 0xe1c11782f106a2 0x1894597853d0702 0x1bc1e086750d0e 0x2a641f28d2102aa) (w 0x164a075c0550156 0x7fc63c8c4b0f42 0x13ec493810f0ada 0x166c28b892b1242)))) (q (q (q (w 0x5ba0a5c0551532 0x5be02a84770aee 0x25f20bec68309e5 0x26f4515817d17a2) (w 0x52c1d187310e6e 0x2a642cd85170d06 0x154087856d02aa 0xc340b78c5d03fe)) (q (w 0xbc41a88d2101d6 0x14f41c083871532 0x1a1c31280ab165e 0x1541f283c10cea) (w 0x14f41c3847300de 0x189434380ab165e 0x19d41f283c100aa 0xffc53e406f80de))) (q (q (w 0xf940378d070157 0x5ec279406f80aa 0x192441840eb8d06 0xffc31d414b9092) (w 0x1a0c55c824682df 0x30c65b417d89a6 0x1e2c53482a5060b 0x145c269817d063b)) (q (w 0x28fc6908155194e 0x5f6037814b00aa 0x10847018461180d 0x1d5a1c3c0550bf2) (w 0x1da43a28387117e 0x5f45c643878d06 0x1fc408417d80de 0x5e43cb86bd0066)))))))) (q (q (q (q (q (q (q (w 0x1a0c55c8a0f1366 0x75c3ce86b3004a 0x165c2be8573039e 0x17e44db89b90b26) (w 0x961c680e907ce 0xa942b08d591a31 0x3ac07f80b70216 0x27cc3af87751456)) (q (w 0x39cc01287a90f4e 0xe340aa8dcf196e 0x145c1ca8a9d171a 0x2cb420183ff0b36) (w 0x28fc6908155194e 0x960be805500de 0x23415d890b0d41 0xba421081a70666))) (q (q (w 0x1c5c3ba826502ea 0x1e9c0f5870113e6 0x2b4c2cb8d4d0f52 0x32dc06881d51ce6) (w 0x255445f83ba80ff 0xa8432489971356 0x380c3b3876b0e16 0x349c17482bb011e)) (q (w 0x124c3d487170d06 0x1e9c3ba8421054a 0xa34172408f81a2 0x24bc1c381b505e6) (w 0x13ac32489ab12aa 0xa94249809d147e 0x307440740eb8842 0x3ac489890311fe)))) (q (q (q (w 0x192448540eb87ce 0x74407541cf932e 0x1ea404787c50e2e 0x1e742b98593174a) (w 0x26ac4aa808f870e 0x1542fc86831182 0x73c51f84eb1b9e 0xa942498b2d07ce)) (q (w 0x2740688ca70842 0x244c047890281d7 0x124c0758649112e 0x1a0c2108809054a) (w 0x13ac6e780550bf2 0x2cb41f381cf147e 0x55404e80d1194e 0x186404d8094811f))) (q (q (w 0x15b4114850716f2 0x23c3b989e90b26 0x32dc03f8a9d071e 0x8bc0be8025013a) (w 0x329c0b786291bbe 0x16946908b2d02aa 0x17e42cd83ff0806 0x1bc6e58a3f00aa)) (q (w 0x15b42c98b2c804b 0x2eac0ce822080ff 0x114c48d408f8296 0x137c4e840959256) (w 0x1541e58ca702aa 0x106c60640eb947e 0x5f6738890282df 0x18fa0e8c18f196d))))) (q (q (q (q (w 0x114c5c541d7804a 0x2e340aa80c50a92 0x133427384df0296 0x3ac28b868303ae) (w 0x5520ebc06f02fa 0x137c354814b063a 0xe3434184cd09ce 0x3ac28b8b8d0c7e)) (q (w 0x75c04e817d004a 0x329c0aa402580de 0x1e5c4f98b1e81d7 0x35dc73986b51896) (w 0x75e324817d171a 0x120c110c4e30989 0x2dc068814b02aa 0x42454f854d0552))) (q (q (w 0x27465b8c5d125e 0x75c54e8395071e 0x114c51f80550d06 0x21a40be8b8d1aee) (w 0x9fc41241d78c92 0x266429881d68543 0x75e51f85170c92 0x55218ec06f004a)) (q (w 0x16bc05b81031a3e 0x27467089dd02e6 0x1541c6838f153a 0x1e5c4f9890d147e) (w 0x32dc0be8b8d1896 0x1a8c034810a8667 0xe1e0838105046a 0xe1c2a6859102e5)))) (q (q (q (w 0x27417981b50d3e 0x9f413c8a9d072a 0x2a7c1d283090746 0x73c341833311fe) (w 0x2144480889708a6 0x312c3cb89f30e72 0xe1e65b817d171a 0x65440743bb9aee)) (q (w 0x243429888510776 0x28fc28b8b8d063a 0x52a0cac02500de 0x1bc0eb431d8632) (w 0x52c0c48cb683af 0x74449743bb8632 0xe9a0e8cb8d0776 0xbc432486830542))) (q (q (w 0xa8662587970e72 0x2a740a58e8b196d 0xe341c78319013a 0x35dc0e882a1125e) (w 0x9428b8b8d0c92 0x96037817d03ae 0xf2c65389d102a9 0xc7447f41d1947e)) (q (w 0xccc0ebc18f0312 0x2caa150cb8d196e 0xc760aa8d1513b6 0x5f45248cf10a8d) (w 0x28fc24184eb0046 0xfe405b84df00aa 0x145c02a831d0906 0x65465b81d71aee)))))) (q (q (q (q (q (w 0x24342988535171a 0x1bc0a58a3f004a 0x204094854c863b 0x2dc229806300d2) (w 0xfe4011817d1132 0x1a0c26f848302de 0x13ac6e5851700aa 0x75c48088971aee)) (q (w 0x50c5c68195196e 0x9448685310a6a 0x4a199c06f147e 0x27cc3628b3b006e) (w 0x241459587970e72 0xc7419981551a2a 0x225c0e786830296 0x32dc0eb82f11202))) (q (q (w 0x65415088ff171a 0x9428b806f1aee 0x9f404586a0863b 0xe8c1d382e506c6) (w 0xeee34187390e2e 0x3d21e0cc4b1205 0xf043cb89f30776 0x17e4199815501a2)) (q (w 0x245c44b81cf00aa 0x2e3465b81d705e2 0x145c6bb82a111fe 0x8bc186809d004a) (w 0xc4c037831b1bbe 0xb2a117c195063a 0x16bc0858155016e 0x27043c583c08543)))) (q (q (q (w 0xc3404e822f0542 0x145c02a8535063a 0x75c4868d77147e 0x945c68195196e) (w 0x32dc0eb838700de 0x35dc28b8b8d032a 0x377a012c06f004a 0x1be0e381c1038a)) (q (w 0x6564128649101d 0x1e2c08a838f141d 0x1a0c0be811114d2 0x14342308b2d171a) (w 0x372c51f8025082e 0x8be2298d7683af 0x2e340aa81d702fa 0x4442298c4483af))) (q (q (w 0x2cb40be8ca71ce6 0x143423081551aee 0x28fc0128dcb082e 0x138c26681d7153a) (w 0x75e0378c4f171a 0x32dc150c22f07ad 0x2e340be814b0d06 0x32da0ebc1d7194e)) (q (w 0x2fd471c42cb87ae 0x9402a81d702aa 0x75e0378dcb147e 0x2b7c04c81b30c31) (w 0x8c20d84c50a1e 0x2c5a189ce390906 0x1fc3d38b8d0ebe 0x9418981550b36))))) (q (q (q (q (w 0x744596817d080a 0x28fc6e5805503ae 0x32dc5078758863b 0x5540ea8a9d071e) (w 0x28fc6e581d70626 0x52a199c055004a 0xccc04e830d0596 0x1d6c4f98afb0b32)) (q (w 0x2e342298b170ec2 0x101418981550d06 0x94287810302fa 0x28fc6e581d1165a) (w 0xb2e0eb80550c7e 0x2d601480b501fd 0x35dc2b6831d0595 0x52c0478ba88597))) (q (q (w 0x35dc4da8b8c811f 0x23a18ec17d080a 0x2e340be84050d06 0x36418680b4811f) (w 0x8bc04740b58b42 0x75c1898155171a 0x372c0be8055004a 0x3aa047c38d147e)) (q (w 0x28fc6e581d70626 0x23c06cc055004a 0xf2431481b1016a 0x2dfc309861916f2) (w 0x1540eb806f0596 0x143c6e5841b082e 0x2e32047ca3f004a 0xc4c0aa814b0fc2)))) (q (q (q (w 0x143c0e88cb70206 0x75c51f8dcb004a 0xc3408940b580aa 0x24c04c81d7016a) (w 0x27c30b86270792 0x154012850f011e 0x1bc51f8dcb082e 0x2bec19985988127)) (q (w 0xc743b0875b13e6 0x744596856d0206 0x23c049809d1cde 0x9451f81d70a1e) (w 0xc14210408f80aa 0x55418e875b14c6 0x118401281d70626 0x372c02a808f01b2))) (q (q (w 0x1b42049c14b147e 0x18fc15a8b2d0b36 0x32da05ac1d7061a 0x2d404e80eb81a2) (w 0x298c57d8421016e 0x364049831d0eb6 0xc4c0aa808f08c2 0x372c02a802503ae)) (q (w 0xa840a5408f947e 0x9418981550d06 0x3645c68cb702fa 0x1540eb8a3f1b96) (w 0x2d60dd8dde8127 0x32dc73980d118c9 0x169c314863c8227 0x52e0eb80551bbe))))))) (q (q (q (q (q (q (w 0x3fa0cac05d0329 0x65463280b701fa 0x52c0138cb70272 0x9245dc8d0d077a) (w 0xc4c0aa806f0b86 0x24c02a8dcb03ae 0x14440818a2f01b2 0x94047850d08c2)) (q (w 0x2cba07ec17d147e 0xec44da413983ae 0x22fc267875f0f46 0x1fc16983e70f4e) (w 0x166c2d38d7708a6 0x373c341863d171a 0xc4c0aa84eb039e 0x118406c8dcb03ae))) (q (q (w 0x1434306856d02fa 0x15451f8025011e 0x86c0898a9c8297 0x52c1868d0d013a) (w 0x1bc07e860d0272 0x372c0eb831302aa 0x40c06c809300aa 0x23c28684610a22)) (q (w 0x1e8a07eca3f004a 0x4e622184250762 0x5543ba80eb0841 0x3646e581d70626) (w 0x94047850d08c2 0xc3404e8a3f00aa 0x166c31b40eb8126 0x52c07587a700fe)))) (q (q (q (w 0x143430680d903ae 0x15451f8025011e 0x75c02a860d165e 0x28fc012808f0a1a) (w 0x23c6e580fd0b96 0x6dc0dc80b480ff 0x23c51f8a2f00fe 0x365402a407f804a)) (q (w 0x372a05ac09303ae 0x144403f80490b96 0x3ae51f808f004a 0x44c54e824d04cd) (w 0x52c186809d035a 0x1bc05a800b01d6 0x372c0eb831302aa 0x40c06c809300aa))) (q (q (w 0x124001850d08c2 0x94288807f008e 0x2cba023c08f147e 0x12402385cb0c1a) (w 0x75c288850d00fe 0x1540128a3f1b96 0x2ab42ca4047811e 0x38f46fd80c503aa)) (q (w 0xabc04f85131bee 0x1c0c6e140498516 0x341c704891d0b36 0x278c2e6831b1c96) (w 0x28a43f88b2f099a 0x94530824f08ee 0x1be02a80470c4a 0x1fc4597834d150d))))) (q (q (q (q (w 0x281c12784771452 0x11c312802514c2 0xe22037c06f00aa 0xc5c18585e90eda) (w 0x11dc51487f100de 0x1546c7824f140e 0x1be023802514c2 0x1ddc4148d5f10fd)) (q (w 0x11842518b370302 0x143472780d50206 0x26bc5d5407f8a22 0x23e72d8df7033a) (w 0xa2c3988a931445 0x3140478aeb0746 0x1fc6fb8dfb1cb6 0xc5c185810f0b76))) (q (q (w 0x363c1a8868305e2 0x30540aa8c4f099a 0x278c03785e1165e 0x9453080550c4a) (w 0xbe4594407f808e 0x3141c78e5b011e 0xd440248dfb153a 0x166c0aa81bf1b1e)) (q (w 0x37dc511828b0ada 0xffc1e484a10a1a 0x1fc27485bb1a0e 0x17845978c4f182a) (w 0x15431289e300de 0x126023802514c2 0x2a746ed8e0b1c35 0x1241c68395011e)))) (q (q (q (w 0x12842868df71c7a 0x13a41ff85bb0792 0x30540aa807f1a0e 0x298459784cd189e) (w 0x278c03785e10c4a 0x1260128055008e 0xb4416a80ab0f29 0x363c53080490a7a)) (q (w 0x1540128047049e 0x11e50d89ca804b 0x5c408a844f1ad5 0x236c11e869e8093) (w 0xe941d181eb0cda 0x1be1f98d6a80ab 0xcdc01e823116dd 0xfbc161407f8672))) (q (q (w 0x17c13b8a3a811f 0x24e2e78c6080bf 0x2cba04fcd051c45 0xa2c23b40ab8c4a) (w 0x21541ab891a816b 0x23a45a2880c81b3 0x3f610787fa81d7 0x23b2089c9ad0aad)) (q (w 0x2ac29e414b9af2 0x20840c5803282fb 0x263c49f8af11366 0x17d20c0c92b1172) (w 0x104454419584ea 0x5e40478170833b 0x1cc43c583a50746 0xd5c36b89c10d9e)))))) (q (q (q (q (q (w 0x275c2688522811f 0x1dbc41641ad82f2 0x420ddc46d0f7e 0x1464741cf95ee) (w 0x2374234869e83a3 0x1bf20ebc2f305ee 0x34da106c20d00ca 0x79c2ca421b8196)) (q (w 0x178c706422f83e6 0xfd44fa85f68493 0x51c03e424d87e6 0x117435d8a2b1146) (w 0x353c168853c80fb 0x51e6c78a7d0156 0x243a133c68d13d5 0x23da150c9110ade))) (q (q (w 0x38b436d42b59926 0xb0e584845500ba 0x1122165c20f13ed 0x1bcc10c42d18ebe) (w 0x51e127814685a7 0x93e3128d85161d 0x2b7216ac1970a4d 0x62c44443058402)) (q (w 0xcce495831d9042 0xe1e236811f0971 0xe9649589b315f1 0xca1ddc7eb0bed) (w 0x2dca1e0c27300b6 0xf164c0897f0ef6 0xf5e4d0836910c1 0x25ac4c98ccf12b5)))) (q (q (q (w 0xf9602285830afa 0x10da1fac45d1165 0xf042b144038c4a 0x26043428984886f) (w 0x7146dd444d9212 0x9d437a44698382 0x20e4323884888e7 0x1ab42f7808289d3)) (q (w 0x19142b444f390de 0x144e71985c489f7 0x28344fb845f1ae5 0x1bf40e4453d841e) (w 0x1a7c0da873b08be 0x354c29e826d04e2 0x11f45ce453d841e 0x110a1dfc3bf09b6))) (q (q (w 0x1b8223ec78b1522 0x189449e8615090e 0xdfc00644db9b1e 0x29c445a454786f6) (w 0x5e22a4c1a70356 0x1f7c70245578f1e 0x362427685fb0b23 0x1edc2e7852f0b6a)) (q (w 0x2e5c2b186af142e 0x13b42c845a186b2 0x17ec6c185f28b23 0x14bc2da8d890b42) (w 0x1abc50b87b7156a 0xd645cb849f0ac6 0x16862e780830852 0x10a42d083f1173d))))) (q (q (q (q (w 0x15d43b885f305ee 0x158c39c8a17156a 0x20c1ac8b97093e 0x238419243f18b9e) (w 0x5361c9814c864b 0x26ec50a807d0dfd 0x32ca03ec05b04ee 0x30454a417f82fe)) (q (w 0x146422787468b43 0xbbc26b85051152 0x306a2d3c5691456 0x2db22ddc26f05fe) (w 0x12e22e4c5171862 0x1e0408c87410112 0x7c422244b98ad2 0x145428784050a2e))) (q (q (w 0x1e2c6ad850c83e3 0x5cc5f189c1080a 0x10da0f8c1f10206 0x264c4a088bd0082) (w 0x24b45e38af111be 0x1f22f4c823003e 0x10bc2ee8785046e 0x65412684990cb6)) (q (w 0x9cc22e853b1146 0x1e5c3e789a900b6 0x250445e83c1086e 0x260c57888df1326) (w 0x208c00f892d178e 0x1f62f484eb0b52 0x208c03e8045086d 0x237c4c98941117a)))) (q (q (q (w 0x7c4968bc715e2 0x13433e401f9116 0x1d0419182e4809b 0x1f62b187170182) (w 0x111a126c4531bd9 0x9ce3478453096a 0x2cfc5cb82c515e9 0x53400f42e589da)) (q (w 0x2bd41918542803f 0x5361cb8af10e82 0x5d20c2c1851611 0x10145a843c1823e) (w 0xa4c235860a885f 0x1eec3de86970e7a 0x7bc2f685df0e36 0xfb401d801b047a))) (q (q (w 0x1c0464e82651466 0x2b2c2b589e90ac6 0x15bc5f784270ace 0x109e6408c8c8527) (w 0x11ae13f818b10dd 0x14ee1ac86d50cc1 0x29e22a8c56f0aa1 0x7a2efc5190a36)) (q (w 0x43c00f45e98806 0x2fdc12b83368bdf 0x14dc50f45f1852e 0xd0610783408bf7) (w 0xa5c14682950a79 0x15ac1a087010f6e 0x2efc00f453d8ac6 0x183634888448bff))))))))) (q (q (q (q (q (q (q (q (w 0x7a30ac2c10d3d 0x334c40642b7856e 0x305c4ca887e8c4f 0x1c42314ca9d0d22) (w 0x18a461a88f9104e 0x1a444774629953a 0x183441d463d91f2 0x25cc34889688c1b)) (q (w 0x260402f89468cdb 0x234c4be88ef1032 0x31447c405f9572 0x1a445e440c5908a) (w 0x7ac13146879ba2 0x1b6451a81cd1a4e 0x268a346c6db14a2 0x1a1a349c97f0d22))) (q (q (w 0x36e2343caf10716 0x2c54350c9f71392 0x16d406a87b88d53 0x93c2b682f10632) (w 0x28c2e683f90c26 0x363c2018c910136 0xc415882af0c4a 0xa2c1c686830c7a)) (q (w 0x1a4c53d8af10716 0x1d0a309c6b10d0e 0xdcc37082b10146 0xb34578838d0d62) (w 0x29c427842b18c26 0x186400f44f199fe 0x244c34889088c27 0x2194348885a8c33)))) (q (q (q (w 0x1aee58883368d67 0x11842b686030c25 0x36a43488d108c07 0x13e413b88268d7b) (w 0x2bc41c6826504c2 0xdf401846c58d0e 0x20643488c348d9f 0x1aa2348c64100b6)) (q (w 0x1ebc34c82f10c36 0x16e42da83b10bd6 0x1a8437c857f0f6a 0x16e634189f70ade) (w 0x16e42f5c6eb12f9 0x7c13486870c32 0x9541c686288b73 0x3a40608af10d0e))) (q (q (w 0x186400f82970c82 0x2e9a34ccaf10716 0x1acc34881091486 0x5ec34c860d0342) (w 0xa5c32086870d06 0x2bc41c58619003e 0x2bc41c585b88d33 0x17ec128867c8b73)) (q (w 0x1acc081866d0a6e 0x1c844fe833d167a 0x33cc38a870f0dba 0xc6435e860d0182) (w 0x16e41d682f1062e 0x1a0c00f82970d32 0xe2c30c86cf0d0e 0xac46cb8af10c82))))) (q (q (q (q (w 0x2bc41c6863d0d26 0x2bc41c6863c84a3 0x294434886c48b73 0x186414b83370e46) (w 0x1a1c3418d97003e 0x9441b983510562 0x94635885b915e2 0x68a158c38b198d)) (q (w 0x68e2e185c5080a 0xeb40fe8db719bd 0x18bc53e866f0ce6 0x2bc41c58ddd0d62) (w 0x16e631d825104aa 0x19c435e81fd0759 0x1ac41288af10bc6 0xe0c04886bc8ce7))) (q (q (w 0x18b4339867d0702 0x18ec2dc86b10c5e 0x246578831913de 0x17c55c88050395) (w 0xe0c28b866d0a02 0x19dc655857906a2 0x5426686330cf2 0x178430c838d09c6)) (q (w 0x2bc41c58ddd189e 0x17e358825104aa 0x2d5c14b854f0cd9 0x15b402f8d07003e) (w 0x186426683190562 0x5431e864101a2 0x313c2f0838d09c6 0x954578838b1bba)))) (q (q (q (w 0xeb202fc6b104a2 0x17c1c0867d048a 0x37743588c4f0bc2 0xc6412882550716) (w 0x17e04884e715e2 0x1f2400f81bb0cd9 0x34465e84030a2e 0x186432086b3189e)) (q (w 0x138c00a863d0d62 0x37741c684cd09ce 0xeac12882550716 0x246578805f0342) (w 0x178c1e485a50d79 0x8142b685c50686 0x1c84565833d0c0e 0x2e9c00f86d7052e))) (q (q (w 0x1fbc53e862d0212 0x186432086910d66 0xe34341863d0d62 0x94412a838b1bba) (w 0x27bc02f81a102f6 0xc64048863b0c36 0xc4435e405f95e2 0x2bc41db863b165e)) (q (w 0x2c02048c6b104a2 0x19b429b84330492 0x130400a846d1982 0x43c00f860908c2) (w 0x27f42b683cb0d66 0x1b7456585950b2e 0x1c4c38a870f13d2 0x9546ee868305d2)))))) (q (q (q (q (q (w 0x3041c5861904a2 0xd2c02f860d0c82 0xe3431e85eb03aa 0x244317861b15e2) (w 0x19b2087c59b0d62 0x92428b85370eba 0x8a435e86b3080a 0x1b743c0831713fa)) (q (w 0xba408787150c7e 0x189400f8579052e 0x17ac0ea80910c5e 0x1ac430c86410182) (w 0xe2c128838d0c7a 0x24602f860d15e2 0x15e42e282050c51 0x18f432080c104aa))) (q (q (w 0x9442f1860d071a 0xa5c3588af10d7a 0x1af41db8625003e 0xe2c30c86b104a2) (w 0x17c578838d0c7a 0xffc2f08afc821f 0x18bc31c86790cf6 0x6ee578831106fa)) (q (w 0x17842e180110af1 0xffc60a86350f92 0x72e6ee8639161e 0x189433785790561) (w 0xc5c0de805f0396 0x24435881bb021e 0x94412a838b1bba 0x27cc53341cb95e2)))) (q (q (q (w 0xe0c30386b30fae 0x1a0c158867d0ada 0x304358825104aa 0xe2c30c82970c82) (w 0x916578838d0c7a 0x1dd415283d516f5 0x17ac0ea82e90e2a 0x9142f08c15002a)) (q (w 0x186c312801f052e 0x19040608619099a 0x17c306838d0c7a 0x1ac40dd810f037a) (w 0x9541c58ddd0122 0x6f60e58af104a2 0xa5c122ca23003d 0x4242508a890516))) (q (q (w 0x17ac35983c903aa 0xffc1a883830bc2 0x6f431c867b0cee 0x6ec08783170396) (w 0x1ac430c86410182 0x37741c686830c7a 0x94412a8af10716 0x17e048805f0c1a)) (q (w 0x278a048c06d0781 0x3054091410f8022 0x30543f741239566 0x6f61c78a9c8377) (w 0x10202fcaf100be 0x2400284771422 0x7460e8801e8397 0x24ac501819f1395))))) (q (q (q (q (w 0x17f2124c05f1226 0x35c43d283f70fda 0x2f4a128c05f0c92 0x240a158c05f00da) (w 0xac44aa8945148e 0x19144244311947e 0x19144a743179086 0x19144cd433d92aa)) (q (w 0xe0602f8e8c86fb 0x1c421d5c05f0775 0xede0d381a9034a 0xeee08f83590671) (w 0x7ac14b82f300fd 0x11545af8b088783 0x9745c0440380be 0x10ce02f871f052e))) (q (q (w 0x7a22ac64712a9 0x185c00f44838906 0x1306508801e8943 0xaca1d3c05f074d) (w 0x17e424842b38bf2 0x45602f81148923 0x7a0b8c05f02e1 0x11fc00f45018c4a)) (q (w 0x123e2fc848e88ff 0x7a244c489003d 0x17c2fa4487890e 0x16e602f85f28a9f) (w 0x5e22e1c05f0cd1 0x17c123417980be 0x17ae02f866a848f 0x7a156c2ad003d)))) (q (q (q (w 0x17c1d142ab8556 0x17ce02f85f68747 0x140a25ec05f0979 0x2bdc00f450380be) (w 0x15e62fc85788beb 0x14122fbc05f16a9 0x17c5b2450580be 0x150e02f85428bfb)) (q (w 0x1f8a304c9e3003d 0x2fac00f460d80be 0x186602f8d708c2f 0x15922b1c05f0ac5) (w 0x17c2b3456580be 0x15a602f85688acf 0x2d1a2b5c05f0ad5 0x17c3a0462580be))) (q (q (w 0x18ce02f86b68c53 0x7a31ec9d1003d 0x17e45d6434d869a 0x5ae02f816a8c83) (w 0x7a334c05f0fe9 0x17c47044ab8956 0x19b602f8ace8cd7 0x22a2339cbc1003d)) (q (w 0x17c52c467980be 0x18c62fc86308d07 0x2f12343caed003d 0x17c46846918bf2) (w 0x1a6602f89248d27 0x7a350ca8b003d 0xd1c00f46a999ae 0x1ab602f86ac868f))))))) (q (q (q (q (q (q (w 0x7a2a6c05f0a99 0x324400f46b196d6 0x1ade02f89ea8d67 0x7a35ecd07003d) (w 0x17c3d246c5957a 0x1b46691801e8d9f 0x2d9a36acd1f003d 0x17c21646d78bf2)) (q (w 0x1bae02f89ca885b 0x7a37acd8f003d 0x1afc00f46f994fa 0xa8e151801e8d7f) (w 0x28ca09fc05f027d 0x17c259470380be 0x1c2e02f8a388967 0x30622edc05f0bb5))) (q (q (w 0x17c211470f80be 0x1c4602f87fa8847 0xf32389c05f13a9 0x17c54643cd80be) (w 0x13be02f84ee8e37 0x378a391c05f14b5 0x2abc00f473b8bf2 0x18ae315801e8e7b)) (q (w 0x2a3a37bc05f0ded 0x17c2f2474180be 0x1d0e737801e8bcb 0x28da154c05f0551) (w 0x17c3d9474580be 0x46008801e8eaf 0x7a37ec05f0df9 0x35fc00f475d9c72)))) (q (q (q (w 0x14fe02f853e8ed3 0x22ea1fbc05f07ed 0x17c177476d8bf2 0xce02f803285df) (w 0x306a3b7c05f18ad 0x17c50e477380be 0xfee02f83fa8f1b 0x122a3c7c05f1a85)) (q (w 0x308400f448b8bf2 0x1e8649e801e8f2b 0x119a3d2ca99003d 0x361400f446780be) (w 0x1ece2fc8b948f5f 0x23aa38fc05f0e3d 0x17c27e47b980be 0x1eee02f87fc89fb))) (q (q (w 0x37c2009c05f0025 0x17c07747bf80be 0x1f5e02f8bee81df 0x35ea28fc05f0a3d) (w 0x17c1dc47e180be 0x25e2fc80968773 0x2fb23f1c05f1269 0x17c55847e580be)) (q (w 0x1fbe02f8b5a8fd7 0x102022c5f90089 0x290400f40418bf2 0x1fd62fc899e8fe3) (w 0x7da3fdc05f1285 0x29fc00f41f780be 0x53e02f814e8ffb 0x7a404cb7f003d))))) (q (q (q (q (w 0x5f400f41918322 0xc4e189801e82fb 0x7a0e7c1cf003d 0x17e447d48239802) (w 0x11e02f8046905b 0x2bd21fac05f07e9 0x17c463483980be 0x215e02f8c3690a3)) (q (w 0x154a19dc5f90675 0x2ac00f455380be 0x12602f80488157 0x6762fc805f0339) (w 0x7a0d6c05f0359 0x2f3400f416f82de 0x23e02f808e90b3 0x83202ac05f00a9))) (q (q (w 0x136c00f420d80be 0x16ee02f85ba89b7 0x7a21bc05f086d 0x17c07e424f849e) (w 0x219e02f8ad481fb 0x13ca2abc05f0aad 0x17c1f844f380be 0xf962fc83e487e3)) (q (w 0x7a2d3c05f0b4d 0x2c8c00f4147828e 0x65602f81949117 0x2052192c05f0649) (w 0x17c2c845f98bf2 0xefe1df801e8b23 0x1f227dc05f09f5 0x17c0f8407d80be)))) (q (q (q (w 0x12e602f84b883e3 0xa4a172c05f05c9 0x17c213429380be 0x14ee02f853a884f) (w 0x14f21a0c05f0681 0x43c00f405f80be 0x7e6ca801e821f 0x248229eca031225)) (q (w 0x120c20f444d889a 0x226617c8838902b 0x228e2b5856f1b01 0x243a448c4611121) (w 0x5d2454c9110d26 0x2d842dc417594ba 0x36e447148b38a9e 0x339a45dc911121e))) (q (q (w 0x36e447248bd88b6 0x231e3ed8162917f 0x22fe49388bf1251 0x244c484868f1205) (w 0x234614b88569193 0x234e47c868f11d1 0x305246ec95911d1 0x1a3c47c48df91e6)) (q (w 0x133446e88f891c3 0x23ae13a821c91bb 0x23ac34a87c30a9d 0x239447488f908a6) (w 0x19a455a88e30716 0x1e5c3c587910e72 0x21c22a7c51711ba 0x213c2a787c38306)))))) (q (q (q (q (q (w 0x20b43e185048a9f 0x153c42784cd0716 0x149c0a280ee91bb 0x1fa4313827f0e8a) (w 0x65c40688f911d2 0x153c46e88e5099a 0x14cc32040ef909e 0x21c20a2c3c3082e)) (q (w 0x297a077c8ef01de 0x213c26688ef0f86 0x3be07788fd0c86 0x23ba1e1c78b0229) (w 0x309a2a7c80d1b8a 0xd6441c46418af2 0x238c2a788fd013a 0x1f0e20b8cdc8e8b))) (q (q (w 0x191e28e86470d59 0x1c2a3f4c1f31859 0x257c0b148dd80b6 0x1b9435387db0f62) (w 0xcc23d8c2f305ee 0x23ae0ea87db84de 0x23ee39b8a2b02f1 0x238c476855310e1)) (q (w 0xc3c18a800a9203 0x22b40c6800e920b 0x246606d88ac801f 0x206a219c4330fc9) (w 0x179c303419b8336 0x65c430481b8ae2 0x16e248ec97d124e 0x29b413a8735156a)))) (q (q (q (w 0x1d0c04d86d48e6b 0x237a339c6730bfe 0x23e23a1c4831672 0x11f40bc48df88a6) (w 0x23a4477854f11be 0x10143a1863d0796 0x120c28785f50a2e 0x1d0e24187a088fb)) (q (w 0x1d0c47e89651349 0x143c427810310e2 0x132c05b854f1952 0x18f447784cd0906) (w 0x3aa3a1c8f30ce6 0x1e2c4e088710a9e 0x1a1c35484cd02e2 0x153c23e8103026e))) (q (q (w 0x23bc28b88f30ce6 0x23bc46f85fc81d7 0x1a1c35484cd11d2 0x1d0c20281370796) (w 0x19cc075875d0a1e 0x3ae24188f30a9e 0x1d7407584170aed 0x11f635488f3182a)) (q (w 0x2642658b911115 0x143c025847d112a 0x16aa025c4830eba 0x23a42a783cb0c4e) (w 0x21c42a68c5110e2 0x120c31a81cf0206 0x12c47784530a2e 0x153c26688e911e6))))) (q (q (q (q (w 0x23ba0e7c8f909be 0x15044e0878b1b1a 0x5bc4718871109e 0x153c04c889519c6) (w 0x2dc354804b0a2e 0x120c0e788e91116 0x18c35284d682df 0x11240b8844b00d2)) (q (w 0x2704518878b0886 0x13542ed44498db6 0x1fb40bc81711896 0x26d447c447d8f16) (w 0x23f404e847d1522 0x238c2a0884f0a6e 0x112454a88c50726 0x153c473889311e2))) (q (q (w 0x2dc1e5804b0a2e 0xf8c1f388e90b52 0x20bc04084050c7a 0x3ac0d9887101ae) (w 0x106c56f84a10c36 0x1aa4445816f0bea 0x15dc4778483039e 0x942b5404b81d6)) (q (w 0x1dfc3d1409d9462 0x942b486ad0ebe 0x23c41dc84cf09a2 0x13ac2a788e71126) (w 0x114c471804b002a 0x23bc47c85a911ea 0x3ae0258015192a 0x23bc266854f11a5)))) (q (q (q (w 0x7cc160872a82df 0x27e453684730482 0x1e5c39c84531746 0x6ce4ac8791156a) (w 0x23140d9838b11c9 0x190c474839311f2 0x13340b7882d0c9e 0x50c2a7889311e2)) (q (w 0x23ba077c8ef01de 0x5be2a788e911c2 0x3da0d9c4d11695 0x18444a34027804e) (w 0xee62cd8b98839f 0x1c8c3b786630ff5 0xf8e14b846d0c86 0x2354224ca730acd))) (q (q (w 0x1c8c084888288e7 0x137e2e788a289ab 0x8a42028b171295 0x16ae11b82188a9b) (w 0x9d40d1806d1105 0x16242c28ae9153a 0x7140e381c1113a 0x26444bd894b08a6)) (q (w 0x3442f241a3804a 0x141c42f819718ea 0x18241c28345099a 0x16242c386b30f4a) (w 0x11dc329897b113a 0x22944c686451332 0x7040e28651068e 0x10435888f3185e)))))))) (q (q (q (q (q (q (w 0x68c23485850b16 0x14dc1c441a3838e 0x11a61788ab28713 0x71c3fe860f185d) (w 0x161c17586bc8bb7 0x2982175c5db0ffa 0x7140e38a7b0712 0x161e45e86ac8713)) (q (w 0xb5c6a784e31615 0x184628b8c4a8bfb 0x25742fe839511e5 0x1c4c0688c748bfb) (w 0x353c53084cd0a2e 0x25ec0e281c70382 0xbac1ca88f31552 0x17f62fe838912da))) (q (q (w 0x15bc2b387b509e1 0x7140e381c10346 0xe244c48a9d041e 0x16142fe8cc7131a) (w 0xbac48681c50b12 0x2aa4625894a85d7 0x11a4330438992f6 0x227417588c31552)) (q (w 0x71448686690e62 0x35aa234c1c70382 0x15ec2e782e500ea 0x68c4bd8939115e) (w 0x71c0e0889d04fa 0x2632278c991038a 0x13cc61484f10a9a 0x24344bd889d0b0a)))) (q (q (q (w 0x68c4c88dff0ebe 0x7140e082eb1186 0x229468d8aa9038e 0x1cc43e2896d068e) (w 0x161423986190a3a 0x26440d1897b0b16 0x227417588c306b2 0x24340e281c70382)) (q (w 0x81466544f188d2 0x26343fe828b1b12 0x230c2c2846909e2 0x71c0e0889d05d6) (w 0x1ba175c90d038a 0x312c5e1827d05ca 0x22bc2bd84f70d1e 0x71c0e0889d1272))) (q (q (w 0x18643e2897b038a 0x2aa44a581a31322 0x227463a8aa51456 0x25ec0e281c70382) (w 0x16242c28ae9131a 0x1412037c1a305d6 0x29846a78517099a 0x68c4bd806f1332)) (q (w 0x1e2c1c4406f9552 0xbae0d189910c32 0x6542dc845b0fd1 0x24e4457857b0cca) (w 0x219c527827512f6 0x7140e381c1113a 0x2a7430c87c51552 0xbac0d1899100de))))) (q (q (q (q (w 0xe2433f89988713 0x293c1a882eb0a2e 0x162c554806f153a 0x71c0e0889d0b12) (w 0x1be4c881a3038a 0xe3447984d50bb5 0x217c1a8838b121a 0x68e0378a7b0706)) (q (w 0x2aca175c38b00dd 0x1a3a037c06f0632 0x7146ef89910336 0xbac0e081a3038e) (w 0x353c266806f107e 0x9dc46e406f9296 0x1be037897a8337 0x68e489886711fd))) (q (q (w 0x5720e0c8cd0ad1 0x3c397415d8342 0x63402d84bc801f 0x316202dc81d12fa) (w 0x28a415741c58a02 0x20746f489a0838f 0x22144be896f121e 0xa5c6e6890884ef)) (q (w 0x2a042a781d505d2 0x28d42b486dd00b6 0x350202dc0450aca 0x2214438887303aa) (w 0x1142b28a3500b6 0x238c6c588fc80b7 0x21c42a788ef11da 0x38c27180e6855f)))) (q (q (q (w 0x2ffa175c38d0006 0xc144f7438980de 0xbac1c6800301c6 0x404589890488d3) (w 0xc07181a108d2 0x11a603782eb071a 0xe34008838b00b5 0x1e3c380856280b7)) (q (w 0x106c1c58dcb153a 0xd24027805b0bf6 0x90c54e807302c2 0x9a41c6828300a2) (w 0x27ba028c1a1075a 0xeb4028800b03fa 0xbac0d080e7016e 0x38c23480af01e6))) (q (q (w 0x146037838d0006 0x28fa02dc1fd1441 0x80a057c4771936 0xe340f0805b0b4a) (w 0x13a02dc3890006 0x13e64d84190456 0x1b74380809119c9 0x158c6768bdd1bae)) (q (w 0x9dc38581d50ad2 0x16c1e4804f055e 0x1cc1a48ab9015e 0xe0c05b838d153a) (w 0xe3c037837106fe 0x39c07880b102ae 0x56400180e301e6 0xdc41c686e108d2)))))) (q (q (q (q (q (w 0x8044f7404f80a2 0xe240a989050202 0x14603781a106fe 0x21c42a78dfb0979) (w 0x1f94385888480b7 0xa5c4394073804a 0x4402287e50a86 0x40c13480728123)) (q (w 0x1ce05b812f153a 0xbc407980910279 0xe3c0394091816e 0x40c0d08091075a) (w 0x13c098812f00a2 0xc07380e305d6 0x4bc05b805b071a 0xd241c6804f0262))) (q (q (w 0x6e2027c38f153a 0x305464b405181b6 0x1bc1e4405b80de 0x24603784dc80e7) (w 0x130a057c06f0f91 0x1bc50240b180de 0x39e0378b6281c7 0x2a006c06f0019)) (q (w 0x1bc003400b80de 0x3c6037840c800f 0xd32079c06f1829 0x1bc298410180de) (w 0x4f60378c4e825f 0x2f520abc06f16ed 0x1bc537415980de 0x68603783f882c3)))) (q (q (q (w 0x1b520dcc06f0d89 0x1bc35f41e180de 0x8060378bda83fb 0x3432101c06f08dd) (w 0x1bc3d7422b80de 0x39603780e48487 0xf7a13bc06f1555 0x1bc0be428380de)) (q (w 0xabe037882282fb 0x151a127c06f049d 0x1bc0dd42eb80de 0xd360378c128377) (w 0x19ca1c4c06f1209 0x2e0c23c406f80de 0x1efc0e08493011a 0x18a401b806907aa))) (q (q (w 0x127c6b2408d897a 0x2e5c23988390dd6 0xf7e28b81468793 0x279c32343f9899a) (w 0x1dca206c88d10fa 0x2bec2b2441985ba 0xed41d7872688d3 0x11be119884c876b)) (q (w 0xec41d7897510ed 0x2bec1da893a88f3 0x11e449843b58eb6 0x24da1dac8cb076a) (w 0xebc2b58a31136a 0x9449f89310762 0x11e41c983b488f3 0xed41c888e6876b))))) (q (q (q (q (w 0x11e629b86f4876b 0xec41d7809d1369 0x24fc49b83b51262 0x105c073850e813b) (w 0x18c08e8172875f 0x27405c8cda823b 0x9fc0c587728763 0xf2c23084c684ff)) (q (w 0xe9a1dac5930c16 0x1fd224fc1731386 0xcae4c2888d0656 0x1fd45be838b125d) (w 0x1cec52580db111a 0x130e717864311fa 0x130c73d80d70655 0x754717804512aa))) (q (q (w 0x268439d8393153a 0x1312195c64311fa 0x13fc13244c3899a 0x8144c285170d6a) (w 0x105c60885110406 0x1b426483e100e6 0x11ec71784cd111a 0xe4c54e81d50986)) (q (w 0x268439d80410af2 0x2554022864311fa 0xcac26184851496 0x2092195c643008a) (w 0x98a0bfc86902fe 0x5fc36d8a511baa 0x38bc32189a103aa 0x2a74321895500da)))) (w 0x4cc081873b0726 0x190c022873b111a 0xcae32188fd0656 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,80273610948641),(8,121510666362994),(9,239478555724302879372056982676053456799775627191435274),(10,14362787926),(14,8377647825138995449960361045000223),(15,118759403757682),(17,118761685926023),(18,1523835),(19,55616823422429918951276679),(24,139103925928117),(25,71946493676246668789299004826024402958),(26,11585073225236054728730),(32,15704481907),(34,14630740083),(35,783693409734328352),(36,8276094665860160089353458796740640),(37,986406528108871734),(38,1139531665628430507),(39,869281049879920779),(40,7932879158553416450186),(42,528181378281776873853403463729148384788512),(45,7933045819779256090770),(47,170161456479582186305375642384497956372511),(55,8338914727845095194738),(56,1582191371073917348503010435743750),(57,14228750536),(58,13577312604388663763017),(59,563012083009781840),(62,302075807881349942685877919769),(63,427414925729817454208058675220165660360744),(65,563009333223759931),(70,166076738645668949901560569231460517797910),(71,390660774542806199975480254115423709274138),(72,119311441690777),(73,13577366650333239771216),(74,105559626489920),(75,950370033636417651),(78,67),(79,981886983817388059),(82,64987511238522682488291475),(83,792729753094307879),(84,195611453197918226425913270294),(85,139102717812850),(87,139103053766856),(88,7933045819780329840787),(89,11437274089914821189654),(90,15704481843),(94,13097638680886774136866),(98,819738702582046743),(106,117659959230487),(108,864776895597092923),(110,14429905049),(113,968386083359498375),(114,977393279460065414),(115,7933050323380293140618),(117,581898014015761143379503005719),(119,119309226369078),(120,1139540462795325640),(121,14564384972),(122,1288047087694594070),(126,4501487472134567878682),(128,1139531116812361842),(133,1288047087694561294),(134,1134992873239355453),(135,1139540462728306802),(136,12618036865563303231567),(137,33853169968009996071591962),(138,1585320401054597152),(142,10551947481160811274251),(144,122407096840672632358789126),(145,1139528916916437161),(146,819738705199775883),(148,1825580289944514897476308764278790),(149,842259452384034928),(151,121510733349021),(156,55497419007054343473973257905663180870),(158,14564294809),(159,4501361355949959495697),(160,623987673341388103006021746718),(162,9335110967620351402099),(163,139102986633330),(165,8043618185727237677083),(166,302077016807169557315052625942),(167,114852565098911132379734061),(168,7140235161609678654624763700576270),(170,14362820694),(171,986406529988247702),(172,139103053611165),(174,66498041229166870657138828),(176,1139531116342493384),(177,921139219441979310386612437042),(179,13651694112460438921266),(181,4243215057748501389391),(183,100063746129974),(184,1585320401323098144),(185,1288047087694594062),(186,16624574865262352122691598),(187,12765696388745191309338),(188,1585320401323032608),(190,1139529465061539954),(191,86447493964088850350596122),(192,15975745120536732360718),(194,10551893411576533925905),(200,9334957826538504134770),(202,13577312604387119996975),(204,10201079841),(205,36876406926307849530499089),(206,8633594193785437945888),(207,85769423691809),(208,995413729243398294),(209,58035302079768664473985056),(214,555399310875267255700511885950643375169565),(215,94018043199622),(216,98416089710726),(217,136129065503743931046839593349617379590150),(218,14905419600110310195234),(219,92918531571846),(220,1139540462795292786),(221,1139528916916437173),(222,1581102),(224,549486988798509078),(226,139102718066802),(227,9335043395481851289746),(228,194621209362531),(229,128655411011707),(231,117657945448526),(232,118207567519858),(235,64473683330876377718920003313610309666),(237,1139539913509396685),(238,10847144907794660253702),(239,108816532138533191453835302),(240,986406526230118514),(244,9335110974765364846745),(246,8117553796211801292946),(248,542281209391555010140188172302),(250,4125806662055217741960492344610865374659149858),(251,19647258389713345988214801),(252,14508844018487257410486286),(254,1139514072167063666),(255,1139529465866444878),(256,98967590625448),(257,986399382491603098),(262,36876037883342183842832395),(266,163425616307353245215308726278),(267,10994736874783114616842),(268,10994736881380184383498),(269,11437373171306787553299),(270,1531950),(272,118211594100886),(274,1058470171944280203),(276,1058470170803470504),(277,101716369694873),(278,139102919499964),(279,1612345298024603689),(282,117570471175457090184601610),(285,6288294709540321106910483858055195),(287,31738066224965565326655522),(289,1139522868260053106),(290,139102315233394),(291,1585320401323098192),(292,7084387479605253898288),(294,37783433377471236348837917),(295,9335047914476117885042),(296,37783175028475312430604314),(297,304564381902405600126041317393),(307,4612235521360850067548),(313,6774626899144977018705631592505358),(315,869296444452053127),(317,10588894999310626013198),(319,4501514496480909713425),(320,2028399432408039214169089823227920),(321,968390481808908423),(322,12148154542),(323,26297162157928485549760526),(324,1053947873639292992),(329,11327998191319609669637327268873207728793018744866),(334,1338782651207984607975840436797446),(335,11289920813158069854226),(336,1053944575104409658),(337,124257096343666),(338,1540279456911376406),(340,2398346975798534291481),(341,100617327632498),(342,102816350888050),(343,9335070435771178877042),(344,4501361364196363853850),(345,819754100241612915),(346,1053942376081154102),(347,1032479775902164654429017956383),(353,255044967754003262176997064721),(355,917537),(357,91277847448039477437923375),(360,1932087675817869326),(361,14905446625006609326090),(362,29319845722916825407553565),(368,117570471193471488694116358),(370,556722723944823243973432583674370365603872),(373,869298643206906003),(374,12027736546106740891654),(375,12986944727088460570656),(386,15637487750),(387,120960977133715),(388,167437701899023334501682213272641794752543),(392,623987673119482211075583369242),(393,8670960626972531286130),(395,1135035759159369752),(398,7516725281),(402,29231147873723330936595397665455919958160799113222),(404,100953275899617767240359950),(405,76170259555404339852763225),(407,123323641973908741550309414),(408,59485224696296469153607600217912557602),(409,12885819425),(410,108211921663782136115421222),(413,6369300574202904886927544151261210),(414,138554169581646),(416,20771357899574858552920570202153041951),(417,129207784546474),(419,1099002568590942322),(420,385039),(421,16980312277),(422,64987289796530653948436616),(431,921139219441979310386612699218),(438,589389498415937186641159165153120086130719),(446,128651250065510),(448,11806425149670160793647),(450,1139514620849135674),(451,856691383666142408773032435743),(452,869296444452053131),(464,9298140897932193685543),(465,1441187618913452064),(466,111228259517278971203420207),(467,1441187618644951072),(469,549501283926147120),(471,581898317464849823625718743178),(472,15089589791725851959306),(473,2332724718724998253256490438705158),(474,503677390377333134855980148529495246913586),(475,247723820377620494),(476,7047159865),(477,777464128104497187087668625439),(479,14430150770),(480,3501383073074167873625085761191209626340040750),(481,1855536378696826912),(482,13356577745122391490634),(483,1139531116678127770),(484,20771662170395441077438150307458859040),(486,3579060206902842753046),(487,1053962171786944566),(491,1134992874849968189),(494,12027664488512367419398),(495,139102717362269),(497,37783175023969513712836634),(498,1666451723256750181),(504,1393962651480737270213637483792754940882321442),(506,37783101264002722077868049),(507,549489738181656602),(508,139095872086105),(509,589385676195812714046778662438842814054414),(512,55616786528941771532173446),(513,29319845682366284872990737),(518,1135026959374614558),(520,12175256455500821782538),(521,262466865186225991416331493382),(522,12175328519691929477130),(524,36874635822700142472200215),(526,118210788794518),(527,1053962723422060682),(528,1540278906820018198),(529,4501442453181932240922),(531,4501487489178407657542),(534,481918149437308975),(535,7505387883296789250697935456788507),(537,302092128379910232181995421718),(538,13624508557),(539,2474701579603035179835384437923857),(540,16913375373),(541,44535254671390),(545,1504246261309063238),(546,1504246261309063182),(547,1504246261309030414),(548,3121274),(550,9298023806539093368864),(552,309519165923766780676683456544),(554,138546720235598),(555,279807093454649707523289243680),(559,122406174417886809864421391),(561,127557845295161),(562,96723363592960381469196320),(563,11806208973589243486237),(564,2941050),(565,4612194960923368349713),(567,2150183024433192946639856491315210),(569,4612235519711515476028),(570,12470404365078758055954),(571,15704932475),(572,1139531114865729650),(574,37635061123922729321231117189900065289477254545433),(575,120410819158130),(577,120410953375858),(579,118211661160562),(580,120410684416114),(581,8043753310219270684787),(582,247614909629780805311978291224),(583,963886882650996851),(584,981901281160478835),(590,1139531115805499549),(591,19647110820264355939172366),(592,134154512908402),(593,1540279456911474710),(594,1139531116543705242),(596,9335151501116777660572),(597,124259378307186),(601,29319845736439718850330655),(604,4501415422235299274771),(605,1139535512979595432),(606,549456748805799950),(607,14508844000472858901004302),(608,842271545871089778),(619,123314123386405014953541657),(621,76472897009856740022730866),(623,37783433386487233576230954),(628,1135026963066347544),(630,123616834470152191827386402),(631,436899197472727065),(633,309521886228244375318720634912),(636,100058712563728),(637,28723617899),(638,2398324453952106733582),(640,16980549746),(641,19647110820264355939139598),(642,549492487027884064),(649,1135036313881780394),(655,20272755416868205347821407340079603741),(657,123314123386407213708361757),(659,29319845722916825407553568),(661,123313975794438577060413468),(663,11585118260682304167978),(669,7708107996299383899174030186864672),(670,864793393506418749),(671,3579082724901046706193),(672,10551803340134145040406),(673,549469944556175382),(676,1630431714076123171),(677,4549806655356813774617112663118893514687528970),(679,12214255649),(680,896306371617738378730550288463),(681,409860003831472142),(682,1139514622124294256),(683,34155991763780352531103776),(684,4612167956920005230624),(689,3539066),(690,3440762),(691,3407994),(692,3506298),(693,3473530),(696,194620672491619),(697,194621209395299),(698,11806479192865622130736),(699,1917155),(700,1859699),(707,1360499281357533844668523989267678438113951776),(712,170161456499879453608604782221811719217186),(720,86441110935733452277014553),(721,1621357445551554600),(723,8275525205886191734344584161132569),(725,10994750418568285085706),(726,96718677764131256539545629),(727,10551929453568162258958),(728,279794095989347741577211330592),(731,13356510174086020554794),(732,1657386792527921200),(733,4501298313802184654873),(737,14020088513050675347516),(740,827010140613364059372920627214),(746,35365286459720864111280180),(747,2535581007851665260734022372622370),(750,307042076882487431396084695084),(751,117269494288334069109948482),(754,542278793642921171429886263318),(755,1819518574713471015),(756,139101979770994),(757,14020088513050675216444),(759,1139539913509093490),(760,52178486683627208446127590441239322671),(761,1657386792259289136),(762,986406529451376754),(763,29319698144468883111936022),(764,950359589014364275),(767,1017933926738837618),(769,97863179329587),(772,139104060407922),(774,4501401918585793077279),(775,950361788171845811),(776,12987503185538090393632),(777,124258908258418),(778,117269494126184688160931874),(779,1139534964968824946),(780,3383418),(782,11585037196439035723823),(784,1675403390463148084),(785,12322861933837510909966),(786,481935743771099215),(788,549456748805832726),(789,1139528917520367730),(792,1135025867581882483),(793,517249969381996858393991276495674932789314),(798,986407080079966322),(800,9298217471225789636723),(803,563003285842821152),(811,255044967790932804961032200217),(816,11806479192865622130720),(819,11843201539279130247199),(820,27716902971),(821,11806208973589042167833),(822,19647258394225192691040270),(828,549492486759383072),(832,138554170359931),(833,19647073926779507122053142),(834,4612194960923368480800),(836,827043686533867342118183862342),(837,4612235521361185693788),(838,86743637538542289527496718),(839,4501514514075243634720),(840,134705007009907),(841,517972787932479526),(842,1441187618913386528),(843,14351864145614343323654),(844,549502933931933778),(845,14499438098204019736582),(846,14647012050793696149510),(847,14315123789751604543522),(848,139103388975218),(849,14942159955973048975366),(850,15089733908562725388294),(851,15089887040847405711394),(852,986407080079450226),(853,118210990121095),(854,549492487027818528),(855,3547451),(857,139104060145778),(859,563017031416119388),(860,968374535333167216),(861,3501383070581053986107205716584766583720722438),(862,139103791677554),(864,3449113),(865,3514649),(867,14206428078128464511811598),(869,86441553801713007995387935),(870,105565598990369),(871,549472143847866394),(872,1049459124130234482),(873,8296332496021207130562548075782162),(875,1062978718233084019),(878,3514655),(879,139102986395829),(881,14647165183078376472610),(882,14794739135668052885538),(883,14499591248083033849922),(884,10588822942266880737311),(885,549474892694028320),(887,3186987),(890,139102986403954),(891,19647258394225192691089440),(892,139102717935730),(894,4501469454986473979918),(896,3547439),(897,549465545972727846),(898,282280554095039643588122443799),(899,109412288162616966606446603),(901,4501469454986541129742),(902,1589801458478759958),(903,4501361364196363853846),(904,549472143847800858),(907,3547447),(909,19647258394225192422604814),(911,4501523500381562552346),(912,3416379),(913,517946946456313882),(914,13429788193594314154028),(915,13208332681418425950255),(916,8043618171432042995739),(917,2515266397298923014271456770277404),(919,80273610948638),(922,34156139369243294849949728),(924,3547457),(925,138550948356211),(926,1017933924591100018),(927,846853145309220565352855535686),(928,409860003831472150),(930,9297996782740225589302),(931,15052993570294320398402),(932,3219787),(934,3252579),(935,8633913931764177690667),(936,3252585),(939,29319845682389375690997777),(940,10551929453568162258970),(942,990912328974811250),(943,3514703),(945,76170370280882236046180384),(946,3187027),(948,1139539909952118898),(950,1135028616629387379),(951,517964540790104090),(952,563012083009585200),(953,549474892425592864),(954,3514711),(957,128650578780256),(958,138554169466976),(959,1504253408134668358),(960,3514715),(961,15827815375333176762400),(962,2515266406971510306941989988876316),(964,80273610948710),(966,2398324453952576544793),(969,1058466873409683661),(970,9335070434673949311090),(972,80273610948720),(973,1053922586415644778),(976,139103389237362),(981,282270278373146871828672757766),(982,52781859987471),(984,276899572657913806991181239232938856001824483575169058),(985,856725237389530740534217719834),(986,3416427),(987,3481963),(988,166076738848517798088996164920423752155168),(989,11806208973589243494429),(991,4501469473131100495894),(993,8670960626971792859293),(997,563003285842886688),(1000,1139540462862344349),(1001,3449203),(1002,12618090910408166268998),(1003,549497984988561450),(1005,3991985854153201052113576856492454261295464482),(1008,27716984939),(1009,542264285352494175162378485782),(1010,549456198714441742),(1011,684577383084515351),(1013,549487538889867286),(1015,37782510941182860168790047),(1016,986406526162886770),(1018,1134990677236408344),(1019,2398324455051618361358),(1020,11437373169657520209951),(1021,549502933931802674),(1023,19647258394216945615552526),(1024,1950089428668301334),(1025,1245217),(1026,1277985),(1028,124259109847154),(1029,31243321878943707634555287773012210295862385197087),(1034,8634062633022300176498),(1037,549957788919316701138740612613394363940903),(1043,100063074705447),(1051,14020088509750865256508),(1052,549474892694093856),(1059,9298212935736029659259),(1064,309521886043754401739678548000),(1067,4501487471584208085018),(1068,1017931725836279922),(1075,4501514496480909844512),(1078,1504263854031978510),(1079,562985691509030944),(1093,986407080079573106),(1095,4612122915974116933661),(1096,856718282523955311097500098591),(1100,4501298320949949759513),(1102,864790096045736000),(1104,80273610948686),(1105,4501523527323087593514),(1108,8633913959253377761318),(1110,80273610948704),(1113,7464206541237453734074509424951330),(1115,108202661326189092844003375),(1117,886435797151788246415526281263),(1119,886435797373149175300040949807),(1123,990463861641960605780963393586),(1124,837736606806261792),(1127,2312442300355490579888528234397719),(1128,36876480731300742438445082),(1130,14020088508102268911676),(1131,279798327561762288056119066655),(1132,123615100291544634567647238),(1133,940931148534693687421135396896),(1141,3991985854153201052113576967186430602147889186),(1149,1445708812874547232),(1152,8043618185727237685262),(1162,13577938674006167920670),(1164,7932789085461021802592),(1166,105563586084897),(1177,2312442301262406305528384630046738),(1193,817074581993870206836018864138),(1195,111225787599529898595065903),(1196,12987016787981637378080),(1203,1135024762096869462),(1210,12322780866295170981919),(1238,7516905543),(1240,13429788191944845393964),(1241,12885303343),(1242,12322934001327489499206),(1245,11142342353119804121105),(1246,3383655),(1247,2941249),(1248,3383583),(1250,1630370142498668579),(1251,103367400792108542871592982),(1254,2941215),(1255,4501442438886804815897),(1257,3383599),(1259,12986944725439260139551),(1260,981886980193509403),(1262,279803768724178316658479456278),(1263,10551785325185745502233),(1264,864753254150823966),(1266,28724166778),(1267,6510223390),(1268,3481959),(1270,819754099772031030),(1271,127557845917849),(1272,981904030141407378),(1273,3547423),(1275,11142297321521979711530),(1276,11806425149669892284448),(1277,981870488190722141),(1279,91300373395483912796995860484942934075223104395755526),(1280,14955417426364607916704153666395979791),(1284,10551893420373029634070),(1285,12618090908207934595091),(1286,11142315338119512449038),(1287,1572897),(1289,117657945636953),(1290,14508844018487257410519054),(1291,233104854622267),(1292,10551974489564368805902),(1293,11677474865),(1296,127557778735257),(1298,4612194984015730008106),(1299,7084333417714134810646),(1300,139102986346675),(1301,3514721),(1304,3481935),(1306,3449143),(1309,255041945181199821217651351566),(1310,1135012667535532079),(1314,120410953146515),(1317,1134987379708313724),(1318,15975092057907826737166),(1319,4501514496481178279968),(1320,3481903),(1321,138553095594014),(1322,3383607),(1323,240186664156269352916145717279),(1327,4612235510914146893853),(1329,3449175),(1330,23879015370789649801011222),(1333,16926990841650492131688462),(1334,11806425149670160719904),(1337,3416445),(1338,134154848501913),(1339,247607352773352924822072737816),(1340,14315123807345938333762),(1345,279803768576604364068803043350),(1352,3383631),(1354,10551893420373096783894),(1357,56080395001871),(1358,1425454),(1360,837755299443515453),(1363,1053905541636317214),(1370,3481969),(1372,81),(1373,8080646800016091431062),(1375,981884780365078567),(1376,15200626076826045120544),(1377,86445058647057664491905046),(1378,27918860410),(1379,2170465435547780508135207559380998),(1381,3416435),(1382,11142315338119445266446),(1384,64684246423623442796642318),(1387,42884107853839),(1388,6442835983),(1389,986406529451647123),(1391,98416425255046),(1392,990912328639144083),(1393,139104060407989),(1394,1135035761172635702),(1395,255039526407083772286255489046),(1401,4362477615),(1405,3449191),(1407,10551947455322220896270),(1409,1053963273782313099),(1410,127557845844085),(1411,119853277724753),(1416,2028404386284037923462673126735878),(1419,100949475365906288218857546),(1420,279807093454708262015361998880),(1421,986403780672577675),(1422,8006855301971831169081),(1426,1139539913039519898),(1427,1139544861848600780),(1429,106390010462029247152390169),(1431,16376332457),(1432,118211594494102),(1433,100059182391311),(1434,1053962721878532243),(1436,120410617782426),(1438,94904624852840169098043423),(1439,123617277192009961460531234),(1440,10551947470165694996502),(1441,100953275899579284265820174),(1442,10551893412126692425745),(1444,563003285842837578),(1445,2028466290842674116885172300431366),(1446,14362001441),(1447,118211795894472),(1449,13356005721448725102666),(1452,96718234826095207838384153),(1454,16617114724944771795730637837180223498),(1460,56078247387151),(1462,12322934001327489499150),(1463,262473513392659557448776220682),(1464,13577312604388730871887),(1466,1062978719843696715),(1470,34154552728566677006180377),(1474,2028471242300489109506482273075206),(1475,12322785372643577421855),(1476,1139531665762771132),(1479,579393721486876025016562384936),(1481,128107534418070),(1483,563013732679901244),(1485,118211594076294),(1486,118761685926088),(1488,1134975281120272399),(1489,111225344855148633803726895),(1491,10551803340134145040398),(1495,458071970269077539887304269856),(1497,1135007169910628406),(1498,8043600154838469697559),(1499,1139544860908806301),(1501,118761685827607),(1502,13651694063531701583954),(1511,1425423),(1516,70427898814747242860322966),(1519,11031603344631304355874),(1520,282270278373169389826809610246),(1522,1139539913106366621),(1523,134154915586201),(1528,9298140897930448912416),(1529,837722862441324602),(1531,11437499272096421175334),(1532,29922832695026112912244742),(1533,7505328437694192634765444486185044),(1534,13355992207350704087117),(1537,8117432186925086769185),(1538,13318999609771288756258),(1540,139102717911193),(1543,1058466873409495179),(1547,100062000963623),(1554,195611453197918226425913270297),(1556,11806479192865622065184),(1557,118761684885527),(1558,20771215915288153484462613428554760226),(1561,1135026959375114318),(1562,7516577807),(1564,1135036313882042570),(1565,138553095839840),(1567,128657491943547),(1568,102265051004955),(1571,102265051283483),(1572,130306826453197),(1573,12987016787981905813536),(1574,100062403944471),(1578,13355929156955920621615),(1580,16376332488),(1581,128107601912018),(1582,12886179873),(1583,26296202859679909463449614),(1587,111228259463236327041671215),(1588,837768498281513018),(1589,105557411618831),(1594,98967590600734),(1596,117660629655616),(1597,981886980864598043),(1598,995415378779332754),(1599,65289410570967669760229511),(1602,1139539913509036205),(1603,104576584920183399508426778),(1604,119859653066785),(1605,224308023312483),(1612,5839052830),(1613,1058466873409249419),(1614,13208386729564038815782),(1616,11142342363015744405542),(1617,139104060137653),(1622,138546787393617),(1624,139102986633397),(1625,10551749296938616569873),(1629,109412682375302),(1630,1139539913106628796),(1631,100062068351030),(1632,108202698242195238399959087),(1633,138546787311687),(1634,972895730435014790),(1637,1135036313881641130),(1644,123615100178952994481725446),(1646,990912328102273181),(1648,102258474082319),(1649,1058466323049701515),(1653,139103053717688),(1654,3288719390),(1656,120410617364555),(1657,11437499272096421175318),(1658,124806986391724),(1663,98967590600782),(1664,100060793004071),(1669,128655343706227),(1671,8633913996085943459883),(1673,837732760126152755),(1674,963872585039691799),(1675,5608057922228349820951),(1676,12885540897),(1678,58035154244601798247841814),(1682,100949106358957323512569887),(1683,11437373169657520111647),(1684,3367548648892260790728930442054176270729756678),(1685,869298093987987513),(1686,981870488190181403),(1687,7084369463005371957271),(1688,1139539913509134509),(1692,11585104777371481120794),(1694,968367938397724810),(1695,23878056036510077672480790),(1696,11437499272096353927190),(1698,111829881506892948957519927),(1707,279794095952431733781381193750),(1708,12322888959833724805134),(1712,122408351372412926619615298),(1715,747805852612901954708832616486),(1717,123315045737123898500644930),(1718,8043744286519219970071),(1719,1058470171944239243),(1722,119859250946183),(1723,138550948356208),(1732,562985691509047338),(1740,138554169581680),(1741,128657491189872),(1742,13208332681419566997542),(1743,138553095839856),(1744,107295856132375647535620130),(1745,16616688715104353277841031299877453839),(1746,128651249950798),(1747,1139540462795194525),(1748,98967590600816),(1751,9298212975316300472413),(1754,864793391291850816),(1756,108203104088588605979025455),(1763,128655343706142),(1765,138554170097787),(1766,837722860897443871),(1769,138554169581598),(1778,123314123386405015691821122),(1779,85772108431393),(1781,9335151497266473664664),(1782,4612235510913610022941),(1786,16926990787607296603275286),(1791,235303877951601),(1792,138554169466958),(1793,846853145309220564801958363154),(1799,9298140900131283918875),(1800,166074412009839068039427271965867809964063),(1803,6491138615640113003696900110884896),(1804,1058470170803527819),(1806,1000289707586574404256400736290),(1815,138546720432240),(1821,15975362285431414972430),(1827,102262836715632),(1829,128655343706208),(1830,100949475365906288218857486),(1831,12886147105),(1835,12765561280206010277919),(1839,1139531116342124698),(1840,105559962165281),(1841,119859250684016),(1842,1666398940054568995),(1845,9298023790046486437952),(1846,7084401006901038776476),(1852,34154552733070276633559054),(1853,990912328974688403),(1855,128655746220065),(1856,61579160985631),(1857,128649974784033),(1861,279803768724178321057532600345)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568226 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x61e0c382f90151 0x114195841b1c31 0xe442bc873b0082 0xe4439d432b8e76) (w 0x131e1c9873a8987 0x135602085790a25 0x142c52580f30045 0x10420d8417026a)) (q (w 0x137632180450e76 0x39e01186ab01cd 0x292c56f848502ad 0x1fdc424809101ce) (w 0x2a74497828b00da 0x1374263838b069e 0x106c4aa84d5111a 0x1cec0208045082e))) (q (q (w 0x39e32184c311fa 0x39c02085790b95 0x104320873a81cf 0x5fc13d89a0898f) (w 0x81426188fd00da 0x10439d8223153a 0x4cc321888d01ce 0x1cec02289550206)) (q (w 0x5fe02285110c86 0x131c0bf83bd0ed9 0x7545d0826482ff 0x145c3e1886884f7) (w 0x28ac4ac82470326 0x114c4d0827b0dfe 0x26143fa8e2f12aa 0x23f4195817f09c6)))) (q (q (q (w 0x88c54e82050986 0x10439d8643008a 0xf0a0bfc4c701ce 0x188c656818d1522) (w 0x10141958825130a 0x39c1118a9d00da 0x1040bf89550e76 0x39e321888d0c86)) (q (w 0x2f3a0bfca9b1a01 0x1b5a0c9c0250726 0x10402285e1082e 0x16f430b8072848f) (w 0x121c0d7427b8bc2 0x24469e86ab098a 0x2bcc3c641af877a 0x209c1c5892b1112))) (q (q (w 0x88c54e839111f2 0x89c02281af108a 0x88e1c5892a835f 0x9ec087432b830e) (w 0x6be0d780451b3e 0xba4693803717c1 0x27cc38b87590b5e 0x279c0a0427b813a)) (q (w 0xef625587948283 0x161a1e1c70d1655 0xca1cec09d073a 0x98c0d2841911e2) (w 0x29442b1870f00da 0x1a5a20cc09d0ad6 0x1ae04e806b00ca 0x1dcc033825b04f5))))) (q (q (q (q (w 0x96e06884bd0ac6 0x9ee28b81471b5d 0x6940d58d9d1161 0x130e4f985628957) (w 0x156c2ef83eb084d 0x2745ae44c7813a 0x1214022848689ab 0x137606b84e3098a)) (q (w 0x12c40628a130bc9 0x3141e144f19302 0x92062c8f9108a 0x14fc41043c38722) (w 0x260427bc9511112 0x2b6c73d84050a2e 0x13fe0228ce30f32 0x106c1a786750dad))) (q (q (w 0x1e641138137181e 0x11471784ff090a 0x34b40fb88208837 0x2a741a8837918ba) (w 0x24ac4448393069e 0x15cc0ef41f78716 0x864378874d0ea2 0x98c132826f04d6)) (q (w 0x1b6436d8afb14a2 0x26744138c3515fe 0x219462e8393153a 0x222449581f70256) (w 0x25cc0d7802f0716 0x121c24187991b3e 0xbe18f85a90786 0xbc67182451b3d)))) (q (q (q (w 0x2a74413832a805f 0x35c4448393108a 0x1e644a881d1016e 0xf0c47c841b005e) (w 0x17fc2e085f4805f 0x94c410412b835e 0x222447c892b133a 0x4ac1a7838b06a2)) (q (w 0x4ae1e18393153a 0x21140c3c0c1030d 0x32f454e80e3104e 0x222409d83790726) (w 0x1400183c311f2 0x367c1c5892b005e 0xe008812b12a2 0x1cc071c5e10c11))) (q (q (w 0x44315800307c2 0x5ca001c02f1b3e 0x1ea44c089f30306 0x4ee4ce83cb0b32) (w 0xbec0ef82311809 0x34fc3638afb05ea 0x21146f386d9184a 0x132c05b80db1412)) (q (w 0x2a744138c350276 0x15b4444839310ca 0x22e424185ff0266 0x26741e188f9131e) (w 0x4ac0818951005e 0x1bd46cf40038006 0xc19f80450022 0x2792001cd9b008a)))))) (q (q (q (q (q (w 0x1e62095cb870ebe 0x260209dc135026e 0x6be43288890306 0x77e495853d1071) (w 0x1c4436e8259174d 0x244c44485690492 0x24ac0cf853d10ca 0xe3409a8103004a)) (q (w 0x7de1ca8a9d025a 0x8c40f58da3174d 0x77c12486dd0522 0x15a431486cf0e22) (w 0x244c444898f1172 0x24ac0cf853d10ca 0x258a0cfc09d1c8e 0x21140d787590442))) (q (q (w 0x391c2b486dd13be 0x222405080990206 0x23e40968865026a 0x2640e8422183ee) (w 0x34401286288133 0x4d4081809912c6 0x8840fb88f91112 0x260204cc12d035e)) (q (w 0x26020fbc8890312 0x91430c89ab08fa 0x107c2d481f7004a 0x12b403983e712a2) (w 0x26c42284a10c36 0x263c00481e101ae 0x26428785171672 0x254204dc09d0912)))) (q (q (q (w 0x222406888210806 0x26428785171302 0x23e404d89630912 0x11242f5409b858e) (w 0x24ac25083590c36 0x26ac244838d0556 0x145c12289131aee 0x26c15580990a1e)) (q (w 0x286c38d409b8912 0xe2c1a8892b0666 0x2a74413834f186a 0x184c1c883930b82) (w 0x145404d80050982 0x107c00480990912 0x26e24480990012 0x7de3f5843f0cf1))) (q (q (w 0x15a43af8ab91ab1 0x208402e8951133a 0x258c4a8809b1c8e 0x6042b1405d9112) (w 0x1740028b9a8443 0x28c002800915be 0x179c0ec86a280bb 0x27406887f905d2)) (q (w 0x26459c81a0848b 0x240028adf15c2 0x12f20d0c05d0146 0x2a744448c3501a2) (w 0xc7415388f90726 0x6844b1838b1256 0x1d5c41041a180ba 0x65c1c98a9d0493))))) (q (q (q (q (w 0xe2c43289811256 0x25440d08e2f1cbe 0x2b8428a8517080a 0x26c04c80a300ba) (w 0x145c124898080bb 0x10141c98a9d15c2 0x28e04c89510a2a 0x25440d0c9ad14c9)) (q (w 0x2a7404c8511080a 0x8a2124c8f901a2 0x133460480970af2 0x26044b184f10bca) (w 0x23e406882490a0e 0x258c03983911112 0xe4c05184850902 0x38bc0e58099164a))) (q (q (w 0x14dc5db40a38136 0x26c71780a3035e 0x22240c782228147 0x67e623819e8447) (w 0x1b1a111c2231301 0x258c0688223104e 0xd3c102839111f2 0xe4c54e888900da)) (q (w 0x8a64a8809900ba 0xc7405b802f0e1d 0x8a42428157083e 0xe2c4448a9d1256) (w 0x24002805d0726 0x55a002c9510132 0xe4447c402f8132 0x2dc017896301a2)))) (q (q (q (w 0x88c4a888890e1e 0x1a44287402f843a 0x1404d802f0146 0x30c0d0402f8132) (w 0x1cc2028097108a 0x2a744b181450a22 0x36a444481af0726 0xde41bb83750d22)) (q (w 0x2640e58e2f0146 0x121400289510136 0x16ba051c02f0902 0xe341b888f9035e) (w 0x1461a82211112 0x258c1c98a9d1112 0x15a436e802f090a 0x15bc4d140058146))) (q (q (w 0xf543bf86ac805f 0x1bb46f281dd0896 0x1a40fb86a30d4a 0x1c3c31484bd0236) (w 0x28e04e85690ebe 0x28a061c351066d 0x28d417481e71d02 0x22e404085650a86)) (q (w 0x391c4c08951131e 0x26c0028913052e 0x516444896301a2 0xe5454e8c350301) (w 0x51447c838d0ac6 0x222404d80051c8e 0x20820abca45028b 0x222442280c1030a))))))) (q (q (q (q (q (q (w 0x60647c85690dba 0x6bc6238b451041 0x55c0c080a5015a 0x254404c85690dba) (w 0x222404d80051c8e 0x160a2848500ba 0x1312001c0031cc5 0x274563405d81ae)) (q (w 0x26e04e869c8133 0x1a8a000c09d0001 0x27435240a5813a 0x55e04e8784828b) (w 0x1d1a0c0c09d14f1 0x2743734185813a 0x77604e86968343 0x1b4a0fbc09d0d35))) (q (q (w 0x2743194221813a 0x8a604e85d48447 0x175a124c09d1015 0x27446c4253813a) (w 0x85604e8214854f 0x3582155c09d19b1 0x27469442c7813a 0xcae04e8d6a863b)) (q (w 0x117a1b8c09d0a95 0x27411a43c3813a 0x100e04e8b10846b 0x1772170c09d05c1) (w 0x274291441b813a 0x4a604e8128883f 0x2802224c09d0f55 0x274090445f813a)))) (q (q (q (w 0xce04e80328243 0xfea23ec09d09ad 0x27400e43fb813a 0x120604e89fe803b) (w 0xc22009c09d0025 0x2747084309813a 0x123604e848c8943 0x147a256c09d1bc9)) (q (w 0x27403844d7813a 0xdb604e836c80e3 0x6b2024c09d0091 0x27404741ad813a) (w 0x10de04e8436811f 0x169a1f8c09d07e1 0x27419244f1813a 0xa7604e829c864b))) (q (q (w 0xa4a02fc09d00bd 0x2746164293813a 0x141e04e86ba89ff 0xd02285c09d0bbd) (w 0x2740464341813a 0x2a7413588ea811b 0x13943ca856d0726 0xbe4179884509c6)) (q (w 0xe8c1c8899d11f2 0x1e5c3c58739137a 0x2cbc49582d502e2 0x15541b9886513f6) (w 0x22e44c7835106f2 0x1404254409d8a02 0x31216ac09d0dea 0xaf43b48cf50322))))) (q (q (q (q (w 0x9ac282872b1b36 0x24ac1d3826f0746 0x444b1838b0f2a 0x5641788393153a) (w 0xb540a1853903fa 0x145c0b887970e72 0xc7c4d5809d0dea 0x1f2c27588b9131e)) (q (w 0x24ac0c78888813b 0x209c4008562818b 0x16a0c8c8f9153a 0x78459c80e101b6) (w 0x5c202dc0050906 0x1b043c580ed0292 0xaa44ef86d91382 0x3b60c782f90182))) (q (q (w 0x219407687f11089 0x24ac02d81030266 0x1aa426689810716 0x16e444839111f2) (w 0x143c202851709ed 0x260402d813b0a2a 0x17342e3405b8906 0x101c4d18223044e)) (q (w 0x2d243128a73080a 0x1474230898f0ace 0xf9c04e81471356 0xc4b98799198a) (w 0x25441c583331302 0x16c26284870022 0x26ac55c864681db 0xccc4c08973038a)))) (q (q (q (w 0x3b41f0805b0716 0x133404e40ed8992 0xe2c4c0833301da 0x222204ec05b12e6) (w 0xc1c583330e1e 0x2a7404e80b700b6 0x135a001c9510726 0x50c394405b8caa)) (q (w 0x26004804e813b 0x16a027c4d30cad 0xc9c130405b8306 0x1c040b9869501db) (w 0x27942b186dd0e72 0x22342d6884a8277 0x14dc402414990ea 0x13442678156838b))) (q (q (w 0x28c435689d70efe 0x89e30c878b0ad6 0x143a154c43f0549 0x216403742d58906) (w 0xdce0228618864f 0x327210ac2370429 0x1dfc256440788d2 0x32c25a8221087f)) (q (w 0xfa42148b8488d3 0xf54505845e8853 0x103c3834487938e 0xcdc01e8338881f) (w 0x1b3c16d86288673 0x27a43e987b08953 0x15943b9856f06aa 0x268c43786eb0ad6)))))) (q (q (q (q (q (w 0x2dba26bc8b9131e 0x1c7c2a983550072 0xbcc17b82970d9e 0x84c70b848089cb) (w 0x1c7c2a987310e2e 0x267426b86690ac6 0x13de4d188b9131e 0x147e63d87231225)) (q (w 0x3d411a80591041 0x31ec26188b902e6 0x263c45c869f1cc6 0x130e0ee869e80b3) (w 0x148e446818f125d 0x1abc679839b066d 0xa5c2b28563146a 0x14e622981f08a63))) (q (q (w 0x1dba149c2931145 0xb442b4453d8aba 0x344c47c42d187aa 0x1a3c1dc83aa8a7f) (w 0xfcc11f43b98ee6 0x1a541d389590582 0x5122a3c7310f16 0x12f431480690232)) (q (w 0x224c47884f10762 0x13c62b486dd023a 0x112c22284250d59 0x2922a5c5690ebe) (w 0x47c47f454d8172 0x774285457b923e 0x110c222801b07d6 0x111608e811909ea)))) (q (q (q (w 0x158a27ac7ad0aa5 0x35c48c450b8066 0x161e51a85648b0b 0x1d2a2c4c3c30369) (w 0x240db458b83ee 0xa141d641b781b6 0x200c187880506f6 0x1a142c38f02f6)) (q (w 0x9e06d8277004e 0x200c06b8009001d 0xe2c6ba4277900a 0x3dc0fd83ac861f) (w 0x32ec05841fb862a 0x7ec0068053069a 0xc3c13b800f0142 0x5ec0af81650086))) (q (q (w 0x3614288051006 0xc54021c4e301f5 0x9c13b82eb0143 0xa14402800d06fe) (w 0x10a058c17b1006 0x9dc058800f0712 0x2014006837f004e 0x360bd8803050a)) (q (w 0x2014098812d001d 0x57421a82028087 0x100407b802b0086 0xdfc01382770752) (w 0xa14402880302f6 0x2aec039402b801a 0x24407c80290042 0x10c06d802700a6))))) (q (q (q (q (w 0x34015815f02ca 0xa14402880302f6 0x138406d8c7e801b 0xae1fe84c88053) (w 0x1384014827701f2 0x2014401817b025e 0x1384015400d801a 0xa4050802c8053)) (q (w 0xa613b880302f6 0x9dc014831901ed 0x56a014c80302f6 0xdfc006824b061e) (w 0x20140bd8285004e 0xeb2006c8030052 0x9c1bf800d0632 0x2014401817b0052))) (q (q (w 0x2c007400d850a 0x6dc5ec4007800e 0x2e27189ef0632 0x3fc26480210609) (w 0x3c0048050801f 0xc644f7800b000e 0x2b4142817b09c6 0x1e4028803001a)) (q (w 0x392c4848e3b0ac5 0x1c507400b92fe 0x36730897c800f 0x1ca007c5231309) (w 0x138c0a340219662 0xa6159834e804f 0x2c7441a868f1089 0x1c31f8a21099a)))) (q (q (q (w 0x126c114402b85e2 0x20dc12888db089e 0xd6428e86470f96 0x1cc42b38a730846) (w 0x9d4285402d8c32 0x81c16c83368087 0xfec035869f03ae 0xe7c17b82f30736)) (q (w 0x4dc3cd40518e02 0x1fc4368806f064e 0x395c1c5891080a7 0x10ac3c0848d0926) (w 0x191c2b486b707de 0x3a4741898b0f96 0x25c461f827b110e 0x1be44d3857700a6))) (q (q (w 0x138c4f784b1071a 0x14e18c8a750c36 0x1ae3148c2b07ed 0x15043cd800910c5) (w 0x131401180b701ae 0x244414b87fb08c2 0x1042b486dd0716 0xc6453a861b00a6)) (q (w 0xe3447b8e8309c6 0xfa408a4009910e 0x149419584ad054a 0x266c161894e8047) (w 0x25840688e83103e 0x221c1c688f70012 0x14e26681468013 0x92050c069054d)))))))) (q (q (q (q (q (q (q (w 0x168444340b18716 0x23dc74185690dba 0x253c0048843071a 0x26058838f153a) (w 0x18a2058c0410ad1 0x6c34940d78232 0xfc3eb40db8032 0x53448440f7807a)) (q (w 0x3e6490887f11de 0x3ee0f581e704bd 0x3fe06484b50441 0x22dc174828b0c05) (w 0x2a5454e411583aa 0x4b629b885a8233 0x15a425e87750551 0x279c2fb412f8cf2))) (q (q (w 0xe4c08c415b9932 0x252444f84288233 0x6c09785050cf2 0x128c31484bd006e) (w 0x1ca0aec5690eea 0x11fc404416587fe 0x251c0ae82a4836f 0x5762b487bf0eea)) (q (w 0x5744a6812f12f9 0x1b74398801282bb 0x13fc44c40138d86 0x21e40b5887c83f7) (w 0x6020b5c87b110a 0x1484227873f0eca 0x19e45318a310efe 0x6062b2856b0a0a)))) (q (q (q (w 0x8860ae8c990fd5 0x25fa125c44116a5 0xfc16842518012 0x4441d9806302e6) (w 0x298c518877f089e 0x141433c80cf13e6 0x1efc2b185650ad6 0xe641e0411187aa)) (q (w 0x350213bccf304bf 0x143cc427b81a2 0x114c2128248850b 0x1282124cb171896) (w 0x242447780d104ee 0x24844558979128e 0x158c38b85670e42 0x224c08888e8854b))) (q (q (w 0xaa606888f101a2 0xb0e4a6868f1339 0xbae07f843f1895 0xb0a182c2a90441) (w 0x1982110c2210552 0x1864398886f04be 0x245a12fc5670e42 0xaa64bb88fd0d96)) (q (w 0x992187c68504bd 0x1eca18ac1a7034a 0xd641e443278eb2 0xdee2c883f0869b) (w 0x3ae06880eb11d1 0x139c09e85e10371 0xdfe07f84ac8373 0x1ba42d743898ebe))))) (q (q (q (q (w 0x15cc0a2879e8727 0xf0622a89448753 0xfa6132874f04c5 0x23b21fbc05f12e1) (w 0x224c471884f00b6 0x10f40bb405b91e2 0x16c47741778d5a 0x23dc44884c480b7)) (q (w 0xf0c38443fb81de 0xa7e15e8087053e 0xa5c391839b0a85 0x114c2a385f2857b) (w 0x15fc2c085b887fb 0x112c292817887ff 0x100623e804882f3 0xbf60bc82fd0d4e))) (q (q (w 0x85c214c0a50de5 0x326c1d78202842f 0xa9c0bc84ac8407 0x186431480690f16) (w 0x4be32484bd025e 0x9f403180690901 0xebe25084bd04f2 0x10a024c4ad0091)) (q (w 0xd84276443595b2 0x16045b8443d883e 0x12a4233443f8afe 0x1864398810906ae) (w 0x17ac215822886af 0x1fb41ac86ad0106 0x53c353444f8c32 0x113c29280230452)))) (q (q (q (w 0xbcc3f184d1099e 0x1fb43ba810305ee 0x15a4314814d0f16 0x23a0a7c0d10c32) (w 0x311c0f68ba70a2e 0x22e44c7800510ca 0x7b603681f108a6 0x5520f8c0cd0215)) (q (w 0x328445c444f83c2 0x2843144455834a 0x31c0a240a1897a 0xba223ec0a1019a) (w 0x1b4021447f865a 0x244c67080428947 0x255225ac90b112e 0x138661a806d0d0a))) (q (q (w 0x1c2285c2d502a9 0x2a72291c0370116 0x11842174525872a 0x3242128412885f) (w 0x104e00b876f070e 0x10d2212c06302e5 0x1a7a21ac9791156 0xc3c476454785c2)) (q (w 0x16d22c9c96b12e6 0xcaa2ccc20b0ba6 0xb942e785a780ea 0x16d439287d685cb) (w 0x1f043ef81630642 0x1f4c1a983550d4e 0x8f42da45ad8aca 0x794203420b8416)))))) (q (q (q (q (q (w 0x20e43b985ad03de 0xec052423d8ade 0x18a40b987d7002e 0x58c14d83230642) (w 0xd5435381b50fbe 0x1f4c2b486dd06a6 0x14442bd43218aca 0x14dc72f842f0206)) (q (w 0x40c2bd810910a6 0x1ed42b287d311fe 0x312a217cdb5158a 0x532222c453088a) (w 0x5b404645ad81a2 0x34422745b585a2 0x9e4240444f816e 0x1206250806304fa))) (q (q (w 0x6c63098b030361 0x312c26685170625 0x133403545bd92b2 0x152035c51d0f96) (w 0x774094851706d2 0xfc04280cf0a22 0x13ac2da808d080a 0x40c30c87ed0e62)) (q (w 0x160c2c085c280ab 0x12f4045845e810b 0x23c0b9445f8a86 0x15a43c08176811f) (w 0xca2dac91b0aa6 0x14b22e0c701062a 0x5b4296c7870a96 0x1ab41d7847d0932)))) (q (q (q (w 0x47c453896b0cf2 0x27604e814b0236 0x170e21f86690f89 0x245a2e3c27d074d) (w 0x240a2e9c9070c8e 0x4401345d597e6 0xfcc0498688804f 0x24e3a481a107d6)) (q (w 0x7c20d0c2f70b8d 0x156c29d41f180d2 0x37e06f81d08a77 0x74601284b50a49) (w 0x14942adc11f0561 0x175e0e880250b8f 0x2e42dd83550b11 0x2a7441a8a6d0cd6))) (q (q (w 0x154c398839501ba 0x254444f83730e82 0x940e885d71292 0x12e408e81dc8173) (w 0x102c36e84c707b2 0x2c40ce84270d5a 0x243c48185d51222 0xc82058c90b112e)) (q (w 0x12b43ea411d8ade 0x32420984d5028a 0x108c28c803b002e 0x12cc1c387410aa6) (w 0x1dd42d481d1023e 0x1f4c73285690f02 0xc86012846d0aca 0x12b416183d10fa9))))) (q (q (q (q (w 0x5c0648145030a 0x154c21185190076 0x47c25983870e82 0xf9473283210162) (w 0x15943ba87810fa6 0x2e40aa846d0ad2 0x128c292403b804a 0x19842cd84628173)) (q (w 0xc861ac8077172e 0x25ac4a280b912e5 0x9401d8373914e 0x27cc5a1810a8077) (w 0xe1e3c58a910f2e 0xf4607180f3028d 0xd6461482b70e65 0x254413a83d112aa))) (q (q (w 0x441ca8a9d0ab6 0xe2434742b7804a 0x230422985690e82 0x146c3f789ab132e) (w 0x4f441a43898966 0x38c0a384ef07b3 0x12cc28b85c712aa 0x74415b81550fde)) (q (w 0x1c1215bc03b004a 0x19845a083bb0576 0x9e439c89f30d5e 0x235442887f304fa) (w 0x255461983591b4a 0x9f64a789511292 0x2a7439a859b0d79 0xe542e683510616)))) (q (q (q (w 0x9f408786f5055e 0x9400885d712a2 0x7442bb82a305ae 0x9f61de8146821f) (w 0x145c13e838912a9 0x43c0aa87ef0966 0x9415b857703a2 0x941b9403b8076)) (q (w 0x10d4292403b8076 0xec087c0251302 0x9a410280a68077 0x1394250833b05c6) (w 0x265c4608a9d052e 0x1ac18888fd12aa 0x28d42a9811f00ae 0x15e2b186af0aca))) (q (q (w 0x12341a583e70915 0x55405b80c1098a 0x133424c85d30c52 0x11141778c4b0eb2) (w 0x244c47188c90baa 0x242c44b89071206 0x1d7c36e86190f16 0x162053c0250ad2)) (q (w 0x1c7c1a983551c2e 0x263c47c851f0942 0x28d430c87311172 0x2d2a02cc0250aca) (w 0x110c732808107ce 0xf2c23084910916 0x13341a584c9098a 0x16422985c30d1e))))))) (q (q (q (q (q (q (w 0x1e043af81770a32 0x47c2b287d30ad2 0x2dc01285a900ae 0x15e3a08553002e) (w 0xd4c1aa80390985 0x68401a871f018e 0x25244a8889f11d2 0x154c08f801700ae)) (q (w 0x1abc30c87310e82 0x5ca02bc0250ac6 0x25cc0f88481013a 0x25ac583894511da) (w 0x15a436e8593114e 0x39940d988e880b3 0x321c11084cf0192 0x5541f2846d01a2))) (q (q (w 0x154c08f8057002e 0x1f4c05380590e82 0x942b485650f02 0x255202bc5a90076) (w 0x326013809d80d6 0x1ab426683df122d 0x244c2ea868f0c8e 0x5de01289071206)) (q (w 0x26ac4cb88c10901 0x154c016801711fa 0xb604e811f0e82 0x27608f801107a2) (w 0x344154805302dd 0x15a43a085170dba 0x2740aa87ef0966 0xca2029c177004a)))) (q (q (q (w 0x1d7c05b8d6d0902 0x15a41d780cd099a 0x251447689730cf2 0x14c453896b160e) (w 0xec012805702ee 0x13dc2e1848080a7 0xfec2a4803506aa 0x158c35785690f02)) (q (w 0x1d0400b80b7023e 0x47401a40578aa6 0x227c474894f0342 0x15c4a6894912a2) (w 0x47c193815500d6 0x1e0436e86190e62 0x942b186af0ad2 0x12342ce83b4806b))) (q (q (w 0x2ff405b8d6d01a2 0x3042b784cd0932 0x6743568297075e 0x2514476897300b2) (w 0x25bc453896b160e 0x1f4c3da80a7006a 0x942b28ac515f6 0xaa201ac0530076)) (q (w 0x15a428b86dd04fa 0x15e0aa87ef0966 0x9400884db0059 0x15c0bb811f0aee) (w 0xb60bb8577004a 0x145c6b684db12ed 0x25c435683af069a 0x2c1c4a288ed12e6))))) (q (q (q (q (w 0x5dc01688a712d6 0x940298577006a 0x13d44b4402d8076 0xb60168909128e) (w 0x14dc623808f10c9 0xd64c788b90a2e 0x5e406782a70091 0x22e44c789ab025e)) (q (w 0x12623d8b4e8077 0x2672029c4ad0221 0x2fc19240578172 0x9bc135898f108a) (w 0x1c3c18a813b04ea 0x2a7406e806d0562 0x158c3988701072a 0x1660e880250c32))) (q (q (w 0x15a43af82730979 0xa9c4c78052811f 0x12f40b9808f019e 0x2762b486dd0a96) (w 0x14c0a1844b044d 0xf54505898f033e 0x29e01285690eea 0x114c21f81ad044d)) (q (w 0x18643e2878b014e 0x14a053c3d5004a 0x29c1ac8179010a 0x2740348063028a) (w 0x1fb43c583d51416 0x942b487750c32 0x14c4c3805680a7 0x5542b28afb0956)))) (q (q (q (w 0x13ac01281d100b2 0x15343144057805a 0xd4c1aa8325036a 0x20d4033806105fe) (w 0x3740218867149e 0x25240128395153a 0x240c3348731113e 0x133c1af405992a2)) (q (w 0x397c0ae87d908c2 0x40c620816d05c2 0x15943e9889f1206 0xa6c5fc40698cb2) (w 0xecc2cf86050ff6 0x173430d807518ce 0x36429b867d0cf6 0x2b041a8835306aa))) (q (q (w 0x293c270806700c2 0xe5454e804304ea 0x1f4c4a8805902aa 0x227c33485650f8a) (w 0x15c4a689491206 0x6c202bc02d004a 0x133428b85770d52 0x120c3478c4b0b7a)) (q (w 0x234175868e80b3 0x243c48985d507aa 0x1d7c30c878b1216 0x159457d84ab0ad2) (w 0x101401a8510813b 0x5cc43681030076 0x1b7430c878b011e 0x244a01ac5690ebe)))))) (q (q (q (q (q (w 0x90a01dc4830a72 0xc3428889170a66 0x101468a810300aa 0x554168808d0562) (w 0x242c44b890f0076 0xee03684eb004a 0x39453283cb0c79 0x2ce420280b701c2)) (q (w 0x156241851503c2 0xf2c3ae840512e9 0x1ae414184cb0a6a 0x28c40f68131050a) (w 0x15408181730db6 0x120c06f83bf0a72 0x55202ac03b00da 0x9401d8055006a))) (q (q (w 0x15c1ca8a9d00da 0x316c31b4035805a 0x120c28081010077 0xe543428a9c80ab) (w 0xd440fe80d8814f 0x2a744338a4f05e2 0x25444818025072a 0x2e405389548173)) (q (w 0x15c01a890312a2 0x117c3144035821e 0x8f410587b080af 0x112c0d640a78ade) (w 0x18c24381450766 0x7c42688a0b0382 0xf5406885af0eb2 0x243c48188e3060a)))) (q (q (q (w 0x18643c5890b112e 0x2e62b487750dba 0x1f7c051857d02c5 0x28408b81e705e6) (w 0x3443ac827b0ff2 0x28d42b486dd052e 0x269a051c5650fa6 0x268205fc98b04be)) (q (w 0x21409740d99b12 0x1fb406880a306b2 0x10940a240a38c32 0x12b450580cf054e) (w 0xc141ea8179025e 0x28c47a88f111fa 0x1b7430c878b0956 0x159457d85690eea))) (q (q (w 0x2cbc1c28e6c819f 0x18b411685e30c76 0x3760ed807301e2 0x178c31d81531cd9) (w 0x8b41e3847b095e 0x2bc03980f10c5a 0x1204153817281bf 0x3862b486dd03e2)) (q (w 0x1dac5b8858d17f5 0x55c276841b0efe 0x1dcc3dd835306aa 0xf9c178861b1072) (w 0x27b40398123165e 0x13ac2d48c8503b6 0x1f1439885790cb2 0x15943e985690ebe))))) (q (q (q (q (w 0x224c47888f50962 0x312c28b8cb10696 0x3bc30c878b11f2 0x31642308bbc81cb) (w 0xec405040f1973a 0x3c41f38185091a 0x23dc15a8bfd081e 0x312c54e849901ca)) (q (w 0x3bc0b788f90946 0x23a447888e31126 0x15943e986190f16 0x15a072c4b1004a) (w 0x1dcc418843d0182 0x48c178831b1072 0x32140ed83e718d2 0x225c48584eb01ba))) (q (q (w 0x244c62585171962 0x15e01286190f16 0x55c24682ab13bd 0x2ff407883e7030a) (w 0x126402b89110542 0x7c42668c4b153a 0x240c4648913096a 0x1964275890b112e)) (q (w 0x15a436e86190f16 0x39425885650fa6 0x942bc8ac50f6a 0x2eea02bc02d006a) (w 0x12843cc827707c2 0x159451a898f000a 0x55a06ec5630d5e 0x312c24084990a96)))) (q (q (q (w 0x13ac06e85c30d1e 0x7c41ab86190f16 0x3761f385690dba 0x165417c859b0055) (w 0x6940d588b117ee 0x3c62b28afb146a 0x76c07980dd01bd 0x19640128255044a)) (q (w 0x75c5fb40dd8b52 0x9d4170898f104e 0x159451a84190562 0x1b740f885630e02) (w 0x126429641018ad2 0x312c24080e1021f 0x18643c585c30d1e 0x15a436e81f106ae))) (q (q (w 0x268c05384d68223 0x374088899d131e 0x19642758101153a 0x1ed42b287d315f6) (w 0x29e0128579158a 0xc6c41c807d1069 0x32c467f812305e2 0x14dc5f281db01e6)) (q (w 0x19da03ec35710aa 0x186c2308b271892 0x15bc06ec6070c16 0x215429b807d129e) (w 0xa5c07880a7129a 0x1f4c072805706ae 0xb456287b50aca 0x15e0128579006a))))))))) (q (q (q (q (q (q (q (q (w 0x23d4474889300a5 0x9dc2ec85b880a7 0x15bc2c78bf9095a 0x25344a489511a02) (w 0xbcc0a280a300d2 0x45c0d281e70032 0x1d6413d814d006e 0x2e402980d10b5e)) (q (w 0x1abc02b81550442 0x158c3e286dd146a 0x9430c85690aca 0x14e01a802d09d6) (w 0x230202bc8c10221 0x69c0d588b5144a 0x4bc0bc837e80d3 0x224c47e816f197e))) (q (q (w 0x1e2c47488f111c6 0x28e2b4875f0c32 0xf9c36781030405 0x23dc18084d90522) (w 0x9e438c877905fa 0x7ac190884f0a2e 0x21bc0bc85210126 0x32fc1ac824d09e6)) (q (w 0x23f40b7874511f2 0x23c4471889301de 0x1e2c39884eb11d2 0x15a43af86190f8a) (w 0x1232049c4b1004a 0x18c2053c49903f6 0x312c05383e70092 0x244c0bc84cd0342)))) (q (q (q (w 0x242c44b89171192 0x9430c878b0e62 0x151a024c0930962 0x1c8c17b82f30462) (w 0x12841ac86611b12 0x1cc445c898f1356 0x15a436e81f10c32 0xc8418740e5852e)) (q (w 0x15c080c6190e62 0x114c2e1868f099a 0x13ac012804901ca 0x68417240498126) (w 0x254418784f310de 0x2524481889f12aa 0x1cc40498049129a 0x12601286190f8a))) (q (q (w 0x45c1ac83f500e1 0x254400c8d01006e 0x16bc3ac889f12aa 0x2e405180cf04f6) (w 0x1b7451a804902aa 0x9402985690aca 0x119a00cc035005a 0x14cc127884f05e2)) (q (w 0x12240e340578a6e 0x238c02b87a10d42 0x14ec07f40578096 0x5e40c084ad099a) (w 0x23c4275805711fa 0x12c0aa889311c6 0x18643f6878b0e62 0x15dc01285690ebe))))) (q (q (q (q (w 0x5541ea808d01d6 0x23d447488930096 0x392a02bc4eb004a 0x59c26240098012) (w 0x20d418c84e314ea 0x2dc06880c102aa 0x24e4818297004a 0x27143eb81451915)) (q (w 0x28e2b387b5041e 0x2a05cc4e313dd 0xeb2005ca0d1d06 0x30e13482570186) (w 0x81c052879f1035 0xce419b8117054e 0x1f4c14b87230c3a 0x193c2b186af0aca))) (q (q (w 0x3b2067c1d3034a 0x30c067843302d2 0x158c357870102f6 0xa5c068854305e2) (w 0x193c2b28a3504f6 0xe342a78007169a 0x33e741897e8187 0x1fe2004c6530011)) (q (w 0x100c28382e10c2a 0x21740f2826d03a6 0x46c1db8261159a 0x28d406881690212) (w 0x158c35787010aca 0x3961078007169a 0x383c1db896b07ed 0x3440b4811f18f6)))) (q (q (q (w 0x1fe2076c007169a 0x74c1d6840305e2 0xe0c134827104da 0x3b40058acd12d6) (w 0x5a408f811b18f6 0x1c042b28a3502f6 0x153c0038b4d0ac6 0x6ba005c0cf071a)) (q (w 0x1014288853701ca 0x45c56681d30146 0x1c0408181690236 0x2c04f40e58ac6) (w 0x289447e400b8012 0xad447b88f91a1e 0x261c1a089a0813f 0x234411d81a503aa))) (q (q (w 0x28d4107809f052e 0x27e2b187010aca 0x213c076c5370fa1 0x2ccc4518ba70b9a) (w 0x446107838d11ea 0xb0c625806d021d 0x209c0ea8d0108fa 0x42408d81a5182e)) (q (w 0x44414b88d10476 0x1b74334878b041e 0x1c042b28a350ad2 0x94404f86590ac6) (w 0x426275838d0012 0x153c06181d504f5 0x30e1c68007169a 0xa441b780a50e59)))))) (q (q (q (q (q (w 0x34e40338061010e 0x50c3a08b3d01fa 0x23b40a589011146 0xe5c47a889300b6) (w 0x30c2b186af041e 0x16e1c68565146a 0x234459e8abf0475 0x30c084805b052e)) (q (w 0x1c04357809f0cb2 0xe342b28563146a 0x16e128820f0012 0x83c47c89bb1019) (w 0x158c3808a9d04a2 0x268204fc38d0012 0x265a084c98700be 0xba41918403010a))) (q (q (w 0xb2c0ea827104da 0x43e08d80690212 0x14bc38e84d30605 0x26ac1e187e301f6) (w 0x43c45c89810322 0x944107838d072e 0x159451a86190fda 0x3442b186af0e02)) (q (w 0x19c3ac81170206 0x2a742b486dd0b5e 0x3b42db8510821f 0x9b420140ed8a6e) (w 0xba4623811184e2 0x218442e82cb03aa 0x46c033810f01da 0x1d642d785410206)))) (q (q (q (w 0x944107809f01a2 0x2a7402d806f02aa 0x159451a85690dba 0x159c3da85630e02) (w 0x27e004838d0aee 0xedc076c1091339 0xb9a087c20f0dfa 0xb2c0ea82691a56)) (q (w 0x6a41a880ed023b 0x43c0b4885701fa 0x158c3808565146a 0x3b61c6854f02f6) (w 0x83c0b486fd01c9 0x380c176841081cb 0x1d9c3a9874b0146 0x404d81f7023a))) (q (q (w 0x1840d4829506a2 0x1f9442b80fd00ce 0x34407680e51412 0x1c0404f817b0a9e) (w 0x158c36e8775146a 0x1bc0aa85690aca 0x242bb838d09d6 0x26e54e805b04a2)) (q (w 0x1d0442b829f01f9 0x52c47688931202 0x16c1288009071a 0x17a04fc09b153a) (w 0x31ec70788a712d6 0x15f42ca405f823e 0x2bec08481110afe 0x83c38181a90aca))))) (q (q (q (q (w 0x26ac03589728147 0xb7c03080a31302 0x215c0b98155019a 0x1b7402f87590c52) (w 0x19c088405f8ad2 0x75437e896b0476 0x47c08d8c7b0596 0x159451a820f13b2)) (q (w 0x1a82035c5630e02 0x1ac42b80a38516 0x242bb809f00be 0x26c54e805b04a2) (w 0x31542e8836e80bf 0x25f44ce81c90306 0xf0c08e879d0e5a 0x28d438087b50cb2))) (q (q (w 0x6a4146829506a2 0x158c2b380ed0fca 0x34442b80fd0aca 0x1c5a6854f0016) (w 0x16c04d805f02f6 0x241c68397153a 0x11d2004c38f04a2 0x2e3058607092e)) (q (w 0x58a02dc4590445 0x181c11a82c90fb2 0x1c7c2b781a70426 0x15943e98723052e) (w 0x8cc10b405f8c52 0x1c7c06381a70072 0x2112035c0170e46 0x25d45b683cb083a)))) (q (q (q (w 0x152c1538755082a 0x3340608093062a 0x15a43af80b702da 0x158c38085650fa6) (w 0x3404174409b8236 0x16a404d409f8e1e 0x27c068815509d6 0x159451a82970012)) (q (w 0x26e1c6838f153a 0x26c1588cb31025 0xe3c2b486dd153a 0x31ec0cd88168137) (w 0x39654e811f13b2 0x39415880930c51 0x15943e98a9d0136 0x4444fb4093871e))) (q (q (w 0x25244a8809b865a 0x1c3c033809f129a 0x40c08d844f097a 0x158c3808565146a) (w 0x1e4c048883481cb 0x120c26685050a2e 0x2dc06081551116 0x39415886290eb2)) (q (w 0x2e2072c5690dba 0x1e7c2b985950b36 0x3346b68bb5054e 0x2afc4ec856515f6) (w 0x2e608f88a7071a 0x12f417480670135 0x31ec55f896b0172 0xe3408f811b13b2))))))) (q (q (q (q (q (q (w 0x158c3808565146a 0x251406488348137 0x3260d583a88173 0x3040aa82b10171) (w 0x39404d86290eb2 0x242d4838d0126 0xe3c2b486dd153a 0x26040cd88188127)) (q (w 0xe3c54e809312fa 0x2ccc2e48c4a8127 0x2a74081814b11d2 0x3b615888e88137) (w 0x15a43c5875f0136 0xe3447c8a9d0cd2 0x23a4075870e8137 0x3ae0a5804b02aa))) (q (q (w 0x3ac1c680ed1539 0xe3c477809b153a 0x941c680930012 0x2a742c380c28127) (w 0x11fc37e409b871e 0x5a440e80c383aa 0x6342a78b4d01a2 0xe3c2b28a35153a)) (q (w 0x3ae1c68093000e 0x32438e822f0605 0xb9c10d828d0786 0x253444f8d0105d2) (w 0x2bec51a838d072e 0x15a436e8a090aca 0x3443f2806100ce 0x26c1c78a9d01d6)))) (q (q (q (w 0x2d3400485a90312 0xe34049854f000e 0x3440b480c28013 0x1f9204dc007169a) (w 0xe3c54e809b15b2 0x244be8565146a 0x153c0038b4d01a2 0x26012838d0126)) (q (w 0x11d424984950a09 0x7ac0da82c50ff6 0x1bf43858bf7040e 0x2c2be857103aa) (w 0xa9c052879f0ed6 0xa5c066816d062a 0x28d408b811b023e 0x158c38085650fa6))) (q (q (w 0x26e04f8a9c8127 0x28d404d80d10125 0xa5c54e85a90aca 0x111c1f5841e8127) (w 0x17544648c4b0252 0x242448589030162 0x15a43af86190f16 0x3340a2816d1226)) (q (w 0xa8407b88e3018e 0x85204dc8971222 0x182c3eb85b30532 0x143c2888461080a) (w 0x2c462589070a2e 0x1e2c48488e31206 0x1ed42b287d30c32 0x36c15089130ace))))) (q (q (q (q (w 0x243c488838d097a 0xa8407b809b0012 0x954004838d1222 0x274285409b8206) (w 0x312c2228517120e 0x225c48589030d1e 0x1d7c36e86190f16 0x27608189130ad2)) (q (w 0x26e00489090136 0x27e481813f101d 0xf7204dc0090136 0x34406680c70b16) (w 0x30e26f82928163 0x3ae14c828f0131 0x28d425e82e900ce 0x66c40740f78aca))) (q (q (w 0x2a741c688e3121e 0x26e00489130136 0x26207ec2bb0891 0xa6414780c307b6) (w 0x22ec17488a90b3e 0x243c44b890b03aa 0x2bec51a891111c6 0x373404d40c38aca)) (q (w 0xb9a04dc0091212 0x75403382e901fa 0x2941694037806e 0x1bf4385803d0462) (w 0x29606380cd02da 0x126401f814506e1 0x312c5b6854b088a 0x242c0b689031192)))) (q (q (q (w 0x16a4484890f112e 0x18643c589130136 0x3342b4875f0dba 0xe3400488e3018e) (w 0x2db204dc009013e 0xfe0318173007e 0x11145b6854b0829 0xfc30c878b02da)) (q (w 0x18e2b486dd0ebe 0x1b7404d8ac31205 0x24246e680090ad2 0xdc08540098012) (w 0x26e4f9871701ea 0x4e2004c0250011 0x114c62583d5087e 0x1ab204fc4d1099e))) (q (q (w 0x17207ac9e714a6 0xc1c262405d890a 0x36c1d940fd890a 0xec0aa8e4d09a2) (w 0x181c305861b08c2 0x2a9c266840f17fa 0x222414b868f1896 0x21ac4398879110a)) (q (w 0x15a4515875f1102 0x159c3da85650fa6 0x27c0aa403b8082 0x4540e041098b7a) (w 0x83410d80c901a6 0x16a40ea83d5116e 0x159457d85630e2e 0x1a3c1fc86ac8217)))))) (q (q (q (q (q (w 0x37602080dc821f 0x446350860f0f41 0x1f5a08bc06f02a9 0x1f4c305846119e2) (w 0x26b4393411d8aca 0x33b41a4870a8253 0x4c62e68b74825f 0x289a09cc36b0451)) (q (w 0x89454e413b84aa 0x52e6428a9c827f 0x642023c255008d 0x954049414d84aa) (w 0x54e0038b4c8127 0x1e603d807904c5 0x244428025025d 0x241c68871037a))) (q (q (w 0x16f404f80148013 0x14610d805080f7 0x1d54031806b02e5 0x1a3c01f8cf308fa) (w 0x16a448d8095021e 0x2484491889b11fe 0x158c38b89f31256 0x9400485690ebe)) (q (w 0x1ae091889c80c7 0x18fc31d816718b5 0x543658248825f 0x1a3c14b84cd025e) (w 0xbc448d8095021e 0x23fc2d482d700c6 0x2484493889b10ea 0x1e2c5628acb1256)))) (q (q (q (w 0x1d7c2b189f30c32 0x9400485690eea 0x1da400f817c80c7 0x24507806282af) (w 0x1fe40ec852280c7 0x244c13f87590b5e 0x1c5c4f98873121e 0x244c3dc81a50ac6)) (q (w 0xe720b4c8971216 0x21fc4448505099e 0xd4c2d6886b1102 0xd4437a851702d2) (w 0x5a601288390ee6 0x2443980531211 0x22b4355883a82db 0x37c1d780fd0182))) (q (q (w 0x25e44c0812d01e6 0x14c0ed813f00fa 0x15e4004802d06ae 0x1f601282d701e2) (w 0x31d42628167165d 0x145c13b8cb1016e 0x1a3c62583b9099a 0x21fc444887913ce)) (q (w 0x1c842d4807d1102 0x1e2c0048ac51596 0x942b187170c32 0x5b414b85790296) (w 0x14c152407d80c6 0x11a44e340df8012 0x279c3478c4b013e 0x21fc442888910f2))))) (q (q (q (q (w 0x5406f886b1102 0x18c2d482d700fa 0x1d7c30c87c50f16 0x1f601285690eea) (w 0x461e880550021 0x3e4356845303bd 0xbc428b853702d2 0x57426686f9028e)) (q (w 0xb5c004802d01a2 0x279c08740df804a 0x37c43f888910f2 0xb5c03e8011002a) (w 0x245078063004a 0x69c069831c80c7 0x7544fb82e90436 0x27dc01c846e80fb))) (q (q (w 0x37e44b890f0e16 0xd5403e88b103e9 0x219c16080df052e 0x1cc413a8a4f0342) (w 0x158c38b87010c32 0x1bd203ec5650fa6 0x219c1a882f1049e 0x4bc00a40f9949e)) (q (w 0xba4266846905e2 0x7543478c4b05c6 0x24ac48d8095052e 0x226c49189271242) (w 0x1e2c16b800911fe 0x1d7c2b187170c32 0x942b287d30ad2 0x160c2be860681fb)))) (q (q (q (w 0x1ef407886e2827f 0x90421589b101be 0x166c1d585b90b02 0x1f1432c82d70056) (w 0x942b187010c32 0x2522015c2c104ea 0x1f42bf89871982 0x684433802b002a)) (q (w 0x196416b8b59149e 0x159457d86190e62 0x4ba015c0fd004a 0x34c0ee40f189c6) (w 0x3c400a821b025f 0x83417882f9108a 0x14fc5fb82e903ae 0x2674489882712a2))) (q (q (w 0x3f401588b9131e 0x158c38b870105ae 0xae01285650fa6 0x23fc493810b1235) (w 0x1aca078c0250012 0x293c07c83510bc2 0x3f6094899c81f3 0x4400a80f101f2)) (q (w 0xb5c01585ef0ada 0x18c2b28afb0b52 0x21c214402b804a 0x5c0d382330432) (w 0x2fdc17182e70072 0x3e60ea870b13ee 0x2fdc1a981cd03e9 0x243c458829706aa)))))))) (q (q (q (q (q (w 0x42e13a838101f2 0x4a619b820703e9 0x24ac48d8c6b1c99 0x1d7c00489271242) (w 0xe020a5c0250ad2 0x2c5a07cc27501f2 0x24244818ba30262 0xba4097869e82bb)) (q (w 0xa5c10d8207027e 0x3e417b82f302ba 0x27dc01c81a7040a 0x942d481d50e16) (w 0x4a2097c2750af2 0x42c1cd82f705e6 0x243c4588987052e 0x196401285a9025e))) (q (q (w 0x1445fb412982a6 0x263c489882712a2 0xb5c0a581291172 0x1c0430c87c50e62) (w 0x1d7c2b186af0e2e 0x18c2b287d30ad2 0x1460158153004a 0x2bec00488b71a31)) (q (w 0x562094c1530aca 0x17340ab860909ce 0x24744a68ba30332 0x1f14004812912fa) (w 0x54c07880250c32 0x3f416b85ef0ada 0x54c02885ef0ada 0x18c2b28afb0056)))) (q (q (q (w 0x37a015c02505ae 0x9d452781a105e6 0x242c47f89130346 0x1c0430c87310012) (w 0x5c0ee40518ac6 0x754385821b05d2 0x69c10381f50d3e 0xbdc1798339066e)) (q (w 0x54c13a810b0736 0x2c12031c297027e 0x11842cb87fb0b36 0x2dc26484c50796) (w 0x2bec2b1871705d2 0x6443940df8aca 0x3c600488ff1212 0x191c290847d06e1))) (q (q (w 0x2540bc8c4b007e 0x24bc43a80fd9236 0x226c49389211256 0x1e2c01585a90012) (w 0x1d7c2b189f30c32 0x15943e9813f0ad2 0x4a601280f1052e 0x97c44680191309)) (q (w 0x15943e9813f0252 0xac01285a90012 0xac2094c0f1052e 0x2443a891b0126) (w 0x2232049c02505ae 0x64097c8890d0a 0xac004844d0126 0x16a4012812900a2))))) (q (q (q (w 0x5427180de80a3 0x1f442481d50127 0x1a145ac82f11342 0x186439882d710ce) (w 0xa5c2b287d3027e 0x81409840df804a 0x294c6c48b490106 0xf8c08f887510fe)) (q (w 0x3c0a98c8908da 0x1184286411f852e 0x34420281c11872 0x24844958875136a) (w 0x300a094c5690ebe 0x173421c80830a2e 0x81408185c50a26 0x4a41ac8d890e46))) (w 0x54c08f8d1907aa 0x343668297001e 0x15e401580250012 0x5180a2)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1805962143481282566),(1,118210050277488),(2,14698045552),(3,1761313),(4,1581242),(5,7505328437694155664711705086541842),(6,12885737505),(7,138551351017505),(8,139103993258098),(9,4784070647042639330752900292227786498428289034),(10,14362787926),(12,58035302048264908162990111),(14,1022662088029581465168818470943),(15,118759403757682),(16,968390482211733654),(17,67797768039999964398932169738355474454),(18,1523835),(19,1139530566921822322),(20,465521978768795551508016021619),(21,139103993020471),(22,8043645209524763361311),(23,1053905542240329827),(24,139103925928117),(25,8782530966035846037480816169443342),(26,7084387494444835012639),(27,51509897286393485911977136659542229007),(29,579412157679403124352744685598),(31,827030388608137522873677111307),(32,15704481907),(33,2474733776319926066446879800156174),(34,14630740083),(35,549474892694020128),(36,41875124247298488370751175428210425887),(37,986406528108871734),(38,1139531665628430507),(39,31133418915283602346598425),(40,129205099454519),(41,626455695180450684007119847455),(42,139102919516274),(43,4442308271904661071306045339729951),(44,58490474194597845310238833743434997792),(45,4237311749177318276345395076729543830356500552),(46,986407080079597715),(47,20605508673396393135407907357124190234),(49,18582182966027898590996237639321590554100115311890098358181921),(52,1135035756541599779),(53,626462647168343079786200268864),(55,8338914727845095194738),(56,193132550029904561722414415878),(57,14228750536),(58,13577312604388663763017),(59,563012083009781840),(60,11142198237931459846161),(61,2256096864337142039112038602702300043055490634904760868896),(62,2074138103790400430271575739499788827904827424),(63,427414925729817454208058675220165660360744),(65,563009333223759931),(66,1711436586065633340),(70,20273039385457635486030325331441999894),(71,302091525319097107249663041550),(72,119311441690777),(73,30575935680447458182844386092649955366),(74,105559626489920),(75,950370033636417651),(76,264949393471234821048244518918),(77,8782565639842110285384908540207126),(78,460550571057954238309920399387),(79,4103816289599820338179000673535831432927764512),(80,1012671827287790605775281578006),(81,139103388450867),(82,20272877126171133685374280814479761431),(83,93547249854331739838764411994332303352590607902326816),(84,195611453197918226425913270294),(85,139102717812850),(87,139103053766856),(88,193140409412957761349448032266),(89,11437274089914821189654),(90,15704481843),(92,36225823905295570196281343723385864216),(94,13097638680886774136866),(95,41875428253164234601298343761279303712),(97,38883691855542119273771968498787278870),(98,105560633253921),(100,4206335084793312657414),(103,15704342561),(106,117659959230487),(107,4501415399145487908883),(108,9297618416049693540394),(109,517972787932028935),(110,916152102263339167538985320498),(111,41874454680171494308212863130042490912),(112,556722225301750943292321754638186598105119),(113,1139539913106628722),(114,2620635679089013563863427012648862181415452703),(115,138552894513267),(117,2332742053813524032056022133964806),(118,55010626041239833128722458),(119,119309226369078),(120,102262299377696),(121,14564384972),(122,9298140864945099898910),(123,1360502004779604464098097720454240170311671830),(124,3568541232080713245952994315262617950693548079),(125,1360118426701742121),(126,144821175213421666547513329266839374438957187178899452623308718111),(127,8296332498741585417643786171047959),(128,294024736681863703753253325242880443736096),(132,2256096864337142039112703216700192500991942538434901041184),(133,2268332881229737694506380754047830378288538113303252492335),(134,1134992873239355453),(135,626434536322267274184139333664),(136,9335070417079615520882),(137,33853169968009996071591962),(138,7261870192064704909931283600498710),(139,8338914711901907599446),(140,10552379826725038841878),(142,542264285352575250401769963562),(144,14942272559708702466054),(145,1139528916916437161),(146,819738705199775883),(149,58032940707387591113433119),(150,1139532216457232412),(151,9297451779564140494878),(156,309520375107804789588892295197),(157,7084099198646533488662),(158,14564294809),(159,1666398940054724658),(160,76170370280931164917334046),(162,1841990940500246534),(163,139102986633330),(164,792357794553531445545344958494),(166,6715164343561225625622),(167,163886674932681773741528123553864215255288274787500063),(168,7140235161609678654624763700576270),(169,704545),(170,14362820694),(173,3579064714897765154838),(176,1139531116342493384),(177,921139219441979310386612437042),(178,128107668996300),(181,981902374229180446),(183,100063746129974),(184,1585320401323098144),(185,1288047087694594062),(186,16624574865262352122691598),(187,8043618148346728235040),(188,12987070831176561827872),(190,1139529465061539954),(191,819711210428882959),(195,23878683261842329021177881),(201,1007631),(202,13577312604387119996975),(205,36876406926307849530499089),(208,11806425149669825126432),(209,58035302079768664473985056),(216,579424250811919991410277793906),(218,14905419600110310195234),(219,124259512524914),(220,9335110967620552302706),(221,1139528916916437173),(226,139103053766689),(229,128655411011707),(231,117657945448526),(235,64473683330876377718920003313610309666),(237,1139539913509396685),(238,1751918947952836614),(240,986406526230118514),(244,9335110974765364846745),(248,10551893424771143294983),(252,14508844018487257410486286),(255,1139529465866444878),(256,98967590625448),(268,10994736881380184383498),(269,11437373171306787553299),(270,1531950),(273,63140865403075788378172763244100943944),(277,101716369694873),(278,139102919499964),(287,31738066224965565326655522),(289,1139522868260053106),(290,421969577030705656456758333513648002187274),(291,1139523417076097139),(293,896306371543924375888534757391),(297,309519165997517732022256468002),(301,20273039345835997372510837581623328799),(307,4612235521360850067548),(317,93695994163116321102151711),(320,2028399432408039214169089823227920),(323,26297162157928485549760526),(324,1053947873639292992),(329,168800327052463252566774282149446663061538),(334,143617366974359995321851920390),(336,1053944575104409658),(342,102816350888050),(344,4501361364196363853850),(345,819754100241612915),(346,1053942376081154102),(350,302092128601289179863200251926),(355,14942425704640249831496),(357,91277847448039477437923375),(362,990912328974418034),(382,3925101312742167678799194081404364583195639833),(388,20439172595095621887412378998919151647),(393,8670960626972531286130),(394,166029410197518),(395,1135035759159369752),(398,411077715827796721407849408258558233034758),(405,15053106169082507141192),(407,123323641973908741550309414),(408,59485224696296469153607600217912557602),(409,12885819425),(410,108211921663782136115421222),(412,11585104750433446281227),(414,138554169581646),(417,129207784546474),(419,1099002568590942322),(420,385039),(422,20771662170395441077438150307391750176),(427,36874635840718388802609181),(438,71946960255851707316687074760767832095),(445,1393962651647012483963807287444517811009257506),(446,128651250065510),(451,874050957662197947152369704974),(457,26296202859673312393682958),(464,9298140897932193685543),(465,1441187618913452064),(466,111228259517278971203420207),(467,1441187618644951072),(471,166076572431295006645427239434683704139798),(475,247723820377620494),(476,302091525319065582054486179872),(480,138553095839822),(481,14942074387581001416719),(482,13356577745122391490634),(483,1139531116678127770),(484,20771662170395441077438150307458859040),(486,3579060206902842753046),(487,1053962171786944566),(491,1134992874849968189),(492,119310702460952),(500,91282533294836266733715470),(504,170161456479582186305338748896350872928290),(510,560846487465677548217813907633216331989024),(511,202317723639856),(512,8276094665860160089348510792810521),(515,4501523526773130453030),(518,1135026959374614558),(524,450647049452254990266431438879),(528,1540278906820018198),(534,481918149437308975),(535,5131925054918252048440466153398299),(538,36876406894788149697052703),(539,302087595129411570263327498257),(541,44535254671390),(547,1504246261309030414),(550,9298023806539093368864),(552,309519165923766780676683456544),(554,1360122824748253219),(555,279807093454649707523289243680),(562,96723363592960381469196320),(565,4612194960923368349713),(569,4612235519711515476028),(571,15704932475),(572,1139531114865729650),(574,8295807609141580737087798440615946),(577,120410953375858),(583,963886882650996851),(590,1139531115805499549),(591,19647110820264355939172366),(593,2474733776320442656352883920076831),(594,1139531116543705242),(596,302075505649899542628211613722),(597,196818420490275),(598,15052993577442018517068),(605,1139535512979595432),(606,549456748805799950),(607,14508844000472858901004302),(608,842271545871089778),(609,247603725516224686323537100806),(622,118207768846459),(623,37783433386487233576230954),(628,1135026963066347544),(630,123616834470152191827386402),(632,3691700634553998438835707269341209),(633,309521886228244375318720634912),(636,100058712563728),(637,28723617899),(638,2398324453952106733582),(639,2535548817784198423395765091368994),(640,16980549746),(641,19647110820264355939139598),(642,549492487027884064),(643,427414925608023961080626757365047582867462),(649,1135036313881780394),(658,1499182),(659,29319845722916825407553568),(661,123313975794438577060413468),(664,302092128601289179863804289046),(668,542281209981927381692559122446),(670,34760196392147388622708762),(673,549469944556175382),(679,12214255649),(680,896306371617738378730550288463),(682,1139514622124294256),(683,34155991763780352531103776),(684,4612167956920005230624),(689,3539066),(690,3440762),(691,3407994),(692,3506298),(693,3473530),(697,194621209395299),(698,11806479192865622130736),(699,1917155),(700,1859699),(701,8043645209524696244251),(706,968358042658750560),(712,170161456499879453608604782221811719217186),(716,109412398910640352687251501),(720,86441110935733452277014553),(721,1621357445551554600),(723,8276134279941896886416015664881757),(725,10994750418568285085706),(727,10551929453568162258958),(728,279794095989347741577211330592),(730,31903946592997802726293685041864368154),(732,1657386792527921200),(733,4501298313802184654873),(734,7139990078500473355283763900833824),(736,1072086299564922611997035716622),(754,542278793642921171429886263318),(756,139101979770994),(759,1139539913509093490),(760,52178486683627208446127590441239322671),(761,1657386792259289136),(762,986406529451376754),(763,29319698144468883111936022),(764,950359589014364275),(767,1017933926738837618),(772,139104060407922),(774,4501401918585793077279),(776,12987503185538090393632),(780,3383418),(784,1675403390463148084),(788,549456748805832726),(798,986407080079966322),(803,563003285842821152),(816,11806479192865622130720),(819,11843201539279130247199),(822,19647258394225192691040270),(828,549492486759383072),(832,138554170359931),(833,19647073926779507122053142),(834,4612194960923368480800),(837,4612235521361185693788),(838,86743637538542289527496718),(839,4501514514075243634720),(841,517972787932479526),(844,549502933931933778),(847,14315123789751604543522),(848,139103388975218),(851,15089887040847405711394),(853,118210990121095),(854,549492487027818528),(855,3547451),(857,139104060145778),(867,14206428078128464511811598),(870,105565598990369),(871,549472143847866394),(878,3514655),(879,139102986395829),(882,14794739135668052885538),(887,3186987),(890,139102986403954),(891,19647258394225192691089440),(894,4501469454986473979918),(896,3547439),(897,549465545972727846),(901,4501469454986541129742),(903,4501361364196363853846),(907,3547447),(909,19647258394225192422604814),(915,13208332681418425950255),(917,2515266397298923014271456770277404),(919,80273610948638),(922,34156139369243294849949728),(924,3547457),(926,1017933924591100018),(940,10551929453568162258970),(943,3514703),(945,76170370280882236046180384),(952,563012083009585200),(953,549474892425592864),(954,3514711),(957,128650578780256),(958,138554169466976),(961,15827815375333176762400),(964,80273610948710),(976,139103389237362),(984,276899572657913806991181239232938856001824483575169058),(986,3416427),(987,3481963),(993,8670960626971792859293),(1001,3449203),(1005,3991985854153201052113576856492454261295464482),(1008,27716984939),(1010,549456198714441742),(1011,684577383084515351),(1016,986406526162886770),(1020,11437373169657520209951),(1023,19647258394216945615552526),(1025,1245217),(1026,1277985),(1034,8634062633022300176498),(1043,100063074705447),(1052,549474892694093856),(1059,9298212935736029659259),(1075,4501514496480909844512),(1079,562985691509030944),(1093,986407080079573106),(1095,4612122915974116933661),(1100,4501298320949949759513),(1102,864790096045736000),(1104,80273610948686),(1113,7464206541237453734074509424951330),(1115,108202661326189092844003375),(1117,886435797151788246415526281263),(1119,886435797373149175300040949807),(1123,990463861641960605780963393586),(1127,2312442300355490579888528234397719),(1128,36876480731300742438445082),(1131,279798327561762288056119066655),(1149,1445708812874547232),(1162,13577938674006167920670),(1177,2312442301262406305528384630046738),(1193,817074581993870206836018864138),(1195,111225787599529898595065903),(1196,12987016787981637378080),(1203,1135024762096869462),(1210,12322780866295170981919),(1238,7516905543),(1241,12885303343),(1246,3383655),(1247,2941249),(1248,3383583),(1251,103367400792108542871592982),(1254,2941215),(1255,4501442438886804815897),(1257,3383599),(1262,279803768724178316658479456278),(1264,864753254150823966),(1266,28724166778),(1267,6510223390),(1268,3481959),(1270,819754099772031030),(1272,981904030141407378),(1273,3547423),(1275,11142297321521979711530),(1276,11806425149669892284448),(1287,1572897),(1290,14508844018487257410519054),(1291,233104854622267),(1292,10551974489564368805902),(1300,139102986346675),(1301,3514721),(1304,3481935),(1306,3449143),(1309,255041945181199821217651351566),(1310,1135012667535532079),(1318,15975092057907826737166),(1319,4501514496481178279968),(1320,3481903),(1322,3383607),(1323,240186664156269352916145717279),(1327,4612235510914146893853),(1329,3449175),(1330,23879015370789649801011222),(1333,16926990841650492131688462),(1334,11806425149670160719904),(1337,3416445),(1339,247607352773352924822072737816),(1345,279803768576604364068803043350),(1354,10551893420373096783894),(1360,837755299443515453),(1363,1053905541636317214),(1370,3481969),(1375,981884780365078567),(1376,15200626076826045120544),(1378,27918860410),(1381,3416435),(1384,64684246423623442796642318),(1387,42884107853839),(1388,6442835983),(1393,139104060407989),(1394,1135035761172635702),(1395,255039526407083772286255489046),(1405,3449191),(1419,100949475365906288218857546),(1420,279807093454708262015361998880),(1421,986403780672577675),(1422,8006855301971831169081),(1426,1139539913039519898),(1429,106390010462029247152390169),(1431,16376332457),(1432,118211594494102),(1433,100059182391311),(1434,1053962721878532243),(1439,123617277192009961460531234),(1449,13356005721448725102666),(1452,96718234826095207838384153),(1460,56078247387151),(1462,12322934001327489499150),(1463,262473513392659557448776220682),(1470,34154552728566677006180377),(1476,1139531665762771132),(1479,579393721486876025016562384936),(1481,128107534418070),(1489,111225344855148633803726895),(1495,458071970269077539887304269856),(1497,1135007169910628406),(1498,8043600154838469697559),(1519,11031603344631304355874),(1523,134154915586201),(1528,9298140897930448912416),(1531,11437499272096421175334),(1538,13318999609771288756258),(1540,139102717911193),(1547,100062000963623),(1562,7516577807),(1565,138553095839840),(1567,128657491943547),(1573,12987016787981905813536),(1574,100062403944471),(1578,13355929156955920621615),(1582,12886179873),(1583,26296202859679909463449614),(1589,105557411618831),(1594,98967590600734),(1596,117660629655616),(1597,981886980864598043),(1598,995415378779332754),(1604,119859653066785),(1612,5839052830),(1616,11142342363015744405542),(1617,139104060137653),(1625,10551749296938616569873),(1632,108202698242195238399959087),(1633,138546787311687),(1637,1135036313881641130),(1646,990912328102273181),(1649,1058466323049701515),(1653,139103053717688),(1664,100060793004071),(1669,128655343706227),(1675,5608057922228349820951),(1676,12885540897),(1678,58035154244601798247841814),(1682,100949106358957323512569887),(1683,11437373169657520111647),(1687,7084369463005371957271),(1688,1139539913509134509),(1695,23878056036510077672480790),(1698,111829881506892948957519927),(1707,279794095952431733781381193750),(1715,747805852612901954708832616486),(1719,1058470171944239243),(1740,138554169581680),(1744,107295856132375647535620130),(1747,1139540462795194525),(1748,98967590600816),(1756,108203104088588605979025455),(1763,128655343706142),(1765,138554170097787),(1769,138554169581598),(1781,9335151497266473664664),(1782,4612235510913610022941),(1786,16926990787607296603275286),(1791,235303877951601),(1792,138554169466958),(1806,1000289707586574404256400736290),(1815,138546720432240),(1830,100949475365906288218857486),(1831,12886147105),(1839,1139531116342124698),(1845,9298023790046486437952),(1852,34154552733070276633559054),(1855,128655746220065),(1861,279803768724178321057532600345)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568226 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x86c069833903b9 0x5208fc1d705d2 0x2740bb87590b7a 0x37fc36e8a2b1206) (w 0x242448b891310e6 0x14416b802b004a 0x27cc3af80fc813b 0x18642b185690f16)) (q (w 0x2484495892f10ea 0x2444d8923124e 0x3f601580250b52 0x1a3a00dc01b0b2d) (w 0x26844d5895500f6 0x1f143c585a9130a 0x13ac2b4875f0c32 0x17b400d894c80f7))) (q (q (w 0x11ac2c883af00e2 0x214437856515f6 0x46c25e82f30fda 0x186439886610952) (w 0x324197401b86b2 0x26744a881f10142 0x27cc254811b0036 0xb640d4856515f6)) (q (w 0xbcc03f829505b6 0x21bc0f585630d5e 0x1fb404287310cc2 0x5200dc3590c32) (w 0x13b427985bd0046 0x6c444887f10f2 0xbcc03f81a905b6 0x21bc330808503d6)))) (q (q (q (w 0x16a416b807b06b2 0x18643f6878b0e62 0x15a43ba85630d5e 0xb407a887e8037) (w 0x94004801b0047 0x27407e80510056 0x4bc072802c8037 0x6c226809d01fa)) (q (w 0xac01282d70012 0x191c48f401b80a2 0x283a015c92f012a 0x6e00d80518012) (w 0x15ec497851d0b69 0x248443a8071923e 0x344046407b8012 0x2bec255888d1342))) (q (q (w 0x4364407f8aca 0xce406580d3024e 0x158c35785430d9e 0x1abc2f885748003) (w 0x2361ac87390e2e 0x3c204ec2750b71 0x2f9a072c0090d9a 0xac49040f1827a)) (q (w 0x27cc01f847c81eb 0xfe2b4875f0ac6 0x1b3207ec5cd1165 0xec44341278012) (w 0x17201dc01b10fe 0x10bc02f405d89c6 0x2449389290512 0x17e32c801b1a16))))) (q (q (q (q (w 0xd5c096877b01b9 0x2401d805f0032 0xa5c68585650fa6 0x312a094c01b01ca) (w 0x24a42e7803f0b4e 0x24bc495891b10ea 0x1e2c44d89271242 0x14aa01fc6190f8a)) (q (w 0x3843058409092a 0x251c3bd83c50106 0x22ac3be89851302 0x1ed416b804906ae) (w 0xa5c09f84eb0ace 0x6c68585650fa6 0x5e42ce80a68093 0x2454279868f0342))) (q (q (w 0x22244358879111a 0x12c4024888510fe 0x18643e2878b0e62 0xa5c09f8129007e) (w 0x342c07285650fa6 0x251a024c0090036 0x3444558981075e 0xa5c09f80090032)) (q (w 0x6c68585650fa6 0x1a3c26681008107 0x222443c89e7111a 0x12400a808310fe) (w 0x4fc094803f017e 0xb5c00480e5052e 0x6c68585650fa6 0xec016805e8093)))) (q (q (q (w 0x1ea01dc0e50012 0x124072803b0046 0x8e00d8d0b0012 0x91453b811b0579) (w 0x9ec3fc81a503ce 0x54c2b1871701a2 0x15943e98297027e 0xfc41cf80008077)) (q (w 0x21d4444886b06b2 0x1ed42cc861f0076 0x4fc3038d450ace 0x1f4c2b7860b08e2) (w 0xee0a982970aca 0xec00781c501b9 0x50c0748d451912 0x3174727856f052e))) (q (q (w 0x54c73f800d024e 0x15943e980090046 0x2672011c01b1a16 0xa64463402f805e) (w 0x36c01dc0990dca 0xbcc1f48ca10466 0x68c0ea859f14da 0x22ec48888ff1226)) (q (w 0x225c485890f0542 0x186439882d70012 0x1f4c57d85630e02 0x8c00d8d0b0aca) (w 0xb2c2f68c548093 0x24ac4948289117e 0x24a02fc2d7124e 0x210c03e81d505e2)))))) (q (q (q (q (q (w 0xb5c4d1899b0216 0x4fc38b86190e62 0x12402f87d3052e 0x2bec2b387b50046) (w 0x342c2b187010aca 0x268c5ac80090036 0x12402f86190e62 0x2bec2b387b50046)) (q (w 0x342c2b187010aca 0x2fda03dc0090036 0x10b40ea82cb0732 0x369c55f407d852e) (w 0x6d40e985cd0242 0x219c0d08ca11166 0x1f44ce8aa104ea 0x11541a8835306aa))) (q (q (w 0x1ec10788d1085a 0x12414b813f00be 0x1f1439882d70012 0x158c38b87010c32) (w 0x1ed42b287d315f6 0x8c00d8d0b0ace 0x17c47f40498cb2 0x2bec2b187010012)) (q (w 0x342c2b387b50aca 0x1a6202fc0230036 0x12dc04c860b057e 0x167c06980cb1942) (w 0x244c06181d50e4e 0x243c15088bb1222 0x158c38082d71216 0x342c2b287d315f6)))) (q (q (q (w 0x1ee02f80230036 0x186439880631345 0x158c35787170e02 0x6c68585650fa6) (w 0x1ec32c805f0046 0x14c2031c04902a6 0x18c107807d189a 0xb5c024815300f6)) (q (w 0x342c2b187170e02 0x12602f80230036 0x2d4c1f484411205 0x244c48b81d50e4e) (w 0x1c0448782a11222 0x1ed42b28afb0ac6 0x8c00d8d0b0ace 0x268a031c04900be))) (q (q (w 0x17c011801b01be 0x36203dc0630092 0x1f614b820f00fa 0xd640ea811f02a5) (w 0x269c4cd807b011a 0xa5c09f807d116a 0x8c02f804900c6 0x1c0438b86af0fa6)) (q (w 0x6c68585630aca 0x13341e584c88047 0x17e0d384548093 0x18e2e783671165) (w 0x24ac408845d0749 0x129c056848e80f7 0x1f629b8e5f02be 0x1a8408882cd0061))))) (q (q (q (q (w 0x15dc011801b05ae 0x126c31040838036 0x1da046c68b0a0a 0x13fc22d867907e6) (w 0xd8c59f87df011a 0x242c44b89090792 0x1cc40d0800911fe 0x2447f80230c32)) (q (w 0x244c04189171b96 0x1822046c01b1222 0x1cdc2e68a2b0c22 0x2c62049ca6d08ae) (w 0x1bd435985170b9a 0xc72049c09306a2 0x1f1445940a7818e 0x293c30c82f306ce))) (q (q (w 0x1562056c27510ce 0xbdc3f684ff0446 0x293c30c845b08b2 0x173c13a877110ce) (w 0x236093808c817f 0x30e48d8095021d 0x21fc444809310f1 0xfc04640d990ea)) (q (w 0x6c0418dcb1246 0xd74140403f8012 0x1dc4239859f06b6 0x3762b0855d00ee) (w 0x63406e8c790c19 0x24ac491889b011a 0x54c490892f1252 0x20c6e5803f000e)))) (q (q (q (w 0x21d400489270036 0x1f1403d403f8012 0x24bc490803f0c32 0x20c6e580091252) (w 0x1fc00a403f8036 0xb44aa84eb00de 0x372c01182d70012 0x6c2bb803f0106)) (q (w 0x7641e9859680df 0x141c5c785ed1336 0x16441a6852116de 0x1abc03484f304f2) (w 0x21bc2b28afb0ac6 0xbcc3f68359010a 0x1864398866105ee 0x31ec0a7811680f7))) (q (q (w 0x46c03d88b91346 0xd6433080850952 0x23401182d700de 0x1fb43988577007e) (w 0x6c0418dcb0c32 0x1bc041888c80df 0x266c16c833480ff 0xd3419c85ed0f3e)) (q (w 0x1a403d859109da 0x159457d85630d5e 0x1fb41ac808510de 0x1864398866105e6) (w 0x8c037807f1112 0x6c0418dcb011a 0xd344c2406f807e 0x22ac4bc898112fe))))))) (q (q (q (q (q (q (w 0x372c046802300de 0x1be01f801b0106 0x1a144d382cb1341 0xd64023407b84ea) (w 0x158c380807b1356 0xfc0418dcb011a 0x2023c01b00de 0x1dc41cf8591051a)) (q (w 0x173c239855f0a3a 0x2140cb818f00d2 0x54c30c87ed06b2 0x6067800f018a) (w 0xbcc14687f910fd 0x26043be898506f6 0x1c5c00088ab12f2 0x372c0a980cf0ac6))) (q (q (w 0x6c011808d0106 0x60238009007e 0x221c43588810699 0x1caa00dc88d1112) (w 0x30142d14023851e 0x8e41378022807f 0x1c5c41c877305c6 0x9ac4fb40238ac6)) (q (w 0xd8c3ed40478412 0x186439883a30ee6 0xcc2034c56515f6 0x9bc467406f85ee) (w 0x1dcc17182e706c6 0x1c5c30c87310746 0x1c447f407b8ac6 0x1c600489210012)))) (q (q (q (w 0x58a02dc07500b5 0x1841e1829d0fba 0x88c0b8407580ce 0x11645158a7300ff) (w 0x155c3e687c708b6 0x2b0403f40838b72 0x18a03fc78b0fda 0x31f40a340638582)) (q (w 0x14c477408593e2 0x2429288e510e2 0x15c01640538002 0xb6472887111de) (w 0x400480530a4a 0x21c400c88ee80a7 0x66000800911ca 0x2401640578a4a))) (q (q (w 0x1e2c08440018002 0x18643478ab51462 0x9427585a9142e 0x246c49588ff005b) (w 0x249c029892f1242 0x2484015800900ae 0x21ca046c0530012 0x22344448879005a)) (q (w 0xd443f8141110a 0x14c00480570002 0x13240aa402d811a 0x23c05b84cd0796) (w 0x21d409d868f0256 0x14e0048c6b1236 0x244958921012a 0x23601680e50c9e))))) (q (q (q (q (w 0x114c047c2750771 0x193c444887f10f2 0xb4046803501ca 0x14a046c0190012) (w 0x24ac4908095004a 0x4ba062c02d0012 0x31401a887301b2 0x24016808d0002)) (q (w 0x2540298524805b 0x342c004892b1242 0x15a029c02d0032 0x222443f8453011e) (w 0x64029803510f2 0x6601680091a16 0x2449580250185 0x55407f80a080a7))) (q (q (w 0x1cf41f980590656 0x1c403b875f1456 0x9427d868f0d5a 0x24ac491889b11fe) (w 0x248404a89291236 0xb401a892f0aee 0x14c00c80010012 0x400480351242)) (q (w 0x43c00d40018032 0x21fc6e3888908a6 0x4439887510f2 0x600c802d0012) (w 0x266928b1710fd 0x1002000c0510001 0x2143d0401982f2 0x9618f80008037)))) (q (q (q (w 0x2016c38b0001 0xdd40004035843a 0x14e10f800080a3 0x202bc4c10001) (w 0x4d40004059826e 0x1de099800080e3 0x2042c3450001 0xde4000408d869e)) (q (w 0x2860128218811f 0x2061c3910001 0xab400040c5867e 0x3761bb8000819f) (w 0x206fc6df0001 0x328c00040e19636 0x3fe671800081cb 0x1caa080c0251acd))) (q (q (w 0x33740004109804a 0x43e59a80008217 0x2088c4bb0001 0x7a400041179a62) (w 0x47e0e580008237 0x2090c0250b55 0x127400041278f86 0x4b6012825a8253)) (q (w 0x2097c5550001 0x46400040038006 0x601480008233 0x292014c025006d) (w 0x944994037804a 0x26e012809a814b 0x1ea011c0250045 0x9403a407b804a)))))) (q (q (q (q (q (w 0x4a429b804c804b 0xad4305404d811e 0x10406380870112 0x2bc5c4816080eb) (w 0x1bd2010cb310042 0x6a042c0850a12 0x21e0228c3f023e 0x1a0204fc09f12b1)) (q (w 0x2143d04087810e 0x5c31440858d42 0x5e2b486dd02e6 0xe8a057c1f10985) (w 0x17cc23241298cce 0x1b6c4e08ab50e62 0xb8c3f385428263 0x2392099c565146a))) (q (q (w 0x31ac63c8875050e 0x27dc0bf4135802a 0x4de13a8ca104c2 0x4ee25e803702e5) (w 0x239409fc19b1021 0xd40168875124e 0x51e09b80348283 0x52e00080810639)) (q (w 0x51c0a7c20504ba 0xb041a887310342 0xcc0338a4f10ce 0x15ac528805f0ac6) (w 0x18643e2827507fe 0x23a40a3c0350282 0xd40a082750832 0x4065ef810082ab)))) (q (q (q (w 0x27dc0d081578466 0x554442887103aa 0x294402f87310b52 0x293c43382c10ad6) (w 0x1f140a0827507fe 0x4720aac0350c32 0x18a447682050116 0x20403a80d70002)) (q (w 0x51c15a88f7004a 0x2b2c2b186590066 0x294402f802d158a 0x219c16083510ad6) (w 0x50413a83ff149e 0x55401a86190f8a 0x81406d814a804b 0x7544fb870b0342))) (q (q (w 0x944428871110e 0xd4416083ff02aa 0x293c433827500be 0x1cc43e28a510282) (w 0x9601a86190ad6 0x22e00a822b0245 0x1b1c06080d11066 0x814029889d18d6)) (q (w 0x21d40208045164a 0xb4472892703aa 0x25c44e40d7806a 0x1314000807301ba) (w 0x5409e805d078e 0x2dc06080d11066 0x23940208045164a 0x4d406e806a823b))))) (q (q (q (q (w 0xba41458601011a 0x2a436c82f1146a 0x35c48d811d152a 0x21d449388e503aa) (w 0x114592802d006a 0x139c41a406b8082 0x542d7806d03fe 0x27e403982f10246)) (q (w 0xd4436e8731094a 0x2df437b86ff13a6 0x9d459281d513ee 0x41c05740d7806a) (w 0x28541798365020a 0x235c43086dd0cda 0x253402686ff00da 0x35c4588987026e))) (q (q (w 0x814029820103c6 0x9d40208045005a 0x13601a802500d6 0x129400084850041) (w 0x2dc0688351002a 0x8601a84bf0e36 0x8403683d903fd 0x1040228b2516fa)) (q (w 0x7e2010c03504ea 0x1b413a88d705ba 0x1aac6b78788815f 0x541e384dd00e6) (w 0x1040228b250af2 0x8cc1fe8c1681af 0x16bc06889c10ffe 0x21043e780af01ae)))) (q (q (q (w 0x1b44c384fd0b82 0x840d28d0103aa 0x1ac13a802d009a 0x27b2010c035004a) (w 0x18fc2d2804d822e 0xbc41a884a500e6 0x9d459288d70cda 0x25d2057c8e9006a)) (q (w 0x1d541e5844712a6 0x2dc01e801d0992 0x27e4281849f0e62 0x5409182f104ea) (w 0x23ba00ec893006a 0x2bc026801d1c9a 0x23a4599836d0ec2 0x224c47888f501de))) (q (q (w 0x192c32685790042 0x9d40208045164a 0x8601a802500d6 0x145443c84050011) (w 0x20a40918097002a 0x27e45ac807305e2 0xd443af8731094a 0x1bdc63a86ff13a6)) (q (w 0x2c94102805313ee 0x1ac13a8041008a 0x21c444281d5004a 0x18ea004c0350042) (w 0x4f42e2850f0cde 0xbe404688290bf2 0x1c6c73c835105e2 0x21c401a8275164a)))))))) (q (q (q (q (q (q (q (w 0x8dc5ef8120807b 0x241a4803c809b 0x84442887103aa 0x94022804100d6) (w 0x4ea004c0350af2 0x22e44f286dd186a 0xd44ce88f91112 0x862d4802d0012)) (q (w 0x1b1c42280d10115 0x36a44a88c35030e 0x23e4444820500a6 0x2c94016892b104e) (w 0x2401a8021008a 0x19c409e8b2e804b 0x4bc0c385c5108a 0xacc012808d12a2))) (q (q (w 0x840228b25000a 0x209c47c88890af2 0xb4004892b006a 0x3341b08098800b) (w 0x53441c826f00ea 0x11c3d880230ee6 0x2b2c52889e90526 0x268c562856b0d26)) (q (w 0x24ac0028041005e 0x222447c899d104e 0x196400488b9131e 0x249a002c02d006a) (w 0x294409b4009827e 0x19c0a780218ad6 0xffc1a882f30086 0x293c433805f0342)))) (q (q (q (w 0x1f14398800904ea 0x8e2b58a510c32 0x9647284371019 0x8e011889311e2) (w 0xe401ec6ef0141 0x98c1b383630d3e 0x9d452781a11942 0x21c4446887503aa)) (q (w 0x8c4358881110a 0x18642b5873114a2 0x34457340238b52 0x28f444689a112aa) (w 0x39c4b3864311fa 0x1dac00540238046 0x2640a28551051e 0x1d406680d10162))) (q (q (w 0x16742cf821101ee 0xa240ea84df0d26 0x248c4978929117e 0x15ac4f489271136) (w 0x18c4d0400b8082 0x20400040539336 0x7544fb831d040a 0xd44179806700a6)) (q (w 0x17c0d083ff0066 0x2c13a8a4f10ce 0x18643e287310ac6 0x6020856b14a2) (w 0x1ae4728b330085 0x1ed4000889311e2 0x60208ac51596 0x1a4c4ab843b16a5))))) (q (q (q (q (w 0x223443a81d5154e 0x44428871110e 0x2b1430c87b50f8a 0xb8a000c0230082) (w 0x2082011c28f05e6 0x263c44488b9086e 0x11c03780688103 0x24aa017c02f1346)) (q (w 0x471780478102 0x60168035000a 0x54c06889c71a31 0x322400689e50eea) (w 0x1c62e808f00fa 0x3872002c17b1c9e 0x1bf438180fb0786 0x1a60ea856b14a2))) (q (q (w 0x1be10285130119 0xa2c14c828f00d2 0x248c0ea8d2705d2 0x28d42bc89271136) (w 0xd2034c0d10aca 0xa2c037407d89f2 0x62c03e82e91942 0x54c2bc80d100d2)) (q (w 0x28d42b58a510a9e 0x201a034c0350aca 0xe4026819500f2 0x8c650826305ee) (w 0x21d40ea80f904ea 0x1a44358881110a 0x1cc4199854f0b52 0x15ac52886190f8a)))) (q (q (q (w 0xe601a8565146a 0x167c17483db01d5 0x22fc0ea84df0d26 0x249c491892f1252) (w 0x19c04c8e7e80d3 0xba413182f70532 0x1f469380231942 0x1a413a818b07fe)) (q (w 0x153c0a9803501a2 0x27a452886190f8a 0x1a62b28a350ad6 0x221c0ea8c990d25) (w 0xb4507800080df 0x101c2bf80988003 0x4ec03a80cd04de 0x15a436e84bd0e16))) (q (q (w 0x159451a80230fa6 0x82401f4075834e 0xfe38586fd03de 0x18dc17380b71725) (w 0x6fc0dd80f305e2 0x59431d40798c5e 0x349c1788ceb0c72 0x28d40ea8079002a)) (q (w 0x18bc06f80350aca 0x21042cd811a80f3 0x249c5ac807d813a 0x17342f08079133a) (w 0x1f14398800101ca 0x1e601680350c32 0x22040c1c31995 0x20410280470042)))))) (q (q (q (q (q (w 0xd4000857900f2 0xf434f4009805a 0xbdc0ab8ca0807b 0x75413a8a4f13f2) (w 0x2204442888910ea 0xae4016800910d6 0x294430c87310002 0x262d480350ad6)) (q (w 0x21c447c802d00d5 0x24023c89311e2 0xfb40584009806a 0x1e6028803080d7) (w 0x167c25180b101ed 0x15943e987b70016 0xfb42bf8211034e 0x1a4c2b589e91b72))) (q (q (w 0x18401e408183aa 0x1d41ff82330102 0x27e402f82f71942 0x1cc40058275149e) (w 0x1edc52886190f8a 0x7542b287d30ad6 0x26ac017892a8017 0x1e400588b9131e)) (q (w 0x27a452882b903aa 0xc4029400b8ad6 0x9d452789f906a2 0x2c458899d124e) (w 0x18643e28731005a 0xba4044860a8017 0x1c2c06d80990532 0xb443a82751942)))) (q (q (q (w 0x2a9c0ea8db90b3e 0x22044428889110e 0x27a452882b90016 0x15943e98a350ad6) (w 0x401a8009008e 0x2e0ea87028013 0x170427e87cf00f9 0xb407289270b9a)) (q (w 0xbe4ce8987006a 0x22140178b690069 0x9d40168926805f 0xd44d0802f133a) (w 0x34469f8954805f 0x190c01a80e712ce 0x20cc0488c088063 0xe9c17881ba807b))) (q (q (w 0x3443988015007a 0x12fc01689d30182 0x7540188b2504c6 0xc60208045006a) (w 0xd4018806d15ad 0x145c58c887e8063 0x21d407280df0b9a 0x2224446802d10f2)) (q (w 0x190c01780350062 0xbe00080090082 0xbc01a802d1365 0x17345d188ee805f) (w 0x1f3c47c88e901ca 0xd2018c8f10b82 0xc4472403d9666 0x190c47e8035005a))))) (q (q (q (q (w 0x9d401688e4808f 0x21c447c803d008e 0xd40008009005e 0xe4321800e8013) (w 0x32007c009005a 0x3c4401400d805a 0x15e404682cf0686 0x24007800100a2)) (q (w 0xccc00289e0805f 0xd401782050016 0x3c006802d0a9e 0x16fc04640058012) (w 0x14440288a2915c6 0x3c0028045038a 0x22002c0090002 0xb4034400b801a))) (q (q (w 0x1bc00280410012 0x2c0a9802d0666 0x242a78035000a 0x6000800500f2) (w 0x15a436e834902e5 0x1601a80010206 0x1b4143860102e9 0x255466181d501a2)) (q (w 0x454210400991fa 0x6841b1804c8017 0x267452780ad0042 0x22c44c389a1124e) (w 0x3630c87310b52 0x29b413a81a10639 0x30d44a4889f0046 0x18400681d518d6)))) (q (q (q (w 0x18a400b8173018e 0x1b7400081030562 0x1864398802d13ca 0x159451a856b14a2) (w 0xd9c080400d806a 0x8c53682750342 0x223443a888903aa 0x344358881110a)) (q (w 0x1864398802d0b52 0x159451a856b14a2 0x94438400d806a 0xd4006889311e2) (w 0x24446400d805a 0x190c07389671342 0x40818035001a 0xd9407e85c48013))) (q (q (w 0x29b413a820505e6 0x249c430813713f2 0x294455a8035133a 0x364e087310db6) (w 0x340ea89b304c5 0x5cc36d8a51062a 0x1dc08180350326 0x40028045005a)) (q (w 0x55c53640058af2 0x3613a81a11942 0x294451a80231112 0x18642b585650e62) (w 0x3e440886b0b52 0x5200bce4d10fd 0x76c03980170d56 0xd443af822d1052))))))) (q (q (q (q (q (q (w 0x39e438d86ff05f2 0x9d443c81d504c6 0x27a00bc03510ea 0x863af8a2b0f8a) (w 0x1cbc4448349002d 0x3c022807100b2 0x22140ea802d10ea 0x42bc8035000a)) (q (w 0x40c07640058012 0x14000803510e2 0x1014692801c801f 0x23a408b85cb13da) (w 0xc43b08205048e 0x16a42bc8033142a 0x23d407788f11126 0xd447c82750c9a))) (q (q (w 0x3c01688e51666 0xd4004800510e2 0x2532002c0010206 0x2608180350562) (w 0x227c6dc806b0d25 0x24007c1d5129e 0x18a4158856b13d2 0x15a436e817300c2)) (q (w 0x408180050082 0x40c5264009806a 0x1040ea85630002 0xd40048885000a) (w 0x1edc43c88890496 0x223455380410ad6 0x75400288870d26 0x2601a8009110a)))) (q (q (q (w 0x226a00bc2930d25 0x253200ec1a708aa 0xac40b98061001e 0x158c4f981030c52) (w 0x10401a856515f6 0x1dcc0f9803a801f 0x36e43e980db04b2 0x5c104856515f6)) (q (w 0x158c38b81d50046 0x98c13a803e802f 0x1c5c3808023002e 0x2bec6dc83ed0ac6) (w 0x5e0ea86930aca 0x2a9c00b802d10e9 0x22144358881110e 0x40048659001e))) (q (q (w 0x260028041006a 0x244388cb31019 0x40c020856313e6 0x1601a8001000a) (w 0xbcc16e809904c9 0x145c085884e8013 0x2db46258529080a 0x293a007c7970ec2)) (q (w 0x1ce413a89f900c6 0x5e30c87c50ac6 0x1a3c09580b70091 0x12011c4530e1e) (w 0x2cfc1d140058186 0x64135826f05fa 0xbe398878b004b 0x15fc2c0809d131d))))) (q (q (q (q (w 0x403b88048063 0xd243f24033800a 0x153c0688033008a 0x40c01a800502a6) (w 0x5aa019c0c30002 0x40c03b887d0a7a 0x2003c153000e 0x317443f80070186)) (q (w 0x60168033000a 0x34bc04a84d30bed 0x12c44908c791066 0x305c3c18d00800b) (w 0x9d453686f70e6e 0x14a41b48450800f 0x340405988348067 0xee1ea800a8073))) (q (q (w 0x1ffc17883511bd5 0x14041a489b30a06 0x401a8e4f01b2 0x23bc027882e807b) (w 0x1201fca6b15a2 0x4400a80d5007a 0x1606180011c9e 0x249c06081d50151)) (q (w 0x4643a88e51236 0xf62d08d0116f9 0xe2008c0111065 0x140c52a8b3300da) (w 0x1064fc82750e62 0x11641a82f911d1 0xe8460b800f11f9 0x1ce40368e791a2e)))) (q (q (q (w 0xf4474404793f2 0x27044338047106a 0xf602089f90e62 0x21e443f85bd0819) (w 0x27e439b8a2b007a 0x393c01a80050022 0xb5201ec0010006 0x145c73580f500ee)) (q (w 0x239448d88331d16 0x393c01a88751242 0x16f2020c0010006 0x27041d08c170f16) (w 0x401a8a951a7e 0x222c29c8b1c808f 0xbe45d940498906 0x2dc02484e9176a))) (q (q (w 0x1b413a8001008e 0xc13a8419006a 0x11e02280350002 0x12641482f910e1) (w 0x1401e8041008e 0x1a9c00c403d9c9e 0x3474363878b0462 0xbd406081d51382)) (q (w 0x249c0088a1905f6 0x246c419892f18d6 0x226c491892111ca 0x2682008ce4f10ea) (w 0x7544208987004a 0x1b428180a9182e 0x2a544e0878b0e62 0x20bc01288fc8033)))))) (q (q (q (q (q (w 0xc5400c88f111de 0x270452887310f16 0x1b42818a950db6 0xb9c52a802e8033) (w 0x197c59540258d06 0x4b404d81290f2e 0x23a4680894d12aa 0x400c8947106a)) (q (w 0x7540124041806a 0x21fc4388885111a 0x21ac440882910f2 0x2102012c0350082) (w 0x28d401a82f90076 0x23d201dcafb14c6 0xec477882f009e 0xee01a8a950db2))) (q (q (w 0x35401280450092 0x393c008803d002a 0x160618005006a 0xba2012c0650191) (w 0x249c00881d50146 0x30436c8a350aee 0x239448d88330b42 0x14000803510ea)) (q (w 0x13f447740119c9e 0xc13a80931076 0xf601a806d0002 0x10643380b51aad) (w 0x78440a810f0249 0x393c01e8010808f 0x158c0238c3e807b 0x3046fa809b0206)))) (q (q (q (w 0x23a4680894d008a 0x14000803d106a 0xf60088e4f006a 0x6438782f9062d) (w 0x9bc004807a8033 0x158c20c870104d6 0x20ac42483171086 0x3040668d17107a)) (q (w 0x1b40008019018e 0x13c44764009806a 0x20bc57288ef0096 0x1ea004c0010012) (w 0x11419e889906ce 0x20d44748d0112aa 0xf40048949113e 0x393c01a80050002))) (q (q (w 0xa2c01f40098022 0x1b4387803b08ee 0x6606a8015006a 0x1c5452a80610025) (w 0x1140e780390726 0x227c41a88e91a02 0x5406a80191292 0x393c00280350012)) (q (w 0xbc4e740098022 0x21ac4468dd30fc2 0x2222009c8871102 0x20a417c80198082) (w 0x15461f402f806a 0x9ac05240398002 0x16ec44c89cf0266 0x4c01780bb0072))))) (q (q (q (q (w 0x393c01a80050002 0x21fc43c888110d6 0x20a4008887105f2 0x36401a40138012) (w 0x35400c402f8002 0x20a443882f90026 0x1472780110012 0x23ba002c0c3006a)) (q (w 0x26c2b1400997e2 0x4e06285e88023 0x158c3e280310b81 0x16c32340198c32) (w 0x248c00087630a3a 0x1f843f687c50c8a 0x24bc49485cf123e 0x1601680048073))) (q (q (w 0x158c387809b1299 0x21fa01dc0350002 0xdf44d0403d881a 0x40088034807f) (w 0x4442f186b28023 0x400f80ab02fa 0x17bc0dc801f800a 0x2282020c0050002)) (q (w 0x161428b872f13ba 0xc18980ff016e 0x138c241888b00ba 0x400280350fe2) (w 0x5244df8726808b 0x3446268c991112 0x260413a84be808f 0x21fc4908c1715b2)))) (q (q (q (w 0x246c73589dc8093 0x140c0368d008097 0x2734393404f94ae 0x30d44d6899d0b5e) (w 0x223c4aa40519112 0x12c541827510aa 0x114c0868a6c80ab 0x9d44e081310e62)) (q (w 0x434129873480b3 0x16454a889f12aa 0xbdc179863f0b36 0x1344267804f05e2) (w 0x12e025805504ea 0x5244f3852911f5 0x12e025888d1096 0x12fc2b982f31b41))) (q (q (w 0x209c4c780510726 0x22244958c351172 0xd400080490096 0x9d40328a3a8097) (w 0x222443c89e70192 0x34c023887510fe 0xd40688c4d0196 0x15408940478002)) (q (w 0x105c2f2810302b6 0x12402584cd027a 0x16a40028035008e 0x11e0208045002a) (w 0x23a402185290611 0x23bc47e88f91666 0x224c47888e5109e 0x10401a804710e2))))))))) (q (q (q (q (q (q (w 0x4d42308538808f 0x12e01a8c6b1236 0x114c36d8ab50be5 0x13400340558232) (w 0x1f3c2dc865b0cba 0x255425f809b00c2 0x34044a68949113e 0xbcc31f859b00aa)) (q (w 0x9d402782f105ee 0x16a401a803b0096 0x1e00a80410002 0x863d389bd0041) (w 0x1e7431f82c7175d 0x22dc66085730b36 0x221443c83cd0042 0x1c4408875111a))) (q (q (w 0x427585a90092 0x1040228015006a 0x28ec01288b6800f 0x21e44f382750042) (w 0x32c069887510fe 0x400380d1189a 0x5401a84eb0b52 0xbcc05e4007808a)) (q (w 0x34fc05485730462 0x3442d7868d0d8e 0x2544413898f00a2 0x22244958c351172) (w 0x49a010c0350002 0x1c01040258a6a 0x4f402280150b52 0x1e0028047004a)))) (q (q (q (w 0x3c021827506d9 0x23f447c8b3311d2 0x224c47888e511de 0x10401a800710e2) (w 0x1ea451a800a800f 0x16bc04d86d90eee 0x31ac48d892718f2 0x2e0688001006a)) (q (w 0x8fa003c0c3000d 0x1ffc0fc8a3b0466 0x114c1e68055076e 0xbcc13a80d100da) (w 0x960148758801f 0x401a89c114aa 0x12b40b8402981a2 0x2b04536865f167e))) (q (q (w 0x26c3cb80290e62 0x252444f8955097e 0xbdc0078d01129a 0x12401d8275009e) (w 0x406880210016 0x3e00a80350b52 0x34413a85270091 0x5401a80210016)) (q (w 0x23e4184816e8017 0x23c447288ef11d2 0x1acc1a8800b1126 0x38c2f080d90a2e) (w 0x7c26684e3027a 0x1400080350bde 0x1d840a8400b8b52 0x128c229836d070e))))) (q (q (q (q (w 0x23044bb895500da 0x1c6a00fc275132e 0xe1c1d08c4b0cbe 0x9d403684530046) (w 0xec01b80b88043 0x841e0889f129a 0x40748035003e 0xc015800509c6)) (q (w 0x30ec21a401f8002 0x7c5f840219242 0xd400080030042 0x3c004401f807a) (w 0x1c2d4803d003e 0x1b7401240078016 0xd437d86ff146a 0x1a004c0d10002))) (q (q (w 0x12a003ca0f0186 0x15dc0008501068e 0x4e2005c92b000e 0x11cc1f784590936) (w 0x191452f8ded0d16 0x24ac005892f1cd6 0x214c00389290002 0x3440f08014801f)) (q (w 0x2c497401f816e 0x1dc00f80110c8a 0x24844948927001e 0x317a005c0070002) (w 0x90c0ff82f100da 0x1401a8013027a 0x15dc00086a10516 0xd1c00f80150076)))) (q (q (q (w 0x15dc0008501010a 0x3842188544801f 0x120c42380138362 0x40db80050fe2) (w 0x4140844021823e 0xc7410486450eb2 0x27dc00686dd14da 0x1c540188731003a)) (q (w 0x1f3c03380290012 0x34404d84bf05d2 0xbdc1798021002a 0xa2c0ea82750b62) (w 0x423b803f1b32 0x8600780350aee 0x1742ff801300ad 0x6dc00287f10906))) (q (q (w 0xf5c53640138002 0x18640088731133a 0x84009801501a2 0x4e00780350aee) (w 0x380419e826712a9 0x145c2028a65128e 0xb542fa83cb0c36 0x14271863d068e)) (q (w 0x860008577006a 0x29b410486450211 0x1cc400e89f7001a 0xbcc01480090062) (w 0x16c425f87cf05ee 0xa2c0ea809b04ea 0x423b803f1b32 0x5c4ce4009806a)))))) (q (q (q (q (w 0x44458899b1342 0x7c01080150012 0x3c009814300ee 0x1c0058001006a) (w 0x23f404988e88013 0x239401a884f0066 0x400388f711de 0x23c23c400b91f2)) (q (w 0x1fc2cf84fe801b 0x1dc43e2845b013a 0x2b942e783c90fc2 0x9d4005800d11fa) (w 0x2394478889311f2 0xd400388f711de 0x26004800111ea 0x1a8406780270035))) (q (q (w 0x249a002c0050002 0x2e490892b0072 0x14c0ea80a70021 0x29440338031003a) (w 0x6417b82f30f8a 0x219c52786190ad6 0xc006c03504ea 0x1400580870002)) (q (w 0x444ce40038aee 0xc00a80d1001a 0x15dc04380050016 0x1fa001c0070012) (w 0x173c041859d0fc2 0x1413a88fd0a3a 0x23b4478800111f2 0xf3c2bb88f5006a)))) (q (w 0xc47288ef11ee 0x2232001c0070012 0x22240178dd3017e 0x401a888110d6) (w 0x1c443887f10ea 0x283c061800310e2 0x5a 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h31 h55 h59 h72 h79 h95 h97 h103 h112 h115 h120 h124 h125
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568226 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3886,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1012 82),(R u98 Z1840 98),Z2931⟩,⟨⟨Z406,(R Z3973 u79 79),Z406,Z406⟩,Z1203,Z2097,(R Z3229 u128 128)⟩,⟨⟨Z617,Z4051,Z617,Z617⟩,(R Z1418 u60 60),Z2299,Z3543⟩,⟨⟨Z780,(R (R Z4137 u112 112) u120 120),Z780,Z780⟩,Z1541,(R u34 (R u18 Z2560 18) 34),Z3739⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3914 u72 72) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1059,Z1905,(R Z2989 u60 60)⟩,⟨⟨(R u65 Z450 65),(R Z3994 u103 103),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1260,(R u98 Z2145 98),Z3324⟩,⟨⟨Z637,(R Z4070 u112 112),Z637,Z637⟩,Z1452,Z2341,Z3591⟩,⟨⟨Z815,(R Z4157 u115 115),Z815,Z815⟩,(R Z1628 u31 31),(R Z2671 u60 60),Z3784⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z3934 u115 115),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1094 18),Z1971,(R (R u124 Z3123 124) u128 128)⟩,⟨⟨Z518,Z4015,Z518,Z518⟩,(R u18 Z1299 18),(R (R Z2217 u111 111) u123 123),Z3434⟩,⟨⟨(R Z670 u79 79),Z4097,(R Z670 u79 79),(R Z670 u79 79)⟩,(R u95 Z1475 95),(R Z2378 u112 112),Z3635⟩,⟨(R u82 Z909 82),(R u98 Z1737 98),Z2745,Z3817⟩⟩,⟨⟨⟨Z314,(R Z3955 u115 115),Z314,Z314⟩,(R (R Z1153 u31 31) u55 55),Z2064,Z3194⟩,⟨⟨Z558,Z4033,Z558,Z558⟩,(R Z1362 u31 31),Z2258,Z3488⟩,⟨⟨Z721,Z4119,Z721,Z721⟩,Z1512,Z2453,Z3688⟩,⟨(R Z969 u115 115),Z1781,Z2787,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3899 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1027,Z1855,(R Z2935 u59 59)⟩,⟨⟨(R u1 Z421 1),(R (R Z3977 u79 79) u120 120),(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1233 u72 72) u120 120),Z2109,(R u63 (R (R (R Z3247 u31 31) u55 55) u59 59) 63)⟩,⟨⟨Z621,(R Z4056 u112 112),Z621,Z621⟩,Z1428,Z2309,Z3560⟩,⟨⟨Z784,(R Z4142 u115 115),Z784,Z784⟩,Z1547,(R u98 (R u82 Z2586 82) 98),Z3756⟩⟩,⟨⟨⟨Z176,(R Z3919 u79 79),Z176,Z176⟩,Z1070,(R u34 Z1916 34),(R u124 Z2995 124)⟩,⟨⟨Z471,Z3998,Z471,Z471⟩,Z1274,(R u98 Z2154 98),Z3333⟩,⟨⟨Z643,Z4074,Z643,Z643⟩,Z1456,Z2345,Z3601⟩,⟨⟨(R u18 (R u1 Z838 1) 18),(R Z4162 u120 120),(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,(R u95 Z1633 95),Z2700,Z3792⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3939,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1109 82),(R Z1984 u55 55),(R u63 Z3128 63)⟩,⟨⟨Z525,Z4019,Z525,Z525⟩,(R u18 Z1306 18),(R (R Z2221 u111 111) u123 123),Z3446⟩,⟨⟨Z690,(R Z4106 u103 103),Z690,Z690⟩,(R u95 Z1484 95),(R u63 Z2388 63),Z3642⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2751 u125 125),Z3829⟩⟩,⟨⟨⟨Z318,Z3960,Z318,Z318⟩,Z1182,Z2070,Z3199⟩,⟨⟨Z565,(R Z4038 u103 103),Z565,Z565⟩,(R (R Z1367 u31 31) u59 59),(R Z2271 u112 112),Z3495⟩,⟨⟨Z726,(R Z4124 u112 112),Z726,Z726⟩,Z1516,Z2459,Z3704⟩,⟨(R u18 Z974 18),(R u34 Z1800 34),(R Z2805 u120 120),Z3869⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3903 u72 72),Z88,Z88⟩,Z1039,Z1874,Z2948⟩,⟨⟨(R u65 Z434 65),Z3982,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1242,(R Z2115 u97 97),(R u63 Z3272 63)⟩,⟨⟨Z626,Z4060,Z626,Z626⟩,(R u124 Z1433 124),(R (R Z2326 u111 111) u125 125),Z3575⟩,⟨⟨Z789,(R Z4146 u120 120),Z789,Z789⟩,(R u127 (R u95 Z1592 95) 127),Z2604,Z3761⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3924,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1077 18),(R u98 Z1936 98),Z3016⟩,⟨⟨Z498,(R Z4005 u115 115),Z498,Z498⟩,Z1283,Z2170,Z3341⟩,⟨⟨Z653,(R Z4079 u103 103),Z653,Z653⟩,Z1466,Z2362,Z3614⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 (R u1 Z1666 1) 34),Z2720,Z3800⟩⟩,⟨⟨⟨Z281,Z3945,Z281,Z281⟩,(R u82 Z1121 82),Z2017,(R u63 Z3138 63)⟩,⟨⟨Z531,Z4024,Z531,Z531⟩,(R u82 Z1325 82),Z2228,Z3456⟩,⟨⟨Z700,(R (R Z4110 u103 103) u120 120),Z700,Z700⟩,Z1500,(R u63 Z2396 63),Z3663⟩,⟨Z926,Z1754,Z2757,Z3835⟩⟩,⟨⟨⟨Z323,(R Z3964 u79 79),Z323,Z323⟩,Z1189,Z2080,Z3221⟩,⟨⟨Z593,Z4042,Z593,Z593⟩,Z1394,Z2283,Z3521⟩,⟨⟨Z746,Z4128,Z746,Z746⟩,Z1529,Z2511,Z3719⟩,⟨(R u18 Z984 18),(R u34 Z1811 34),(R Z2880 u55 55),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z3909 u72 72) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1048,Z1887,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u65 Z443 65),Z3986,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1251,(R u34 Z2128 34),Z3318⟩,⟨⟨Z631,Z4065,Z631,Z631⟩,(R u124 Z1439 124),Z2330,Z3582⟩,⟨⟨Z794,Z4152,Z794,Z794⟩,Z1617,(R (R Z2620 u55 55) u59 59),Z3765⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3930,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1087 18),(R u98 Z1950 98),(R (R u124 (R Z3119 u123 123) 124) u128 128)⟩,⟨⟨Z513,(R Z4009 u120 120),Z513,Z513⟩,Z1288,(R Z2191 u59 59),Z3395⟩,⟨⟨(R Z665 u79 79),Z4088,(R Z665 u79 79),(R Z665 u79 79)⟩,(R Z1470 u31 31),Z2374,Z3619⟩,⟨(R u82 Z902 82),(R u34 Z1723 34),(R Z2726 u55 55),Z3809⟩⟩,⟨⟨⟨Z302,Z3951,Z302,Z302⟩,Z1132,Z2025,Z3177⟩,⟨⟨Z546,(R Z4028 u115 115),Z546,Z546⟩,Z1343,(R Z2247 u60 60),Z3463⟩,⟨⟨Z716,(R Z4115 u112 112),Z716,Z716⟩,Z1504,(R u63 Z2402 63),Z3682⟩,⟨Z937,Z1765,Z2769,Z3842⟩⟩,⟨⟨⟨Z362,(R (R Z3969 u79 79) u103 103),Z362,Z362⟩,Z1197,Z2089,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z613,(R Z4046 u120 120),Z613,Z613⟩,Z1400,Z2293,Z3538⟩,⟨⟨(R Z750 u31 31),(R Z4133 u112 112),(R Z750 u31 31),(R Z750 u31 31)⟩,Z1536,(R (R Z2538 u97 97) u115 115),Z3726⟩,⟨(R u82 Z1007 82),(R u98 Z1827 98),Z2912,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3895 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1021,(R u98 Z1841 98),Z2932⟩,⟨⟨(R u1 Z411 1),(R Z3974 u79 79),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1210,Z2102,(R u63 Z3232 63)⟩,⟨⟨Z618,(R Z4053 u103 103),Z618,Z618⟩,(R Z1420 u60 60),Z2300,Z3546⟩,⟨⟨Z781,(R Z4138 u112 112),Z781,Z781⟩,Z1542,(R u34 (R u18 Z2561 18) 34),Z3741⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3915 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1064,(R u34 Z1906 34),(R Z2991 u60 60)⟩,⟨⟨(R u65 Z452 65),Z3995,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1265,(R u98 Z2148 98),Z3325⟩,⟨⟨Z638,Z4071,Z638,Z638⟩,Z1453,Z2342,Z3594⟩,⟨⟨(R (R (R Z828 u72 72) u79 79) u112 112),(R Z4158 u120 120),(R (R (R Z828 u72 72) u79 79) u112 112),(R (R (R Z828 u72 72) u79 79) u112 112)⟩,(R Z1629 u31 31),(R Z2673 u60 60),Z3787⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3935,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1103 82),(R Z1979 u55 55),(R u63 Z3125 63)⟩,⟨⟨Z519,Z4016,Z519,Z519⟩,(R u18 Z1302 18),(R Z2218 u111 111),Z3437⟩,⟨⟨Z671,(R Z4103 u103 103),Z671,Z671⟩,Z1478,(R Z2379 u112 112),Z3637⟩,⟨(R u82 Z910 82),(R u98 Z1739 98),(R (R Z2747 u119 119) u125 125),Z3823⟩⟩,⟨⟨⟨Z315,Z3956,Z315,Z315⟩,(R (R Z1154 u31 31) u55 55),Z2065,Z3196⟩,⟨⟨(R Z559 u79 79),Z4034,(R Z559 u79 79),(R Z559 u79 79)⟩,(R (R Z1363 u31 31) u59 59),(R u124 Z2259 124),Z3489⟩,⟨⟨Z722,(R Z4120 u120 120),Z722,Z722⟩,Z1513,Z2456,Z3690⟩,⟨Z970,(R (R (R Z1795 u97 97) u103 103) u115 115),Z2788,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3900 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1032,Z1866,(R Z2938 u59 59)⟩,⟨⟨(R u1 Z423 1),(R Z3978 u79 79),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1235,(R Z2111 u97 97),(R u63 Z3266 63)⟩,⟨⟨Z622,Z4057,Z622,Z622⟩,(R u124 Z1429 124),Z2320,Z3561⟩,⟨⟨Z785,Z4143,Z785,Z785⟩,(R u127 (R u95 Z1583 95) 127),(R u98 (R u82 Z2587 82) 98),Z3758⟩⟩,⟨⟨⟨Z187,Z3920,Z187,Z187⟩,Z1071,(R u34 Z1917 34),Z2997⟩,⟨⟨Z472,(R Z3999 u112 112),Z472,Z472⟩,Z1277,(R u98 Z2157 98),Z3335⟩,⟨⟨Z650,(R Z4075 u120 120),Z650,Z650⟩,Z1457,Z2351,Z3602⟩,⟨⟨(R u18 (R u1 Z840 1) 18),(R Z4164 u120 120),(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,(R u95 Z1635 95),Z2708,Z3793⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3940 u79 79),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1114 82),Z2013,(R u63 Z3135 63)⟩,⟨⟨Z528,Z4020,Z528,Z528⟩,(R u82 Z1316 82),(R (R Z2222 u111 111) u123 123),Z3447⟩,⟨⟨Z694,(R Z4107 u103 103),Z694,Z694⟩,(R u95 Z1485 95),(R u63 Z2390 63),Z3644⟩,⟨Z917,Z1746,(R (R Z2752 u119 119) u125 125),Z3830⟩⟩,⟨⟨⟨Z319,(R Z3961 u79 79),Z319,Z319⟩,Z1184,Z2074,Z3200⟩,⟨⟨Z579,Z4039,Z579,Z579⟩,(R u95 Z1368 95),Z2276,Z3496⟩,⟨⟨Z729,Z4125,Z729,Z729⟩,Z1519,Z2460,Z3706⟩,⟨(R u18 Z981 18),(R u34 Z1801 34),Z2870,Z3872⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R Z3906 u72 72) u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1043,Z1875,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u65 Z437 65),Z3983,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1245,(R u34 Z2119 34),(R u63 Z3273 63)⟩,⟨⟨Z627,(R Z4061 u120 120),Z627,Z627⟩,(R u124 Z1436 124),(R Z2327 u125 125),Z3577⟩,⟨⟨Z790,Z4147,Z790,Z790⟩,(R u127 (R u95 Z1594 95) 127),(R (R Z2615 u55 55) u59 59),Z3762⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3925,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u18 Z1081 18),(R u98 Z1937 98),(R u124 Z3111 124)⟩,⟨⟨(R Z509 u66 66),(R Z4006 u115 115),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1285,Z2174,Z3357⟩,⟨⟨Z654,Z4081,Z654,Z654⟩,Z1467,Z2363,Z3615⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R u1 Z1668 1) 34),(R Z2721 u55 55),Z3801⟩⟩,⟨⟨⟨Z293,Z3946,Z293,Z293⟩,Z1126,Z2019,(R u63 Z3139 63)⟩,⟨⟨Z532,(R Z4025 u112 112),Z532,Z532⟩,(R u82 Z1329 82),Z2230,Z3458⟩,⟨⟨Z703,(R Z4111 u103 103),Z703,Z703⟩,Z1501,(R u63 Z2398 63),Z3665⟩,⟨Z934,Z1756,Z2762,Z3837⟩⟩,⟨⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R Z3965 u79 79),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,Z1190,Z2083,Z3222⟩,⟨⟨Z594,Z4043,Z594,Z594⟩,Z1395,Z2284,Z3524⟩,⟨⟨(R Z747 u31 31),(R Z4129 u120 120),(R Z747 u31 31),(R Z747 u31 31)⟩,Z1530,Z2512,Z3721⟩,⟨(R u18 Z985 18),(R u34 Z1813 34),(R Z2881 u55 55),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3911 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1053,Z1898,Z2965⟩,⟨⟨(R u65 Z446 65),Z3987,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1254,(R u34 Z2131 34),Z3319⟩,⟨⟨Z632,(R Z4067 u103 103),Z632,Z632⟩,(R u124 Z1440 124),Z2331,Z3585⟩,⟨⟨Z795,(R Z4153 u115 115),Z795,Z795⟩,Z1618,Z2647,Z3769⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z3931 u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1088 18),Z1959,(R (R u124 (R Z3120 u123 123) 124) u128 128)⟩,⟨⟨Z515,(R Z4010 u120 120),Z515,Z515⟩,(R u18 Z1290 18),(R Z2193 u59 59),Z3397⟩,⟨⟨(R Z666 u79 79),(R Z4091 u115 115),(R Z666 u79 79),(R Z666 u79 79)⟩,(R Z1471 u31 31),Z2375,Z3620⟩,⟨(R u82 Z903 82),(R u34 (R Z1729 u2 2) 34),Z2732,Z3810⟩⟩,⟨⟨⟨Z308,(R Z3952 u112 112),Z308,Z308⟩,Z1135,Z2028,Z3185⟩,⟨⟨Z547,Z4029,Z547,Z547⟩,Z1344,(R u124 Z2252 124),Z3464⟩,⟨⟨Z718,Z4116,Z718,Z718⟩,Z1507,Z2446,Z3683⟩,⟨Z938,Z1766,Z2776,Z3847⟩⟩,⟨⟨⟨Z373,(R Z3970 u79 79),Z373,Z373⟩,Z1199,Z2091,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z614,Z4047,Z614,Z614⟩,Z1402,Z2295,Z3539⟩,⟨⟨Z777,(R Z4134 u112 112),Z777,Z777⟩,Z1538,Z2541,Z3730⟩,⟨(R u82 Z1008 82),(R u98 Z1828 98),Z2921,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3896 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,Z1852,(R Z2933 u59 59)⟩,⟨⟨(R u1 Z417 1),(R (R Z3975 u79 79) u115 115),(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1231 u72 72) u120 120),Z2103,(R u63 Z3235 63)⟩,⟨⟨Z619,Z4054,Z619,Z619⟩,(R u124 Z1424 124),Z2302,Z3553⟩,⟨⟨Z782,(R Z4140 u112 112),Z782,Z782⟩,Z1545,(R u98 (R u82 Z2577 82) 98),Z3745⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z3917 u72 72),(R Z165 u2 2),(R Z165 u2 2)⟩,Z1065,(R u34 Z1910 34),(R u124 Z2992 124)⟩,⟨⟨Z455,Z3996,Z455,Z455⟩,Z1268,(R u98 Z2151 98),Z3327⟩,⟨⟨Z639,Z4072,Z639,Z639⟩,Z1454,Z2343,Z3595⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4159,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,(R Z1630 u31 31),(R u124 Z2693 124),Z3789⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3936 u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1107 82),(R Z1982 u55 55),(R u63 Z3126 63)⟩,⟨⟨Z522,Z4017,Z522,Z522⟩,(R u18 Z1303 18),(R (R Z2219 u111 111) u123 123),Z3439⟩,⟨⟨Z679,(R Z4104 u103 103),Z679,Z679⟩,Z1479,(R Z2381 u112 112),Z3639⟩,⟨(R u82 Z912 82),(R u98 Z1740 98),(R (R Z2748 u119 119) u125 125),Z3826⟩⟩,⟨⟨⟨Z316,(R Z3957 u120 120),Z316,Z316⟩,(R (R Z1155 u31 31) u55 55),Z2067,Z3197⟩,⟨⟨(R Z560 u79 79),Z4035,(R Z560 u79 79),(R Z560 u79 79)⟩,(R (R Z1364 u31 31) u59 59),(R u124 Z2265 124),Z3491⟩,⟨⟨Z723,Z4121,Z723,Z723⟩,Z1514,Z2457,Z3697⟩,⟨(R u18 Z971 18),(R (R (R Z1798 u97 97) u103 103) u115 115),Z2789,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3901 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1037,Z1867,Z2946⟩,⟨⟨(R u1 Z424 1),(R Z3980 u79 79),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1236,(R Z2112 u97 97),(R u63 Z3267 63)⟩,⟨⟨Z624,Z4058,Z624,Z624⟩,(R u124 Z1430 124),(R (R Z2323 u111 111) u125 125),Z3572⟩,⟨⟨Z786,Z4144,Z786,Z786⟩,(R u127 (R u95 Z1586 95) 127),Z2597,Z3759⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z3922,(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,Z1072,(R u34 Z1918 34),(R u124 Z3003 124)⟩,⟨⟨Z486,(R Z4000 u112 112),Z486,Z486⟩,Z1280,(R u98 Z2160 98),Z3337⟩,⟨⟨Z651,Z4076,Z651,Z651⟩,Z1464,Z2354,Z3603⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4166,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,(R Z1658 u128 128),Z2710,Z3795⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3943,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1115 82),Z2014,(R u63 Z3136 63)⟩,⟨⟨Z529,(R Z4022 u103 103),Z529,Z529⟩,(R u82 Z1319 82),Z2223,Z3451⟩,⟨⟨Z695,(R (R Z4108 u103 103) u115 115),Z695,Z695⟩,(R u95 Z1487 95),(R u63 Z2392 63),Z3652⟩,⟨Z922,Z1751,Z2753,Z3831⟩⟩,⟨⟨⟨Z320,(R Z3962 u79 79),Z320,Z320⟩,Z1186,Z2076,Z3201⟩,⟨⟨Z588,Z4040,Z588,Z588⟩,Z1370,Z2281,Z3505⟩,⟨⟨Z735,Z4126,Z735,Z735⟩,Z1525,Z2488,Z3716⟩,⟨(R u18 Z982 18),(R u34 Z1802 34),Z2872,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z3907 u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1044,Z1877,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u65 Z440 65),Z3984,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1247,(R u34 Z2122 34),(R u63 Z3274 63)⟩,⟨⟨Z628,Z4062,Z628,Z628⟩,Z1437,(R (R Z2328 u111 111) u125 125),Z3578⟩,⟨⟨Z792,Z4148,Z792,Z792⟩,(R u127 (R u95 Z1597 95) 127),(R (R Z2616 u55 55) u59 59),Z3763⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z3928 u103 103),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z1082 18),(R u98 Z1938 98),(R u124 Z3112 124)⟩,⟨⟨(R Z510 u66 66),Z4007,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1286,Z2179,Z3385⟩,⟨⟨Z663,Z4083,Z663,Z663⟩,(R Z1468 u31 31),Z2364,Z3617⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 (R u1 Z1669 1) 34),(R Z2722 u55 55),Z3803⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),(R Z3949 u103 103),(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,Z1129,Z2020,(R u63 Z3140 63)⟩,⟨⟨Z534,Z4026,Z534,Z534⟩,(R u82 Z1332 82),Z2236,Z3460⟩,⟨⟨Z713,(R Z4113 u103 103),Z713,Z713⟩,Z1502,(R u63 Z2399 63),Z3670⟩,⟨Z935,Z1763,Z2767,Z3840⟩⟩,⟨⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R Z3966 u79 79),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,Z1191,Z2086,Z3223⟩,⟨⟨Z597,(R Z4044 u115 115),Z597,Z597⟩,Z1397,Z2285,Z3525⟩,⟨⟨(R Z748 u31 31),Z4130,(R Z748 u31 31),(R Z748 u31 31)⟩,Z1533,Z2513,Z3722⟩,⟨(R u82 Z998 82),(R u34 Z1814 34),(R Z2883 u55 55),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z3912 u72 72) u115 115),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1057,(R (R Z1900 u97 97) u103 103),Z2971⟩,⟨⟨(R u65 Z447 65),Z3988,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1256,(R u34 Z2132 34),Z3321⟩,⟨⟨Z633,Z4068,Z633,Z633⟩,Z1441,Z2332,Z3586⟩,⟨⟨Z796,(R (R Z4154 u115 115) u120 120),Z796,Z796⟩,Z1620,Z2653,Z3773⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3932,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1089 18),Z1962,(R u124 (R Z3121 u123 123) 124)⟩,⟨⟨Z516,Z4011,Z516,Z516⟩,(R u18 Z1293 18),(R Z2195 u59 59),Z3399⟩,⟨⟨(R Z667 u79 79),Z4093,(R Z667 u79 79),(R Z667 u79 79)⟩,(R Z1473 u31 31),(R Z2376 u112 112),Z3632⟩,⟨(R u82 Z906 82),(R u98 Z1735 98),Z2733,Z3813⟩⟩,⟨⟨⟨Z309,Z3953,Z309,Z309⟩,Z1141,Z2031,Z3186⟩,⟨⟨Z548,(R Z4030 u120 120),Z548,Z548⟩,Z1349,Z2253,Z3465⟩,⟨⟨Z719,Z4117,Z719,Z719⟩,Z1509,Z2448,Z3684⟩,⟨Z940,Z1768,Z2778,Z3848⟩⟩,⟨⟨⟨Z377,(R Z3971 u79 79),Z377,Z377⟩,Z1200,Z2093,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z615,Z4049,Z615,Z615⟩,Z1406,Z2296,Z3540⟩,⟨⟨Z778,(R (R Z4135 u112 112) u115 115),Z778,Z778⟩,Z1539,(R u34 (R u18 Z2551 18) 34),Z3733⟩,⟨(R u82 Z1009 82),(R u98 Z1829 98),Z2922,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3897 u72 72) u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1025,Z1854,(R Z2934 u59 59)⟩,⟨⟨(R u1 Z420 1),(R Z3976 u79 79),(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1232 u72 72) u120 120),Z2106,(R u63 Z3239 63)⟩,⟨⟨Z620,Z4055,Z620,Z620⟩,(R u124 Z1427 124),Z2307,Z3559⟩,⟨⟨Z783,(R Z4141 u115 115),Z783,Z783⟩,Z1546,(R u98 (R u82 Z2583 82) 98),Z3749⟩⟩,⟨⟨⟨Z175,Z3918,Z175,Z175⟩,Z1069,(R u34 Z1911 34),(R u124 Z2994 124)⟩,⟨⟨Z460,Z3997,Z460,Z460⟩,Z1273,(R u98 Z2152 98),Z3328⟩,⟨⟨Z640,(R Z4073 u115 115),Z640,Z640⟩,Z1455,Z2344,Z3596⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z4161,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,(R Z1631 u31 31),(R (R Z2696 u115 115) u120 120),Z3791⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3937,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1108 82),(R Z1983 u55 55),(R u63 Z3127 63)⟩,⟨⟨Z524,Z4018,Z524,Z524⟩,(R u18 Z1305 18),(R Z2220 u123 123),Z3445⟩,⟨⟨Z680,(R (R Z4105 u103 103) u112 112),Z680,Z680⟩,Z1481,(R u63 Z2385 63),Z3641⟩,⟨(R u82 Z914 82),(R u98 Z1742 98),(R (R Z2750 u119 119) u125 125),Z3827⟩⟩,⟨⟨⟨Z317,Z3958,Z317,Z317⟩,(R Z1178 u119 119),Z2068,Z3198⟩,⟨⟨(R Z564 u79 79),Z4036,(R Z564 u79 79),(R Z564 u79 79)⟩,(R (R Z1366 u31 31) u59 59),(R u124 Z2269 124),Z3493⟩,⟨⟨Z725,Z4123,Z725,Z725⟩,Z1515,Z2458,Z3703⟩,⟨(R u18 Z972 18),Z1799,(R Z2802 u120 120),Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3902 u72 72),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1038,Z1868,Z2947⟩,⟨⟨(R u1 Z426 1),Z3981,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1239,(R Z2114 u97 97),(R u63 Z3268 63)⟩,⟨⟨Z625,(R Z4059 u115 115),Z625,Z625⟩,Z1432,(R (R Z2325 u111 111) u125 125),Z3574⟩,⟨⟨Z787,(R Z4145 u120 120),Z787,Z787⟩,(R u127 (R u95 Z1588 95) 127),Z2598,Z3760⟩⟩,⟨⟨⟨Z194,Z3923,Z194,Z194⟩,Z1076,(R u34 Z1922 34),(R u124 Z3004 124)⟩,⟨⟨Z497,Z4002,Z497,Z497⟩,Z1282,Z2166,Z3339⟩,⟨⟨Z652,Z4078,Z652,Z652⟩,Z1465,Z2361,Z3613⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R u1 Z1663 1) 34),Z2717,Z3799⟩⟩,⟨⟨⟨Z244,Z3944,Z244,Z244⟩,(R u82 Z1120 82),Z2016,(R u63 Z3137 63)⟩,⟨⟨Z530,Z4023,Z530,Z530⟩,(R u82 Z1323 82),Z2224,Z3452⟩,⟨⟨Z698,(R Z4109 u103 103),Z698,Z698⟩,(R Z1498 u125 125),(R u63 Z2394 63),Z3661⟩,⟨Z924,Z1752,Z2755,Z3832⟩⟩,⟨⟨⟨Z321,(R Z3963 u79 79),Z321,Z321⟩,Z1187,Z2077,Z3220⟩,⟨⟨Z590,(R Z4041 u112 112),Z590,Z590⟩,(R Z1391 u123 123),Z2282,Z3517⟩,⟨⟨Z737,(R Z4127 u115 115),Z737,Z737⟩,Z1526,Z2499,Z3718⟩,⟨(R u18 Z983 18),(R u34 Z1810 34),Z2875,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3908 u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1046,Z1886,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u65 Z441 65),Z3985,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1248,(R u34 Z2125 34),Z3317⟩,⟨⟨Z630,Z4064,Z630,Z630⟩,(R u124 Z1438 124),Z2329,Z3579⟩,⟨⟨Z793,Z4151,Z793,Z793⟩,Z1606,(R (R Z2619 u55 55) u59 59),Z3764⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3929,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1083 18),(R u98 Z1948 98),(R (R u124 (R Z3118 u123 123) 124) u128 128)⟩,⟨⟨Z512,Z4008,Z512,Z512⟩,Z1287,Z2185,Z3388⟩,⟨⟨Z664,(R Z4085 u112 112),Z664,Z664⟩,(R Z1469 u31 31),Z2365,Z3618⟩,⟨(R u82 Z901 82),(R u34 Z1719 34),(R Z2724 u55 55),Z3806⟩⟩,⟨⟨⟨Z300,Z3950,Z300,Z300⟩,Z1130,Z2021,Z3149⟩,⟨⟨Z542,Z4027,Z542,Z542⟩,Z1341,Z2241,Z3462⟩,⟨⟨Z714,Z4114,Z714,Z714⟩,Z1503,(R u63 Z2401 63),Z3680⟩,⟨Z936,Z1764,Z2768,Z3841⟩⟩,⟨⟨⟨Z361,(R Z3967 u79 79),Z361,Z361⟩,Z1192,Z2088,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z612,Z4045,Z612,Z612⟩,Z1399,Z2286,Z3536⟩,⟨⟨(R Z749 u31 31),Z4132,(R Z749 u31 31),(R Z749 u31 31)⟩,Z1535,(R (R Z2537 u97 97) u115 115),Z3724⟩,⟨(R u82 Z1000 82),Z1824,(R Z2884 u55 55),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z3913 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1058,(R (R Z1901 u97 97) u103 103),Z2972⟩,⟨⟨(R u65 Z449 65),(R Z3993 u103 103),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1259,(R u34 Z2134 34),Z3323⟩,⟨⟨Z634,Z4069,Z634,Z634⟩,Z1447,Z2333,Z3589⟩,⟨⟨Z797,(R Z4155 u115 115),Z797,Z797⟩,Z1623,Z2654,Z3774⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3933,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1093 18),Z1965,(R (R u124 (R Z3122 u123 123) 124) u128 128)⟩,⟨⟨Z517,Z4012,Z517,Z517⟩,(R u18 Z1297 18),(R Z2196 u59 59),Z3422⟩,⟨⟨(R Z668 u79 79),(R Z4095 u120 120),(R Z668 u79 79),(R Z668 u79 79)⟩,(R u95 Z1474 95),(R Z2377 u112 112),Z3633⟩,⟨(R u82 Z907 82),(R u98 Z1736 98),Z2736,Z3816⟩⟩,⟨⟨⟨Z310,Z3954,Z310,Z310⟩,(R (R Z1151 u31 31) u55 55),Z2034,Z3187⟩,⟨⟨Z554,Z4031,Z554,Z554⟩,Z1355,(R u124 Z2257 124),Z3467⟩,⟨⟨Z720,(R Z4118 u115 115),Z720,Z720⟩,Z1510,Z2450,Z3686⟩,⟨(R Z967 u115 115),Z1769,Z2779,Z3849⟩⟩,⟨⟨⟨Z378,(R (R Z3972 u79 79) u112 112),Z378,Z378⟩,Z1202,Z2096,(R Z3228 u125 125)⟩,⟨⟨Z616,Z4050,Z616,Z616⟩,Z1411,Z2297,Z3542⟩,⟨⟨Z779,(R Z4136 u112 112),Z779,Z779⟩,Z1540,(R u34 (R u18 Z2557 18) 34),Z3735⟩,⟨(R u82 Z1011 82),(R u98 Z1839 98),Z2930,Z3885⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
