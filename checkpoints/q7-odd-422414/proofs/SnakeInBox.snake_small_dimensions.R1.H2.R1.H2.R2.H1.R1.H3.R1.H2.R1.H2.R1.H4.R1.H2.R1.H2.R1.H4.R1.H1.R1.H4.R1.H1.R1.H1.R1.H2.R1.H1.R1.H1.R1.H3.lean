import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2255201 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 614467) (lf 57731273482311) (lf 119856431841296)) (node (lf 113810124955787) (lf 14027432139) (lf 111830139851395719213367378) (lf 12214288438)) (node (lf 10671579275) (lf 981902380739747986) (lf 3260675) (lf 131956428636256)) (node (lf 58827831877675) (lf 104576584825607806998102042) (lf 3178841) (lf 58827831877675))) (node (node (lf 13355786375) (lf 98531217821732469624815622) (lf 16175145191) (lf 123155906297886)) (node (lf 10403111059) (lf 14027448523) (lf 134706416615636) (lf 14630469690)) (node (lf 86441664369572614550798350) (lf 1761367) (lf 3178789) (lf 15436054630)) (node (lf 1433769) (lf 15101305051) (lf 3309923) (lf 1433769))) (node (node (lf 5033517067) (lf 15638012103) (lf 68727060930667) (lf 14362001443)) (node (lf 10671546515) (lf 62128917192721) (lf 8389615675) (lf 1015875)) (node (lf 1466531) (lf 119311441748119) (lf 3309881) (lf 1466531)) (node (lf 100067571941522) (lf 53332555800657) (lf 3482023) (lf 100067571941522))) (node (node (lf 43432789811215) (lf 99740291233316286277107722) (lf 1925295) (lf 1015843)) (node (lf 10134659209) (lf 63227757764691) (lf 1056863) (lf 128657222615126)) (node (lf 100616656707719) (lf 15101272279) (lf 3244363) (lf 100616656707719)) (node (lf 12282380438) (lf 106993846205060452603936802) (lf 3359103) (lf 12282380438)))) (node (node (node (lf 1204363) (lf 1679561) (lf 13208400238713586335814) (lf 128652524994576)) (node (lf 6420178585566483398790) (lf 15906513101) (lf 134706483716307) (lf 119858981978166)) (node (lf 120407194820755) (lf 6241820755) (lf 3449251) (lf 15436914790)) (node (lf 58827831861259) (lf 120960977617098) (lf 3473755) (lf 58827831861259))) (node (node (lf 13355901063) (lf 127008023109831) (lf 16175145129) (lf 128653464518686)) (node (lf 14161240211) (lf 13893165199) (lf 7986798679) (lf 15435874362)) (node (lf 10671571094) (lf 65426915254343) (lf 3326251) (lf 133057014022256)) (node (lf 1384593) (lf 15101305037) (lf 3457383) (lf 1384593))) (node (node (lf 11476787339) (lf 14027399305) (lf 68726792478765) (lf 15033172003)) (node (lf 14429708439) (lf 114912858284177) (lf 8255266907) (lf 13825253454)) (node (lf 1384611) (lf 118761685926038) (lf 3506491) (lf 1384611)) (node (lf 7852171315) (lf 106390194929471084095537232) (lf 3424627) (lf 7852171315))) (node (node (lf 43433863536651) (lf 120410282221707) (lf 1080992568866095278) (lf 11677491246)) (node (lf 14496743572) (lf 63227757748243) (lf 1007679) (lf 123159932829786)) (node (lf 8486285992611741450374) (lf 15101272277) (lf 3440975) (lf 8486285992611741450374)) (node (lf 32439015923739) (lf 1053968771944571042) (lf 3473791) (lf 32439015923739)))) (node (node (node (lf 1105927) (lf 125358554317000) (lf 128108608643271) (lf 10603487262)) (node (lf 114908697043081) (lf 1695823) (lf 134156727894194) (lf 126456051843126)) (node (lf 1810581) (lf 14564368595) (lf 3383707) (lf 16108003440)) (node (lf 1433647) (lf 120410617757850) (lf 3375457) (lf 1433647))) (node (node (lf 11342585993) (lf 1035941177416278150) (lf 67627146567723) (lf 11677319203)) (node (lf 1237015) (lf 53331750412361) (lf 16376463576) (lf 1015866)) (node (lf 53328528793617) (lf 65426781003847) (lf 3457327) (lf 53328528793617)) (node (lf 1466419) (lf 6510338127) (lf 3391851) (lf 1466419))) (node (node (lf 9731940491) (lf 8560262142083443769480) (lf 132507057873101) (lf 15435874339)) (node (lf 100615985488019) (lf 123709085556881) (lf 70926889558125) (lf 131955220676686)) (node (lf 30239724216359) (lf 53332287348821) (lf 3178821) (lf 30239724216359)) (node (lf 65424633258023) (lf 106390194929471083827036192) (lf 3449251) (lf 65424633258023))) (node (node (lf 43433863667727) (lf 1053955576194228362) (lf 1657395039200706664) (lf 123156980039726)) (node (lf 32437673615379) (lf 120410953392339) (lf 14093889000144529768510) (lf 128657491050586)) (node (lf 1384615) (lf 15101272265) (lf 3162451) (lf 1384615)) (node (lf 94905178124557991190806554) (lf 860261) (lf 9663963152) (lf 94905178124557991190806554)))) (node (node (node (lf 2617434119) (lf 56630687948871) (lf 62129454243913) (lf 10603675678)) (node (lf 3422773267) (lf 12322848423588720623630) (lf 68727329415253) (lf 12214829110)) (node (lf 18144022454287) (lf 14832836821) (lf 3440927) (lf 1876092)) (node (lf 1360121175480778766) (lf 68725987057749) (lf 3490145) (lf 1360121175480778766))) (node (node (lf 2885804043) (lf 5973286983) (lf 13355992207901063725098) (lf 475171)) (node (lf 30238650327047) (lf 62128917192781) (lf 16376463576) (lf 15435874371)) (node (lf 417827) (lf 103367511432038939215151126) (lf 3309875) (lf 417827)) (node (lf 63225878470707) (lf 6376087583) (lf 3285391) (lf 63225878470707))) (node (node (lf 1171471) (lf 58829979639883) (lf 1974479) (lf 16107044899)) (node (lf 118208171532423) (lf 8855378520966094717072) (lf 14020102025499227619420) (lf 123159664394326)) (node (lf 56628540137479) (lf 123709622509781) (lf 3293509) (lf 56628540137479)) (node (lf 93696104730989123407855638) (lf 15101264080) (lf 3391869) (lf 93696104730989123407855638))) (node (node (lf 113809185431687) (lf 6241755211) (lf 1990771) (lf 128654538260526)) (node (lf 50031738707987) (lf 133605361377491) (lf 3162371) (lf 15033213024)) (node (lf 15637749897) (lf 50033349713947) (lf 3408215) (lf 15637749897)) (node (lf 4228309039) (lf 1908965) (lf 9664151568) (lf 4228309039))))) (node (node (node (node (lf 1138823) (lf 680003) (lf 57731273482279) (lf 123154966773776)) (node (lf 96217938911367) (lf 14832738507) (lf 111830139851395719213367346) (lf 12214362166)) (node (lf 14698143899) (lf 1089988771796639890) (lf 3293443) (lf 133055940280416)) (node (lf 32438747488267) (lf 121510733439179) (lf 3211609) (lf 32438747488267))) (node (node (lf 10134610055) (lf 118211393167559) (lf 15638257865) (lf 10604027934)) (node (lf 12013723795) (lf 14027448463) (lf 7986896999) (lf 15033172026)) (node (lf 86441664369572614550765582) (lf 48934106587207) (lf 3260709) (lf 131957099724906)) (node (lf 1433745) (lf 14832853205) (lf 3342691) (lf 1433745))) (node (node (lf 9597722763) (lf 13490512009) (lf 62129722712141) (lf 14362632278)) (node (lf 14429642899) (lf 123709085573325) (lf 8255332459) (lf 117661569302606)) (node (lf 1859747) (lf 119311441649815) (lf 3359035) (lf 1859747)) (node (lf 133053122240674) (lf 53332555800609) (lf 3506545) (lf 133053122240674))) (node (node (lf 43433863553039) (lf 120410416455883) (lf 1892559) (lf 1335420)) (node (lf 14563860629) (lf 63228026200147) (lf 1056831) (lf 131955757547606)) (node (lf 127005875314855) (lf 14564384969) (lf 3342667) (lf 127005875314855)) (node (lf 12282282134) (lf 106994141352965631956762658) (lf 3383707) (lf 12282282134)))) (node (node (node (lf 1335435) (lf 1745097) (lf 13208400238713586335782) (lf 131951059927056)) (node (lf 7600842263877932630150) (lf 14027432077) (lf 134706483716275) (lf 123157516910646)) (node (lf 120407194820747) (lf 7852433491) (lf 3482023) (lf 15704342629)) (node (lf 90068884532266470469812234) (lf 990912328639266970) (lf 3490139) (lf 90068884532266470469812234))) (node (node (lf 9731907719) (lf 118211393151111) (lf 15638012073) (lf 131951999451166)) (node (lf 7748434236364146507923) (lf 936862535504150670) (lf 7986798647) (lf 15704342586)) (node (lf 10671571086) (lf 48934106488855) (lf 3359023) (lf 16107143280)) (node (lf 1974441) (lf 1008927827197329612) (lf 3506535) (lf 1974441))) (node (node (lf 13624270987) (lf 15638143177) (lf 68727060930637) (lf 15033720928)) (node (lf 12282159239) (lf 132506252353743) (lf 8255266875) (lf 15369617486)) (node (lf 1876137) (lf 118761685827734) (lf 3522875) (lf 1876137)) (node (lf 7852204085) (lf 106389051217826615441096736) (lf 3506547) (lf 7852204085))) (node (node (lf 25840603750407) (lf 129207314800843) (lf 1974385) (lf 113261375242286)) (node (lf 14496743560) (lf 63228026183699) (lf 974943) (lf 14630559834)) (node (lf 3825541159) (lf 15101272277) (lf 3457359) (lf 3825541159)) (node (lf 11585104751532957909034) (lf 1089997568963535010) (lf 3506559) (lf 11585104751532957909034)))) (node (node (node (lf 1543626759) (lf 1630279) (lf 128108608413863) (lf 10940039198)) (node (lf 936828446616682632) (lf 44535523139655) (lf 134156727763122) (lf 128655075131446)) (node (lf 120956615032972) (lf 14832804051) (lf 3244315) (lf 16241279077)) (node (lf 25841409253391) (lf 1810525) (lf 3408225) (lf 25841409253391))) (node (node (lf 13490069641) (lf 1035945575462789254) (lf 58830516477995) (lf 11678277678)) (node (lf 30238650327059) (lf 62128917192783) (lf 1999080) (lf 13825065027)) (node (lf 1335331) (lf 65426781003799) (lf 3506479) (lf 1335331)) (node (lf 32439284441139) (lf 6510338079) (lf 3441003) (lf 32439284441139))) (node (node (lf 112709673787531) (lf 1663051) (lf 131957302001868) (lf 15436374118)) (node (lf 118208171532435) (lf 132506252353737) (lf 68727329366109) (lf 133054732320846)) (node (lf 56628540153895) (lf 53332287348809) (lf 3195205) (lf 56628540153895)) (node (lf 65424633258007) (lf 123709823844560) (lf 3187075) (lf 65424633258007))) (node (node (lf 87420906365067) (lf 1053962173263995018) (lf 1657395039200706640) (lf 11677769774)) (node (lf 50029859659795) (lf 133605092925651) (lf 8658067569) (lf 131956025983066)) (node (lf 15637749927) (lf 1843417) (lf 3277139) (lf 15637749927)) (node (lf 4228341815) (lf 893029) (lf 10939924496) (lf 4228341815)))) (node (node (node (lf 4765048839) (lf 47834057990151) (lf 62129454243881) (lf 113260301500446)) (node (lf 5570256915) (lf 12322848423588720590862) (lf 68727329415221) (lf 548922)) (node (lf 18144022421519) (lf 16443449557) (lf 3473695) (lf 128658296356966)) (node (lf 11142112669538808283150) (lf 68725987057741) (lf 3514795) (lf 11142112669538808283150))) (node (node (lf 5033287691) (lf 5973352521) (lf 13355992207350703931434) (lf 1335354)) (node (lf 47830836371463) (lf 53331750395921) (lf 8389615731) (lf 15704342595)) (node (lf 811043) (lf 103367511432038939215052822) (lf 3424567) (lf 811043)) (node (lf 63225610002451) (lf 6376054863) (lf 3375473) (lf 63225610002451))) (node (node (lf 25839664226315) (lf 50033081278475) (lf 1974447) (lf 16107462768)) (node (lf 118209782210711) (lf 8855446076609772716176) (lf 14020102025499227553884) (lf 14362124374)) (node (lf 88858040197222780681601030) (lf 14564384981) (lf 3342661) (lf 88858040197222780681601030)) (node (lf 93696104730989123407757334) (lf 123709823844560) (lf 3416479) (lf 93696104730989123407757334))) (node (node (lf 96217938927759) (lf 6241787981) (lf 65428794531939) (lf 131953073193006)) (node (lf 50031738707979) (lf 120410953375891) (lf 3187075) (lf 15369764960)) (node (lf 1400875) (lf 104576584825608357357961290) (lf 3424599) (lf 1400875)) (node (lf 4228309023) (lf 1941733) (lf 9664225296) (lf 4228309023))))) (node (node (node (node (lf 1204359) (lf 811075) (lf 65427989127207) (lf 15369109520)) (node (lf 113810124955783) (lf 13758980237) (lf 111830139851395719213236274) (lf 113261912113206)) (node (lf 14698111123) (lf 1089990970819895442) (lf 3326211) (lf 15033401440)) (node (lf 58827831894059) (lf 121510733439131) (lf 3359067) (lf 58827831894059))) (node (node (lf 13355835527) (lf 113812943986823) (lf 15638257833) (lf 15369224222)) (node (lf 14161207443) (lf 13893198023) (lf 7986896983) (lf 827450)) (node (lf 86441664369572064459407374) (lf 65426915254355) (lf 3309861) (lf 133056611369066)) (node (lf 1974447) (lf 14832853197) (lf 3359079) (lf 1974447))) (node (node (lf 13624254603) (lf 14564335817) (lf 62129722712109) (lf 14630469667)) (node (lf 10671546503) (lf 114912858316945) (lf 8255332443) (lf 119860592590926)) (node (lf 827437) (lf 118211661586583) (lf 3391803) (lf 827437)) (node (lf 133052920774802) (lf 53332555735073) (lf 3539313) (lf 133052920774802))) (node (node (lf 25840603750411) (lf 113813212455051) (lf 1892527) (lf 100067235512366)) (node (lf 10067542152) (lf 63228026216531) (lf 1007735) (lf 133055269191766)) (node (lf 100617059360903) (lf 14564384969) (lf 3359055) (lf 100617059360903)) (node (lf 100617260679318) (lf 106994141370980030466244642) (lf 3408255) (lf 100617260679318)))) (node (node (node (lf 1335443) (lf 1876169) (lf 13208400238713586106406) (lf 133050571571216)) (node (lf 1187857) (lf 15906611405) (lf 134706483585203) (lf 12214640694)) (node (lf 1269909) (lf 6241853525) (lf 3514795) (lf 15705350250)) (node (lf 95668988559498) (lf 120960977617050) (lf 3539291) (lf 95668988559498))) (node (node (lf 11342520455) (lf 127008023044231) (lf 8855486620552901755048) (lf 133051511095326)) (node (lf 1220755) (lf 1712209) (lf 7986667575) (lf 16107044922)) (node (lf 10671538318) (lf 65426915254295) (lf 3408175) (lf 16241361010)) (node (lf 1974417) (lf 6510338139) (lf 3309929) (lf 1974417))) (node (node (lf 13624369291) (lf 14564270217) (lf 68727060930605) (lf 1335397)) (node (lf 14429642887) (lf 123709085573265) (lf 8255135803) (lf 126457662455886)) (node (lf 15302197410) (lf 118211594469526) (lf 3350935) (lf 15302197410)) (node (lf 1499191) (lf 106390194929471084095537184) (lf 3277173) (lf 1499191))) (node (node (lf 43432789794823) (lf 120410416439435) (lf 62129722695761) (lf 117659421818926)) (node (lf 14496727176) (lf 102157552558725185994768402) (lf 974911) (lf 15369715802)) (node (lf 7046766631) (lf 1777877) (lf 3490127) (lf 7046766631)) (node (lf 11585104751532957909018) (lf 1089999767986790562) (lf 3539327) (lf 11585104751532957909018)))) (node (node (node (lf 2617368583) (lf 47834058006599) (lf 1044962122311188646) (lf 95668115193886)) (node (lf 1812127763) (lf 44535523106831) (lf 133605831098546) (lf 131953610063926)) (node (lf 1302559) (lf 16443416787) (lf 3359007) (lf 16242221170)) (node (lf 1360121175480811558) (lf 53332555817037) (lf 3440993) (lf 1360121175480811558))) (node (node (lf 900812294115631238) (lf 1646665) (lf 13355992207901063921738) (lf 12214255651)) (node (lf 47830836371475) (lf 53331750412305) (lf 1999064) (lf 14362001475)) (node (lf 319523) (lf 65426780905495) (lf 3522863) (lf 319523)) (node (lf 63225610018867) (lf 6376087639) (lf 3457387) (lf 63225610018867))) (node (node (lf 13758505101) (lf 50033081294923) (lf 1974507) (lf 15704342563)) (node (lf 118209782145171) (lf 123709085524113) (lf 114852675792889672658419804) (lf 13825441870)) (node (lf 30239724199943) (lf 1549287205854937160) (lf 3227973) (lf 30239724199943)) (node (lf 65424633159703) (lf 15101296856) (lf 3219847) (lf 65424633159703))) (node (node (lf 113809185431691) (lf 1679437) (lf 1657395039200673872) (lf 15369355310)) (node (lf 32437673615371) (lf 118211795902611) (lf 8658067553) (lf 133055537627226)) (node (lf 1384585) (lf 1777865) (lf 3342675) (lf 1384585)) (node (lf 4228341807) (lf 958565) (lf 95667175669776) (lf 4228341807)))) (node (node (node (lf 9597689991) (lf 56630151012359) (lf 13282128667113555558440) (lf 117658348077086)) (node (lf 5570453523) (lf 12322848423038629232654) (lf 13724936101521842143284) (lf 13825065018)) (node (lf 17044242358287) (lf 16443482325) (lf 3490079) (lf 131956831289446)) (node (lf 1433767) (lf 123709890978005) (lf 3539297) (lf 1433767))) (node (node (lf 2885902347) (lf 14027399367) (lf 1062978719843958954) (lf 13825064995)) (node (lf 47832447049751) (lf 62128917192777) (lf 8389615723) (lf 16107044931)) (node (lf 1368227) (lf 103367511432038389123694614) (lf 3522871) (lf 1368227)) (node (lf 92484965266054652776169490) (lf 6376054815) (lf 3408241) (lf 92484965266054652776169490))) (node (node (lf 17043571204103) (lf 58829174300683) (lf 1925351) (lf 16241279011)) (node (lf 118209782145159) (lf 1728595) (lf 1056891) (lf 15369683030)) (node (lf 88859811084653856798556166) (lf 123709622509769) (lf 3211591) (lf 88859811084653856798556166)) (node (lf 93696104730988573316399126) (lf 1859683) (lf 3473789) (lf 93696104730988573316399126))) (node (node (lf 113810124972175) (lf 7315529805) (lf 64329148555347) (lf 133052584837166)) (node (lf 10404369013426299748362) (lf 133605092909203) (lf 3195139) (lf 126458870415456)) (node (lf 32438747504683) (lf 104576584825608357357961242) (lf 3473751) (lf 32438747504683)) (node (lf 4228243487) (lf 2007269) (lf 113259361976336) (lf 4228243487))))) (node (node (node (node (lf 1335431) (lf 11953940565911115726914) (lf 65427854647335) (lf 126453501706256)) (node (lf 113811198828687) (lf 14832771277) (lf 111830139851395168316571698) (lf 117659958689846)) (node (lf 14698111115) (lf 5973385299) (lf 3416479) (lf 15435874405)) (node (lf 58827026554891) (lf 121510733373595) (lf 3391835) (lf 58827026554891))) (node (node (lf 11208417415) (lf 127008023060679) (lf 16175145161) (lf 126454441230366)) (node (lf 12013756563) (lf 13893197967) (lf 7986896951) (lf 1876026)) (node (lf 87421510402190) (lf 48934106587159) (lf 3309863) (lf 15704490090)) (node (lf 16174669969) (lf 15101305045) (lf 3424615) (lf 16174669969))) (node (node (lf 10403045515) (lf 15638077641) (lf 68726792478797) (lf 14631067738)) (node (lf 12282224791) (lf 123709085573321) (lf 8255332411) (lf 123159127523406)) (node (lf 10773348927599370633250) (lf 118761685926086) (lf 3473723) (lf 10773348927599370633250)) (node (lf 3825639475) (lf 53332287299617) (lf 3391859) (lf 3825639475))) (node (node (lf 43432789794827) (lf 129207314784459) (lf 1695919) (lf 11677417518)) (node (lf 118757323341960) (lf 50033618214931) (lf 1007711) (lf 14362312790)) (node (lf 127005875298439) (lf 1777879) (lf 3408207) (lf 127005875298439)) (node (lf 171527639564328) (lf 133606435250403) (lf 3441023) (lf 171527639564328)))) (node (node (node (lf 89070240874630) (lf 1745101) (lf 13208400238163494748198) (lf 9664692240)) (node (lf 9731956873) (lf 8707854109071898132620) (lf 134156727894226) (lf 15369420854)) (node (lf 14832279693) (lf 7852466261) (lf 3547567) (lf 16107044965)) (node (lf 7315234859) (lf 120960977551514) (lf 3318163) (lf 7315234859))) (node (node (lf 13490004103) (lf 963883583378350214) (lf 1925227) (lf 10604216350)) (node (lf 1745045) (lf 53331750412365) (lf 16443580633) (lf 16241279034)) (node (lf 87421510402190) (lf 52232641470535) (lf 3440943) (lf 87421510402190)) (node (lf 131953073651856) (lf 6510338135) (lf 3359083) (lf 131953073651856))) (node (node (lf 7453250302387237781643) (lf 15638012041) (lf 68726792233005) (lf 1876131)) (node (lf 14429905047) (lf 132506252353741) (lf 68727732019293) (lf 128656685744206)) (node (lf 1368103) (lf 1777753) (lf 3547567) (lf 1368103)) (node (lf 30239992635415) (lf 106390194929471084095471648) (lf 3252619) (lf 30239992635415))) (node (node (lf 43433863536647) (lf 129207314768011) (lf 13577380161132188991568) (lf 119858445107246)) (node (lf 1269787) (lf 102158438020455122562727954) (lf 778303) (lf 126458467762266)) (node (lf 7046897705) (lf 15101272265) (lf 3539279) (lf 7046897705)) (node (lf 11585104751532957843482) (lf 827491) (lf 86871082516496) (lf 11585104751532957843482)))) (node (node (node (lf 4764852231) (lf 56630151028807) (lf 1908841) (lf 100066161770526)) (node (lf 5570224147) (lf 12322848423588720623686) (lf 2007157) (lf 133053121708086)) (node (lf 18144022454295) (lf 14295916693) (lf 3408159) (lf 1015909)) (node (lf 1360121175480811534) (lf 68725987057755) (lf 3473761) (lf 1360121175480811534))) (node (node (lf 1812062219) (lf 5436416071) (lf 13355992207901063921706) (lf 12215148598)) (node (lf 47832446984211) (lf 62127843434513) (lf 1900760) (lf 15033172035)) (node (lf 352291) (lf 103367511432038939215151174) (lf 3277107) (lf 352291)) (node (lf 32439284424723) (lf 6376087631) (lf 3539307) (lf 32439284424723))) (node (node (lf 112159850864778) (lf 58829174317131) (lf 1974503) (lf 15704809578)) (node (lf 100615985488007) (lf 8265082710607389065360) (lf 14020102025499227619436) (lf 119861129461846)) (node (lf 56628540203047) (lf 1549291054346960968) (lf 3260741) (lf 56628540203047)) (node (lf 93696104730989123407855654) (lf 15101296848) (lf 3375485) (lf 93696104730989123407855654))) (node (node (lf 87420906365063) (lf 5436448843) (lf 16175145169) (lf 126455514972206)) (node (lf 50031738740763) (lf 133605361361107) (lf 8657969249) (lf 14630748250)) (node (lf 1908905) (lf 1794139) (lf 3359063) (lf 1908905)) (node (lf 4228341791) (lf 1876195) (lf 100065222246416) (lf 4228341791)))) (node (node (node (lf 10134560903) (lf 56630687883271) (lf 13282160193960214593576) (lf 119857371365406)) (node (lf 10403094675) (lf 114912858300615) (lf 16443662549) (lf 14362001466)) (node (lf 86441664369572614550798358) (lf 14832803989) (lf 3522847) (lf 133056342933606)) (node (lf 1433743) (lf 123709890977997) (lf 3162467) (lf 1433743))) (node (node (lf 5033385995) (lf 14564270279) (lf 1941613) (lf 13825761358)) (node (lf 47832446984199) (lf 53331750363153) (lf 8389615707) (lf 16241279043)) (node (lf 1400995) (lf 119311441748167) (lf 3277113) (lf 1400995)) (node (lf 92487031319405306755432466) (lf 6375989279) (lf 3457393) (lf 92487031319405306755432466))) (node (node (lf 25840603766799) (lf 99739700883462732043010058) (lf 1925327) (lf 16241680498)) (node (lf 7896026205551422750854) (lf 50033618231379) (lf 1056887) (lf 126458199326806)) (node (lf 100617059377319) (lf 15101272279) (lf 3162443) (lf 100617059377319)) (node (lf 12282380454) (lf 63229100089443) (lf 3539325) (lf 12282380454))) (node (node (lf 96217938911371) (lf 7315628109) (lf 63228563054643) (lf 11677958190)) (node (lf 10671579283) (lf 133605361344659) (lf 3227907) (lf 128657893703776)) (node (lf 58827026571307) (lf 104576584825608357357895706) (lf 3490135) (lf 58827026571307)) (node (lf 581699) (lf 1892455) (lf 117657408552976) (lf 581699))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa5a397c2f9068d 0x842398c2b30762 0x17c0cb4733848a 0x14562f185148e6b) (w 0x1a8a39bc5d10a5d 0xd94108473981ee 0x14ae2f1852a86cb 0x1cee37780f70d51)) (q (w 0x48c39ec5150b21 0x14442f084f08e7f 0x1d0e2f185908e83 0x13c42c885e30bc1) (w 0x150a3a3c3d10e8b 0xb0430345438bc6 0xb042f747498e3a 0x142c2d4474b8c56))) (q (q (w 0x1cca3a6c40f0b53 0x178c2dd474f8502 0x8423a9c5e10ea3 0x147a3aac2c50592) (w 0x55c0ca47578a1e 0x1d6e29585ba8eb3 0x17b23aec5eb09e1 0x147e28f84f10a1e)) (q (w 0x1d7e29885c10a35 0xd2a3b0c0c50259 0x132c3504763819a 0xebc36b47658992) (w 0xed43744767875a 0x4823b3c7670db2 0xecc30f476981ee 0xee4310476b875a)))) (q (q (q (w 0x65a3b5c76b0dd2 0x185430c876d830a 0x8f4122834a8edf 0x16963a885a48ee3) (w 0xf541eb83110e9d 0x12da3a7c38f071a 0xdc41ec477386ce 0xb2e16583d88eeb)) (q (w 0x4a23bbc0c90259 0x185433687798192 0x31c06486868ef7 0x190c007477d8252) (w 0x1e0603f800e8eff 0x19fa3c1c6650c6e 0x16623c0c6630f02 0x17042b547858b36))) (q (q (w 0x7723c4c5e90f0f 0xdcc25c478b83d2 0xf623c6c3f907fa 0x166c2b6478f85a6) (w 0x14ea3c8c5330adb 0xed430f47938a12 0x1e5e0f986188f2b 0x1e660828107001d)) (q (w 0x16443cdc5e30b09 0x1a8425f86b08f3b 0x152628685488f3f 0x145c3d0c5db0a89) (w 0x15262a4858a8f47 0x1e6631d87990d41 0x175a323c647001d 0x198c00747a58f36))))) (q (q (q (q (w 0x1ea6325800e8f4f 0x13c231dc63b001d 0xd6c1b247ab8bce 0xedc1dd86d686cb) (w 0x191c04086c48f5b 0x1ec628585308f5f 0x1ece3d480810d8d 0x190c3618081001d)) (q (w 0x1b623dac7b3075e 0x1ed43dbc3b10776 0x1b1c04386708f6b 0x1b0c043866c8f73) (w 0x8423dcc7b9075e 0xef436142c38586 0xeec30e47bb8c36 0x1a223ddc7bb077e))) (q (q (w 0x1bb23dec687076a 0x3a3dfc6dd076a 0x15ea327c2110c9e 0x18dc007457b8ba2) (w 0x14c42e085e88f83 0x1f0e0cc853189e2 0x14d23e2c0c701c9 0x176c2ec45358a1e)) (q (w 0x1476286851c8f8f 0xf3a3e4c3670969 0x4aa286c50d0b32 0x190c0a647cb8102) (w 0x154410347cd8dba 0x1c64331814c8f9f 0x1f4603f812a8cc7 0x18823e9c0c10251)))) (q (q (q (w 0x5323eac3bd075e 0x5040f247d78342 0x42409441e5827a 0x1f6e1d783ce8fb3) (w 0x16443eec5e30ac9 0x1f862ed85868fbf 0x1f8e14d87870a35 0x1f9637184210dbd)) (q (w 0x66429dc7370a75 0x12dc0bb814c8e6f 0x1fa614183d68fcf 0x1fae09e814103bd) (w 0x1fb61b9878d0fce 0x1d9435584cd0de1 0x18540fb86668ecb 0x7f40fa86188fdf))) (q (q (w 0x1f5a3f7c7ef0fe3 0x43409447d78fd6 0x18523f5c0c70f8a 0x18723f9c66b077e) (w 0xee436b47958f2a 0xe223cac795077a 0x18cc00747f584da 0x7960f2800e8fef)) (q (w 0x187231fc63f001d 0x1f563ea86d90766 0x1fe637e83b30c4d 0x18b43fdc3df0c51) (w 0x1c0c1ef86fe8ffb 0x1bea3fec7fd0766 0x184a3ffc6250766 0x48a325c64b0766)))))) (q (q (q (q (q (w 0x20060fe81990ebe 0xbd61ad82f50691 0x1b920b4c13d02d1 0x17aa1adc4a90946) (w 0x147c09145eb8b36 0xfe41fe84b28a3f 0x142e28585be9007 0x16fe1fd828908a5)) (q (w 0x11c22d7c5e30b5d 0x17442e448058eb6 0x201e042800e8b93 0x202634481570ddd) (w 0x66a3ecc0d30fb1 0xcbc207453b8a76 0xedc374432f890e 0x174c27c480b8d8e))) (q (q (w 0x51c0008521101b 0x5fe0bf8187101f 0x1a7430c807d0bf1 0x20462ed85c6830f) (w 0x392409c1850335 0x93401a4815811e 0x13ec27c8000849b 0x13ee081812a89f3)) (q (w 0x1ea22dec7c70b79 0x176c29648178212 0x1b4a2a2c5451033 0x1a1240dc7030762) (w 0x1b1240ec68b0762 0x202e40583ad0762 0x13bc27381b903e1 0x20860ab819a903f)))) (q (q (q (w 0x4a2287c50f0a95 0x55c207454b814a 0x50c1fb83ea9047 0x20962a185d687d7) (w 0x1b0a413c1b90d45 0x120a414c6c7075e 0x1d442b2482b892e 0xec41d9861a8ea3)) (q (w 0x1b1c1df8620905b 0x5d4075482d905a 0x1a2c1d98616905f 0x20a63db88289063) (w 0x13843388805032d 0x192c007480589de 0x20ce20b82508c97 0x185240cc8190b8d))) (q (q (w 0x18a241ac6710766 0x16d241bc6ff0766 0x6e40f645b58b82 0x16c62ed85b09073) (w 0x20ee3d483b10c7d 0x65a41ec50f03d5 0x204403475b8eb6 0x1eba31bc637103a)) (q (w 0xa4404287b3075a 0xec436647af9016 0x174c2b848078dfa 0xcba41fc5510ae3) (w 0x141c28485c70b4e 0x139c0cd852d0a5e 0x174c2af432f89de 0x81c12f85510a0f))))) (q (q (q (q (w 0x21404387f684bf 0x157e04287608a13 0xe422e3c44109b5 0x1104239476185f2) (w 0x210e2e885a69083 0x842422c39f0421 0xd7410848478632 0x8ac1a6435d86b2)) (q (w 0x212e18982109093 0x15e21cec39d1089 0x125c25845798bb6 0x213620b84b6908b) (w 0x10e2427c177096d 0xe841c448518b6a 0xb0e16382c290a7 0x1dfa42ac1030251))) (q (q (w 0x78242bc647076a 0x3460688129014e 0x216636583b70dd9 0x144628885d709b5) (w 0x81c000880d0aa1 0x6cc0db880e901b 0x5260a4800e901f 0x2a432383b70c7d)) (q (w 0xd7c1a583490552 0x3240968129008e 0x2176169821090b7 0x1de242fc2470421) (w 0x216e42d88618206 0xd2a431c0730255 0x364096802506be 0xa1c1ea485b90b6)))) (q (q (q (w 0xed4361486587b2 0x215a3d6c7ad0d8a 0x215e3d68081010a 0xb1c1ec823f0555) (w 0x4ac080800e90cf 0x190e42d864310ae 0x117c13982a10fd1 0x4b406286428543)) (q (w 0xb0a321c85b10ae 0xf641ea87e9874e 0x216c3df87ad10d3 0x21b61b582c290d7) (w 0x21ac42d87bf0f5a 0x219c11982aa90d7 0xaaa433c647009a 0x219c00180290542))) (q (q (w 0x4b432183b510d6 0x1eb423188570256 0x6e419742a190b6 0x1640c286f507be) (w 0x29c09686a1092a 0xfa427580a10152 0x1bc436b87bf001a 0x19bc377815708be)) (q (w 0xa8423180d10f7a 0xcbe42d87ad08ce 0x190e20584170965 0xcbe150832f0fa5) (w 0x207a42bc7d30541 0x614372819b0a8a 0x4b434f849500b2 0x3bc05080a9014e))))))) (q (q (q (q (q (q (w 0x19b436f815710ae 0x13bc19783b50dc2 0x1efc22f800d07d2 0xa8423180d10f7a) (w 0x34642d87ad08ce 0xa8609580a10259 0xcbe36e83bb0d95 0x3443dec1090fa5)) (q (w 0x1d3e1d0874e903f 0x40c42d832f01a2 0x9141ea432f81a2 0x5dc0d7485787ae) (w 0xdbc327485b8966 0xf5c1ec8311073e 0xa8c040808510a6 0x207c068832f054e))) (q (q (w 0x19ac1dd866c8547 0x34415184fa865f 0xa8e1fb83e881a3 0xfa636783b10dfd) (w 0xf42117c23f045d 0x166c2e1464f8582 0x214e17c8348903f 0x123a3b1c3650ec5)) (q (w 0x8fc1a44867863a 0x17c2fb486b869a 0xa0c1c6486f8cca 0x176c28b48718722) (w 0x21d616883d690e7 0x17923a2c7450799 0x13c41bd88778fc2 0xeb427a839710f3)))) (q (q (q (w 0x95412d880c90f7 0x10ec0f4848684ab 0xdec288858490fb 0x12f422084348a23) (w 0x3dc0fb811e8b0b 0x161e439858690ff 0x21ce17382df1019 0x103c204841b02b5)) (q (w 0xdc41b582109103 0x2176167885c9107 0x221625f839706fd 0x1e761be879d0799) (w 0x11ba40fc81f0b31 0x12da443c419057a 0x1cc09348898482 0x2236159846e9117))) (q (q (w 0x1022447c17102d1 0x15fa448c5a107ca 0xcec2f5c4f10bd6 0x22562f284f09127) (w 0x1d120b0c16103c5 0x176c2f24897872e 0x135427885db8bb2 0x156e2ad82068bcb)) (q (w 0x2c42ec85790675 0x17662eb84d68af3 0x12d244bc4bf112d 0x12d244cc49f06da) (w 0x1d0c1e4489b86d2 0x166c2bf47438bc2 0x13c42ed84da8aff 0x2f40fd88928bb7))))) (q (q (q (q (w 0x227628785ec9127 0x47a44fc4f103e2 0x153c29e473d8e7a 0x13c40ec85ed0a7b) (w 0xd1c01483488a9f 0x11bc40f83c89143 0x228e29e81dc903f 0x229620b834f096d)) (q (w 0x229e4508231068d 0x12d2454c1770859 0xd7c1e948ab86be 0x7840138168915b) (w 0xdcc25a48af83be 0x22ce42184089163 0x185245ac3150969 0x47a45bc5f50262))) (q (q (w 0xa241e948b9817a 0x1d4c2784289851a 0x167c2e985508ea7 0x125c25a4551840e) (w 0x12da2e9c4d50b3f 0x155410348bb884a 0x11bc2de84d48aab 0x117c1b388a6917b)) (q (w 0x18cc061800e917f 0x99c1d283889183 0xd3c3f348c38cde 0x17842f185910792) (w 0x18cc1cb84bf09e2 0x13cc33f46338cea 0x164058812c8fcf 0x15dc14d833b118b)))) (q (q (q (w 0x18542c885e30aca 0x86415988930792 0x19ec1a7845f0cd6 0xebc33286770952) (w 0x22a425b48c78cda 0x12fc1cb8675118e 0x22a633a82111186 0xa1c463c37307b1)) (q (w 0x232e1b983d49193 0x22a433882111192 0x19ec3f388bf0cea 0x99c1cf83889153) (w 0x19fa466c66f1193 0x5420748a99152 0x168429383e51102 0xd4410385590b1e))) (q (q (w 0x15ac1e4829b06a6 0x17442e085910b4e 0x17842f385e90bc6 0x12a433986310cd2) (w 0x15ae1598219075e 0x140c20c858f1121 0xb9c009800110e6 0xa6c19b833b04b6)) (q (w 0x16ac2b285770e62 0x16642c8859b0bc6 0x8641d784a90792 0x5cc216425b8566) (w 0x31c0f184b702e7 0x13c43f7825b069e 0x19a422f866b0ad6 0x11e433a86730c62)))))) (q (q (q (q (q (w 0x19ec3f38275085e 0xebc0e686770952 0x230c25f83970cda 0x22a445f86750422) (w 0x13642bc81e284b7 0x216c0d7849702e2 0xf541eb834f05a2 0x12a433d87e70752)) (q (w 0xe4c46545658cee 0x22a410885650ad7 0x117c3358219065e 0x19b433a825b0ce2) (w 0x233425f8677117e 0x19d4108825b0ce2 0x125c259425b8cfe 0x5cc0f1432f89aa))) (q (q (w 0x159607b837e82e7 0x81a2bbc2ad07b5 0x99c1c445598ab2 0x16661ee848e8af3) (w 0x1024207816d083d 0x96e22a825a883f 0xf3a2d3c74309e1 0x170603082990fbe)) (q (w 0x81a2e8c1ad0be9 0x4c42e845e1907e 0x162e2cd858a8ba3 0x13c212dc89904b5) (w 0x2f40ec459b913a 0x179e0f986668bc7 0xdf22cdc59b03d9 0x1cc23a1c4f110ee)))) (q (q (q (w 0x117412d47e78432 0x1e263c484f084b7 0x48241fc12f0c29 0xd7c1ea487780c2) (w 0x1843f181209103 0xa8e0a182a28fc7 0x12820e2c1410389 0x50c1f644a187fa)) (q (w 0x4fe09f818c87db 0x7020c6c1410385 0xfe421641c18282 0xfee1fd84528387) (w 0x1422216c7af0ed5 0x7fc11044538102 0x98610082608443 0x10720c5c1370315))) (q (q (w 0xfd424e441d87e2 0x6fe09c81be893b 0x56a0dec1390379 0x80c177415b826a) (w 0xbb610182ec85df 0xf8a0aec13502b9 0x4ec1f043e38276 0xf9609d83e487c3)) (q (w 0x1f52284c7b90fa9 0x30c17a47af8f6a 0x18de31b883085eb 0x5823dac3b910fd) (w 0xeb444241618196 0x193e27b864e8f73 0x21ea418c1fb1171 0xe9c1ea487b897e))))) (q (q (q (q (w 0x1dbe3f7876e90ff 0x9520bfc13702fd 0x12fc28842558402 0x22161d688968a23) (w 0x207a439c20310e5 0xeb43ce481f89ee 0x224625688928f3b 0x23f1c3bf0fc5)) (q (w 0x141400045038a06 0x13f627e80008a0b 0x227fc4ff0001 0x14840a340018a02) (w 0x148629181468a03 0x81a0a3c525028d 0x155c10345238aa6 0x14962f684f0840f))) (q (q (w 0x13f2278c5e909e1 0x175429144fd8baa 0x13fe2e784fe8a47 0x22a9c5cf0aa9) (w 0x16e429040018b72 0x81e2dc82068a43 0x1562281c58f0a05 0x153429445558b1e)) (q (w 0x14162a685048a53 0x3a09ec13d001d 0x4cc00741438286 0x5060a0800e8267) (w 0x3a2a6c64d001d 0x194c00745578c26 0x163e32f800e8ab3 0x3a2dcc65b001d)))) (q (q (q (w 0x17cc00745cf8cae 0x1e003814c801f 0x532005c00b0299 0x8141f1400d801a) (w 0xf8610283e0829b 0x5321f1c20507c9 0xfbc1f0414d87de 0xf8e1f783e287c3)) (q (w 0x14221f2c3f707d9 0xef441843ed8f6e 0x175627a88848a13 0xf622f4c3bd1121) (w 0x226c10845ed86be 0x19d4108849f0cea 0x184e41284d68be7 0x193600580070281))) (q (q (w 0x17ce1b988650be5 0x11ca329c2130555 0xea41eb46578ea6 0x14e628185388cb7) (w 0x125232fc31310cd 0x4aa3dbc491062a 0x13c2418c05901de 0x19e433d85850b6a)) (q (w 0x22161b583d490cf 0x40409580430225 0x21fe1b5887e9123 0xc022ccc2dd0b31) (w 0xf7424a4893814a 0x53428285a2912f 0x21d61d488749133 0x1fda44dc5050ae9)))))))) (q (q (q (q (q (q (q (w 0x2276005800d000e 0x225e0d882dd112d 0x19e433d84410bb5 0x22a622086568bb7) (w 0x77a044c0470111 0x216c0d7848d02e2 0xbe4140838890b7 0xd3245cc39f115a)) (q (w 0x115c33d48bf845a 0x1d7428e811e9187 0x110412c8510919b 0x233e1d382108a23) (w 0x161c1be48d18cea 0x11bc3a8829691a7 0x2356058834a8ea3 0x235e10d821504a9))) (q (q (w 0x4b246cc5550b59 0x1343fb48db80ee 0x22841c4838d0142 0x237e17888dd8692) (w 0x1fda470c0b10251 0x1202471c10b0212 0x108425b48e58b3e 0xda446883d491cf)) (q (w 0x11ba468c6750422 0x110423747538ea6 0x23ae129838891d3 0x15b419e829705ba) (w 0x23b63d5875d0af6 0x22f2477c2dd0691 0x941a648f1892e 0x8862ae822091e7)))) (q (q (q (w 0x21e22aec6751139 0xa4c1e4487984b2 0x1f843c2833706f6 0x1eac44a875d0af6) (w 0x23d6036880c913b 0x22722d3c2b30b4d 0x3241a448f785ca 0x23ee0bc80ea91f3)) (q (w 0x23f610982dd068d 0xd2c1a380a50609 0x24061f0848291ff 0x13e41bf80370539) (w 0xcec207801904aa 0x15543e785a107c6 0x15b43c283c9055e 0x1d742bd88430fc2))) (q (q (w 0xb7c17387ab112a 0xb9e33b8219113a 0x86c19d80130539 0x10ec10c814c9207) (w 0x26c44c4905853a 0xdec21a8037002e 0x16bc14b829906fe 0xf242c887dd0f36)) (q (w 0x9e414b489984b2 0x4c282427b84f6 0x4e14d82970076 0xcdc19d809705dd) (w 0xbbc0098574920f 0x25e19b833b012e 0xbb22f0c5e1120d 0x24262418481013a))))) (q (q (q (q (w 0xe3c17d81070fed 0xec130490b8712 0x24a486c29b052e 0x334460490f850a) (w 0x22fe06e88be9183 0x9fe13f82790869 0x1d8246ec2f911b9 0xe3a488c26f020e)) (q (w 0x8c3fb491384de 0x245e24b8490922b 0xd2a48cc0671019 0x2a4181491b845a) (w 0x99c464891d871e 0xf5a464c20f073e 0x86419b491f90ba 0x248e10c833a9243))) (q (q (w 0xf52492c11101d9 0x23421acc91f06b2 0xf4c493c2d3059e 0x82c11e88fe9253) (w 0x23be05888ee9257 0x248a496c253071d 0xf7448b49238162 0x234e469811e922f)) (q (w 0xa6a3edc7850fb5 0x19dc10c88ed118a 0xacc278878708ba 0x185433884550cf6) (w 0x1d72462c67d094a 0x115433d82b30fb6 0xe8c10847db894a 0xf1c19d492f874a)))) (q (q (q (w 0x4a402c80b10536 0x15ec3c381030256 0x19dc10c87ab09e2 0x1f6c252861508ba) (w 0x19c4462867d0726 0x231606c891a8fb7 0xe3c094826f1181 0x238a498c6150206)) (q (w 0x238a45fc385117e 0xd3c3bd83851142 0x117433b84a30b4e 0x24c41c984550cf6) (w 0x19c433e87db0cda 0x141c3e743858c2a 0x9e4471c90d0fb7 0xacc3f383530432))) (q (q (w 0x14343ae4931861a 0xe161c2866e8a1b 0x10d246cc8d90839 0x3043fb44d389a6) (w 0x4a4095802300e6 0x24ce08182b50bea 0x16414d82190ef5 0x245249ac1030256)) (q (w 0xe3c09580a50096 0x18540818855071a 0xacc46149158cde 0x24e622b85da926f) (w 0x19b433288bf0ef5 0x185449c84a5094e 0xf3a45fc67f0726 0x128c3ae87851266)))))) (q (q (q (q (q (w 0x1dec49181289267 0xf1e30a83c70206 0x15ec3c38933126a 0x19dc25187ab09e2) (w 0x24541c98615117e 0x19bc338867d070a 0x22fe25d867e870b 0x23921c2c67d070a)) (q (w 0x2d419e48e585ba 0xabc48c491585d2 0xa5c14e82e10562 0x8644818915066e) (w 0xf4449883ce9233 0x864476829b0236 0x1e142788787085e 0xf2208dc2b30eba))) (q (q (w 0x11d2476c39906a2 0xdb410849238a16 0x115433d436d86ea 0x19a4339811b1267) (w 0x105c23a411b8cde 0x128c278850b096e 0x115433d82b30cfa 0x19c408d866d06ce)) (q (w 0x117433b84a3070a 0x19c47a411b8cfa 0x245448c829d06a2 0xabc15884a30432) (w 0xc64143873280cf 0x23d621384b68e67 0x24bc48cc423096d 0xd9c33649358cea)))) (q (q (q (w 0x169c49dc4a51273 0xe4c33e8935069e 0x24f633884550cf6 0xe8c49fc4a10969) (w 0x19dc25185a7069e 0x19f422a867b127a 0x19bc08d83930ce2 0x247648e83888237)) (q (w 0x1d042dd884d08dd 0xd2c20981e2927b 0x129c33280cf096e 0xacc49e84a50cda) (w 0x104e33e88e70cf6 0xbec49ec1050719 0x242e48582690fee 0x239c33d84410825))) (q (q (w 0x129432b44138cfe 0x110415983670cda 0x19f420984570cf6 0x242a209c67f0cf2) (w 0xd2c10888c10006 0x84c10c866d11be 0x23d425b84170812 0x1eac42183df0cea)) (q (w 0x19c420986770946 0x2102460c6790cfa 0x16ec33d88df8566 0x242e33c84a30e82) (w 0x86414984d31211 0x16b42b88293883e 0xabc1cc85550f9e 0xf7c1e887450562))))) (q (q (q (q (w 0x172442187410b22 0x128c44a85b10f56 0x11ac460834f0ba2 0x19fc20986771216) (w 0x19bc33e86690ce6 0x46c33c83850ce2 0x15b403382968827 0x1022033c2190afe)) (q (w 0x24ec3a044d3909a 0x140c29348c18b22 0x9740b6801902b6 0x103c48a85e90676) (w 0x19cc10c80670812 0xf7c25186310cd2 0x16b420f40198afe 0x95c1a983510aaa))) (q (q (w 0x19cc10c80670032 0xf7c25186310cd2 0x242c47a892e8033 0x19f433a89350cee) (w 0x23041e440678cfe 0x56e1a78393126e 0x169c42180191271 0x19dc251875d0f56)) (q (w 0x19f4033834f02b6 0x46c20983930cf2 0x661c286710cde 0x19ea033c8bf0cf9) (w 0x46e20b842708de 0x84200cc0670031 0x11741f5406786ea 0xe1622e867682b7)))) (q (q (q (w 0x91c25b44138946 0xe841ea8018883f 0x120245fc0190cde 0x22fa460c7ab0b92) (w 0x18ca00cc01906e6 0x19fc22a867b0566 0x19f420980190ce2 0xd1c10987308827)) (q (w 0x1212319c2dd06f2 0x10a425b459f8b3e 0x23441d48928917f 0x2342485c41311ea) (w 0x11d248ac20b041e 0x2342494c3930aee 0x104c48c893590ca 0x250e15683d89283))) (q (q (w 0xa6c02c811d107d 0xcf405880ef1286 0xdf44a086770432 0x15b42bf858b1252) (w 0x105c3a0875d0b76 0x131448584b70cf6 0x19f417284a50826 0x90449a483f8032)) (q (w 0x12dc00c837711fe 0x104c41f866d122a 0x110423e88bc8827 0x96433d88670566) (w 0x64262839710f2 0x203241fc6790cfa 0x87410b803d088e 0xf7c204843b086a))))))) (q (q (q (q (q (q (w 0x1ee441f84210cee 0xbac2c588430b62 0x1d743d5889505c6 0x18c4334867310f2) (w 0x19e412c867d098a 0x111e20b8019072e 0x16ec23d85af0b09 0xacc220846f117a)) (q (w 0x128c33b84210cf6 0x19f42628417088e 0x641cb867904b2 0x104c338867f096e) (w 0xdfc319837a888f 0x15de1c9857688f7 0x15dc43c847d09a9 0x219c2dd85d708de))) (q (q (w 0x96433e84c50e82 0x19ec22084470032 0x1d4223ec4130cf2 0x23fc4568213055a) (w 0x11f4252866d0752 0x105c210867b0882 0x19f448c84b711a2 0x104c33c825906ee)) (q (w 0x19fc22389150032 0x86447f866c88fb 0x1eac42184d30426 0x11f433b84a307be) (w 0x19e433e84c506ee 0x111c48a80190826 0x131447b89388827 0xe5c209834f0cfa)))) (q (q (q (w 0x104c33e893b0032 0x248200cc6710cfe 0x13142f584a305ca 0xdcc00c4447894a) (w 0x11540b940198826 0x12ac33686650682 0x19d422e86770952 0xe120b9c24b04b6)) (q (w 0x12ca125c66d0952 0x96c1a081e1091a 0x19b4255866506c6 0x5cc22e86770952) (w 0x248c2c441738032 0x96c1208346870b 0x199c07b877a8827 0xb741c2837d01de))) (q (q (w 0x115433d82b30826 0xe5c0b984e50642 0xe1600c84170cfe 0x19dc1c284a90cd9) (w 0xe160b984b708ba 0x12dc12582f90825 0x19c40b983850cde 0x110440f41738032)) (q (w 0x110444c424b8566 0xd3c46183970566 0x18c423c84e50cf2 0x12a433b80190cd2) (w 0x5cc33f83670cda 0xcc41bd43858ce2 0x16443ee879b0e62 0xcc615984e50792))))) (q (q (q (q (w 0x16ec3ee879b08f5 0x964159844108de 0x3740b44413872e 0x229c24681e103be) (w 0x19dc2558665096a 0x19ec2108429084e 0x139400c82910826 0x19fc25b84170cf2)) (q (w 0xcc4194875081bb 0x108433d82b30882 0x19dc1cb8259082e 0x37433684b70952) (w 0x19c41c286790cfe 0x92c33d40dd82e6 0xcba125c4170842 0x11041e485930f8e))) (q (q (w 0x1394461834f0566 0x12a433b867f0496 0x19e41a783670cda 0x1612125c67102e6) (w 0x12bc24783dd11d6 0x8542a8814c865f 0xcc622087510b0a 0x1fdc065816703c5)) (q (w 0x94c1c78107070b 0x16bc19782ff0662 0x19cc20b846f0b76 0xe6c1cc84790cd2) (w 0x12a433b84ad0cca 0x92c1c983670cda 0xacc00c80dd0cde 0x5cc33c84410ce2)))) (q (q (q (w 0x41c0828384865f 0x19dc2568665071a 0xe4c1b3866d0952 0xcc606e866f0496) (w 0x41c1c7826900cd 0x12340ef81670fee 0xcc418882ff0966 0x19dc25686650cea)) (q (w 0xe4c1b3866d0952 0x6406e866f0496 0x12a433b88c3065e 0x19e33f83670cda) (w 0x19ec247844111e1 0x229c49b84210822 0x19e414884170482 0x12dc1a383930cfe))) (q (q (w 0x92e27288dd05f2 0x12dc33b84250ab9 0x64125866d0952 0x5cc06e866f00ce) (w 0x8d417340678ce2 0x19cc217825b08ba 0x6423c86310cd2 0xd3c338889d05ba)) (q (w 0x168448240dd80ce 0x21cc2aa803d006e 0x240c3dc82b1055e 0x15fc2c585b10792) (w 0x1d7444a85910ada 0x37433c82590e82 0xd9c336889d05be 0x19a433984bf072e)))))) (q (q (q (q (q (w 0x19c400c84790c62 0x23a206ec34f00ce 0xe6404b41738566 0x1d742d3856d0afe) (w 0x96a125c2b30432 0x221c3ed425b86ea 0x23b413c84cf121a 0x142c2ca87e70792)) (q (w 0xcdc2be857b0f0e 0xacc125825b05ba 0x11e431886690ce6 0x3741a780670ce2) (w 0x117433b8219085e 0x24cc1b3866d0032 0x1d042dd88de84b7 0x115c33b42df897a))) (q (q (w 0x25e476809685cf 0x19c43a285d1078d 0xcbe033875d0afe 0xabc19783990bc1) (w 0xb9c10c80970562 0x15b42bf82df0cf6 0x12f43a0875d0b22 0xd9c336825b0cf2)) (q (w 0x19cc33f80dd0cde 0x6423c86310cd2 0x25e1a780670ce2 0x125c26c40dd896a) (w 0xe5c06ec0dd04b7 0x19c3a085d70ce2 0x12da16fc67f097e 0x37433f42e7812e)))) (q (q (q (w 0x37603387410bae 0x117433b89310495 0x19a433981730cf2 0x19fc33884790c62) (w 0x1d742b687410b76 0xe4c46e866d00ce 0x6416f866f01ba 0x1572033c417012e)) (q (w 0xb9c033867b0852 0x19fc260866680cf 0x91c3ba406780ce 0x12dc00c80670be6) (w 0x19c00c85f306de 0x6422f866a8033 0x25e03e812a80cf 0x45c07781290c29))) (q (q (w 0x162c19c837d0162 0xb942ea875d0afe 0xd3c1b3866d094a 0x11642ed40dd8976) (w 0x97a0b9c0190cd6 0x10dc24c824b8082 0xaf415c886709aa 0x19dc33d83df0882)) (q (w 0x16c41e4846308b2 0x1d0444a85910bae 0x3741b3866d094a 0x6433586690ce6) (w 0x19e433e84bb069e 0x376338867f00ce 0x34c12fc0ff0251 0x1e403a87f68573))))) (q (q (q (q (w 0x121c0e4849c85bf 0x23c07542e78902 0x33c1a5408f835e 0x19b433b86650452) (w 0x19ac25284a3094e 0x118c33542298032 0x11042e9432f8032 0x19e426187410bae)) (q (w 0x8a422c867f0cf6 0x19f400c866b08be 0x24bc1c740dd81ba 0xcc605e81228453) (w 0x12f42c987c709b5 0xe1633f86790882 0x3ac115803102d1 0xd9c067834b03c6))) (q (q (w 0x199425585da82d3 0x19ac231867702d2 0xf1e33c84bd0032 0x118c33b84a902e5) (w 0xb042fa83c70cda 0x19e425e83850792 0x64335867f00ce 0xd220b9c67b0ce2)) (q (w 0x19b40b480cf10b6 0xd3c25584a90cca 0x12f42ed43858cee 0xcbc1c280670cf2) (w 0x37400c866b0cfe 0x64335845902e6 0x5ce17e834881bb 0xe1600c84590cd5)))) (q (q (q (w 0x212a1e3c5870249 0x14dc0de44138506 0x10860d88490837b 0x142c21b88870495) (w 0x225427888670b62 0x19a433984a307be 0x19ec22084bb0032 0x118c33b424b8cf2)) (q (w 0x19ac033824b084f 0xe5c1cd83990032 0x19fc33e867101ba 0x62421d424b870a) (w 0x11be1318364870b 0x19d446e82f90712 0x92c00c866b0726 0x37433f83970cde))) (q (q (w 0xbfc49e447b8ce2 0x219c200847088fb 0x241c10982ab04a6 0x17d43e782df0ae2) (w 0x19ec220864f057a 0xe6c1cc86690ce6 0x64335847d08f2 0x1d742bf85bb0726)) (q (w 0x1d042c883d1055a 0x92c0338679097a 0x19fc06e83970cde 0x19b419786770952) (w 0x19ac22c867108f6 0x12a421340678032 0x12da197c0190cd6 0x1d0422085bb0236))))))))) (q (q (q (q (q (q (q (q (w 0x116410884bd0cf6 0x9ac13182f70cf2 0x19fc33a838f071a 0x7ba08dc0190cd6) (w 0x2d409085050072 0x2254466851d0f42 0x185400884c10eba 0x41c08186670fee)) (q (w 0x156c197811b01de 0x19c1a783c106a6 0x92c23d866d08fa 0xe5c1cc839b0cde) (w 0x18c433486730cfe 0xe606e83930ce2 0x172a033c3110609 0x13ec30a411b8afe))) (q (q (w 0xb7c22988b6865f 0xcbe098832e85bf 0x12ac33681690cc9 0x110432b86770952) (w 0x12f423184590cf6 0xcbc2fa845f0cf2 0x19bc125847d05be 0x64335867f072e)) (q (w 0x37401c83c50726 0xb9419c40398ce2 0x245416183d681bb 0x19d400c866b0072) (w 0xb0c44183d882d3 0x6433589150497 0xe40b483a90cea 0xe60d881de8033)))) (q (q (q (w 0x5a633884f50cfd 0xf6433a865b1105 0x5a4493801902d2 0x6433f84f30cf6) (w 0x5a628781ee8033 0xb7e259831b0941 0x7cc33280c703c5 0x15740b887ef0cce)) (q (w 0x1f4096431b8032 0xa161428056865f 0x1f021e0c0c70251 0x1a021e2c10101fe) (w 0x12f42e344018982 0x3c407a8504884f 0x1236266856488f7 0x1f0224ec3a9119d))) (q (q (w 0x12be347800d0016 0x12ba269c68f06d9 0x41c1c544af800e 0x154618883008a6f) (w 0x15961c780a90711 0x224a2bbc1050715 0x1a3c25745958622 0x1e403a87c0895f)) (q (w 0x4b4012834a8b8f 0x16662cc85848b97 0x37202bc0570225 0x130435140dd894a) (w 0x176e023864a8ba3 0x20b43ea87ff08dd 0x24bc1c4446f8ed6 0x1dac10882f10bc3))))) (q (q (q (q (w 0xd1a2f5c7ff0faa 0x20b42f5829f08de 0x1f543ff821105e2 0xd941a3429f8ed6) (w 0xb14164829e88df 0x284325429f905a 0x17ce18e84b48bd7 0xaaa2fac3890ed5)) (q (w 0x18c611588490046 0x1dac3ff892f0be9 0x1d42f583908beb 0x17d4111834d0556) (w 0x1dac41687d50c62 0x105c45945eb853e 0x110421b84b70b66 0x41c027817b0c5e))) (q (q (w 0x84441b87fd00a6 0x84c111833f08be 0x139c27580750556 0x20b423187f90ffe) (w 0xbe4178862b053e 0x13e3ea876b0bd6 0x14e11580790555 0x1f543b582fb0bd5)) (q (w 0x192c22c804e80f3 0x20b43ea805300f2 0xa94416404f853e 0xbec2374053809e) (w 0xa7e3b1864a80f3 0x98c3ea87ff00f2 0x13c416876b04da 0x11bc3ea404f80a6)))) (q (q (q (w 0x18c404440538ffe 0xe241c887330556 0x98c03cc34708ce 0x20b43ea87ff00a6) (w 0x1daa027c04f0ed6 0x20b4115864b0aee 0x1ffc49787d5009e 0x1f5402782230ed6)) (q (w 0x1ffc4974053905a 0x20b402782230ed6 0x1dac02985370faa 0x84417a864a80a7) (w 0x88c029826304da 0x1f543ff804f0456 0x24fa027c76b105a 0x1dac17c82f106ce))) (q (q (w 0x24fa027c04f0faa 0x117c4164053867e 0xbd6111892e8113 0xe3a19fc43f08e5) (w 0xa942f04577820e 0x1f543ff834d0446 0x11ba2d9c82d0ed6 0x1ffc4388391054a)) (q (w 0xa96416876b0faa 0xaac31880750c95 0x1ffc1a1873300f2 0x16cc050882d0faa) (w 0x1e6152876b070e 0x1ffc03c82f5068d 0x1e6416876b0faa 0x1e43fa80cd0c95)))))) (q (q (q (q (q (w 0x1f542d982a50142 0x1f5203cc76b105a 0x41c32542a586ce 0xe1e29a819685eb) (w 0x11be42081850eb5 0x65c29687a103dd 0x16ce27384ef030a 0x176e15580230bb5)) (q (w 0x20b4111834b083e 0x1f543b5807905f6 0x20b41a285da883f 0x1f543b5807905f6) (w 0xd2c11582f48bb7 0x20b41c782fb0bb6 0x1dac3ea8079054a 0x17c2d986a28457))) (q (q (w 0x84411582c50c06 0x20d441b80ef083e 0x1ffc233845f071e 0xbc402783b3105a) (w 0xa943b587d500f2 0x88c17d829e8457 0x1e417882630422 0x8ac13687d50ffe)) (q (w 0x1a8a115c82d0ed6 0x117c37f429f830a 0x20dc14f8804854b 0x20d402783b30112) (w 0x105c3b9429f80b2 0x1c14220829f058b 0xecc3ea8089106e 0x11643804089809e)))) (q (q (q (w 0x13c1d9882d0112 0x13c02982aa809f 0xe0c41682f905e2 0x1f543b580790456) (w 0x12da027c82d08ce 0xa1c10882470e66 0x1f5403c82f10456 0x13e02787ff0ed6)) (q (w 0xfb441d87d91015 0x64403f8083010e 0x4240974053809e 0x40c405407981a6) (w 0x3240974087809e 0x13c4148053010e 0x19e033834a80a7 0x4aa043c0a30281))) (q (q (w 0x70424a40898216 0x364085883a8457 0x13c03c812d0256 0x8c203cc8291016) (w 0x8fe1a68349047e 0x8aa14fc2f90929 0x119c02942f585f2 0x364069864680a7)) (q (w 0x13c040842d04be 0x13c3bb87671016 0x404095425f8ece 0x34c3d987a90707) (w 0x202c148876701b2 0x97e12f83ad009e 0x10b405482a90699 0x202c12f812d0252))))) (q (q (q (q (w 0x4b212fc04f0ece 0x42c40b42a981b2 0x55c22e86fc8767 0x19c4277852b0332) (w 0xadc19f43ed80a6 0x11541f58701087a 0xfb42dd84e108ba 0xcfe41487610d8e)) (q (w 0x6140cb854503d5 0x13bc19f83e907d7 0x209c029867109ce 0x1a8c41487611036) (w 0x12c02480730c06 0x207406c80d31076 0x164414812901b6 0x40c12f804f00f2))) (q (q (w 0xeca03cc04f04be 0x4b412f812b018a 0xa9c1c8433f809e 0x1ea41d98129014a) (w 0x1e419f8081010a 0x6ba03cc25f009e 0x20403e84590292 0xfaa03ec1290046)) (q (w 0x14c33584e709de 0x77219fc0790762 0x117440381570e6e 0x1a740dc833f07d2) (w 0x18dc03e866b1036 0x2943d7876101b6 0x14c27584ef0722 0x97c02c80790762)))) (q (q (q (w 0x13c09480230162 0x1b0c069883a80a7 0x8c02982a70096 0xec41d7804f0252) (w 0x40c12f405380f2 0x211a029c04f00a6 0xd24435838d10e2 0xa9e0dc863a80fb)) (q (w 0xcfe029812d009d 0x2243bf80c5009d 0x1e41d7825f009e 0x84203cc33f00a6) (w 0x32403c43b3844e 0x4aa03cc04f067e 0x13c02980790212 0x6e4242404f84be))) (q (q (w 0x1e6408848480a7 0x75a12fc5350329 0x18c0cc41d78372 0x7ac0a78038867f) (w 0xe629a850f032a 0x78c0ef80d7010d 0xfa6189830281af 0x7aa1f5c1570df9)) (q (w 0xf5a1f6c1f30366 0x10b61ea841f90da 0x2041c144e1809e 0x18c03885ee89cf) (w 0x186c02f85fc89d7 0x1fcc00c44eb89d6 0x151615b84748a57 0x1a2a2d9c0710a3d))))))) (q (q (q (q (q (q (w 0x12b419c43eb87d6 0xacc14c45db817a 0x17ae27b888c8bc3 0x163a2fac83d0a49) (w 0x18c638a800b000e 0x1932319c1a1000d 0x1c31d46378342 0x4b2325c6a70016)) (q (w 0x185a327c0c50106 0x7e42f346578f2e 0x7ec0fb86808bcf 0x192e006864a8cb7) (w 0x155a32bc65b0cad 0x3431280070016 0xb0436846258c4a 0x168c0a6465b856a))) (q (q (w 0x19ae12c82968ccf 0x19be1c8887104e1 0x36c039807703c9 0x115422b82a283cb) (w 0x19ce10c86848ce3 0x39233ac3df0d21 0x152c337467782ea 0x1104314454b8012)) (q (w 0xb4416a82108cdf 0x15de137857685a3 0x121a33cc2b3079d 0x9641bf467b8b92) (w 0x23fc002823086ff 0x11043a94737860a 0x61421b475189e6 0x1d6e1cb861e8ea7)))) (q (q (q (w 0x13c23b1c7910331 0x130431747678982 0x118c0e1476b8c32 0x1d34278477b88b2) (w 0x229a3a6c4c307be 0x712120c3470482 0x7160f181df0146 0x1e3a3c8c1a10c49)) (q (w 0x18923cbc2091106 0x117431347af8356 0x1ee644483468f67 0x13c41e484cf08e5) (w 0x1f743c385910b76 0x1040cb47d589ee 0x141c27882610f62 0xf243e78397099e))) (q (q (w 0x158a267c20111da 0x104130818b0a52 0x1d040cb84bf0982 0x133c2ce85910a6a) (w 0x11cc1f8844b089a 0x62a226c4f708ea 0x158c2a98529028a 0x1041cd82610ac2)) (q (w 0x12fc26088ed0792 0x14d43a08785032e 0x11342e285bb0b86 0xa6414d8201042a) (w 0xacc27b83b10faa 0x7fc10a88d88083 0x6ac257414587e2 0x1a5415986848317))))) (q (q (q (q (w 0x133e0d484ae889b 0x1a12283c35d07b1 0x3143e0452980e2 0x34402745538182) (w 0x15861a0859481a3 0xa12250c31d0941 0x31c2a94285808a 0x12361dc848c8aa7)) (q (w 0x19322cac4f31081 0x13041f645c3801a 0x109e279842687db 0x3722edc3bd0bb5) (w 0x31446d40dd876a 0x19361df8876876b 0x24aa3eac3af11d9 0xee43b447db848a))) (q (q (w 0x1da6027831a8773 0x19e2198c3bd0661 0x132c3a943bd89ee 0x1d4e1b187b88cf3) (w 0x152a223c3b7088d 0x8640a2454b8212 0x169e27b85a6828b 0x21f23dcc4c910f1)) (q (w 0x7d401c47f3898e 0x1fd627b88868073 0xee23eac4f50fa9 0x7ec19843b983ee) (w 0x17861d885e08663 0x169a1dec3b10779 0xedc3dc43b18762 0x1d4625e87508b4f)))) (q (q (q (w 0x11ba3a6c4a30e99 0x18c14d446f89e6 0xebe1d78219056a 0x23ca325c6a70c95) (w 0x68425747b98046 0x7ce0f981f50cca 0x102a3fbc3930719 0xad430747f987be)) (q (w 0x86420647fd8daa 0x1b5410c87208fff 0x164c3e38426900b 0x201e005813c8b27) (w 0x15762ae81750fd5 0x7d60fa87ef03e6 0x35e06b81650279 0x59630182b70d8d))) (q (q (w 0x7d23f5c07b0259 0x15620fbc1f70f22 0x684319800b001a 0x200c00680d69017) (w 0x7d40d081f703e6 0x7ce401800a81af 0x35e0fa81a101ae 0x16e20fac2590875)) (q (w 0x35c30c41f7801a 0x12061728480902f 0x1c005800d0285 0x3409e43f787ee) (w 0xadc369481b8016 0xbe4450481d8c1a 0x164e2c983bc903f 0x16f621385bd0b29)))))) (q (q (q (q (q (w 0x56e129815b0879 0x9161238245096d 0x1212413c2250555 0xb743fb411b8236) (w 0xb7e16f84b6890b 0x18a23fbc2190c35 0x109416f482988ba 0xf540ba892485bf)) (q (w 0x7660dc81d8905b 0x3400580070b9d 0x1c31f48358e1a 0x1b2e365800d0016) (w 0x20de36681570d09 0x206624188190329 0x20ee36382590dd1 0x1a0241ec4cb03dd))) (q (q (w 0x1b4a41fc0d703f2 0x130c355484180c6 0x12ac38f44c3898e 0x1a040c28692908f) (w 0x3400387a89093 0x35c0eb484b8016 0x65c3af83b883af 0x2c007485b81ae)) (q (w 0x1bee37d884a90cf 0x2c00680070ab1 0x34318484b8e12 0x216e02f885a8c63) (w 0x1f2435c25f0a49 0x13cc3b3407d85f2 0x35c2cd476781ae 0x21b601181288b37)))) (q (q (q (w 0x254439c1b703b9 0x72c0a3487781ae 0x1b1a43cc3f502d6 0xb94029487d80e2) (w 0x129c25686e480a7 0xff41fc84b0910f 0x1a4c0ab871a87f3 0x19e21fec1990eda)) (q (w 0x35c34e48898882 0x224e10c829a911b 0x155242dc18510b5 0x4043bf48998732) (w 0xe642ad489d8256 0x125c21048ad8736 0x22661cd88988843 0x10da459c5a10299))) (q (q (w 0xe5c1e748b78b6a 0x22a625e88a8917b 0x13e2431c10110c5 0x22dc3b348c381ea) (w 0x1492467c4c10882 0xb341ec416982d2 0xf541d382d0859b 0x21d444183d911a3)) (q (w 0x12543db830091b3 0x1b74077874e8f6f 0x237e0d087cc91bb 0x492474c3a109c1) (w 0x1e8e06b81ef0f46 0x237607b88dd0dad 0x22f627982c11179 0x247a475c2d107b5))))) (q (q (q (q (w 0x131c41c48ed910a 0xdac168483981ae 0x166a1b5c3d507ae 0x149429e81b710ee) (w 0x53433c487781ae 0xf8424d848291e3 0x141428185a3028e 0x7640aa8151012a)) (q (w 0x6e426080d703ae 0x66c08e81dc812b 0x1c422f86c2828f 0x19b406b819711e7) (w 0x1304292853511be 0x1a7c37380d709ea 0x1b0c038876c91ef 0x35c3ac86df08c6))) (q (q (w 0x149429a88f70dc2 0x237c336868701ae 0x1b9c27a869f0982 0x12ac22e86de91ef) (w 0x240e34388f711ff 0x130433c891709ad 0x11040d686e289af 0x48c09885ff09ae)) (q (w 0x14740f581b103a6 0x14cc3d085b10f8e 0x13d426080d70a5a 0x74e06b81970dce) (w 0x241603884630d85 0x19b448186e103a6 0x12ac36f869f11be 0x230a0e9c68711ee)))) (q (q (q (w 0x35c3e148c381e2 0x1b6427a804f02ae 0x117436f88f30982 0x1b9c0c286e10d0e) (w 0x1a7c02786d903a6 0x1b8447f88df0cda 0x1a1c34f81d3030a 0x1b6402788df0cda)) (q (w 0x35c26085f483a7 0x35c26087c291ef 0x168c43c89009207 0x55404a847b0a06) (w 0x3c4479890302ae 0x1494287853d1072 0x35c26087ab0b92 0x614370817d0306))) (q (q (w 0x187427a81b911ee 0x221c35a86db0c82 0x13c36c81d30dca 0x1b9c46f866d0d0e) (w 0x1b0a04ac61d0d3e 0x65c0e9c07108b2 0x1ec444a84f30dc6 0x7bc30e85470f42)) (q (w 0x187446e84c101ae 0x7543d8819a9203 0x35c0f787a30a8e 0x12ac36f89050982) (w 0x187446e86871202 0x1eec47487948f47 0x1e8e36e87a30f2b 0x1eee2d083e30815)))))))) (q (q (q (q (q (q (q (w 0xdcc25b8503082e 0x117405c81cf0dbe 0x1eac28e8843024a 0x1a1c32086b50eba) (w 0x203a474c6e108f2 0x5f40c1815502a2 0x13cc22a86e29203 0x35c0db88e91207)) (q (w 0x60c46e84c10d0e 0x166a474c1850dc2 0x23a446e84c11206 0x1e8c30e81850dc2) (w 0x19b434f86e7012a 0x23fc34348e991be 0x23cc3ca88e891ff 0x1e8c0c286e111fe))) (q (q (w 0x1874373866d0dba 0x1e8e34f88df012a 0x35c2a387b1032d 0x240e1d088ec91d3) (w 0x241636e80f70dae 0x24140f881d311d1 0x1b9c26080d70dc6 0x74e34381b90c3a)) (q (w 0x74c279879511ed 0x6e444386e70dba 0x166a0e9c6870dca 0x1b9c260861d11ba) (w 0x1a1c37281b9110e 0xf6418f885c91bb 0xdcc18fc0e907aa 0x23a636e81250162)))) (q (q (q (w 0xc7e36e80b1063d 0x7740ab88e70dbd 0x6e433680d7063e 0xea448f431f8d0e) (w 0x1e4c18f888306d2 0x1b8c48288e90a32 0x35c36e88dd09e6 0x23cc37288870dce)) (q (w 0x74c0c286e10d0e 0x1e8c3ca866d0c3a 0x237c34f86dd012a 0x166c4808198812b) (w 0x14d432086db0d6a 0x13d402784c10a4a 0x1b9c34380d70db2 0x74e46f866d0d3e))) (q (q (w 0x117402c88210dbd 0x149429a86870256 0x3bc06b84f50982 0x1b8c0d587cc863f) (w 0x55c22b86de86d3 0x164220819b0dc6 0xc7c370812b09ae 0x1e8434381eb0362)) (q (w 0x14d444a87c70b62 0x35c27a84c10a4a 0x164093431f81de 0x55c0ee80b10332) (w 0x7a4370845d0dbe 0x1a1c077831f030a 0x1304292853d0a6a 0x35c36c84f5009e))))) (q (q (q (q (w 0x35c2608168824f 0x203c0b78474863f 0x2c403782b303b6 0x115409686c30dc6) (w 0x1b6c35a859b08be 0x16ec292853d0c82 0x13d426080d70e82 0x1b840e9819300b2)) (q (w 0xc7c0c2818302fa 0x13c34f8687024e 0x25437386d909ea 0x11ba093c8df0cda) (w 0x16437186c30566 0x1b84095845708c6 0x12ac36f80ef01ae 0x19b434f88ff0d0e))) (q (q (w 0x1b9c36c809511be 0x1f9425941d3824e 0x135e26c8427092e 0x13ec3cac059032d) (w 0x1b8426b83970dae 0x150c3d885d711fe 0x130406b81ef0a8e 0x1a1c255866d09ea)) (q (w 0x1f9622e86e08f47 0x1b7c33687a3030a 0x49c0e986870956 0x25437388df0d3e) (w 0x6142fa41278db2 0x228c29241d381ae 0x117405886df02ae 0x1b8406b80ef0252)))) (q (q (q (w 0x221c37281b903a6 0x130402786d909ea 0x13d402784c10b36 0x1b940dc88870db2) (w 0x19b4343869f024e 0x49e04a86e711be 0x17d609580590331 0x203c281841b0f75)) (q (w 0x1e8c03781988f47 0x60c0be80ef0b36 0x1ec42d481950bea 0x1b8c279876710ee) (w 0x117c22a80d10d86 0x190436d86b5085e 0x55c23c84c101ae 0x1ec43b383688c83))) (q (q (w 0x61406b81948d87 0x1e8c06886c28f47 0x19060ab86410dc2 0x35c07787950255) (w 0x117437081850d86 0x1b8a361c6410dbe 0xc7c3cac4f308ae 0x117437081850d86)) (q (w 0x92a18fc6410dbe 0x92e27083a70752 0xc7e37380d1063d 0x1b7c22e87a30dc1) (w 0x254343831f0956 0x138646f866d0d3e 0xab416785950dc5 0xe4c1ea83d71106)))))) (q (q (q (q (q (w 0x150c28585d709ae 0x135a167c6dd0a8e 0x138429687c70ad6 0x35c16781eb03a2) (w 0x61426f86e70982 0x12ac36f845d0dc2 0x2540938687063e 0xc7e46f866d0d3e)) (q (w 0xea61ec83a91105 0x3bc2fa44d787ae 0x3440ab80d70b36 0x138607788e081a3) (w 0x1e843c9883903ba 0x6e406b852d0a5e 0x1b9c26080d08a5f 0x344279836881a3))) (q (q (w 0x221c37381570a5e 0xc7c34386e50372 0x237c04a869f0cda 0x2543f286de812b) (w 0x61416781ea81a3 0x1b9c26080d701a2 0x25434386e50372 0x237c3368127063e)) (q (w 0x25436f87950d3e 0x19428140958dce 0x14fc0f340d180d6 0xf9420a41278a42) (w 0x160c1aa42cf88ba 0x6140f5431f8a46 0xda61ef848686ab 0x12da1f2c14f0819)))) (q (q (q (w 0xee2206c42306ea 0x6a43e6452180e2 0x14be25d86f48a47 0xf420dfc539037d) (w 0x144c07e45398e7e 0x1d7c0cd40fd89fe 0x2640df44ff8246 0xccc39e41bf8272)) (q (w 0xcce272879d079a 0xccc192832d11a5 0xe5c25f84d8864b 0x144e25f852e8667) (w 0xd2297c2191045 0xacc3054035849e 0x1cb2127c65b0bfa 0x144e28986f7098a))) (q (q (w 0x1a422a3c4f30e01 0x185a2b5c4ad0952 0x1c409145298a52 0x162c193837c8b07) (w 0x12ac0ab87c2864f 0x1d7419388cc8beb 0x139419243278e8a 0x8643a64325864e)) (q (w 0x1c54318432782ae 0x4f609e81de8c63 0x190630783970c01 0xc9232dc75b0c5d) (w 0x2332192c0f7099a 0x224a336c0f7099a 0x1bda361c1570ec6 0x58c0e246dd8982))))) (q (q (q (q (w 0x1b5c05e8688838b 0x1c00688668e7b 0x1d6e2ea86988e7f 0x1d7e39584c10d59) (w 0x44a3b1c0f70d01 0x4f23cac3a3015e 0x133436e479d8282 0x14ee29d81dc8dbb)) (q (w 0x166a3d1c0510125 0x1eca3ddc4a70372 0x55c3ff47b38956 0x1f9610c840e8f87) (w 0x1b42297c4ad0a5d 0x1a1a3ffc6cf0882 0x1a1e2b586df0956 0xd6c36f84a50e3d))) (q (q (w 0x1b7e080888a86b7 0x7de005800703ed 0x20860dc82e5090d 0x219e39383970de1) (w 0x3e607c80fb0a05 0x135207dc2e11019 0x129c2c744d58f4a 0x12bc003800b001a)) (q (w 0x129c25186908f4b 0x21dc423869690ef 0x1fe60ab87f8908f 0x130c35784cb0e49) (w 0x170c00687b69117 0x18a426586188f6f 0x237626086aa91a7 0x237e26584bd0d61)))) (q (q (q (w 0x238627b84f50e55 0x23a635681850e45 0x180c0b2806308dd 0x1c430c48f38d8e) (w 0x165431748ff8d3a 0x241e0d586fa920b 0x1eea485c83f0635 0x131c31647bb898e)) (q (w 0x1b7636e879e921b 0x185a0a2c44b0289 0x1304331444b8f66 0x1304396479f8c96) (w 0x12ec35747b3898e 0x1a023d9c7b30d62 0x191a48ac689099a 0x245e006800b000e))) (q (q (w 0xdfa0fbc71103ed 0x1bb448b437f8992 0x1816302873e8ddb 0x48a388c05f0bf1) (w 0x6b40fb473f80be 0x1b543ff84da922f 0x248640185c2923f 0x14e246ec8df11b9)) (q (w 0x14e63f884eb049e 0x237646f88dd0e4d 0x11ba46fc2b30e8d 0x1bda491c05f0582) (w 0x17e2492c6b101ee 0x47c02f860101ee 0xad430649278246 0x61439349298da6))))))) (q (q (q (q (q (q (w 0x128c38e492b8d62 0x23fc07b86c49263 0x1fc4091811f00e2 0x24d60d486249267) (w 0x170c003800d0279 0x4f6401800b8016 0x10540148343045d 0x77c259848b08c6)) (q (w 0x58c45d842503c6 0x71409e422f827a 0x248c34f41c5845e 0x1b842ff86e30dce) (w 0x664203829a845f 0x16ec29a87dd0e82 0x1021a1c5450b8a 0x183c2ff85fd0952))) (q (q (w 0x14e409886070c16 0x5dc0f187730162 0x13ac3f8813d02e2 0x5dc09e4041838a) (w 0x1041a784b7080f 0x10622a842f08be 0x200c02081a90015 0x1c6c49186068017)) (q (w 0x10638e86a90e42 0x10562fc81d30c11 0x147420a81310e7d 0x6c411784a90eba) (w 0x78c0ef80b1019e 0x23740d581710082 0x6a409e4041827a 0x2c0e287f10082)))) (q (q (q (w 0x171416085948017 0x6a401c862b0bde 0x61426086250f5e 0x13ac3c388928073) (w 0x12a43b382c10c36 0x18a430e862b08be 0xe43b985ef0356 0x18bc09e8407126a)) (q (w 0x2c0e286270c32 0xe622085e48017 0x10638d84a90dc1 0x1b8a067c4270de5) (w 0x2220e2c71d0952 0x36c096408980e6 0x5c409e41e583ca 0x2e00580c703c6))) (q (q (w 0x4ba117c8410c19 0x4d443c412f8102 0x10560d48916880f 0x7ba0f6c0d703d9) (w 0x35c0f841ef81ae 0x7ae06b81ea83e3 0x202a212c0d70ed9 0x129c0eb45398e12)) (q (w 0x170e06b883c83af 0x19aa2e2c3bb1125 0x129c0ec45fd876e 0xeb61d688bc83b3) (w 0xd522f1c4ad0bc5 0x35c23743558996 0x14e262805288df 0x24020e9c4cb03a5))))) (q (q (q (q (w 0x7e42fa466b8272 0x1a7e26288208beb 0xff239fc0d7113d 0x4e440743fd81ae) (w 0xefe1df85b29017 0xc9a0b4c0d702d1 0x7e429d43278776 0x14ee06b88f28777)) (q (w 0x242a0a3c1fd028d 0x8343cb44ef89de 0x76606b81d8841b 0xcca2d9c1fb0bc5) (w 0xedc1bf433389ea 0xd5606b835486ff 0x1f0a029c4ad00a5 0x12b434f43b78952))) (q (q (w 0x1a7e27988a88bc7 0xc9a1dfc1fd077d 0x7e4361432783f2 0x1e5e15a82988d87) (w 0x19e3dc802500cd 0x17e434e80630f2d 0x1f0e22086fe8f73 0x1a723fbc7f70c4d)) (q (w 0x1ea2407c6a90432 0xadc2e2482190c6 0x210615b846e907b 0x23520dec0010379) (w 0xbe41c448798426 0x1a8c29d86fe9127 0x19fc00587048a77 0x146c3d884248cff)))) (q (q (q (w 0x1dbe3b78628913f 0x1ab2454c90d0c31 0x132c37f48bd898e 0x227c29048d58d46) (w 0xacc2e2489f80e2 0x194e156865291e7 0x1b12480c1070451 0x191a485c69d0cda)) (q (w 0x392486c63b099a 0x9340724917815a 0xcc049424d81d2 0x4e409d84869247) (w 0xda61728368926f 0x203e40284c1101d 0x29e05380a90929 0x1c449cc4c10da9))) (q (q (w 0x3ea3b5c76b11fe 0x35403e40fb85d2 0x19e002806681ab 0x7ba097c10b025d) (w 0x2204027493b8a1e 0x210603188409103 0x5ca46dc0d911b5 0x42c489417381a6)) (q (w 0xece1d9872e9227 0x1272463c8c7009d 0x231c122804f10b2 0x216444087ac90b3) (w 0xc7618e88aa8f5b 0x231c1fc82c307aa 0x2166027835f0f5a 0x1eb43df824b009d)))))) (q (q (q (q (q (w 0x3642e5424b90b2 0x9c614082708f5b 0xdcc3dfc3a107a9 0x1bda027c04f0496) (w 0x92e39386d506fe 0xd2a067c0cf0de1 0x1272012c0250046 0x18430048598f1e)) (q (w 0x242c027866d0a3e 0x3dc1be4881809e 0x18430748c7809e 0x161c463490b8532) (w 0x164237493d8f6a 0x1f441c1824f0636 0x1b4431f810110c6 0x24fe02786c70d9e))) (q (q (w 0x1aa24a0c1010ef1 0x16524a2c4ab08ae 0x21622cbc5970a16 0x82c1d5485987f2) (w 0x225c1bd43ab8412 0x9640c283550876 0x13c2d7879b0a86 0x404012808a8a87)) (q (w 0x16be0648129025a 0x66a44bc1ad08b6 0x13c0ab84ab0a62 0x231c2a481ee8a63) (w 0x225c3d7454981ee 0x2254255884a928f 0x2c46384af0fc2 0x229c0d5852b05ba)))) (q (q (q (w 0x251c22b890708b6 0xeac36e80d70726 0x251e027889710b2 0x180c29580610ed9) (w 0x1b1c06b81ad034a 0x12342c685350c42 0x13d437f883b0c42 0x225c42c8393128e)) (q (w 0x10a4376452b88aa 0x12ac3444429896e 0x10a629584288edb 0x1e1c0d687fd1215) (w 0x1c9c12582590b12 0x1bdc36a87050726 0x2740f6424b809e 0x231c1e5830704aa))) (q (q (w 0x1e843f08591091a 0x87410b85170a2a 0x1ff430787e30c9a 0x1b5438b866101ae) (w 0x183c098804f01ee 0x92c22e8721035a 0x1c1437b862f01ee 0xe4c42c88970852)) (q (w 0x13c288409d8dba 0x7b421084d8842f 0x1f7410985fc8497 0x109c16e85d7068e) (w 0x8c210bc2b3042e 0x1eb449f42318b96 0x218c2e743cb82e6 0x1b3425586848843))))) (q (q (q (q (w 0x1c6c25586928853 0x110426a837e8a23 0x36c118834a8a57 0xf64122849c81b7) (w 0x150c41a423187f2 0x12d424b84d90bae 0x117418d83cb0a87 0x1b741c988bb08ca)) (q (w 0x3bc3bc43cb809e 0xb741c9879b06fa 0x175c26c45cb809e 0x12d445384970b96) (w 0xe4c11883ab0796 0x177a1e5c09d0dba 0x247c07b81851276 0xe4c2a1861b0d9e))) (q (q (w 0x119418d88bb0dba 0x10442474543809e 0x19bc315448f8962 0x27422e85428b97) (w 0x135446345438796 0x18a226ac61b0ffe 0x85e3158621042e 0x177e38e84ab0d29)) (q (w 0x1e6c28785d70495 0x85c07b88c70b1a 0x55c12f421789aa 0x2c22586170a4a) (w 0x152402786270c42 0x10f40bd84610636 0x229c16e8489042e 0x13c25a849701ae)))) (w 0x17cc108828d0506 0xf2c2a182310756 0xfe404e86dd0726 0x42f)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,15302197383),(5,824229107063308335),(6,15302197395),(7,657604719695413264),(9,67963555842068352477073370509482319890),(12,95663820357678),(18,118761685377159),(26,1049431081818857606),(28,21270183535852147602728915695626321982),(32,1053968771004162154),(39,95),(41,111829918476942290041921591),(43,8117486211428514922634),(51,8929206034601757237383),(60,126035018231867612016033842),(62,8966144560948835467414),(67,98416425255046),(68,120407194738827),(71,8855410028568883937423),(74,14362787926),(75,113810125045905),(78,72845935074565467850522683),(83,133605830647955),(103,114856808354507320143347802),(104,122406174417886809864421391),(106,73450656243292862095245459),(107,516155),(109,69521204589668203077492895),(110,12618090910408166268950),(124,122407096840672632358789126),(125,19109680895795185690677187267669344262),(126,222849156487367540645478612998),(141,103669890568996972283969586),(147,3689605548510925881378),(151,986402128519151755),(153,80273610948643),(158,1499304),(159,11678343306),(160,98416089710726),(161,124804368777350),(162,2535581007852440091549010001190952),(163,51513710416536266725746101328833404955),(164,92918531571846),(166,194621209362531),(173,1090000867967713355),(174,10847144907794660253702),(176,12282306695),(178,8265069165717538734161),(180,38690127764698555757183002),(185,1094493471136538771),(191,2170465435547780508135207559380998),(195,644057631560024080),(197,16174727222),(198,16241836211),(222,1338782651207984607975840436797446),(223,282270278373146871828672757766),(224,12215279762),(225,1080992019110232232),(226,1080990368768385136),(233,38689980141206370179760175),(235,11437499272096421175334),(236,11437499272096421175318),(242,968374535870103697),(245,1414197357163462698),(246,1414197357163462682),(247,1414197357163397146),(248,11585104749883086422042),(249,1376395),(250,109412288162616967747461162),(251,16107503728),(259,14794739153262386675778),(262,16175079625),(267,40379783324296373714329585225481019451),(272,14462706768234112671750),(276,1026941125121343642),(277,1094498968359321746),(279,8929151952371149299727),(280,15101305048),(287,8486470663288824971398),(288,8597218685024632193230),(290,1712329),(294,756687210703618182),(295,1080977169931051089),(298,2028466290842674116885172300431366),(301,14020628948305098784860),(304,12175328519691929477130),(312,1053957225595887754),(317,12322848430735546228806),(319,13355992207350704087117),(322,13624279181),(324,130307229155533),(329,83687871929959324239137645420497607799469311714705680605720530403173541208136),(335,1094498968963571890),(336,10671513742),(337,15705358563),(338,123159194714208),(339,5387070839946763231283),(340,118208171458695),(348,14429708435),(353,1026944424327389391),(354,1761385),(357,132506252411087),(358,123709555335313),(359,1089998668676251814),(360,1026944424327389329),(367,16242237609),(371,7545972485668694524207276902482002),(374,12470404365078758055954),(375,12470512453668838203410),(378,8966135553749580955794),(397,11677712430),(398,123709890945237),(399,30226429398166602210934850),(402,21269615559050744215693932671453626399),(403,316947410622438421332469669935),(407,113810125013137),(408,10551929453568162258958),(409,1711436585662947419),(415,11142189238979146334225),(417,1427413769278472365133233376132437746793979918),(426,1414189110826254383),(428,1085492869623152855),(429,133056343752823),(430,1026944424662982860),(434,125358889951436),(436,7504793646388258601357863297933362),(437,125359426863249),(438,15302598860),(447,12765628834750780792858),(449,10671472779),(450,109412288162616966606446603),(451,1950092726666346510),(462,1026944424931451080),(468,125359426871504),(469,123160135155913),(470,106390084321065885076029457),(471,100949106403997718168330257),(472,302093037066712479041694851134),(473,601708682971479263127449272524),(474,10671497351),(475,108202698242195238399959087),(476,10551947470165694996494),(477,292170473846255545673081602062),(478,12987016787981905813536),(479,316949526648343008170691780630),(480,12282224794),(482,819742553758810166),(483,104877783118695159373676558),(496,194620672491619),(497,194621209395299),(498,13208620922791976034374),(500,1089992620221554834),(501,8486511180284925698087),(502,11585118260682304167978),(507,1859752),(508,1876184),(509,16108069068),(510,91282533493058972573622286),(512,100063947743286),(515,1819518574713471015),(518,1892553),(521,1026942225236975816),(522,1187952),(526,1621353597059530792),(527,1026944424864325839),(528,8633792379110902775914),(530,1360145915297783822),(531,1711436585461702748),(532,1035941176207663182),(534,125359426863311),(547,316947410474810426097557692478),(549,1058445978594369566),(550,8855364996965891448886),(553,932332543839166510),(567,37783101309046964621795342),(573,123615100291544634567647238),(574,133605428519059),(576,916112505662633731795905634391),(578,120406858768467),(582,12765561280205473407007),(583,9003105609687802462407),(590,125359426871496),(592,16443654365),(599,12215189558),(609,15704481907),(615,12215001142),(617,119310703312950),(619,15302664400),(624,10670530583),(627,13892837515),(629,927828394320977935),(631,12215238719),(632,15643415502336132104254),(636,14351864145614343323654),(637,14698143886),(638,14499438098204019736582),(639,1906700021514556485133593624100878),(640,14315123789751604543522),(641,14942159955973048975366),(642,15089733908562725388294),(643,1026944424528707788),(644,10551929453568162258970),(645,3481969),(646,2596450522303890217423131734687776),(647,3547451),(648,1053968768856678506),(649,16242131067),(650,3383583),(654,3514655),(655,2596450522303779392810512764026894),(656,86441553765684210439553055),(657,14362484822),(658,15938563407515484930110),(660,7600878300365559554063),(661,21270183535851543029111614094478794778),(663,108202661326189092844003375),(664,316949526094864129164793167886),(666,3547439),(667,990912328639266955),(668,15436472422),(669,579423645832163533328311124015),(670,3547447),(674,13577380161131920351249),(675,1080987064529297504),(677,1053962723153666195),(678,80273610948709),(679,2596450522303779392823708514402326),(680,981904030141407378),(681,87421308977206),(682,14942313105852063088706),(683,711649014735487006),(684,1035908187906162790),(685,15052993570294320398402),(686,100616992186414),(687,13892837511),(688,119861331779735),(690,120960977551507),(693,126456051982423),(694,3514703),(696,3187027),(699,129207382007947),(700,1058466873409683661),(701,3449175),(703,3514711),(705,708130115142863273691581767702),(706,13356005721448725102666),(707,2842911),(709,3514715),(711,1089951383434608754),(713,37783101309056312685486112),(714,1657393389933256784),(715,1589839395522699344),(716,896342341883292443312474710090),(717,38690127764698555757248538),(719,111833607857297074630049842),(722,3023207),(723,316948317316753594907674402878),(724,3481959),(727,7969961827023786860688),(728,3416427),(729,11437373169657520209951),(730,3481963),(732,1080944184179867760),(734,563012083009683536),(735,16108069073),(736,21269615559050743809829540848082346001),(737,1414189110826188826),(738,12322888959833724805134),(739,7637771781922016583734),(740,3449203),(741,8855491084563197567006),(743,1053922586415644778),(744,123153691926624),(745,114855922433359094091710556),(746,37783285731457754703839264),(748,15200693646216638922860),(749,12617969311018801094687),(751,1080990366620901488),(752,12322934001327489499150),(753,111829881506892948957519927),(754,2596457951153826611658494940250174),(755,11677458487),(756,38690127629586719383674911),(757,13577312604388730871887),(758,15101255888),(762,38690127697144561078231054),(766,12322906976431257542726),(770,11275468816),(777,11622025295916985909356),(786,11275583518),(792,16241721458),(793,15302254727),(795,125356339486866),(797,80273610948666),(799,927821796849270862),(800,981863890114289680),(801,13208967699963216412710),(803,981864992377716826),(805,1376314),(807,11745353863),(809,932356183070220359),(811,12215107647),(813,981871586695684126),(815,133605831188693),(817,1376380),(819,224308023312483),(821,247607957310063223079140941863),(822,2596440611529799511630939739643926),(824,1974499),(825,7600878270131204579382),(826,8486321992267675230262),(827,11342626964),(828,13355929156955920621615),(829,127243944051481690294075442),(831,8264965599419790491742),(835,126458199982199),(847,37783285803524145237590078),(865,255044061059643080644877475854),(869,13825802318),(878,1785979),(879,87421241925771),(886,14631108698),(893,15033761888),(904,648550235332927503),(919,1094495120471548102),(920,12322934001327489499206),(921,125359158403281),(922,11142112669538808225809),(923,4908912642396202648349303235002568),(924,1008859099196284955),(925,1035947767907999771),(926,8043744286519219970071),(927,316949526648410568763380154394),(928,15237587132714521968702),(929,2596450522303779527950940601040922),(930,2596450522303890217423132271558688),(931,2596450522303890217420932711432224),(932,8855473062466563088465),(933,8855148803293056737310),(934,316947410622438425180156444710),(935,125359426855066),(936,309520677302469803284835729470),(937,14430126281),(938,1026937277300465809),(939,3547423),(940,11142297325370740170794),(941,450645841190635277872351592480),(942,15790989454925808517182),(943,16107135088),(944,1094495120404332698),(945,819705163584626715),(946,15705260155),(947,15643401989337891192891),(948,15033810990),(949,927828392911691791),(950,981884782311694426),(951,11142887358501488934926),(952,118211527385238),(953,1900759),(954,15101198537),(955,14429708430),(956,14429708442),(957,128106997809320),(958,87421509877814),(959,963850593868234838),(960,5866722219609308495918),(961,55011991514685236757053486),(962,3514721),(963,3481935),(964,12359895057215831916606),(965,6287839149721816348717595582750742),(966,1876193),(967,132506252411081),(968,11745345566),(969,3449143),(970,120410818691212),(971,100948885029553636389298190),(972,85221144477754),(973,3383643),(974,100615112966278),(975,1376379),(976,3416379),(977,936828446616674440),(978,1089996466364416119),(979,80273610948732),(980,1008886590141939808),(981,15495841549746455691326),(983,16174530590),(984,3481903),(985,1982587),(986,10551947470165694996502),(987,8966144564797327982760),(988,827006211235443371109331189807),(989,4722884448507799199770),(990,14698143891),(991,15101288664),(992,819735405792378934),(993,8634085101539662078048),(994,100615985463432),(995,3416445),(996,1999063),(997,113810125045899),(998,14362673238),(999,14315123807345938333762),(1000,96217939001483),(1001,10671571091),(1002,12987070831177098764368),(1003,15302320303),(1004,120410952949907),(1005,1089990971021205705),(1006,3383631),(1007,2892111),(1008,3416411),(1010,108203214751035350118424614),(1011,100949475365906288218857546),(1012,1026944424931369167),(1013,96217938968721),(1014,1843383),(1015,11678236735),(1016,10603716655),(1017,61484137329517490863202840530167226395),(1018,13577312604388663763017),(1019,8486430102296889712670),(1020,886400735683243987683269599279),(1021,8633787858466026315806),(1023,8855491110951476633678),(1024,28411490926041094410125326),(1025,229),(1026,1035941172315086919),(1027,1026913085225582726),(1028,8486484158686758821927),(1029,2028404386284037923462673126735878),(1030,2028448957264014187361744988487686),(1031,1035941172247978055),(1032,3416435),(1033,91277847263391892178780174),(1034,82473305383055),(1035,10603716638),(1036,20273120547290047306256316925210869798),(1037,125355601223814),(1038,8929151952371149840465),(1039,1094495120471548039),(1040,8264857497636711743584),(1041,108203214751035348977377327),(1042,3121467),(1043,7674777890850203615367),(1044,127004197077022),(1045,111834677768453349784174642),(1046,15101264041),(1047,14496899222),(1048,10670530575),(1049,7969930299079226622057),(1050,15704850538),(1051,8486430115490425069607),(1052,1414193508872806426),(1054,100949475365900790123339790),(1055,12214329391),(1056,37783101309046414865981457),(1057,3449191),(1058,15571026037),(1059,133056343490679),(1060,1053942371987087403),(1061,15436415078),(1062,1769577),(1063,1769641),(1064,15680281961188467228714),(1065,1094495120471548054),(1066,14698143894),(1067,15101296841),(1069,32342123247850964247633937),(1070,1085492869623087313),(1071,1049464071731683532),(1072,14698602655),(1073,10671497355),(1074,15101264077),(1075,1053962166686457949),(1076,125359426830543),(1077,316949526648410570412446269478),(1078,87421510344839),(1079,6715398548333900587023),(1080,120410617782426),(1081,767558489956276409755230191635),(1082,15101173905),(1083,126456051982451),(1084,118761684787223),(1085,37783285731457754301284414),(1086,8265069139324829949967),(1087,1843413),(1088,296760454496933734176278738214282380697622),(1089,125359426838732),(1090,15101296853),(1091,133055269232695),(1092,109412398870107956040917039),(1093,16242262139),(1094,13825065023),(1095,126455515504774),(1096,120956950577291),(1097,1094495670428688586),(1098,15348267597156779278398),(1100,122408351372412926619615298),(1101,12507189738243388162054),(1102,7895922616162319384662),(1103,32342123337929554871451679),(1104,118761685926023),(1105,130870573684138420438614038),(1106,860249),(1107,8486475169637500305608),(1108,133051511169054),(1109,16376406231),(1110,123315045737123898500644930),(1111,1035928531555958952),(1112,1999073),(1113,222109000056931),(1114,14497259731),(1115,15680281961188467425322),(1116,1094498419207758029),(1117,15503917225),(1118,131949650665584),(1119,16175005865),(1120,2596450522304591288276824347000894),(1121,117570471193471488694116358),(1122,1040450275608092807),(1123,104576584816600607743238175),(1124,8929282601297611768013),(1125,1843420),(1126,2596450522303779392810512764059670),(1127,309520677302469799986300674090),(1128,1026944424595824785),(1129,128653464657950),(1130,128657893843040),(1131,2028466291749552967052931537059858),(1132,15302664337),(1133,118208171483271),(1134,1917051),(1135,21270122678718304475098229727960743968),(1136,16107184225),(1137,3724368744495445259213762556098501381221564482),(1138,111833608258119640690876514),(1139,16175128792),(1140,1080992560945946667),(1141,8412728728488490205329),(1142,132506453811420),(1143,118761684885527),(1144,896375582583995310105178890287),(1145,100949475365906288218857486),(1146,16175005897),(1147,38690238445162998014558250),(1148,118761685926047),(1149,128107601535126),(1150,118761684885575),(1151,927828388549615631),(1152,1026941125121343627),(1153,132506453811419),(1154,13577515269120942800926),(1155,16175071328),(1156,61483650561591430563878382284814598228),(1158,981864992377716859),(1159,7674768884196946591880),(1160,1094503916765896843),(1161,1058466873409265803),(1162,119858982248502),(1163,10067533960),(1164,15503917257),(1165,1040450275608019079),(1166,8929215044004330766538),(1167,940906974040069925070057472078),(1168,1466536),(1169,936859233143603340),(1170,119855089180699),(1171,5801308932026303940310295139049494),(1172,8929151952371149709393),(1173,128651182333995),(1174,120960977158219),(1175,125359158419656),(1176,1080990362393010288),(1177,5801308950767015471693670245457942),(1178,10604388382),(1179,13651140118578511626275),(1180,113257952690235),(1182,302085178237160672568728084502),(1184,14429708427),(1185,15101263953),(1186,132499137577015)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2255201,get4 s2255201 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2255201 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13d427982310e01 0x1bb210bc09d042e 0x16ba10bc217109e 0x1e9c08088630fa2) (w 0xc6a0b9c173118a 0x1e1c2f0807108ca 0x5cc317848d0b12 0x1c1422e872704b2)) (q (w 0x1cac37b83930462 0x13c10b86d5013a 0x10f424488aa82e7 0xe0c02484690096) (w 0x16fc3d381010fa2 0xd1c17e877101b2 0x1c6424e83d9047a 0x1841e388c68093))) (q (q (w 0xb74024862f01ee 0x1dc430783470162 0x12741ec82d1047a 0x1b7406b8393074e) (w 0x1bdc36a8719013a 0x1260278173042e 0x2c429881570f15 0x4a402c80250f02)) (q (w 0x14f41be80ef0256 0x12ac44a85250fc2 0x35c1c980db0d32 0x4f206cc04f0e42) (w 0x12ac34c867f0342 0x18bc46387e1112a 0x238416e82fd01b2 0x1241d58705114e)))) (q (q (q (w 0x35c1c981730e42 0x85c04e86f70dba 0x1f0c3804049809e 0x1261b38048813b) (w 0x36636282b30de5 0x181c06dc1a91095 0x1ba4290862082e7 0x8f63b686ee842f)) (q (w 0xf62125c4ab0d31 0xacc315425f85aa 0x133446342838c36 0xb56266893c851b) (w 0x166217ec4ab0d15 0xe42d385b1092e 0xdf60278259112a 0xe9e30381570bed))) (q (q (w 0xf1e02782b50b81 0xf2e1af885d07b1 0x20fc3dc89450f11 0x13d400581ad0d02) (w 0xc6c12c83cb0d46 0x1a9c34e86ab0d62 0x1bf21e5c04f0eca 0x197c1e542fd85fa)) (q (w 0x12422d84570546 0x1c8a1e5c0490d42 0x246424e44698566 0x10da246c35f07f2) (w 0x135636a86cf0ffe 0xa7414d825908d1 0x2743824469809e 0xf1e09883c68a43))))) (q (q (q (q (w 0x1ab435182b30b79 0xe4c34e86ab0d62 0x12361e58049091a 0xdec3cd85d70ba5) (w 0xd7c24e875305ba 0x192a2a1c04f0726 0xdf42f385498342 0xdf627986810956)) (q (w 0xdf400585490635 0x110427985430d46 0x1ac435686a904b2 0xe4c353869d0d56) (w 0xf2c3b28049009e 0xdf602486a1091a 0xc4e1898319114d 0x1a52118c35f0461))) (q (q (w 0x12d218cc71d02ae 0x22541a787c704b6 0x115435685e70762 0x1a0435184ab09ea) (w 0x1a7435886dd0d52 0x8c422e80490726 0x96e027837d08c2 0xf2e47085470e09)) (q (w 0x13d400584610635 0x96c02786b10d46 0x1261be80490462 0x1d0a118c7570b6d) (w 0xc4c39b425b809e 0x47a189c049114e 0x13c091411f809e 0xcde02783368247)))) (q (q (q (w 0xf321bec04f07a1 0x13c09043cd809e 0x49602781248243 0xf3a1bdc04f06f5) (w 0x13c1e443cf809e 0xcee027833a8793 0xce219ec04f0679 0x13c1c04339809e)) (q (w 0xa6602782988703 0xa5a14dc04f0535 0x13c14e4297809e 0xf46027851e853b) (w 0x1d12246c04f1001 0x13c2a7451f809e 0x151e02787408a87 0x1eaa292c04f0a49))) (q (q (w 0x13c44a454f809e 0x1666027875c8b13 0x4a278c04f09e1 0x13c39f4013809e) (w 0x16de02788cc8b5f 0x238a13dc04f04f5 0x13c00c45bd809e 0x170602787468033)) (q (w 0x1d322e9c04f0ea1 0x13c46045e7809e 0x1436027850c8be7 0xc6a2f2c04f0bc9) (w 0x13c2cd431b809e 0x193602787668b37 0x74a32fc04f119d 0x13c34f41d3809e)))))) (q (q (q (q (q (w 0x19fe02788f68cdf 0xc9234fc04f10d5 0x13c2fa4325809e 0x1b0e02786c28beb) (w 0x1eea0b4c04f02d1 0x13c0054717809e 0xe602780388017 0x13fa1a1c04f0685)) (q (w 0x13c3cb44ff809e 0x1cde02789268e37 0x237a39fc04f1265 0x13c3364741809e) (w 0x13e02785828cdb 0xc4a2c1c4f50e59 0x6ac3184313873a 0x1d1638a84d68e87))) (q (q (w 0x1c5424e888510b9 0xcea169c74505a6 0x1243db47458afe 0x22fc22c86710742) (w 0xdcc16988cb07f2 0x7dc279866285a7 0x1d1e03081228ce3 0x1dda033c02300cd)) (q (w 0x23e1b380c9011e 0x73442388bb0f49 0x1d3638a888706ce 0x44a3a8c8790535) (w 0xc74161475380a2 0xc761af83d507b2 0x1d763a687ed0d2d 0xf3a3b3c0710535)))) (q (q (q (w 0x1f5a1cac2af072a 0x137c00580190e2a 0x1a5c276875d0e06 0x26c40644ed8e9a) (w 0x1f7c1e743098612 0x4a407f858e8e9b 0x163a36fc6df076a 0xc0a3aec07700e6)) (q (w 0x1e141e443038f2a 0xb7c38f476d8b32 0x1ecc2c186310bea 0x1fc33e80c70d2e) (w 0x163a03fc38300b2 0x18c2060c0c50182 0x1fc06040c78352 0x4c4063860c80ff))) (q (q (w 0x1fc3b8c62d05bf 0x1fc094877080ff 0x13d41cb876c8ee3 0x13b4075872d069e) (w 0x21400e80d71252 0x163c35786f50a26 0x11c07f81030dbe 0x1dc416f862d025a)) (q (w 0x1d5c292407f80fe 0x1aba2c7c12505bf 0xdcc41646df81ae 0x1fe318807f0e06) (w 0xd923b6c0750f45 0x6142d7477184ce 0x1e263ef829a8f03 0x1cd23c5c88307b5))))) (q (q (q (q (w 0x96a39ac1150fe2 0xe02262c4c505ca 0x1d5c09045878b0e 0x216c31047958ade) (w 0x1ab23cbc6030dfe 0x6e440c47a38372 0x138c26f84dd02ae 0x63e0c781ee89bf)) (q (w 0xa620f7c03709f1 0x17d434047958f2a 0xcf21fec3fd0d52 0xe4c1e747a585ca) (w 0x1eb628584f08f57 0xcf23dbc4f30da9 0x1e42c447b98afe 0x35c2a487ee80f3))) (q (q (w 0x4dc09d843a8f77 0x49603881248f87 0x13c23efc26b0721 0xa8444e47e190a2) (w 0x1b642ff81310c3a 0x3fc3e942a18a46 0x11c1e0809481ff 0x187407f82a10efe)) (q (w 0x148c36c85ff0262 0x25408687c48543 0x314094812d003a 0x1b64098861d0542) (w 0xdcc150c5230bfe 0xf0441687cc8783 0x127447642a18542 0xe5c1e6420d841a)))) (q (q (q (w 0xf1e12c83c68783 0x148e37084ad0d25 0x17622ffc5b509e1 0x12f422084f30a8e) (w 0x176616083ce897b 0xdf212fc37104bd 0x15b42cc43718566 0x132412c87e08c3b)) (q (w 0x1f1612c83808eff 0x1a023e6c39d07a9 0xd4c2ad47e181ae 0x1d142cc47e386a2) (w 0x151a3f8c2190e8b 0x1f3a3fec0d7098e 0x1b4215dc2bb057e 0xf7c38e42bf88ce))) (q (q (w 0x17fe2ff843a9003 0x1ab240cc5350a49 0x211a416c6f301ee 0x228c292483b85f2) (w 0x129c0dc85ae907f 0x81421a86ba908f 0x128c27648518402 0xcf418382ee90b3)) (q (w 0xb4c394485d8676 0x205a435c72d09e6 0xa0448741fb83f6 0x21e6038829c8503) (w 0xce2337c2b30cdd 0x121419c411b8236 0x12162a7857b0a3e 0xdaa442c4a509d9))))))) (q (q (q (q (q (q (w 0x8643d24887893a 0xc1618a83048f4b 0x1c0244ac65b0c41 0xa6a0b2c24f02ca) (w 0xb7c1dc424f8652 0x1aa4260872085bf 0xf1e1cb83c68653 0xa6a192c3970649)) (q (w 0x7ec2c74897856e 0x119c44641fb822a 0x22360e684ef0b1f 0x223440b855d0cc9) (w 0x2c3f686a28abb 0x157427180d709de 0x157606b869d08ce 0x157408a858f0fdd))) (q (q (w 0x7840af89208abb 0x57c365458f83c6 0x28c40186368fdf 0x119c2c787ef03be) (w 0x1d1644287448b1f 0x18823f7c027111d 0x58c0d7448d891a 0x6a440d47ef8fde)) (q (w 0x9e40180270fde 0x77c3f7c1a91241 0x1a8c1aa82a4902f 0x1c142908612854b) (w 0x77c0d8800b054a 0x107a152c45f11ba 0x135a20fc4d90726 0x7140208595055a)))) (q (q (q (w 0x175c2ee85470a16 0x74a020c35f083e 0x1c9c39086e70952 0xa941af80410d62) (w 0x12cc24b88dd08c6 0x6bc427817708be 0x9c0ef81b1102e 0x6ba013c0191006)) (q (w 0x1fbc0f0404182e2 0x9c0f18041004e 0x9c3f686c6804f 0x15742c780190016) (w 0x1063db86d0804f 0x9c0f0c7ed0795 0xa960d5813c804f 0xb1c3ba4027804e))) (q (q (w 0x13e0fe804e858f 0x176220fc1f90eb1 0x13d41e044b389ee 0xdc627b83708783) (w 0x13fa0fac4c903e9 0x7f439b44d783fa 0x13fe08a873e83fb 0x13122c7c0d70cd9)) (q (w 0x12a43f844c5894a 0xda626483688bb3 0xe2020c041123d 0x1324295403989e6) (w 0xc2610183088993 0xd0a07dc20301f5 0x7e42984343856e 0x14c625587f88a57))))) (q (q (q (q (w 0x1d021b4c4a306d1 0x13cc26444f789ee 0xd0e03183428993 0x177635d84cb0d35) (w 0x184e30280610c49 0x1804379883d0ddd 0x18c305466d8dae 0xcfe19f86028daf)) (q (w 0x5c60b88921115d 0x77c0f180cb010d 0x205c30140cb82e2 0x1a8c22e86ff1082) (w 0x2c3828701004e 0x32c3f681e10ed2 0x36401800c82e3 0x5c40b181670f52))) (q (q (w 0x7843b4800b0196 0x200c31940cb8fda 0x78c051879d0196 0x57c09e416783be) (w 0x1c12065c0cb02ce 0x187441e415f8ba2 0x67444741678952 0xd9c36c41718006)) (q (w 0x174403180d702ce 0x1c1430186a30dfa 0x1da4427800b0e02 0x77c40b8637027a) (w 0x784401802702e2 0x4f606580090fda 0x9c148845d0a75 0x1c1440b8701027a)))) (q (q (q (w 0x1fb40f087690016 0x201a005c8030fae 0x32c00480031006 0xa9409e800b02c6) (w 0x9e24f848e8017 0x186c36280f70d39 0x4f607b87c48197 0x185c44a84ab0a19)) (q (w 0x1dfa0b1c6570c4e 0x1ba436386ff0a42 0x92c39041718796 0x77e0bb8772833b) (w 0x4820f0c4cd05bd 0x12ac354424b8a3a 0x30c48b42a58d02 0x18bc25f816285bf))) (q (q (w 0x18820b1c6210c3e 0xe5c36a448f90fa 0x18ac03886d0899b 0x2ae06180aa8a43) (w 0xcda266c4cd0d89 0xfa41c8453b8432 0x9b448043e9871e 0x1a4405e86268ba3)) (q (w 0x1a0426386968c67 0x100620086988c6f 0x25232bc45511b9 0xb7419c46d98016) (w 0x10ae215879e8dcf 0xf741f384090651 0x1cba39bc8dd09ca 0x117440786d906c6)))))) (q (q (q (q (q (w 0x237436e87b30426 0x1d0649c869c8e7f 0x10ae1ba842b096d 0x1b742608719125d) (w 0x1a9c49747198856 0x10ae21586dd0e32 0x84c407872f0db1 0xacc35647198dba)) (q (w 0x1da60a5879e8eb3 0x1daa3bac46111b9 0x15f43c385c50206 0x117c3a0853b0566) (w 0x1b64272845d0652 0x13a400c86dd11ba 0xb741c784550ebe 0x10ac46e82670712))) (q (q (w 0xd9c1a787750dba 0x1da41b6837302be 0x15f6159875e8a77 0x21c05081430929) (w 0x22841378349071a 0x23d23b5c89305f2 0x14ec25b47758a76 0x57c2b687e68eff)) (q (w 0x91c39b83d30b56 0x1dd43af877f082e 0x1d04129876b0db2 0xf9c38c83290856) (w 0x127c108853b04d6 0x237413387b30926 0x12d22d5c7690dba 0x14ec3d985ab0916)))) (q (q (q (w 0x57c32b857c8917 0x10ac14b82ad07a6 0x9ac3a082530a76 0x8aa1e9c6dd11ba) (w 0x11f43d9848b0016 0x122e36e87b30856 0x78c194841707c9 0x14ec272840d096e)) (q (w 0x108c1db832883c7 0x14ec3b586d9082e 0x1ecc21586dd11ba 0x10042308019096e) (w 0x210c19e80b103c6 0x1cfc1e985690af6 0x122c16e82f70422 0x1b643b484e509d2))) (q (q (w 0x1ecc215853b0ed6 0x2374135874104ce 0x117c46e41e38dba 0xf9622e88dc87a7) (w 0x4fe46e8461027d 0xe24244853b0969 0x1ecc36e842b03c6 0x9e410085bc881b)) (q (w 0x16942f54423852e 0xa2420b815f076e 0x5841fd84b70802 0x237429d876b0db2) (w 0x1d043d9842b0dba 0x10fc1f2832907a6 0x115400c879f0ebe 0x4fc2068461087a))))) (q (q (q (q (w 0x4fe0f188dd09d2 0x159409f81490f3d 0x15dc21581e30dba 0x4fe21586dd11ba) (w 0xcdc2ed86730c65 0x58619b87f70672 0xf341be82b11159 0x136c41285c283c7)) (q (w 0x141c1ae88d08513 0x5ec0ad432990ea 0x5ee03186c282b7 0x70e12384770385) (w 0x239a123c2590531 0x6140b443e586e6 0x1036109876687f7 0x1c72215c7630d11))) (q (q (w 0x1ca4379872306d2 0x21642e043698dc6 0x1a4295443d9116 0x2dc43940698306) (w 0x9dc13e8434887f 0x5bc0b5840a84ef 0x122627a85e488ef 0x122e35583df0d51)) (q (w 0x107a272c6750d25 0x15b414e44e9830a 0x66c218852e8a77 0x1e1c29a884309e2) (w 0x10c60ab856f0ad2 0x153c21988430a5d 0x864218829d0a56 0x10ce12f839c8863)))) (q (q (q (w 0x7d401e821d1019 0x9dc11b82eb05c6 0x169c1ef837f053a 0x16d43c38259048e) (w 0x7d62cc858b09e2 0x5a62cd866b02d1 0xd210ec7490a19 0x21b427d403582f2)) (q (w 0x1eb423a41798206 0x1c4c24086da848f 0x144c1fa83ef0dd6 0x182c02f862a84ef) (w 0x894017825085c7 0x132c22f85ce805f 0x13d439342258c76 0xbae12f87cc84a3))) (q (q (w 0x109420f80d11165 0x2521bfc889030a 0x734256848186ce 0x22fc425457791ce) (w 0x2541b385770956 0x212a2bbc1cd095a 0x2541b384ab109e 0xd1a2bec1cd095a)) (q (w 0x9e1b28211004e 0x15221a3c00b09dd 0x230a1a3c34701ae 0x35c091811f00ba) (w 0x166e15685ec89df 0x13b41178819032d 0x13b444585248b4b 0x21ac38145a78dbe)))))))) (q (q (q (q (q (q (q (w 0x168447845ab8b06 0x6dc4058503031e 0x18b409580ef0b5e 0x54402c805f00b6) (w 0x1a7c274819702aa 0x1a5c38986bf0cba 0x143c29a81850016 0x13c42da842f0b4e)) (q (w 0x18b202dc4ed0dbe 0x63e07780f70256 0x1bd40cb805907f6 0x169c29a86af030a) (w 0x13b428986df085e 0x17c03f81e08b5f 0x1bd436f84ed0c5a 0x5a40cc41e18c1a))) (q (q (w 0x1afc0b4c5250a6a 0x1b7c00586970e26 0x8ba2dec4ed0a26 0x16bc39285bd08be) (w 0x139c06045af8d5e 0xb3a060c0ef0252 0x84c38f8417029e 0x225c41e84750332)) (q (w 0x1c541068729103a 0x16f6369860d0dbe 0x3042de80c90dc9 0x3bc0c7812900b2) (w 0x15b429a850b0b5e 0x13b42cc852509e2 0x78437a85130dbe 0x31c33e86af0b56)))) (q (q (q (w 0x12e40bb86308183 0x1f1c1a78333092e 0x1b7c27685890baa 0x1bd4289872d0e06) (w 0x30603f80c10b56 0x14da063c0850551 0x1de402580430606 0x40c0bc875d0116)) (q (w 0xe4c06087bd09f6 0x13b403f82910a1a 0x1ca2021c6df0b06 0x10c1598929035a) (w 0x1f3a021c13f0522 0x1d9c18682790472 0xacc27b85e1077a 0x1d0c394408b80e2))) (q (q (w 0x2e409088c30116 0xf4428e856d0f0a 0x1c403f813f0b32 0x19742c180430c5a) (w 0x1b7c27687130d7e 0x19f4357800b0d2e 0x1c94435805a8087 0x183416c83611192)) (q (w 0xf5c1b583d510ae 0xa6202dc7151206 0x1e1c39285a502b6 0x207432688410b7e) (w 0x21ac1ec860d045e 0xe74441825f0e5a 0x1b7c276805b073e 0x1c5448187290522))))) (q (q (q (q (w 0x10c38186af027e 0x1b4a021c0c10cfa 0x1c7a02dc04308c6 0x61429a805b083e) (w 0x16ac22f87250b4e 0x1abc00586970cfa 0x1782021c0430da6 0xa6202dc393125a)) (q (w 0xe3412983930e9a 0x1eac1c4407f8722 0x1e5428a82530b22 0x1fe03f80ef0242) (w 0x18c2045c1010fa1 0x17f2021c0430342 0x1d443a340c18c3a 0x61433f415b80c2))) (q (q (w 0x6e40db837e831f 0x13c40c785350b6a 0xd941d941b78a4a 0x10a0f0c3a50746) (w 0x184342422f853e 0x17c246425f8bee 0x1a2c1f58603017a 0x1bfc386820c853f)) (q (w 0x1c9a128c72304a2 0x24aa181c25109e6 0xc0c0c286a309ea 0x12e40e183d886ff) (w 0x115c18941c38942 0xab4361431387f2 0x17e434e83db00c6 0xdcc0d682cb0386)))) (q (q (q (w 0x1aa416984790356 0x116418941c3830a 0x2541af83590f1e 0x13cc35684570386) (w 0x2c42486a71256 0x198a0e1c303030a 0xdfa165c6fb09ea 0x6ac16541c38386)) (q (w 0x115c384820c8597 0x55c0c543038596 0x1a12189c00b0606 0x1a2412c835988b2) (w 0x1a4c27289030876 0xb4c00584dd0d1e 0x192c26884de84b3 0x13741ef84370cc6))) (q (q (w 0x65429685b105a6 0x964128830309c6 0xc4c0ca852d0b62 0x6ac23584e308ae) (w 0x10a0e1c1c30596 0xf7423f8251892a 0x52c338425985ba 0xf6443f885e8297)) (q (w 0xb2e1b984b710ca 0x52e0e183cb0296 0x52a0e1c78d0595 0x52e0e183cb08aa) (w 0x138c0a581a50031 0x52c00c81a10ce2 0x42c3e8414b89c6 0x5ee15b817a85a7)))))) (q (q (q (q (q (w 0xdaa125c24b0b31 0xd8416682eb0092 0x52c038824a859b 0x1a7433786ac8497) (w 0x91a175c6b10d56 0x4d41dd42478296 0xa6209cc1370272 0x7440f8430391ae)) (q (w 0xc4e02c84fa83e3 0x129c0dc8193107d 0xdfe0a581f9108e 0xe761d38063106d) (w 0x3a21cfc6d70da1 0xbe402143a386ce 0xe96248804285f3 0x10a1ddc4930085))) (q (q (w 0x52c1be43cb87ce 0xf360a583cc86fb 0x10a179c2f30085 0xbfc02142f785ee) (w 0xf6e0a5847285ff 0x11c21f3c14b09b5 0x52c1e743f98296 0xf260a583c8879f)) (q (w 0x63221dc14b09b1 0x127c021418d88f2 0x11c60a5847488d7 0x10a1e8c14b07a1) (w 0x52c28f44738ec2 0x11fe0a5854288eb 0x10a246c14b0bd1 0x52c2a344919172)))) (q (q (q (w 0x12560a585248927 0x162224fc14b0a9d 0x52c2cc44a18296 0x13460a584f08973) (w 0x10a26cc14b0b6d 0x11e448e44db8e5e 0x137e23c87da89bb 0x10a223c14b088d)) (q (w 0xbd4021447d88fa 0x138e0a585c085eb 0x17ca276c14b0bcd 0x52c2a244f18296) (w 0x13d640f804289e7 0x1792285c14b0a19 0x8ac021450d8296 0x1f603e80428457))) (q (q (w 0x1a7a0e9c14b03a5 0x52c2fa451f8296 0xefe0a583be8a4b 0xd6a193c14b064d) (w 0x52c38b435b88f2 0xd0e0a583428a5b 0x163a2a1c4790f65 0x11e403345458296)) (q (w 0x151e23c88a880cf 0x10a06ac0d50085 0x12402140a7814e 0x14ae0a5852a8093) (w 0x10a2a7c8930085 0x52c12d43b38766 0x160e0a5888084b7 0x13121cac14b0729))))) (q (q (q (q (w 0x11e416744c58296 0xff60a583fc859f 0x17fa2c4c14b0bb1 0x52c3fe458f8296) (w 0x12160a584848b33 0x1d120fdc14b03f5 0xc922d2c4790296 0x11e428943258296)) (q (w 0x1e60a580788a27 0xc120b3c14b02cd 0x11e41f4430588f2 0xda623c836887d3) (w 0x10a1e3c14b078d 0x11e431b45a78ed6 0x16be0a587808b57 0x78a144c14b0511))) (q (q (w 0x52c21e41e38296 0x52c0b1443d88f2 0x16de488804282c7 0xfea034c14b00d1) (w 0x52c10e43fb8296 0x7d60a581f4843b 0x10c2013c0270085 0x11e413b44318296)) (q (w 0x11e6429804284ef 0x1fa0b4c14b02d1 0x52c060407f8296 0x63e0a5818e8183) (w 0x10a0a5c14b036d 0xb3402141b783c2 0x786219836a8087 0x22da041c0830551)))) (q (q (q (w 0x1aa2166c4d107be 0xf6a1b5c6ab09da 0x10ce31586210e96 0x1a02166c4a30599) (w 0x16f635586a90a62 0x13da2dfc8db1041 0x1a8c340869d094e 0x6e42d745c18d5a)) (q (w 0x176627b86948b87 0x13722f2c4f70d09 0x127a1c4c3890622 0x37625280dd0af6) (w 0x236c15c88630f81 0x1cc03b87c089bb 0x2bc08788ea80e7 0x154048878a80ef))) (q (q (w 0x392048c033093a 0x2be44881750aa6 0x185c09888cb0d15 0x133c2fb84af015e) (w 0x179e12480ec815f 0x1a3c39984cf05b2 0xb5a2f4c0af050e 0x133c2f4820d0bce)) (q (w 0x2bc143868f0e66 0x13ec040855285af 0x9241d5861701ce 0xa1c34582db0262) (w 0x17dc34787330316 0x133c34782d70fd2 0x1f2c3e04249815e 0x3fc143c55f078a))))))) (q (q (q (q (q (q (w 0xea434581310c2e 0x17dc34780af0492 0x117434942d7899e 0x1a540b388410d22) (w 0x12bc34084010356 0xe0c332877d00b2 0x1a643f0808b0202 0xb5c34281310c2e)) (q (w 0x2bc12483a90d16 0xb5e26785f70d1e 0x1f04096801d01c9 0x185c07f82d70aa6) (w 0x9241d4868b0262 0x133c2fb868f015e 0x154c094810d003b 0x59c45d8690815f))) (q (q (w 0x12bc20081ab0d2a 0x18c094877d01c6 0x2bc04581010cca 0x7426785f70fc2) (w 0x4441ea40af8d0a 0x1a2c080c01d06e6 0x17dc05786170262 0xa1c30b40af899e)) (q (w 0x2bc080868b0262 0x133c2fb801d015a 0x220c03b80e6803b 0x1a3c165407780aa) (w 0xb1c24e88ca815f 0x1261d0804881cf 0x4061cb84bf0a15 0x1492088c0ef0a59)))) (q (q (q (w 0x16441e7424980be 0xb1e22783e6850f 0xb2e3d48131001d 0x7ea16bc7910c29) (w 0x120a16dc4a706fe 0x5f41bfc3e1080e 0x140c2d081eb03a6 0x3d4078815702aa)) (q (w 0x6e416d847f03ba 0x172424a850f0a7a 0xe0e26384a7093e 0x45e1c181170a59) (w 0x8bc05380a300f9 0x29e34780a385ea 0xd3411687710545 0x153c05382f90d1e))) (q (q (w 0x1f02116c0cd09ea 0xe34026822d08fa 0x24bc026c2f90a9e 0x1f02116c3630d1e) (w 0x11e427a80a10b6e 0x30c0a142f5845a 0xbd4239826f014e 0x9be11684f508f2)) (q (w 0x29c1518227125d 0x134347822d09b6 0x4fc268404d84de 0xacc14d8787014f) (w 0x86403880af0d16 0x1a1c34286950cca 0x117c22a84610d22 0x1a0406b809508ba))))) (q (q (q (q (w 0xb34348422d809a 0x1a4c42484630882 0x1a6433284bb08be 0xbd622b869484df) (w 0x21da1a6c4590d29 0x9bc2f2438388c6 0x1a2c2a1834f003a 0xbd4272426f86e6)) (q (w 0xea6137869508aa 0x1a4c17a82930d21 0x16c424f85c91086 0x22642d683a90942) (w 0x1a1415882070ae6 0x138c2ea826f069a 0xd3c23a83990d1a 0xdcc3458543003a))) (q (q (w 0x1a0c26982750d32 0x99c228828e8527 0xad42fb80550526 0x9bc34a834d0d0a) (w 0x138c3448393055a 0x741a785d508ea 0x150c26983730d16 0x129424040558d32)) (q (w 0x17da02ac34700aa 0x13dc15a8695034e 0x69e1a7801d09c6 0x1540d384670d09) (w 0x150c3f08095094a 0x1561b383730d16 0x5c634584ad02e1 0x7434285d90d15)))) (q (q (q (w 0x99e25285d4834f 0x18ea016c02d01c9 0x1282072c1090216 0x372085c4270f8e) (w 0x110416640dd8a26 0x164295855284df 0x212a147c4530102 0x173c0c2828f08c6)) (q (w 0x524325822508be 0x294011808108a6 0x1d43aa82aa8103 0x1ed407b8586844b) (w 0x200c1d0842c851f 0x89640182248527 0x182217ac7b90971 0xd362fb86070a62))) (q (q (w 0x6be071884f035d 0x15fc19c834f01d9 0x15740d788dd0972 0x25416e80b10522) (w 0x117c22c8467003e 0x118c34380a501be 0xc5c07641af8016 0x200c3aa83118622)) (q (w 0x8441ba80ec862f 0x29406f801f0622 0x5dc01743999006 0x8441cc80e3000e) (w 0xc5c15582630622 0x8c014801f035e 0x200c00580a501be 0xc542a884b4803f)))))) (q (q (q (q (q (w 0x7e052801f0602 0x155a014c1310c01 0xa9c243402f8596 0x173c3e0855907be) (w 0x130c05282dd0046 0x92400740e390ee 0x3342ab87c10ab2 0xaac23387550032)) (q (w 0x21dc24f85c901c6 0x294148855d08c6 0x117c17c84c30016 0x200c00f834505e2) (w 0x1d2c426824681c7 0x6be26186210c56 0xf7c20b884509e1 0x210c1248609069a))) (q (q (w 0x48a153c4c3093e 0x182c38082e30262 0x4c402f83d085c7 0xf42188c6070dfa) (w 0xc44153801d10de 0x642318383035e 0x1164071822508ce 0xb7405882910aba)) (q (w 0xbc41a283410016 0x117c00f82f90986 0x72404c81bc81c7 0x13c424387f3006e) (w 0x139400883d109b2 0x1a0c3e0801d0d26 0x16c424f85c90c6a 0x26626188770942)))) (q (q (q (w 0x18ec1ef87f30b85 0x33426185cf0ab2 0x17242d884670032 0x157424f84a10132) (w 0x29416e80b10522 0x118c43b82530986 0x2c22f80e304da 0x18ba04cc01f05f2)) (q (w 0x16c422c84350b96 0x18a431384a10ff6 0x94c23188770132 0x157417c84c301c6) (w 0x117c00f800b0522 0x29406685568133 0x89421940e3803e 0x18bc1bd844104a6))) (q (q (w 0x18a41a282dd0cb6 0x124c2dd861f0c42 0x189c25584b90b16 0x2643b2800b0c2e) (w 0x38c148855d08be 0x38e00f82f30c56 0x1fec24381b90c31 0x127c2e482dd01c6)) (q (w 0x2c30b86270956 0x157422f80990eca 0x38e23184590522 0x12d20d7c75303f9) (w 0x2641a080a5060a 0x6e433d41bd803e 0x156431d83df093e 0x248c20941c98b9e))))) (q (q (q (q (w 0x1d5403a822500a2 0xb5411e40519006 0x119c00c42a7854a 0x12e428e81fd05ab) (w 0x157402882a7060b 0x118c1c982dd0522 0xa9a028c2f30eca 0x8f2153c2dd08c6)) (q (w 0x8f6005809908c6 0x67218ac92b0e69 0x643cb839708c6 0xc5e148855d08ce) (w 0xd3635183970d61 0xa3c18b82530449 0x1d9416e823d069a 0x38c0de82a705e6))) (q (q (w 0x7c1a2845f0132 0x1db211ec0b10016 0x640d781fd01c2 0x136428e80ef08ce) (w 0x2c4148855d0972 0x157418240e18eca 0x1d9417987550522 0x14411e80e11006)) (q (w 0x38c22f80990162 0x2c00f8345037a 0x18240a5860e80a3 0x3862fc85fb0be2) (w 0xc5437f846f0d45 0xb8c070813100be 0x125429a84b90a3a 0xab43aa84670032)))) (q (q (q (w 0x1d9405882910aba 0x1164071845f0132 0x7400f81bd05e6 0x6be401800b00a2) (w 0xc44171824901c1 0x12e428e84670032 0x8420fec2910aba 0x89413280451246)) (q (w 0x6bc23181fd00ea 0x117c04c87650162 0x6f4179845901c6 0x14400e801f068a) (w 0x15f2022c8030016 0x74022807588c6 0xb2a022c00b00a2 0x17c16a4051819a))) (q (q (w 0x156400784ab07a2 0x334148855d0f82 0x2c05280b100a2 0x38c22f80990eca) (w 0x3e00f804508c6 0x18ea028c0cd003d 0x1f042ac84ab0a8a 0x29405880510c8e)) (q (w 0x118c07180990016 0x1dec25b4051808a 0x9cc104828102ea 0x2641a283410556) (w 0x3c3aa845f008a 0x200c00f81bd05e6 0x14ac0c2863a801f 0x16401185cf0ab2))))))))) (q (q (q (q (q (q (q (q (w 0xa442ae8019001e 0x117c04c8765014a 0x14400e804508c6 0x7a007c4670016) (w 0x3e401800f063a 0x7e10782630601 0x1bfc37e84e90d45 0x142c29a868b0047)) (q (w 0x20ec3434045892a 0xbd4329804480a3 0x3a02fc2910aba 0x20600780810256) (w 0x2060408103001d 0x158406488b50601 0x3e052800f0102 0xc06f81df03e5))) (q (q (w 0x7ec3b740818016 0x125429a801909d6 0x200c19440998f76 0x12541ce838681c7) (w 0x200c10841758a3e 0x6f64018364835f 0xd720efc8030585 0x200c00341fd9006)) (q (w 0x83e401892e800f 0xb42108c80306d9 0x200c03e423d9006 0x98e40188d880fb) (w 0x352114c8030451 0x200c1d940d59006 0x9ce401849c84cb 0x141a106c8030419)))) (q (q (q (w 0x200c3aa42819006 0xa9e4018886851f 0x1742161c8030e9d 0x200c01342cb9006) (w 0x78640181e0804f 0x6da021c8030085 0x200c04841b79006 0x1de40180768123)) (q (w 0x39a168c80310d1 0x200c18e40e79006 0x28e40180a285ab 0xbba171c1a10df5) (w 0xbd4183809b1136 0xdc03682190b12 0xa6a04dc3d109b2 0x2c34142ef8606))) (q (q (w 0xc6c0c2858e85e7 0x10bc2ee82050402 0x694180c69b01ae 0x117c35d43038aee) (w 0xc0c22e86ba860b 0x103c2d480a68607 0x7fc0d2866902ae 0xc0c35c84ab040a)) (q (w 0x29c06b869a814f 0x8140ff8822814f 0x1aec22e86b90956 0x15a42d888430b0a) (w 0x1af410282010ace 0x166c35b4303814e 0x1b041818731052e 0x29c35e820103fe))))) (q (q (q (q (w 0x250c35b43038cd2 0xcdc3988297069e 0x127c268857b0f0e 0x7e4101820103fe) (w 0x12b405386bd0cd2 0x7e609f83030d6a 0x7e435983010609 0x7e60fc86b300ea)) (q (w 0x1184428420388ce 0x16d4204829708da 0x127c26888430f0e 0x7e4102820103fe) (w 0x1ae406b82030d66 0x1a6c09f80a70d7a 0x1ae2053c1f908ca 0x7e405384ab08ca))) (q (q (w 0xae40f240a785e6 0x7963ad868a81af 0x16020fcc1590c85 0xd5c14e838103de) (w 0x19420f7c0a704aa 0x7fe09a813b0fca 0x15bc24a824f06f9 0xac41104201868e)) (q (w 0x2e414c829d09fa 0x29c25c83d10ada 0x2c34a4203868e 0x177c49880d4840b) (w 0x11f206ac105038a 0x1a5425686e3036e 0x81206ac0d50016 0x1f206ac0d5094e)))) (q (q (q (w 0xaea0dbc1050186 0x3b20e2c0a709de 0x714110c60b0066 0x14741a8820f015a) (w 0x196425c850b08ea 0x1ab41c980d50e1e 0xd1c3158211027e 0x1c043de862b017a)) (q (w 0xbfc082838d10e2 0xe8434a81b70dc6 0x6de17f8105071a 0xe4c24b843b0e55) (w 0x71617f8105071a 0x7141dd80870251 0x2400284a10f8e 0x4fc08282ff01aa))) (q (q (w 0x4c41104005868e 0xe843808211015a 0x6dc002862b041e 0xbfc082838d10e2) (w 0x2c0c640058016 0x564281418d800a 0x2f42d981dd080e 0x121a0dbc347014e)) (q (w 0x1a540dc84631002 0x1c8c25088110016 0x22f435682dd01aa 0x71622f8347000a) (w 0x6e4356818f0e55 0x35400c800b0d2a 0x7143ef8723000a 0x7161a386ad020a)))))) (q (q (q (q (q (w 0x714107c1a10019 0x1de0488076838b 0x1dc02b828b07ad 0x2405683a10226) (w 0xe2c131828480af 0xe8402b8113014a 0x6202bc105015a 0x1de1a38521041e)) (q (w 0xabc39588ad0791 0x169419c821501f6 0x12e42bf870f0cb2 0x7da048c347014e) (w 0x11ec048834f1176 0x83c00c81550632 0x77403b81fb01ea 0x166424f85910f26))) (q (q (w 0x15c38086d10cb2 0x73406a81c5117a 0x2f400286ad0372 0xd1c053862b0dc6) (w 0x2b40554005840a 0x1417d818d020a 0xbba002c1050fa6 0x661a384b90ada)) (q (w 0x15e315852103f5 0x11ac11e81df05b1 0x22c41ec8865048a 0xd1c0cc407786e6) (w 0x2ae1a381968123 0x66a06ac3470329 0xd1c08f4113868e 0x48e1a38122823f)))) (q (q (q (w 0x76a090c3470241 0xd1c0ee418d868e 0x65e1a383d0832b 0x11d20bfc0a702fd) (w 0xd1c43d4199868e 0x7161a385d48337 0x124a0e6c34708fd 0xd1c1d841db868e)) (q (w 0x77e1a3849483bb 0x1282102c347093d 0xd1c25c420f868e 0x605380008423) (w 0x1412110c0a70a05 0x29c103423d814e 0x93e0538554840f 0x156a142c0a70f9d))) (q (q (w 0x29c27c428b814e 0x4e0538012852f 0x111a14ec34709b1 0x29c23d42bb868e) (w 0xbbe1a384e285b3 0x13b2179c3470ba5 0xd1c2784301868e 0xc161a3850a8607)) (q (w 0x22b2188c3470a19 0x29c0684315814e 0xc5e05388c281a3 0x3f218ec3470a3d) (w 0x29c0df40fd814e 0x3e605380f8837f 0xd0a01cc3470071 0xd1c27b4329868e))))) (q (q (q (q (w 0x96e1a3825a866f 0x131219cc3470b05 0xd1c3a34341868e 0xc7e053831e8687) (w 0x1f8a1a2c3470979 0xd1c2c7434d814e 0xd761a3848486af 0xcfa192c3470649)) (q (w 0xd1c03c433f868e 0x59e1a3816680f3 0x78a1b2c347087d 0xd1c21e41e3814e) (w 0x8761a3821c86db 0x7d61a380a703e9 0x10c21b9c3470911 0xd1c123437b868e))) (q (q (w 0x29c1a38168848f 0xe0605384ee82d3 0x52a03fc34700fd 0x19ba0a5c0a7068e) (w 0xd1c1754383868e 0x92e1a3824a85d7 0x56a060c3470181 0xd1c0ba415b868e)) (q (w 0x99e1a3826682eb 0x722137c34704dd 0xd1c0b841c9868e 0xbd61a382f482e3) (w 0x1702022c3470089 0xd1c0804387868e 0x4961a381248203 0xb32085c3470215)))) (q (q (q (w 0xd1c40942cd868e 0xdae1a3836a8733 0x45a0d3c347034d 0x38208bc0a7068e) (w 0xd1c04d40e1868e 0xd1c0f2409b814e 0x3761a380dc814f 0xc640ef853d0319)) (q (w 0x7962ef86950636 0x62a1a3c00b095d 0x24040418b8016 0xd9625683648103) (w 0x70206ec37701b9 0x128c3d2439d8016 0xeae25385c28753 0xdea0b0c56b02c1))) (q (q (w 0x15f40e4437b8952 0x1a2c25985f68393 0x3842f743b18d2a 0x88c16540e18c16) (w 0xc6c02282ad0556 0x130c00483e908ce 0xe44231805108be 0x2c136838f0726)) (q (w 0xc6c14f8620808b 0x1d2c05e805e853f 0x8443c283b1060a 0xbe404a829f11ba) (w 0x117c233831b008a 0xe3c1c982dd08b2 0x4bc005846300a2 0x1161368391001e))))))) (q (q (q (q (q (q (w 0x18ac314874b1209 0x92437e405f8262 0x3842dd805f0c42 0x11400e88dd03b6) (w 0x116422f84670636 0x4bc005846300a2 0xe841368391001e 0x8a2022c26d071e)) (q (w 0x88c1f4409584da 0x2404a820b044a 0x1db2004c04504da 0xc1198243051e) (w 0xbdc112846308e6 0x9b402280090722 0x77c29a83fc8007 0x164233831b00a2))) (q (q (w 0x9b41c8800b0006 0xa1a001c13f08c6 0x117c00140098a2a 0x21dc05186868007) (w 0xe0838002808b 0x92028c2950675 0x3bc14e402586ce 0x4c13d834c812b)) (q (w 0x16b2097c0b70656 0x5bc221841d049e 0x198a0b7c47107b6 0x100c1fc4223909e) (w 0x8960ed831d0b76 0x7b2119c25d0709 0x14020f6c1eb007a 0x6843024243852e)))) (q (q (q (w 0x1fe159807e8493 0x261cb80090771 0x842127c35104a9 0x95625482190a76) (w 0xc12143c7a30d29 0x15b4157829904f2 0x36414d428f8422 0xb8c18d429f88d2)) (q (w 0x1e9c1cb86468557 0xae4320886311b6 0x28c0258142855b 0x40c27d81790722) (w 0xb2e3ec82f90016 0xc6a1c2c7930409 0x125c1d243b38346 0xab42e784c90773))) (q (q (w 0x15dc22e81f70f4e 0xfdc49084a70afa 0x6521ddc2b90c8e 0x45c00e43c58a7a) (w 0xae42df43d18016 0x241c420870087d3 0x14021fcc6a30dfe 0x60c241829707ea)) (q (w 0x60e09b81b902fa 0xfac14bc3c503bd 0x137c02443c585fa 0xf6416a804984e6) (w 0x9ce1b083d50742 0x129c16d88ff03f5 0x334040814885ab 0xb6c1b380ea85b7))))) (q (q (q (q (w 0xcca018c03105be 0x143c2eb88390772 0xfdc146858d0f36 0x28a16fc64b01ee) (w 0x192c005801d022e 0x340f9813307ee 0xb741284117800e 0xe5c1e882df0667)) (q (w 0x1bec08b81330dda 0x198c32583f7000e 0x18940f9800d0382 0x7401881a30636) (w 0x1a018c2730016 0xba016c0cd005a 0x9cc01880c30102 0xba016c02d0746))) (q (q (w 0x6ba003c00703e6 0xb6c47d402f844e 0xd2066c367096e 0x86075834b0042) (w 0xb405680cd000d 0x382016c2730062 0x19dc006403180be 0xccc12d4035813e)) (q (w 0x3bc1dd405f8286 0x23a04fc8db011a 0x17c255855908ae 0x8bc37684bf072e) (w 0x1e9c0a081490f52 0x3bc02380350286 0x1ddc02188db0ef2 0xcfa021c0c90fd6)))) (q (q (q (w 0x943bb405f87d6 0x23e086824c804b 0x1ddc02380350292 0x9406480430ef2) (w 0xd6005801d005a 0x1ddc02380ff0291 0x43440a40438ef2 0x3243bb8043011e)) (q (w 0x19a021c02d0ef2 0x1ddc01a804310c2 0x84c419402d805a 0x24c02c829b08e2) (w 0xb4402483d4806b 0x27a021c28103fa 0x5a43e040498352 0xae4431854d01ae))) (q (q (w 0x2434024831b11b6 0x40c02c807b0c7e 0x4a4096832f01de 0x18ec06b87c10192) (w 0x12646d82b910c6 0x6a441a407b87d2 0x12c37385368127 0x5e442a85cf0162)) (q (w 0xf241c9886709f6 0x20d40d587230582 0x8443c2857f0542 0xb4005852311ba) (w 0x1824098862901fe 0x211421d404b8126 0xd3c1e1883502ee 0x83c3e387270096)))))) (q (q (q (q (q (w 0x2374016800b0a46 0xed407f84208097 0x1ef400185ce8127 0xad4367855f10ce) (w 0x182402582ef0332 0x69418d409f8126 0x27e46e809e815b 0x11c2066c1ab1069)) (q (w 0x3861a780d7909a 0x33439182c1013e 0x76c2dd80930c12 0x213c41a409391ba) (w 0x336233831a813f 0x246c02380a90b9d 0x1ddc06488f90ef2 0x24c288852306ce))) (q (q (w 0x22ec41a40478016 0x1444291809386ce 0xa3435540eb8016 0x9f42c5831f060e) (w 0x40410883110476 0x18a4025870b038a 0x1d9443380eb008e 0x24c15180a30de2)) (q (w 0x125c190800b0e4e 0x23bc12d40938f92 0x2042e7410d853a 0xb741a488a10186) (w 0x130c35581b900f2 0xd9c3e484970126 0x3ac023800b0d26 0x12c2a286aa8103)))) (q (q (q (w 0x20437080bd01d6 0x11c314800b0d26 0xb1c10340938de2 0x30e0f381270a7e) (w 0x30e06181cb0875 0xb8424c83510235 0x12c1a98198822f 0x46e04086e101d6)) (q (w 0xa5a093c1db0bad 0x49c08d80c302d6 0x1aac0dc8727022e 0x20437080bd0986) (w 0x1a4c023862901d6 0x73432a870b0016 0x2f426186ab0372 0x11c314800b0d26))) (q (q (w 0x46e07580810dc2 0xe0403583b30c11 0xd4c1a6828505b2 0x2f4025870b0caa) (w 0x2c34980810dc2 0xc22093c0470c52 0x4ce1be8237002e 0x1a4c02581270a11)) (q (w 0x1b8402386290016 0x147410841278102 0x6e408b81270283 0x1a4c05e84c30d56) (w 0x1b8402386290016 0x46c1cd80eb0102 0x4cc19d41178e4e 0x8442bf87850bb6))))) (q (q (q (q (w 0x45c0a0850901ea 0x1b8405e80eb0096 0x11c31484c30102 0x1a4c355870b0caa) (w 0x1c9c08d839b0016 0xcec11b837c822f 0x4ce1cd8315069a 0x6c19d834f013d)) (q (w 0x20437080bd01d6 0x11c314800b0d26 0x6c16c88388037 0x15ec2c881950266) (w 0x146428a87a10f26 0x46c08b83310a2e 0x195435581b90e4e 0x2f4075804b0e16))) (q (q (w 0x2c34980810dc2 0x142200dc0470c52 0x8d418a82d90282 0x7c2e781af0022) (w 0xe3c36782f704da 0xc6c1df847d071a 0x2f4025870b0caa 0x20d40d083930dc2)) (q (w 0x11c314800b0d26 0x2374355808101d6 0x237404a80930036 0x1b8405e80eb0096) (w 0x18a400586930102 0x49a008c727008e 0xc141b9851d04fa 0x1aac46e8211032e)))) (q (q (q (w 0x1a4c05e80eb0096 0x4402386290016 0x12d424b872706a2 0x6e1a780810dc2) (w 0xd7200fc23d0699 0x1d5c28480ef11ba 0x3ac02583cd0b3a 0x1a4c04086e1017a)) (q (w 0x24c02386290016 0x992008c01b0022 0x6e0de80270416 0xc02023c0f30539) (w 0xd5a00bc015002e 0x65201ec03d007e 0x5ac06a40818372 0x2d419580128127))) (q (q (w 0x6540d882588027 0x14204fc1570a5e 0xbbc10881970afe 0x2d62bd820480a3) (w 0x149a06ac0110dfd 0x1ba2075c15d0442 0x2f404041178e72 0x204414383688103)) (q (w 0x46e261835b041e 0x44e09b81350225 0xbd2003c00d000d 0x1d2c182400d81f6) (w 0x4ce05e822c824f 0x14543ab85910401 0xad41a180610283 0xcd43c4837c80c3)))))))) (q (q (q (q (q (q (q (w 0x4c1a64143865a 0x168a0aec56d0293 0x1bc20bbc3e3047a 0x29406f41af8296) (w 0xae07680e90056 0xf3a052c8fd0bf9 0x56a06fc2af0736 0xbbc3ab856d069e)) (q (w 0xd32074c1df0422 0x1b42c882d901be 0x65c02881db053a 0xd340f140ed8982) (w 0x3a615a80e882b7 0x7061f883f30bd5 0x48a0f1c4650635 0x1f436c41f38172))) (q (q (w 0xa74077835c80fb 0x8060f4819483fb 0xb0c1c4810704e1 0x41e1d083d707aa) (w 0x89e0c08449086d 0x1f605880bd00f9 0xef41a783930b4d 0xd3c086423786e2)) (q (w 0xcf20e2c397038a 0x93610c825506f2 0x1ac434084a70201 0x1d6434e42558d42) (w 0x1b603681f284b3 0x16743ab87510245 0x1b520f9c5910fba 0x404358425b838a)))) (q (q (q (w 0x9b615286a104b2 0x56a138c3930715 0x3b406f80bb05b2 0x2ee32c870f0e56) (w 0x824105836304c9 0x50c0a0812282b7 0x50e12084b08283 0x1982104c8e5114d)) (q (w 0x4dc09d86550cbe 0x3b406f8148826f 0x18d434c81a7089a 0x1644342868d0d02) (w 0x37e108856d03b6 0x11ac132879910e1 0x13d426d84110962 0xd9c05182f906ee))) (q (q (w 0x10e432804281db 0x52628981a30671 0x3ae0b5813501d5 0xa740b5c0ef0585) (w 0x10e1af8042834f 0x1b6405e84ff03c5 0x4fc108851d0086 0x12b402186d88417)) (q (w 0x10e00580af0416 0x6e17c84910035 0x2bc05e84ad034d 0x4fc005801b0db2) (w 0xd7c3df401b8086 0xdbc153420b8086 0x78c08a87bf09d6 0x147410586d90662))))) (q (q (q (q (w 0x10c09f84a70422 0x6e00580af0036 0x135c3d081d106a9 0x13c03881850a2e) (w 0xdf41e080d88087 0x18040d486ec81b3 0x10c0f141d18f6a 0x10e22e801b01aa)) (q (w 0x1f1c1f3845d0ffd 0x1b543da83970a2e 0x6c02186c50d8e 0x85a021c577027e) (w 0x14cc28e856d053e 0x78c08a80710732 0x354058834b0426 0x22ec365420b86ce))) (q (q (w 0x7541058367042f 0x6c2bb804308ba 0xd9c45d864a8087 0xce404681d083ab) (w 0x82e09f82110a3a 0xd2416e813d0dd9 0x4fc108858b1176 0xe5c146413d8162)) (q (w 0xb7436286c70daa 0x3541b38349027a 0x162c10580b108ba 0x6c0ea80430422) (w 0xe5400f4043827e 0x1a84028806d008e 0x164428e86a50c72 0x82c08b80cb006e)))) (q (q (q (w 0x65c14e81db0422 0x10c36c80bd095a 0x7e00d8115027e 0x17da021c4570899) (w 0xf1c023c31b0346 0x11743498699113e 0x2c34086850d12 0x1b64192869880a3)) (q (w 0x2c028868a827b 0x167a00fc01b003e 0x1461b3834905ba 0x2c428982050b92) (w 0x68c2fc41d58372 0x82e1df83430636 0x982021c00b0085 0x3d42b1820303a6))) (q (q (w 0x44c125828f05b2 0xbc401741d380e2 0x2352017c3490696 0x6e402840118022) (w 0x80e253813f0d46 0x6e423281d30635 0x77c29a837707fe 0x4fc108851d00da)) (q (w 0x964206406d894e 0x68c473834b0636 0x3a403685f906ce 0x2f405986d90406) (w 0x15b400f801b0162 0x129c10285c90422 0x3ac0ca406d827e 0x129c0dc81d901e2)))))) (q (q (q (q (q (w 0x1b41df81e28167 0x1b62036c13f094e 0x4fc05880bd00a2 0x14634e81b9094e) (w 0x54059819303d5 0x65c14e8195006e 0x1b434e81b900a2 0x77c3c985c90a1e)) (q (w 0x4fc1ff84a7040a 0x1b641b38478806f 0x7c036c0b1017a 0x27433c40eb806e) (w 0xe6204ec6a30e0a 0x1fc07688e903e2 0x3540778457013a 0x9c1ee83cb10e2))) (q (q (w 0x1ec417c80a302b6 0x146c36c87a10b62 0x65c09184ad0a2e 0x4fc00d807101d6) (w 0x7c232831b0016 0x8c426a4071806e 0x3bc22b8185023e 0xf741e5887101aa)) (q (w 0xbe4051815b004e 0x119418d800b027e 0xd3c10b40278d3a 0x9c36c84ad03fa) (w 0xdc03886c700da 0x9e00f801b027e 0xe4c09080ef071d 0x7cc2b783cf0eae)))) (q (q (q (w 0x119418d85290ece 0x84c17d87c104d2 0x246c017834b0692 0x10c0058685022a) (w 0x4c13d828a805f 0x15b41a883530656 0x1294108830505de 0x7c058802f0db2)) (q (w 0x16ac31a868d0d0a 0x6c345804300aa 0xc7a009c0270016 0x1d9c14c823904f2) (w 0xf3c1be8787061a 0x14a402781f30a36 0x45419084650636 0x10c02a868d0d0a))) (q (q (w 0x9c005801b0d16 0xefc023402f8026 0xbc36c84a500c2 0x6c34585ab0026) (w 0x4e00580270d0a 0xbbc1df828f02b9 0xc6c29481410422 0x1b6409f804308ca)) (q (w 0x1a3431a8013009a 0x7c013868b0d0a 0x118c08a800b0036 0x6e1f280768027) (w 0x1f0c1ab823d0ccd 0x7e10785b1030a 0x9e05e87730db1 0x1e0d081a3000d))))) (q (q (q (q (w 0xde009802f822a 0x2ac21283e10305 0x77c29a82050b92 0x72c2414043898e) (w 0x168c212804307c2 0x2040aa815105b2 0x1e4c2e485350272 0x77c0e6811901e2)) (q (w 0x131c0dc82d5040a 0x2f425683ff022a 0xb4150800b003a 0xc22021c4630026) (w 0x85410d85db04f2 0x8442bf848d03ba 0x1e2023c03f095a 0x3f425a81bb092e))) (q (q (w 0x1d9c1a783230436 0x15b42f0803f008e 0xacc2a182d50422 0x1a7435688ff0d46) (w 0x45402186a50c72 0x2c00e80bd095a 0x118c009802d0542 0x1e003831a807f)) (q (w 0x4c08a8377007e 0x3cc1a8801880c3 0x23fc351825901ba 0xb5435286390d3a) (w 0x12b408a8043007e 0xa84005801d017a 0x144c2318013005a 0xdc18d401980c2)))) (q (q (q (w 0x84c16740198032 0x13cc44b814f082e 0x98c35685f90122 0x77c2dd856d0a6a) (w 0x23fc09f81db0422 0x12b408a80430d3a 0xb4150800b003a 0x78c00c84630026)) (q (w 0x8842d1837e8033 0x7ac07882d902fa 0x6e4296835503da 0x77c28782050b92) (w 0xfe0aa8135098e 0x73200cc4570031 0x2040dc80bd007e 0x12b426382050f26))) (q (q (w 0x2c00e802d0542 0x10e02586fe807f 0x6ba008c4cb0021 0x3dc41689250272) (w 0xa8405e84ad0232 0x2c00e804b805a 0x3dc014811680c3 0xfcc1a882848053)) (q (w 0x19e410a85db04ae 0x217416e84d5013a 0x168c2ba8391029a 0x7c18b82d904a6) (w 0x3c409c839902aa 0x2f4077811901ea 0x8442bf8043030a 0x83c2d881df0a6a))))))) (q (q (q (q (q (w 0xddc01682a1095a 0x4dc0a586d4803f 0x7c02bc057024a 0x147402180bd022a) (w 0xb415084ad0422 0xc6c231801907fe 0x2c009801d0022 0x4540258056803f)) (q (w 0x12b4108851d017a 0x182025c02d0542 0x7c02540578022 0x2c00e80110086) (w 0x117418d84630026 0x246200fc457006e 0x94c0238229069e 0x12b4108856d0bc2))) (q (q (w 0x2c00e802d0542 0x7c35186390d4a 0xde09f80ef0026 0x23fc01b88dd03f5) (w 0x2f425684630d3a 0xb4150800b003a 0x4c18d801f022a 0x11041cb83e6806f)) (q (w 0x76c2eb801f0d46 0x7401682a1095a 0x1d94358800b0026 0x1aac35680370d42) (w 0x119422e8457003e 0x1a62009c0190036 0x1a4c34a88490cbe 0x1c8200cc87709ca)))) (q (q (q (w 0xeac0a38157031e 0x61400c801b8372 0x77c29a82050f26 0x55c040401990ee) (w 0xb4150801d007e 0x2c00c401f8016 0x6606a80110026 0xb243e085c7104d)) (q (w 0xc1c8822905fe 0x11041128888806f 0x1a4410785b10d32 0xc6c06a81850d2a) (w 0x4c00882a3008a 0x52c390403f8016 0x12e09b84e90087 0x24c1f6854103cd))) (q (q (w 0x19640f2872b01a2 0x3540c2800b0096 0x2f40ef850f0a6a 0x1474198850901e2) (w 0x1b6401f831b0422 0x11418d80190146 0x4c008800b0546 0x4e4021871c807f)) (q (w 0xfea021c1850a56 0x2c00e80430232 0x1b6401f801d017a 0xa8c00580a3008a) (w 0x6406a80110026 0x110414440198636 0x6140088699072e 0x1a24345831b01aa))))) (q (q (w 0x2c34a80190856 0x2494322814a807f 0xc72021c0f7105a 0x16bc0e7804b830a) (w 0xfc2be8043053a 0xc6c06a80110026 0x1a1c1fd403f8032 0x6401f802d00ae)) (q (w 0x44009800b0636 0xb74138401981aa 0x7a41298487084e 0x1a44272826f0b0a) (w 0x3f81de 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(1,14698537099),(2,131956093378672),(3,123155905888289),(4,309514329630138465305336471566),(5,183),(6,1360506089497235590381503450356142131151716358),(7,14161666199),(8,128657893843003),(9,1892383),(11,517972787932028935),(12,8855491120850369208351),(13,3457026605089266705578486775095088013692452895),(14,12214255649),(15,93696104969681552388923423),(16,1049457474862760080),(17,91282533493082064800899119),(18,14429708423),(19,127547040063511),(20,67707889327386155297267739),(21,65289890416013110659940497),(22,1761313),(23,123157046632479),(24,500935525693970045527010638880617596837921),(26,500951143757960956654757307846507830575183),(27,542280306571465963048574795830),(28,37783433399999682128470108),(30,4501537037571609288715),(31,19084657639877927533359820553790889659119377366140130800615451),(32,114856808354500722872254542),(34,1035952173807485047),(35,1360499281357533834765910849009730771784818715),(36,118208171483233),(37,4501537037568992206886),(38,986406528108871734),(39,10551893420373096783894),(40,111833238890868408787918871),(41,111829918476942290041921591),(42,119309226369078),(45,827010140613364059372920627214),(47,747785305227958606541957488687),(51,981902925864427635),(52,36876037883342183842832395),(57,6715330995445109481526),(58,13892509751),(61,123159732019345),(62,8080367521303252688919),(65,118209245339783),(67,98416425255046),(68,120407194738827),(69,11745353867),(71,756689959616905350),(72,166029410222094),(74,5719040166877833977878),(75,113810125045905),(76,38884097483938033080942600422028427286),(77,166077403482805535347676386848504189018134),(79,59489240650537099651588922201820487702),(81,1017933926738870386),(82,827009236169475100496634708047),(83,67706561044736853775138848),(85,166029410254862),(86,1974318),(87,15100985398),(89,421969244703354975981790823339307602886662),(90,23019339894),(93,479157451858156565151976811623482359275547),(96,36876591411782778559782982),(97,63140865403071556547436233091981836322),(99,118211392823431),(101,981897979068268571),(102,1695790),(103,114856808354507320143347802),(104,14942074387581001416719),(106,15705309290),(107,202324635951184),(108,871582331249792817666055667744),(109,15436226662),(111,326708294806609927972416282229963896389663),(112,202317723541584),(113,15101255825),(114,986375739971518522),(115,1843407),(116,532351093484080258388618108945),(124,14942272559708702466054),(125,2332724718724998253256490438705158),(127,1302675),(128,4612217496515839131680),(131,8634089656823114743923),(133,4612235522460697321564),(134,4381532825482244869319593828802586),(136,85219869155383),(137,166029410197518),(141,594281949503914164043419377776),(144,1288047087694594062),(146,10551893420373029634070),(147,4868169537454646125072932369858590),(151,454633859523945113938808465196839636058135),(153,71032472395981558980534295),(155,1053907191574519843),(156,4353679325215831801870),(158,529893346518013433589235187743),(159,123),(161,9003047054646242328782),(162,2535581007852440091549010001190952),(164,4422075377787108286781575955472406),(175,15033393248),(176,846820507706706249576388157522),(177,569520125960773503823714189342),(178,1080987069696835665),(179,36876406926325443863912462),(180,302093036586925975995689418766),(181,15101288475),(183,7464206540935222472843230441963577),(184,4868357728522676066392949486444586),(185,15435874320),(186,569514684466248508110841176106),(187,34458297014635613919461382),(188,14698143879),(189,34155954825249060334985233),(191,264949393471234821048244518918),(195,644057631560024080),(197,1974326),(198,11437512781245968597014),(202,11437512780695877238806),(203,4501536996335426912270),(204,4501537032073648996384),(205,4612217496515839148106),(206,126456052023415),(211,68010157576731203733807126),(219,3456776138491482011854553218895502083442753546),(222,14564384972),(223,34456525915544701768908806),(224,1657386792058101839),(225,225),(226,4361027586671521852964162872008730),(228,4746653343803446474977847106224183),(232,86446239148592095637454864),(234,65894389800436967036870679),(235,11437499272096421175334),(236,11437499272096421175318),(237,27716960374),(239,28992028790),(240,15101288593),(241,1892398),(247,2121223768175452015605800415206951517113204347566848884742),(250,166077403503097852401130927986246290784270),(251,16107503728),(252,108207863398098668853059591),(253,36876591177562608963338254),(255,13208904649567359328291),(256,767558489845577924317393674262),(258,28186722422),(259,1805998431794724936),(260,61481460294116283341046494852262289506),(261,708138579062523181086128988182),(262,1974497),(263,27918286966),(264,28723593334),(270,4868347800820303219835266958852128),(272,1823976541990764550),(273,1769596),(275,109412398910640352687251501),(276,120410080870554),(277,1017928976721657970),(278,8670956103025092378655),(279,1017933926738837618),(281,109412288162616966941990923),(283,7139990078500473355283763900833824),(286,1841990940500246534),(287,8486470663288824971398),(289,247603725516224686323537100806),(290,1712329),(291,549504033309392976),(292,11745230864),(293,36876591285657796515979290),(294,56826971565961781539333572984324669454),(295,136129065503743931046655107892832507150342),(296,124258908258418),(298,65893172301807409129013280),(300,1080977166776803386),(301,35727180865191002804786787263684272154),(303,7600878292668978028559),(304,12175328519691929477130),(305,1843345),(307,37783175050993312446734368),(310,594280740135318630851796221984),(313,1843415),(315,13651572516919498924133),(317,1504253408134668358),(319,13355992207350704087117),(321,8855364983771751915550),(322,1747451636638908488),(327,36876591366740185014599694),(329,15101288655),(333,1504246261309030414),(334,4501536996335426945046),(336,14362001441),(337,15705358563),(338,126456051982394),(340,118208171458695),(341,15033172014),(342,8043748777474933891088),(348,14429708435),(349,4243215057748501389391),(351,131953140301902),(353,15101288602),(354,1761385),(357,120410952949874),(358,4501523527323087593514),(361,120408268595339),(363,10603577374),(364,15089702383366206349318),(369,15033819232),(371,7545972485668694524207276902482002),(373,8855491110951006773306),(374,12470404365078758055954),(375,4501537032073380495392),(377,4612217505313006092368),(378,4501537026575419621398),(380,120410953375858),(382,1035951071812313184),(385,4501537042520553046098),(386,4501537032073648930848),(388,2028471242300489109506482273075206),(393,14698143759),(394,15053106169082507141192),(396,8855473083357954695207),(397,1425454),(398,549504028879700006),(402,37782510941182860168790047),(403,34760565381070958293868591),(404,36876406930837839584550929),(411,36876591438807675395760160),(412,4422075368418080772231588410023958),(415,91282164170820652770910246),(416,517964540790104090),(418,563014832392904811),(419,1376310),(426,1414189110826254383),(428,132503365599286),(434,11437373171306787553299),(437,8634112117636982063142),(438,70726403662516853756526624),(445,302089712151728614191959236622),(449,4612217505313006035023),(450,20871856246),(451,4868332964280395626609110254305312),(462,1466514),(463,8855364976076176875535),(466,134155586650226),(467,8486322008206566809616),(468,103367400792108542871592982),(470,106390084321065885076029457),(471,100949106403997718168330257),(472,871582331471045670604538036256),(473,1187886),(475,108202698242195238399959087),(478,12987016787981905813536),(479,36876591285657796515979286),(482,4665508860988110278266439336321046),(484,1585320401323098192),(489,1695867),(493,202317723697232),(496,194620672491619),(497,194621209395299),(499,1711436586065690716),(500,1008924524702474336),(501,8486511180284925698087),(508,70730425151803563880865809),(509,4501537037568992206874),(510,91282533493058976801480718),(512,12214820918),(515,1819518574713471015),(522,1187952),(527,1360143716006092842),(529,55497419007054343473973257905663180870),(530,1360145915297783822),(532,1035941176207663182),(533,981884777949028379),(549,1058445978594369566),(550,8855364996965891448886),(571,13208400238163494641705),(572,986407080079573106),(581,1053968764360220730),(583,8265069173412978876431),(609,15704481907),(614,981897974974750798),(618,896341132625796231873543389226),(622,968373986114281526),(624,10670530583),(627,13892837515),(628,11142315362309506523183),(629,927828394320977935),(637,14698143886),(644,10551929453568162258970),(647,3547451),(649,14630740083),(654,3514655),(658,549495783079403534),(660,7600878300365559554063),(661,4501469454986473979918),(662,63225878470682),(663,108202661326189092844003375),(666,3547439),(668,15436472422),(670,3547447),(673,1007731),(674,4353841461399285653526),(675,86869673926686),(676,1433658),(677,1053962723153666195),(684,1035908187906162790),(687,13892837511),(690,120960977551507),(694,3514703),(696,3187027),(700,1058466873409683661),(702,15436013623),(703,3514711),(709,3514715),(713,37783101309056312685486112),(714,1657393389933256784),(715,1589839395522699344),(716,227057070923835),(727,36876591411765184360210458),(728,3416427),(732,1080944184179867760),(734,886435798775101724901966823471),(738,12322888959833724805134),(740,3449203),(749,12617969311018801094687),(752,12322934001327489499150),(753,111829881506892948957519927),(777,756691608481161231),(786,11275583518),(797,80273610948666),(799,927821796849270862),(803,981864992377716826),(805,1376314),(807,11745353863),(813,981871586695684126),(817,1376380),(822,6774919088359793276237139554197518),(835,126458199982199),(869,13825802318),(876,1753174),(904,648550235332927503),(909,12322861933837510909966),(925,1035947767907999771),(926,8043744286519219970071),(946,15705260155),(953,1900759),(956,14429708442),(961,55011991514685236757053486),(962,3514721),(968,11745345566),(969,3449143),(979,80273610948732),(980,1008886590141939808),(983,16174530590),(990,14698143891),(992,819735405792378934),(1000,96217939001483),(1001,10671571091),(1002,12987070831177098764368),(1004,120410952949907),(1011,100949475365906288218857546),(1018,13577312604388663763017),(1021,8633787858466026315806),(1026,1035941172315086919),(1028,8486484158686758821927),(1041,108203214751035348977377327),(1044,127004197077022),(1045,111834677768453349784174642),(1046,1080983764852793371),(1047,14496899222),(1048,10670530575),(1051,8486430115490425069607),(1056,37783101309046414865981457),(1057,3449191),(1060,1053942371987087403),(1061,15436415078),(1063,1769641),(1069,32342123247850964247633937),(1083,126456051982451),(1084,12322780866295170981919),(1098,1008926173902381086),(1106,860249),(1129,128653464657950),(1134,1917051),(1145,100949475365906288218857486),(1151,927828388549615631),(1155,16175071328),(1156,61483650561591430563878382284814598228),(1161,1058466873409265803),(1162,119858982248502),(1170,119855089180699),(1178,10604388382),(1179,13651140118578511626275),(1184,14429708427)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2255201 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x28c36c846701bd 0x6417180d5007e 0x17240ed85d70d2a 0x11410785b1040a) (w 0x1a6400980110546 0x68c12f403f8016 0x484005801908ce 0x114108851d007e)) (q (w 0x44009800b0546 0xd3c08686d8807f 0x1a640538325072e 0x10ac00c82e30022) (w 0x10e005803f0d12 0x10c2c984670851 0x6417183970026 0x35434c803f0d12))) (q (q (w 0x1dca01fc00b0d2a 0x860d183670042 0x10e05880bd0db2 0x101c22281810599) (w 0x88405983df0906 0x65c0ec8195002a 0x1e4c0c881370086 0x4c2be82050b92)) (q (w 0x560dc80f101ea 0xbb42b981f90001 0x120c0db84970616 0x1cac1ef8227090e) (w 0x6e400a871d0cb2 0x8142e488430f26 0x4c2be820f0b62 0x607880f501ee)))) (q (q (q (w 0xf9a00ac0130a71 0x10e4129838f0726 0x83c2d881db0bae 0x6dc1a240438882) (w 0x1e4c02181e90302 0x3bc07880f5040a 0x10c23386d48087 0x3dc06a81370136)) (q (w 0x2ec15f4043817a 0x28c36c80150086 0x354151800b0002 0x76c2c8801905c6) (w 0x4c008803f0afa 0x175c18a80ce8003 0x74200ac6eb03b6 0xb6405c819700ba))) (q (q (w 0x191422087f5002a 0x439d882d124a 0x6417180d501ee 0x84428e81db0b76) (w 0x44009803f0afa 0xa7405880208003 0x6400085090db2 0xfc2be82110a3a)) (q (w 0x62000c0110026 0x1184000c001005e 0x6622f86c6802b 0x21e410983670695) (w 0xa3c16c856304c2 0x47405c80510226 0x1724108856d0162 0x15f40ef8535040a))))) (q (q (q (q (w 0x652010c0f50026 0x8201fc3bf106e 0x2f436c8377085e 0x6e4000845f007e) (w 0xc6c2be82050f26 0x14b40058013002a 0x10e08e85248043 0x3dc39d8809032a)) (q (w 0x8143c9831b0016 0x1460dc80130afa 0x1b64009857d03a9 0x84028829d0a12) (w 0x542be82110a3a 0x7a420f40218026 0x117c01f86cd00af 0x1e4c077807d077e))) (q (q (w 0x15f40ef8535040a 0xe4c2bc81bc807f 0x11e417c834f0332 0xa7428480b10db2) (w 0x15f4108851d007e 0xf8c162840a80bb 0x2e439e82d90b46 0x1cec2be82051086)) (q (w 0x191400580131012 0x15c0ca406181ee 0x3dc39d880900c2 0x14d410287930016) (w 0x15e009857d03be 0x5da030c25b0d89 0x92c030406d8276 0x15c28486d908be)))) (q (q (q (w 0x10bc005802100ba 0x84428e831b0002 0x8600980150afa 0x6e41e280430df9) (w 0x176009800b0636 0x17400cc24b0031 0xc6c010857d0002 0x15a02ec013002a)) (q (w 0x10bc009800b007e 0x15f4010805d0032 0x4c00a831b0002 0x14a402d83bc8033) (w 0x3bc215845f0d0a 0x1a12010c31b022a 0x15b4010824b08be 0x21dc2cc82110b22))) (q (q (w 0x2c34a80130636 0xfe1c983b08043 0xde1358037071e 0xdc3428133077d) (w 0x1b6434381db0b22 0xde077842b009a 0x1a6202bc00b0459 0x2c344868b038a)) (q (w 0x14a4004819c80b7 0x117c3448115089a 0xc6c01b805700b6 0x54009868b0042) (w 0x4f400580190002 0x1a2c01080570d12 0x2c00080150032 0xe1400f4009827e)))))) (q (q (q (q (q (w 0xb434384610636 0x43c01a40198016 0xd3c0158033048a 0x11c1c8838f0452) (w 0x181c15985e104a6 0x454383871d0d9a 0x16ec098801d0542 0x1a1c108856d03b6)) (q (w 0x3bc009800b005a 0x80429540218232 0x117c010402b82ae 0x2f408c81390056) (w 0xc6c000801d0542 0x1a1c00a82050f26 0x4c0058009005a 0x150423b81e68043))) (q (q (w 0xd940d980d100da 0x18f441b8195031a 0x210c3c9800b0d9a 0x84428e8125040a) (w 0x2f40fd806500d6 0xc6c010803388be 0x42178019002a 0xb415080130d0e)) (q (w 0x560058009003a 0x7c00cc4610635 0x2f408c802a803f 0x123a010c02d0542) (w 0xc6c01081fb08be 0x1bf4102879308c2 0x1a1c0008115002a 0xb415080bd0026)))) (q (q (q (w 0x560058009003a 0x8143c9801f0001 0x2c004802d0d0e 0xac1d9401f8026) (w 0x2f408c80290e76 0x1e4c00a801d0542 0x240168687040a 0xc6a00ac0130016)) (q (w 0x7c00a84610066 0x4c3438001085e 0x2c00e802d0542 0x694000c13f0012) (w 0x180407480ca8013 0x45405e807d0db2 0x61400d401581de 0x77c29a82050f26))) (q (q (w 0x65a00dc0130afa 0x116408a84eb002a 0x6c009857d01ee 0x73c18e40158636) (w 0x61400a85af053a 0x6b418d80130afa 0x14d408e83fc802b 0x4c151804503be)) (q (w 0xd6200dc00b0856 0x84428e801b009e 0xa8c005842b008a 0x6e00a831b0026) (w 0x6b418d885b0bed 0x6c1fd80450d12 0x354004831b002a 0x4009800b0546))))) (q (q (q (q (w 0x13a2004c00108aa 0xb8c0ef831b0a6a 0x4c37e82fd01aa 0x115400580090d16) (w 0x46405540098002 0x1a1c0ef8535030a 0xfec009800b005a 0x1a1c06a802f0636)) (q (w 0x24005802d0026 0x609f800108aa 0x2c15282eb0d45 0x2623380130002) (w 0x1ac0dd81b502fd 0x8143c98197032a 0x105c20d831d004e 0x210c35586a50b7a))) (q (q (w 0x1a040ab82a5040a 0x5600986a90016 0x2c34080430d51 0x1ac200dc0010026) (w 0x28c350801b038a 0xa8c35180bd0db2 0x2c3408013054a 0x1ab4004831b002a)) (q (w 0x71c0df401b8002 0x6540c6806b00ca 0x5400d829d032e 0x1aa4004831b02ae) (w 0xa9410287930d02 0x435680130016 0x176c1e180388013 0x9441d282dd092e)))) (q (q (q (w 0xa8c0ca81b10d62 0x1e4c108857f0d56 0x1ab400982a5040a 0x1a0401682a1017a) (w 0x435180090016 0x540ab83b2802b 0x4c00586810d52 0x1a8c00481310bf2)) (q (w 0x87c0bf40158002 0x106c0dd81b5063a 0x55c2de819506d6 0x1aac34086a90d4a) (w 0xa9410288430f26 0x2f42fc80150766 0x2401682a10262 0x1a8c00586810d5a))) (q (q (w 0xff2004c0130002 0x77c29a81ad0e22 0x24009800b054a 0x2600480ad0002) (w 0x10c090845f11fd 0x147400486a9022a 0x1a0400982a50422 0x2400c80010016)) (q (w 0x6e22f8008802b 0x65c00d88ff0031 0xa940048115002a 0x56009800b0002) (w 0x1a7447988ff0765 0xa8409885f90036 0x8442b68015005a 0xa9435481150d5a))))))) (q (q (q (q (q (q (w 0x4351800b0026 0xc6c021824a8003 0x2422a8000802b 0x260738001827e) (w 0xa9435485490029 0x82c00586810026 0x84428e80090d3a 0x4fc009800b054a)) (q (w 0x2f413986d8802b 0x2c057801b8002 0x15f40d3401f8002 0x2c05780010026) (w 0x52402840218002 0x2c43b829d0856 0x24009801f0042 0x26c36c4027802a))) (q (q (w 0x1cec065864501c6 0x45414e85450672 0x2ba014c0010026 0x8401380290afa) (w 0x4c0058009003e 0x5609f80150002 0x1a7200fc20d0001 0x8635486a10752)) (q (w 0x7840004027816a 0x13ac0b581fa8053 0x2f400081150052 0xb4343801d0542) (w 0x5400c80130016 0x93433640298012 0x13ac0fd873b0196 0x2f4000811504c6)))) (q (q (q (w 0x15b4014801d0542 0x1a1c00482110afe 0x4c0058015005a 0x17e2014c4550032) (w 0xbe354869d02f6 0x2014c13f0051 0x6c04a40338526 0x446e80af0586)) (q (w 0x4c00582a3008a 0xb740b0401b8052 0xf54082834f0456 0x4541d082c3020e) (w 0xa8c02282110afe 0x2c01488dd0026 0xb415080330002 0x98c000401b8036))) (q (q (w 0x1524017831a8067 0xb415080130d5a 0x1b2c3098166805f 0x684124853903ee) (w 0x13ac015873a806b 0x14f408a831b0132 0xbc01a857d03be 0xb415080bd0066)) (q (w 0x237408a80af002a 0x4c00d80010016 0x600f80090052 0x430c81870255) (w 0x1e44274831a8013 0x240ef85350c4e 0x117c3148291011a 0x118c07780970002))))) (q (q (q (q (w 0x4e1c983048013 0x39200ac1a90c95 0xfec00a401b818a 0x117c06a80090766) (w 0x14d427486268013 0x118c0ef80010c32 0x7e22f80d5019a 0x18ea014c55f01c9)) (q (w 0xa409580850f7a 0x6e41aa402f8006 0x77c287802f0067 0x117c233831b01aa) (w 0x2140438250805f 0xa4094812b001e 0x1ef42ac40298006 0x4ac02c80850a56))) (q (q (w 0x3bc1fd40358006 0x3540148185006a 0x118c15184670636 0x7e00f802f08be) (w 0x189a014c00105ad 0x225409384e908ae 0x188422f80d50052 0x77c29a80010c32)) (q (w 0x1c82014c01f0012 0x55c1d38319075a 0x2c40888128805f 0x212a01ac1b9032a) (w 0x116435640378356 0x1a8c2fc82550582 0xc6c22f80d50066 0x77c287800b08ce)))) (q (q (q (w 0xc6a01cc01f0012 0xdc10e40438046 0xde39086ef072e 0x4b400780a10455) (w 0x2c04880590256 0x192a007c31b0546 0x55c00740478356 0x119c18d8043006e)) (q (w 0x117c23181df0a6a 0x2400f80290072 0x1562004c13f00ea 0x3e273855f01fe) (w 0x4242b28097007d 0x157c3e0401f8016 0x2c0008617003e 0x16c421c82530006))) (q (q (w 0xf4c108820f0f0a 0x1104233831b1092 0x117c06a86950d32 0xa8c02240038016) (w 0xa00fc00b08c6 0x2422f801f08b2 0x1a641cb810a8007 0x2454345845f01aa)) (q (w 0x7e00586950d12 0x31c27382b90f81 0x2c00086170d0e 0xc0c5801f08c6) (w 0x43c840038012 0x2c441786248013 0x2418d8157032a 0x77c29e86190372)))))) (q (q (q (q (q (w 0xd3c25380010a8e 0x186c313862b066e 0x129c00086210a8e 0x8640e084228013) (w 0xd4c1a882b3077a 0x1432785b8803f 0xa60bc8558800b 0x156431d81570069)) (q (w 0x5940094039894e 0xe2009c0891226 0x118418d87bd02f2 0x150c00981df0a7a) (w 0xfe00184a70012 0x10e01a83eb0031 0x129c0ef853d0016 0x242a1803f0d46))) (q (q (w 0x58a004c4550006 0x400586210506 0x11603382a8807f 0x34c09480a9047d) (w 0x77c29e80450072 0x191a01cc4a70a26 0xae415a87a70202 0xc6a022c4cd055a)) (q (w 0x96412a40398072 0x55c06d802e809f 0x8443c280351012 0x129c28981df0a7a) (w 0x118418d800b009e 0x13e0018009007e 0x2c35088090069 0x129c28981df0a7a)))) (q (q (q (w 0x118402f831a80a3 0x77c29a800b00f6 0x15e36384a70a26 0x1640f7823b0b89) (w 0x2c405f80b7025a 0xea410c82bb061e 0x15c36c82e500a6 0x192437486fd0d8e)) (q (w 0xfc02786f90d46 0x15b42bf858b0b92 0x129c0018211040a 0x17ba01fc0090a26) (w 0x186c0b182b5126a 0xe2027c0010016 0xe602781a51282 0x1a8c0ef853d0085))) (q (q (w 0x400580390c42 0x93a01cc513094e 0x99c0cd80bf016e 0x95435880210562) (w 0x24dc108857f0d3a 0x129c10285c905ca 0xad408040218a26 0x55c41b872102e6)) (q (w 0x9dc0288021006a 0x69429e85c90636 0x129c00581df040a 0x13c01c86d90a26) (w 0x14b427082f48043 0x1bf436382e50432 0x8431086a30dd2 0x144c01f80390db2))))) (q (q (q (q (w 0x129c00180010012 0xa0c44a83048013 0x2622e80088043 0xd3c0ed85bb01ad) (w 0xfe08887d08073 0x23cc1a9801701f5 0x125c16e81430db2 0x8cc13f8483090e)) (q (w 0xcdc1de87fb069e 0x186c313862b0372 0x15b431186110c32 0x8142e482110f0a) (w 0x129c261820f0b62 0xaf401e83088087 0xdb40cc82750a5a 0xb740a1834f037a))) (q (q (w 0x5642418487092e 0x1b440dc803507be 0x1a7436686c90c7a 0x8142e481df0a7a) (w 0x402184c3094e 0x105c17982e6807b 0x13e0a184b105ba 0x125c18180a51211)) (q (w 0x81c2b885cd009e 0x9fc1048235050a 0x9641de834f061a 0x1a94356848b070e) (w 0x172410887850ada 0x130c10785b1040a 0x20ac0a1404f8642 0x7242ac82dd07be)))) (q (q (q (w 0x130c25387d905a6 0x22c02240538106 0xcdc1de834f00a6 0x8142e482110f0a) (w 0x10c04184c3094e 0xfc2dc40458002 0xc6c041804501fe 0xf402781b90066)) (q (w 0x130c0ef850f0016 0x2406a8043094e 0x90a01ec0010006 0x1354113849b0312) (w 0x120c24382e90daa 0xd41ef815302b2 0x1b34364863d0372 0x17240ef853d0d3a))) (q (q (w 0x130c10785b1040a 0x3201fc6d9094e 0x4bc13d825d002e 0x1f9c47983bd06a6) (w 0x1ab41c382590432 0x1e142b686a50d52 0x81442181ff0422 0x17140b7400d894e)) (q (w 0x14b4077812b00b2 0xc341a9812f03b2 0xcdc15981c1077a 0x14f410887850ada) (w 0x129c0ed85bb03be 0x46c1698004802f 0x34019831b002e 0xf436c803f03fe)))))))) (q (q (q (q (q (q (w 0x354000800b0086 0x81442181df0a1e 0x2426184a70006 0xc6c1f5804a800b) (w 0x35400586a305c6 0x2400284a70986 0xe1c12c80e0800b 0x76c2dd800b0d5a)) (q (w 0xd5418d400d8986 0x143c06a8465002f 0x3401ec1b903be 0xf2006c4c3094e) (w 0x3201ec4a70986 0x3600280090006 0x14006803d0d45 0x69400b40058012))) (q (q (w 0x3600086190372 0x5e0bc80e50ef1 0x9541cb829503e9 0x208c36c80170d42) (w 0x1aa424586b1064e 0x2c35286390d3a 0x340d2831b1086 0x130c0ef850f040a)) (q (w 0x69418d8033094e 0x129c0ef850f120e 0xc22b84c301aa 0x1b62002c0050012) (w 0x840808237003e 0x15b43c285bb0c5e 0x4fc10881db066e 0x112c310862b0506)))) (q (q (q (w 0x189c001861b0016 0x4002842f1052 0x1240b2400988aa 0x36379872b0202) (w 0x5e3de81790c7d 0x1b2a00fc13f0026 0x7c06c834f109e 0x4fc10887850daa)) (q (w 0x861898524803f 0x4c3de8029027e 0x15f4230831b027e 0x1bba014c0030012) (w 0x18c2928091005e 0x341de82ad0092 0x14d410887850016 0xbd2006c57d03be))) (q (q (w 0xd9403680bf013e 0x55c10c852f00d2 0x210c0ef853d085e 0xacc080402f840a) (w 0xbc38e86ef0e42 0xa4136800d0db2 0x24001800b003e 0x118418d813f0afa)) (q (w 0xfa436c400d800a 0xfac017833f003f 0x3435186fd0d8e 0x77c23085350636) (w 0xc005857d027e 0x115422e8009000a 0x17bc42082d68013 0x186c315862f126a))))) (q (q (q (q (w 0xc6a006c0010c32 0x1640cf82eb084a 0x23740ef853509f6 0x1b6425680d50053) (w 0x14001800d0596 0x18ba006c00901aa 0x186c315865b0b26 0x102019c0d50002)) (q (w 0x23740ed85d7099a 0x324012808e807b 0x198a012c84f0ef2 0xfe0d484150706) (w 0x213c111838303ed 0xfc0b282ef069e 0xf646e80d5007a 0x1b6402483670049))) (q (q (w 0x34019803d095a 0x1ea2006c0090006 0x962a5808902f2 0x180c0128171003d) (w 0x1c1418d83f9030a 0x188435182e30d8e 0xc000800b001a 0x12a006c00901aa)) (q (w 0x20dc025401f82ae 0x1eba012c00b0d3a 0x1641bd40338002 0xc6c01284fb1096) (w 0x8bc36c81ab08b6 0x115c1ce857d0546 0xcc46e80d50a96 0xc0028009001a)))) (q (q (q (w 0x55c06d8036800b 0x69418d80470096 0x237400284570afa 0x2406a800d120e) (w 0x40c3e987c0800b 0x2c345801302f2 0x15442783468013 0x22006c0050016)) (q (w 0x2c22e804d0d0e 0x18c20280908013 0x13742fb40138652 0x167418d85350026) (w 0xe5c34383bd08c2 0x1a6400486890202 0x3422e86910802 0x1a143458695089a))) (q (q (w 0x1400086170006 0x26002818b0016 0x1e0c03988410bed 0x1a142a584fb02f2) (w 0x165c1de400d8016 0x1a640068689072e 0x1a2c3408695089a 0x2c00086170d0a)) (q (w 0x14004818b01aa 0x3bc1a040038006 0x261cf8524800b 0x201437b82b70181) (w 0x16e2006c60f0daa 0x1caa009c0ff0116 0x193c18d400d801a 0x4e009831a8067)))))) (q (q (q (q (q (w 0x30a016c02d0541 0x106c20c823d062a 0xedc03781d706ca 0x1f5401d800702ae) (w 0x186c14188f30fce 0x189c311861108be 0x14f40ed85d70b22 0x15b4102884303be)) (q (w 0xb425686210422 0x186a01bc62f0c56 0xdc00c802f08be 0x12b400086270c32) (w 0x115409f8003005a 0x189c2748006806f 0x440ef85350c52 0xb42568619006e))) (q (q (w 0x18ea003c0010006 0x5a2008c0ff09ce 0x1b405f806f0056 0x210c034852f07de) (w 0x14f40ab8365040a 0x1b1c015c4ad03be 0xc01686a302be 0x4ac00d812c806f)) (q (w 0x1ab434e88f300b2 0xac00b401b8d46 0x77c29e801b006a 0xb425682110ada) (w 0x55c0018089027e 0x36c22f842f035a 0x6200bc0070032 0x6e09f80070042)))) (q (q (q (w 0x8a44258375109d 0x18c38d82530206 0x6c37e86cd0c0e 0x64108856d002e) (w 0xc01684ad08be 0x14b200bc13f000e 0x5541f085a101f2 0x12b401a85e302ae)) (q (w 0xe5c00281288037 0x6c01386b10162 0x14f402882e5126e 0x12b410285c903be) (w 0xedc45283c8800b 0x1ac434e8259072e 0x76c2c886a90d42 0x4fc25682051086))) (q (q (w 0x1b2c01780da8037 0x12b400284550036 0x860d4813f085e 0x1bf41f58035006d) (w 0x10bc003800b0d46 0x6422f81df0a7a 0xc01684ad027e 0x133401c83c8804f)) (q (w 0x76c2c8802b0012 0x512004c165095a 0xf6c14d809102da 0x1c743ea8063048e) (w 0x2439086cd0c0e 0x8422a81650036 0x14d42b68027000a 0x77c10885910b76))))) (q (q (q (q (w 0x5c00c845f03b6 0xb4256842f027e 0xa2002c0070006 0x35401684ad015a) (w 0xc00380cd0556 0x16540094009800a 0xecc00681650066 0x76c2dd80d5015a)) (q (w 0x1c06680090eca 0xc01684ad000a 0xebc00f85f88013 0x3625682110ada) (w 0x2409f801f0029 0xb4256800501aa 0x5d2009c0db0006 0x9400686a9030a))) (q (q (w 0x4fc01684ad0016 0x462af8010801b 0x34008801f001d 0x77c29a80130046) (w 0xc01684ad027e 0x1406a8009000e 0x12003c1e3000b 0x449a400988ba)) (q (w 0x16ec31084570062 0x24469800703b6 0xc01684ad0002 0x118c0024001800a) (w 0x1ab412c8594801b 0xfea007c6a30d62 0x77c29a84251062 0x115c06a800d001e)))) (q (w 0x76c2dd80050002 0x12b40038009027e 0xa000c003005a 0x70c0058001003a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  intro h76 h78 h96 h97 h111 h119 h123 h124
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u80 := (R u96 (R u78 (R u76 Z815 76) 78) 96)
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u124 (R u96 (R u76 Z1439 76) 96) 124)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u119 Z3250 119) 127)
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u95 := (R u127 (R u119 Z3261 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u94 := (R (R u96 (R (R (R Z1655 u80 80) u92 92) u95 95) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1657 u80 80) u92 92) u95 95) 96) u128 128)
  have u86 := (R u94 (R u88 (R u82 Z1113 82) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u78 Z1529 78) 94) 96)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have good : Claims4 f s2255201 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u34 (R u1 Z1666 1) 34),Z2597,Z3908⟩,⟨Z341,(R u98 Z1932 98),Z2933,(R Z4034 u93 93)⟩,⟨(R u78 Z646 78),(R Z2112 u97 97),Z3323,Z4137⟩,⟨Z1032,Z2302,Z3725,Z1032⟩⟩,⟨⟨(R u65 Z118 65),Z1770,(R u124 Z2678 124),Z3972⟩,⟨(R u65 Z443 65),(R u119 Z1987 119),(R (R Z3016 u90 90) u126 126),(R Z4055 u93 93)⟩,⟨Z748,Z2170,Z3488,(R Z4157 u126 126)⟩,⟨(R u96 (R u88 Z1213 88) 96),(R u78 Z2359 78),Z3773,(R u96 (R u88 Z1213 88) 96)⟩⟩,⟨⟨(R u1 Z213 1),(R u98 Z1828 98),Z2755,Z3995⟩,⟨(R u76 Z539 76),Z2031,(R u63 Z3128 63),(R Z4101 u126 126)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2200,Z3586,(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1282 u90 90) u93 93),Z2446,Z3830,(R (R Z1282 u90 90) u93 93)⟩⟩,⟨⟨Z309,Z1877,(R u127 (R u119 Z2847 119) 127),(R Z4015 u126 126)⟩,⟨(R u76 Z593 76),Z2067,(R u63 Z3235 63),Z4119⟩,⟨Z951,(R u76 Z2256 76),Z3665,Z951⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),Z2511,Z3880,(R (R (R Z1390 u92 92) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 Z1735 98),(R Z2615 u55 55),Z3913⟩,⟨Z347,(R u98 Z1943 98),Z2946,Z4040⟩,⟨Z657,(R u34 Z2122 34),Z3333,Z4142⟩,⟨Z1043,(R (R Z2323 u111 111) u125 125),Z3738,Z1043⟩⟩,⟨⟨(R u65 Z129 65),Z1789,(R u124 Z2691 124),Z3976⟩,⟨(R u65 Z450 65),(R u119 Z2003 119),(R u63 Z3035 63),(R Z4059 u93 93)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z2178,Z3525,Z4162⟩,⟨(R u96 (R u88 Z1225 88) 96),(R u78 Z2370 78),Z3789,(R u96 (R u88 Z1225 88) 96)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1838 98),Z2762,Z3999⟩,⟨(R u76 Z545 76),Z2044,(R u63 Z3138 63),Z4106⟩,⟨(R u82 Z901 82),(R (R Z2219 u111 111) u123 123),Z3595,(R u82 Z901 82)⟩,⟨(R u18 Z1297 18),Z2456,Z3837,(R u18 Z1297 18)⟩⟩,⟨⟨Z316,Z1887,(R u119 Z2855 119),Z4020⟩,⟨(R (R (R u76 Z614 76) u80 80) u92 92),Z2080,(R u63 Z3240 63),Z4124⟩,⟨Z966,(R u124 Z2261 124),Z3683,Z966⟩,⟨Z1464,(R Z2537 u97 97),Z3884,Z1464⟩⟩⟩,⟨⟨⟨Z88,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2623,Z3961⟩,⟨Z392,Z1958,(R (R Z2960 u123 123) u125 125),Z4044⟩,⟨(R u94 (R u78 Z716 78) 94),(R u98 Z2145 98),Z3341,Z4146⟩,⟨Z1129,(R (R Z2328 u111 111) u125 125),Z3758,Z1129⟩⟩,⟨⟨(R u76 Z184 76),(R Z1795 u97 97),Z2718,Z3981⟩,⟨Z512,Z2016,(R (R u124 (R Z3118 u123 123) 124) u128 128),(R (R Z4064 u93 93) u126 126)⟩,⟨Z786,Z2184,Z3540,Z786⟩,⟨Z1235,(R u63 Z2390 63),Z3803,Z1235⟩⟩,⟨⟨(R u78 Z275 78),Z1850,Z2782,Z4005⟩,⟨Z550,Z2052,Z3188,Z4110⟩,⟨Z922,Z2224,Z3632,Z922⟩,⟨Z1356,Z2460,Z3861,Z1356⟩⟩,⟨⟨Z320,(R Z1901 u97 97),(R (R Z2881 u24 24) u55 55),Z4025⟩,⟨Z630,Z2091,(R u63 (R Z3247 u55 55) 63),Z4128⟩,⟨(R u88 (R u82 Z997 82) 88),(R u76 Z2267 76),Z3697,(R u88 (R u82 Z997 82) 88)⟩,⟨Z1473,(R u34 (R u18 Z2557 18) 34),Z3898,Z1473⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1763,Z2653,(R Z3965 u93 93)⟩,⟨(R u1 Z423 1),(R Z1982 u55 55),Z2971,(R Z4049 u126 126)⟩,⟨Z726,(R u98 Z2154 98),Z3463,(R Z4152 u126 126)⟩,⟨(R (R Z1154 u24 24) u55 55),Z2341,Z3762,(R (R Z1154 u24 24) u55 55)⟩⟩,⟨⟨(R u1 Z206 1),(R u34 Z1801 34),(R Z2724 u55 55),(R Z3985 u93 93)⟩,⟨Z529,Z2025,(R (R u124 (R Z3123 u92 92) 124) u128 128),Z4091⟩,⟨(R u18 (R u1 Z838 1) 18),Z2193,Z3560,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1248,(R u63 Z2398 63),Z3823,Z1248⟩⟩,⟨⟨Z300,Z1866,(R u127 (R u119 Z2840 119) 127),Z4009⟩,⟨Z556,Z2060,(R Z3200 u30 30),Z4115⟩,⟨Z937,Z2250,Z3639,Z937⟩,⟨Z1364,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3874,Z1364⟩⟩,⟨⟨Z333,(R u34 Z1910 34),Z2912,Z4029⟩,⟨Z637,Z2102,Z3317,Z4133⟩,⟨(R u82 Z1012 82),Z2294,Z3718,(R u82 Z1012 82)⟩,⟨(R u63 Z1571 63),(R u98 (R u82 Z2583 82) 98),(R Z3902 u93 93),(R u63 Z1571 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u34 (R u1 Z1668 1) 34),Z2598,Z3909⟩,⟨Z343,(R u98 Z1936 98),Z2934,Z4036⟩,⟨(R u78 Z648 78),(R Z2114 u97 97),Z3325,Z4138⟩,⟨Z1037,Z2307,Z3726,Z1037⟩⟩,⟨⟨(R u65 Z125 65),Z1777,(R u124 Z2681 124),Z3973⟩,⟨(R u65 Z446 65),(R u119 Z1994 119),(R u63 Z3029 63),(R Z4056 u93 93)⟩,⟨Z749,Z2172,Z3493,Z4158⟩,⟨(R u96 (R u88 Z1216 88) 96),(R u78 Z2362 78),Z3774,(R u96 (R u88 Z1216 88) 96)⟩⟩,⟨⟨(R u65 Z221 65),(R u98 Z1829 98),Z2756,Z3996⟩,⟨(R u76 Z542 76),Z2039,(R u63 Z3135 63),Z4103⟩,⟨(R u82 (R u65 Z866 65) 82),Z2205,Z3589,(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1283 u90 90) u93 93),Z2448,Z3831,(R (R Z1283 u90 90) u93 93)⟩⟩,⟨⟨Z310,Z1880,(R u127 (R u119 Z2849 119) 127),(R Z4016 u126 126)⟩,⟨(R u76 Z595 76),Z2070,(R u63 Z3236 63),Z4120⟩,⟨Z952,(R u124 Z2257 124),Z3670,Z952⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),Z2512,Z3881,(R (R (R Z1392 u92 92) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u98 Z1736 98),(R Z2616 u55 55),Z3914⟩,⟨Z349,(R u98 Z1944 98),Z2947,Z4041⟩,⟨Z659,(R u34 Z2125 34),Z3335,Z4143⟩,⟨Z1048,(R Z2324 u111 111),Z3739,Z1048⟩⟩,⟨⟨(R u76 Z172 76),Z1790,(R u124 Z2693 124),Z3977⟩,⟨Z455,(R Z2006 u111 111),(R u63 Z3036 63),(R Z4060 u93 93)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z2179,Z3536,(R Z4164 u126 126)⟩,⟨(R u96 (R u88 Z1226 88) 96),(R Z2376 u126 126),Z3791,(R u96 (R u88 Z1226 88) 96)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1839 98),Z2767,Z4000⟩,⟨(R u76 Z546 76),Z2045,(R u63 Z3139 63),Z4107⟩,⟨(R u82 Z909 82),(R (R Z2221 u111 111) u123 123),Z3596,(R u82 Z909 82)⟩,⟨(R u18 Z1303 18),Z2457,Z3840,(R u18 Z1303 18)⟩⟩,⟨⟨Z317,Z1892,Z2859,Z4022⟩,⟨(R (R (R u76 Z616 76) u80 80) u92 92),Z2083,(R u63 Z3242 63),Z4125⟩,⟨(R u18 Z972 18),(R u76 Z2262 76),Z3684,(R u18 Z972 18)⟩,⟨(R Z1469 u30 30),(R Z2538 u97 97),Z3885,(R Z1469 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1746,Z2630,Z3962⟩,⟨(R Z401 u80 80),Z1959,(R (R Z2961 u123 123) u125 125),Z4045⟩,⟨(R (R u78 Z719 78) u80 80),(R u98 Z2148 98),Z3445,Z4147⟩,⟨Z1141,Z2329,Z3759,Z1141⟩⟩,⟨⟨(R u76 Z185 76),(R Z1796 u97 97),Z2719,Z3982⟩,⟨Z524,Z2019,(R (R u124 (R (R Z3119 u92 92) u123 123) 124) u128 128),Z4079⟩,⟨Z830,Z2186,Z3542,Z830⟩,⟨Z1236,(R u63 Z2392 63),Z3805,Z1236⟩⟩,⟨⟨Z277,Z1852,(R (R Z2805 u86 86) u126 126),Z4006⟩,⟨Z551,Z2054,Z3194,Z4111⟩,⟨Z926,Z2228,Z3633,Z926⟩,⟨Z1357,(R (R Z2482 u111 111) u128 128),Z3866,Z1357⟩⟩,⟨⟨Z328,(R Z1903 u97 97),(R (R Z2883 u24 24) u55 55),Z4026⟩,⟨Z631,Z2093,(R u63 Z3266 63),Z4129⟩,⟨(R u82 Z1000 82),(R u124 (R u76 Z2268 76) 124),Z3703,(R u82 Z1000 82)⟩,⟨(R u63 Z1566 63),(R u34 (R u18 Z2560 18) 34),Z3899,(R u63 Z1566 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1764,Z2654,Z3969⟩,⟨(R u1 Z424 1),(R Z1983 u55 55),Z2972,(R Z4051 u93 93)⟩,⟨Z729,(R u98 Z2157 98),Z3464,Z4153⟩,⟨(R Z1155 u55 55),Z2343,Z3763,(R Z1155 u55 55)⟩⟩,⟨⟨(R u1 Z207 1),(R u34 Z1810 34),(R Z2726 u55 55),(R Z3986 u93 93)⟩,⟨Z530,Z2026,(R u63 Z3125 63),Z4093⟩,⟨(R u18 (R u1 Z840 1) 18),Z2195,Z3575,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1251,(R u63 Z2399 63),Z3826,Z1251⟩⟩,⟨⟨Z303,Z1867,(R u127 (R u119 Z2841 119) 127),Z4010⟩,⟨Z557,Z2063,(R Z3201 u30 30),Z4116⟩,⟨Z938,(R u76 Z2253 76),Z3641,Z938⟩,⟨Z1366,(R (R Z2487 u80 80) u128 128),Z3875,Z1366⟩⟩,⟨⟨Z334,(R u34 Z1916 34),Z2914,Z4030⟩,⟨Z638,Z2103,Z3318,Z4134⟩,⟨Z1023,Z2297,Z3719,Z1023⟩,⟨(R u63 Z1572 63),(R u98 (R u82 Z2586 82) 98),Z3904,(R u63 Z1572 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u34 (R u1 Z1669 1) 34),Z2603,Z3911⟩,⟨Z344,(R u98 Z1938 98),Z2935,Z4038⟩,⟨(R u78 Z651 78),(R Z2115 u97 97),Z3327,(R Z4140 u126 126)⟩,⟨Z1038,Z2309,Z3733,Z1038⟩⟩,⟨⟨(R u65 Z127 65),Z1779,(R u124 Z2682 124),Z3974⟩,⟨(R u65 Z447 65),(R u119 Z1996 119),(R u63 Z3030 63),(R Z4057 u93 93)⟩,⟨Z750,Z2173,Z3495,Z4159⟩,⟨(R u96 (R u88 Z1217 88) 96),(R u78 Z2364 78),Z3784,(R u96 (R u88 Z1217 88) 96)⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z1836 98),Z2757,Z3997⟩,⟨(R u76 Z543 76),Z2041,(R u63 Z3136 63),Z4104⟩,⟨(R u18 Z896 18),Z2211,Z3591,(R u18 Z896 18)⟩,⟨(R (R Z1286 u90 90) u93 93),Z2450,Z3832,(R (R Z1286 u90 90) u93 93)⟩⟩,⟨⟨Z314,Z1882,(R u127 (R u119 Z2850 119) 127),Z4017⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z2076,(R u63 Z3237 63),Z4121⟩,⟨Z960,(R u76 Z2258 76),Z3680,Z960⟩,⟨(R (R Z1393 u95 95) u123 123),Z2513,Z3882,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z1737 98),(R Z2619 u55 55),Z3915⟩,⟨Z353,(R u98 Z1948 98),Z2948,Z4042⟩,⟨(R u94 (R u78 Z703 78) 94),(R u34 Z2128 34),Z3337,Z4144⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z2325 u111 111) u125 125),Z3741,(R (R Z1070 u86 86) u93 93)⟩⟩,⟨⟨(R u76 Z175 76),Z1792,Z2696,Z3978⟩,⟨(R u78 (R u76 Z486 76) 78),Z2011,(R u63 Z3037 63),(R Z4061 u93 93)⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z2180,Z3538,(R Z4166 u126 126)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R u63 Z2385 63),Z3799,(R u96 (R u88 Z1228 88) 96)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1840 98),Z2768,Z4003⟩,⟨(R u76 Z547 76),Z2046,(R u63 Z3140 63),Z4108⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90),(R (R Z2222 u111 111) u123 123),Z3613,(R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90)⟩,⟨Z1341,Z2458,Z3847,Z1341⟩⟩,⟨⟨Z318,Z1893,Z2871,Z4023⟩,⟨(R (R (R u76 Z617 76) u80 80) u92 92),Z2086,(R u63 Z3243 63),Z4126⟩,⟨(R u18 Z974 18),(R u124 (R u76 Z2265 76) 124),Z3686,(R u18 Z974 18)⟩,⟨(R Z1470 u30 30),(R Z2539 u97 97),Z3886,(R Z1470 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1751,(R Z2644 u123 123),Z3963⟩,⟨(R u1 Z417 1),Z1965,(R (R Z2964 u123 123) u125 125),Z4046⟩,⟨Z724,(R u98 Z2151 98),Z3460,Z4148⟩,⟨(R (R Z1151 u24 24) u55 55),Z2331,Z3760,(R (R Z1151 u24 24) u55 55)⟩⟩,⟨⟨(R Z190 u66 66),Z1799,(R Z2721 u55 55),Z3983⟩,⟨Z525,Z2020,(R (R u124 (R (R Z3120 u92 92) u123 123) 124) u128 128),Z4081⟩,⟨(R u18 (R u1 Z833 1) 18),Z2190,Z3543,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1239,(R u63 Z2394 63),Z3806,Z1239⟩⟩,⟨⟨(R u78 Z288 78),Z1854,(R u127 (R u119 Z2834 119) 127),Z4007⟩,⟨Z554,Z2055,Z3198,(R Z4113 u126 126)⟩,⟨Z934,(R (R Z2247 u12 12) u60 60),Z3635,Z934⟩,⟨Z1361,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3868,Z1361⟩⟩,⟨⟨Z330,Z1905,(R (R Z2884 u24 24) u55 55),Z4027⟩,⟨Z632,Z2094,(R u63 Z3267 63),Z4130⟩,⟨(R u88 (R u82 Z1008 82) 88),(R u124 (R u76 Z2269 76) 124),Z3706,(R u88 (R u82 Z1008 82) 88)⟩,⟨(R u63 Z1568 63),(R u34 (R u18 Z2561 18) 34),Z3900,(R u63 Z1568 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1765,(R Z2671 u60 60),Z3970⟩,⟨(R u1 Z426 1),(R Z1984 u55 55),(R Z2991 u60 60),(R Z4053 u93 93)⟩,⟨Z735,(R u98 Z2160 98),Z3465,Z4154⟩,⟨(R u119 (R u88 Z1162 88) 119),Z2356,Z3764,(R u119 (R u88 Z1162 88) 119)⟩⟩,⟨⟨(R u1 Z211 1),(R u98 Z1826 98),(R Z2751 u125 125),Z3993⟩,⟨Z531,Z2028,(R u63 Z3126 63),Z4095⟩,⟨(R u82 (R u65 Z859 65) 82),Z2196,Z3579,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1256,(R u63 Z2401 63),Z3827,Z1256⟩⟩,⟨⟨Z305,Z1868,(R u127 (R u119 Z2843 119) 127),Z4011⟩,⟨Z558,Z2064,(R u63 Z3232 63),Z4117⟩,⟨Z940,Z2254,Z3644,Z940⟩,⟨Z1367,Z2488,Z3877,Z1367⟩⟩,⟨⟨Z335,(R u34 Z1917 34),Z2920,Z4031⟩,⟨(R Z643 u14 14),Z2106,Z3319,Z4135⟩,⟨Z1025,Z2299,Z3721,Z1025⟩,⟨(R u63 Z1573 63),(R u98 (R u82 Z2587 82) 98),Z3906,(R u63 Z1573 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u34 (R Z1729 u2 2) 34),Z2614,Z3912⟩,⟨Z346,(R u98 Z1942 98),Z2938,Z4039⟩,⟨(R u78 Z653 78),(R u34 Z2119 34),Z3331,Z4141⟩,⟨Z1039,Z2311,Z3735,Z1039⟩⟩,⟨⟨(R u65 Z128 65),Z1780,(R u124 Z2690 124),Z3975⟩,⟨(R u65 Z449 65),(R u119 Z2000 119),(R u63 Z3031 63),(R Z4058 u93 93)⟩,⟨(R (R Z771 u80 80) u95 95),Z2174,Z3505,(R Z4161 u126 126)⟩,⟨(R u88 Z1218 88),(R u78 Z2368 78),Z3787,(R u88 Z1218 88)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1837 98),Z2761,Z3998⟩,⟨(R u76 Z544 76),Z2042,(R u63 Z3137 63),Z4105⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2217 u111 111) u123 123),Z3594,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u18 Z1290 18),Z2453,Z3835,(R u18 Z1290 18)⟩⟩,⟨⟨Z315,Z1886,(R u127 (R u119 Z2852 119) 127),(R Z4018 u93 93)⟩,⟨(R (R u76 Z613 76) u80 80),Z2077,(R u63 Z3239 63),(R Z4123 u126 126)⟩,⟨Z963,(R u124 (R u76 Z2259 76) 124),Z3682,Z963⟩,⟨(R (R (R Z1420 u12 12) u32 32) u60 60),Z2525,Z3883,(R (R (R Z1420 u12 12) u32 32) u60 60)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u98 Z1739 98),(R Z2620 u55 55),(R Z3917 u126 126)⟩,⟨(R u88 Z385 88),Z1955,(R (R Z2959 u123 123) u125 125),Z4043⟩,⟨(R u78 Z715 78),(R u34 Z2131 34),Z3339,Z4145⟩,⟨(R u18 Z1083 18),(R (R Z2326 u111 111) u125 125),Z3756,(R u18 Z1083 18)⟩⟩,⟨⟨(R u76 Z176 76),(R Z1794 u97 97),Z2700,(R Z3980 u126 126)⟩,⟨(R u78 (R u76 Z498 76) 78),Z2013,(R u124 Z3111 124),(R Z4062 u93 93)⟩,⟨(R (R Z776 u95 95) u111 111),Z2181,Z3539,(R (R Z776 u95 95) u111 111)⟩,⟨(R u88 (R Z1231 u86 86) 88),(R u63 Z2388 63),Z3801,(R u88 (R Z1231 u86 86) 88)⟩⟩,⟨⟨Z244,(R u98 Z1841 98),Z2773,Z4004⟩,⟨(R u76 Z548 76),Z2051,Z3185,Z4109⟩,⟨Z917,Z2223,Z3620,Z917⟩,⟨Z1355,Z2459,Z3854,Z1355⟩⟩,⟨⟨Z319,Z1898,(R Z2880 u55 55),Z4024⟩,⟨Z618,Z2089,(R u63 Z3246 63),Z4127⟩,⟨(R u18 Z985 18),(R u124 Z2266 124),Z3688,(R u18 Z985 18)⟩,⟨(R Z1471 u30 30),(R u34 (R u18 Z2551 18) 34),Z3897,(R Z1471 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1752,Z2647,Z3964⟩,⟨(R u1 Z421 1),(R Z1979 u55 55),Z2965,Z4047⟩,⟨Z725,(R u98 Z2152 98),Z3462,(R Z4151 u126 126)⟩,⟨(R (R Z1153 u24 24) u55 55),Z2332,Z3761,(R (R Z1153 u24 24) u55 55)⟩⟩,⟨⟨(R u1 Z205 1),(R u34 Z1800 34),(R Z2722 u55 55),Z3984⟩,⟨Z528,Z2021,(R (R u124 (R (R Z3122 u92 92) u123 123) 124) u128 128),Z4085⟩,⟨(R u18 (R u1 Z836 1) 18),Z2191,Z3559,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1247,(R u63 Z2396 63),Z3809,Z1247⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1855,(R u127 (R u119 Z2837 119) 127),Z4008⟩,⟨Z555,Z2059,(R Z3199 u30 30),Z4114⟩,⟨Z935,(R (R Z2249 u12 12) u60 60),Z3637,Z935⟩,⟨Z1363,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3873,Z1363⟩⟩,⟨⟨Z331,(R u34 Z1906 34),(R u88 Z2904 88),Z4028⟩,⟨Z634,Z2096,(R u63 Z3272 63),(R Z4132 u126 126)⟩,⟨(R u88 (R u82 Z1009 82) 88),Z2276,Z3716,(R u88 (R u82 Z1009 82) 88)⟩,⟨(R u63 Z1569 63),(R u98 (R u82 Z2577 82) 98),Z3901,(R u63 Z1569 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1766,(R Z2673 u60 60),Z3971⟩,⟨(R u65 Z437 65),Z1985,(R u124 Z2994 124),(R Z4054 u93 93)⟩,⟨Z747,(R u98 Z2161 98),Z3467,Z4155⟩,⟨(R u119 (R u88 Z1165 88) 119),Z2357,Z3765,(R u119 (R u88 Z1165 88) 119)⟩⟩,⟨⟨(R u1 Z212 1),(R u98 Z1827 98),Z2753,Z3994⟩,⟨Z532,Z2029,(R u63 Z3127 63),Z4097⟩,⟨(R u82 (R u65 Z862 65) 82),Z2198,Z3585,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1260,(R u63 Z2402 63),Z3829,Z1260⟩⟩,⟨⟨Z308,Z1874,(R u127 (R u119 Z2846 119) 127),Z4012⟩,⟨Z564,Z2065,(R u63 Z3233 63),Z4118⟩,⟨Z948,(R u124 Z2255 124),Z3661,Z948⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),Z2499,Z3879,(R (R (R Z1389 u92 92) u95 95) u123 123)⟩⟩,⟨⟨Z340,(R u34 Z1922 34),Z2932,(R Z4033 u126 126)⟩,⟨(R u78 Z645 78),Z2109,Z3321,Z4136⟩,⟨Z1027,Z2300,Z3722,Z1027⟩,⟨(R u34 (R u1 Z1663 1) 34),Z2594,Z3907,(R u34 (R u1 Z1663 1) 34)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
