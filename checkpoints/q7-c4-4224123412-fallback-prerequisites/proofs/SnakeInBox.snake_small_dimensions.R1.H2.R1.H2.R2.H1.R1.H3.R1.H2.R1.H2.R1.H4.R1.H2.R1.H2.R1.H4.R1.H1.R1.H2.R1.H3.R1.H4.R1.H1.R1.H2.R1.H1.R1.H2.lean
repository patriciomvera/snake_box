import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s2570493 : Store4 := (node (node (node (node (node (lf 155655) (lf 11879686315) (lf 53332287348761) (lf 3416479)) (node (lf 11879440521) (lf 93091568025198314593337364) (lf 128108608643271) (lf 639011)) (node (lf 119309428072601) (lf 106115557187741) (lf 843863) (lf 12885688384)) (node (lf 811043) (lf 7315529805) (lf 3522875) (lf 1876092))) (node (node (lf 10134560903) (lf 11745452199) (lf 121510733439179) (lf 119856968712216)) (node (lf 5570224147) (lf 101717107957911) (lf 1630362445917470794) (lf 1335416)) (node (lf 102814874558611) (lf 106115489988768) (lf 3162371) (lf 16241279043)) (node (lf 1876141) (lf 1712209) (lf 3408207) (lf 1876141))) (node (node (lf 2885787659) (lf 12953460909) (lf 121510733455517) (lf 119857237147676)) (node (lf 954862087250813074) (lf 101717107974297) (lf 1974507) (lf 102266795671606)) (node (lf 103914386186389) (lf 1630279) (lf 3391773) (lf 14362124374)) (node (lf 7046832169) (lf 133605361344659) (lf 3473761) (lf 7046832169))) (node (node (lf 10537246859) (lf 102816619585683) (lf 1089999767986790562) (lf 14630469662)) (node (lf 118209782145159) (lf 103366643826842) (lf 134156727894194) (lf 12482797626)) (node (lf 1318945) (lf 15638077641) (lf 3309863) (lf 15435874400)) (node (lf 102816082665643) (lf 14832803989) (lf 3375473) (lf 102816082665643)))) (node (node (node (lf 1335431) (lf 11879686285) (lf 53332287234073) (lf 3383707)) (node (lf 14027202701) (lf 16443154611) (lf 15503777959) (lf 14631067738)) (node (lf 7969822190145161576596) (lf 106115557073053) (lf 8121131113) (lf 131954281152576)) (node (lf 1859747) (lf 14832738507) (lf 3473729) (lf 15436021862))) (node (node (lf 11208351879) (lf 62125695688749) (lf 120960977617050) (lf 126454038577176)) (node (lf 10403094675) (lf 828762948696850582) (lf 15906726115) (lf 11677491246)) (node (lf 120409073885339) (lf 680003) (lf 3293443) (lf 14630469710)) (node (lf 88859811120682653817520134) (lf 62128917192777) (lf 3162451) (lf 88859811120682653817520134))) (node (node (lf 5033385995) (lf 132504104607913) (lf 121510666272924) (lf 131951865233436)) (node (lf 17044108140551) (lf 106115288703129) (lf 1925295) (lf 117659958689846)) (node (lf 103914386137229) (lf 127008023044231) (lf 3408159) (lf 131955757547606)) (node (lf 11342766217) (lf 7852433491) (lf 3162467) (lf 11342766217))) (node (node (lf 11611119757) (lf 6863008549520194945170) (lf 893029) (lf 15435874334)) (node (lf 1253401) (lf 35738222026805) (lf 68727597867123) (lf 12483035194)) (node (lf 53328528793625) (lf 1663051) (lf 3408175) (lf 983136)) (node (lf 102816082649227) (lf 5973401671) (lf 3506545) (lf 102816082649227)))) (node (node (node (lf 89070240874630) (lf 15906218125) (lf 119311441666201) (lf 10939990040)) (node (lf 936845489046913160) (lf 12685058197) (lf 62129454243913) (lf 15436374118)) (node (lf 32437673631771) (lf 1581121) (lf 8121032761) (lf 639043)) (node (lf 10773348927599370633250) (lf 14027432077) (lf 3178821) (lf 15704490090))) (node (node (lf 13356032135) (lf 62126769446957) (lf 53332555817045) (lf 10201530392)) (node (lf 14161207443) (lf 35737953558553) (lf 1941613) (lf 11677728814)) (node (lf 981870491076804746) (lf 11953940565911115726914) (lf 3514795) (lf 15435874382)) (node (lf 100617059360903) (lf 1728595) (lf 3359067) (lf 100617059360903))) (node (node (lf 10403045515) (lf 1466419) (lf 1585320401323098144) (lf 286750)) (node (lf 30238650327047) (lf 864792845361676440) (lf 1657386792527921232) (lf 15369420854)) (node (lf 8117414157133615939732) (lf 7047028807) (lf 3522847) (lf 14630518874)) (node (lf 15637881001) (lf 7852433429) (lf 3359083) (lf 15637881001))) (node (node (lf 25840603750411) (lf 3825639475) (lf 1941733) (lf 983070)) (node (lf 101715094462613) (lf 68723570860085) (lf 134705476960436) (lf 131953878499386)) (node (lf 53330676293657) (lf 120410282221707) (lf 3162419) (lf 15704342629)) (node (lf 8633859947400709554314) (lf 119311441649815) (lf 3252619) (lf 8633859947400709554314)))) (node (node (node (lf 4764852231) (lf 1360113478899417126) (lf 1558296054712647754) (lf 105563317338136)) (node (lf 1543675923) (lf 3825655847) (lf 108807751456828358694338600) (lf 16107462768)) (node (lf 32437673615371) (lf 1441187618644951072) (lf 1711436585663037532) (lf 1876035)) (node (lf 1417385) (lf 1504246261309063238) (lf 3342661) (lf 16241328242))) (node (node (lf 13490135177) (lf 106114751783081) (lf 68725718605853) (lf 102265050841116)) (node (lf 7748434236364146507923) (lf 66524816023605) (lf 110016382146554406048989228) (lf 131953073193006)) (node (lf 85837127663781805736280084) (lf 1745101) (lf 3211543) (lf 983118)) (node (lf 3288670247) (lf 133605361361107) (lf 3539291) (lf 3288670247))) (node (node (lf 13624369291) (lf 100617462112403) (lf 1859683) (lf 12885426206)) (node (lf 100615582834823) (lf 1414163272303001626) (lf 1085497268139327664) (lf 133053121708086)) (node (lf 17044242358287) (lf 14564270279) (lf 3309861) (lf 131956025983066)) (node (lf 58827831877675) (lf 14295916693) (lf 3539307) (lf 58827831877675))) (node (node (lf 11745222795) (lf 3825639445) (lf 7047274567) (lf 12214255651)) (node (lf 119309428007063) (lf 68723839311917) (lf 991287) (lf 12885450816)) (node (lf 12953329817) (lf 119860459298954) (lf 3359035) (lf 16241279077)) (node (lf 4094042157) (lf 118761685827734) (lf 3187075) (lf 4094042157))))) (node (node (node (node (lf 9518817198302440800262) (lf 12684992683) (lf 66526426882073) (lf 3473789)) (node (lf 14027202703) (lf 12416622771) (lf 15504007367) (lf 1335374)) (node (lf 119309428007049) (lf 103916399665309) (lf 843831) (lf 15369502784)) (node (lf 1368227) (lf 5436448781) (lf 3350935) (lf 128658296356966))) (node (node (lf 11208302727) (lf 792729753094504590) (lf 121510733439131) (lf 10201333784)) (node (lf 3422773267) (lf 100617327796375) (lf 1630362445917470762) (lf 1335420)) (node (lf 120407060603027) (lf 106115221553312) (lf 3187075) (lf 983107)) (node (lf 1876149) (lf 53331750412365) (lf 3457359) (lf 1876149))) (node (node (lf 1812062219) (lf 132504104607917) (lf 121510733389981) (lf 10469769244)) (node (lf 954862087519248530) (lf 106115288719529) (lf 1974503) (lf 105565330604086)) (node (lf 103914386186381) (lf 98531217821732469624815622) (lf 3490077) (lf 15369683030)) (node (lf 7046897705) (lf 981902380739747986) (lf 3490145) (lf 7046897705))) (node (node (lf 11610988683) (lf 133603213631667) (lf 1876069) (lf 786462)) (node (lf 819738705199775878) (lf 103366643761306) (lf 134156727763122) (lf 12482887738)) (node (lf 35736342749213) (lf 15638143177) (lf 3326247) (lf 15704342624)) (node (lf 102815948431499) (lf 9003002018649834406036) (lf 3408241) (lf 102815948431499)))) (node (node (node (lf 1204363) (lf 15906250925) (lf 66526963769369) (lf 85772107743256)) (node (lf 14027202721) (lf 12685090997) (lf 1044962122311188646) (lf 1335392)) (node (lf 7969822190145161576584) (lf 864795044787683500) (lf 8121131097) (lf 133053792796736)) (node (lf 434211) (lf 13758980237) (lf 3506497) (lf 15436054630))) (node (node (lf 13355835527) (lf 35737416622121) (lf 120960977551514) (lf 128653061865496)) (node (lf 12013707411) (lf 101167352037526) (lf 15772442827) (lf 11677581358)) (node (lf 120409073868947) (lf 811075) (lf 3326211) (lf 786510)) (node (lf 100617059377319) (lf 16174948557) (lf 3277139) (lf 100617059377319))) (node (node (lf 10403029131) (lf 16174686377) (lf 121510263619740) (lf 133051376877596)) (node (lf 30238650343447) (lf 106115288604825) (lf 1892527) (lf 119858981978166)) (node (lf 121508719730837) (lf 126457260597382) (lf 3440927) (lf 133055269191766)) (node (lf 12416589993) (lf 6241853525) (lf 3342691) (lf 12416589993))) (node (node (lf 13758603405) (lf 8929043885775664726162) (lf 958565) (lf 15704342558)) (node (lf 84628054252200188107210772) (lf 35738222026797) (lf 68727597867061) (lf 15369453626)) (node (lf 53330676293663) (lf 58829979639883) (lf 3457327) (lf 1015904)) (node (lf 129205167055019) (lf 5973401623) (lf 3539313) (lf 129205167055019)))) (node (node (node (lf 1006706695) (lf 8707709976289488486540) (lf 119311374647496) (lf 95667712540696)) (node (lf 936845490254889100) (lf 16443220149) (lf 62129454243881) (lf 15704342563)) (node (lf 50029859676187) (lf 1441187618913452080) (lf 8120901689) (lf 14362001475)) (node (lf 1384611) (lf 15906611405) (lf 3195205) (lf 133057014022256))) (node (node (lf 1122313) (lf 62126769446953) (lf 53332555817037) (lf 10201563160)) (node (lf 12013756563) (lf 66524816023607) (lf 68727060930667) (lf 15369355310)) (node (lf 981886983818403986) (lf 1679561) (lf 3547567) (lf 15704342606)) (node (lf 127005875364007) (lf 102158438002440724053245970) (lf 3391835) (lf 127005875364007))) (node (node (lf 11476787339) (lf 63225878470707) (lf 1585320401323032608) (lf 1335326)) (node (lf 84023517546404981246148614) (lf 1531963) (lf 1657386792527921200) (lf 126456051843126)) (node (lf 8117414157133615939724) (lf 5973352521) (lf 3178789) (lf 15369715802)) (node (lf 8560118009301034123400) (lf 14564368595) (lf 3391851) (lf 8560118009301034123400))) (node (node (lf 43432789794827) (lf 4094074931) (lf 2007269) (lf 1015838)) (node (lf 119307280507029) (lf 68723570860077) (lf 991347) (lf 133053390143546)) (node (lf 10805813401) (lf 129206375243915) (lf 3309875) (lf 15705350250)) (node (lf 8633913990596238000266) (lf 118211661586583) (lf 3277175) (lf 8633913990596238000266)))) (node (node (node (lf 2617434119) (lf 1360113478899417102) (lf 1558296054712647706) (lf 10201096216)) (node (lf 1812111379) (lf 3825655831) (lf 1080992019110461640) (lf 16241279011)) (node (lf 50029859659787) (lf 869298094524989600) (lf 1711436585663037500) (lf 15435874371)) (node (lf 1482921) (lf 1504246261309063182) (lf 3342663) (lf 16241361010))) (node (node (lf 900812294652502150) (lf 11879702697) (lf 68725987057749) (lf 105563585773596)) (node (lf 86321931657363) (lf 66524816023577) (lf 110016824868412175078228012) (lf 133052584837166)) (node (lf 85837127663781805736280076) (lf 1876173) (lf 3424537) (lf 1015886)) (node (lf 3825541159) (lf 133605361377491) (lf 3318163) (lf 3825541159))) (node (node (lf 13624500363) (lf 133602945179827) (lf 106994141352965631956762658) (lf 548894)) (node (lf 118207768879239) (lf 1414163272302936090) (lf 1990771) (lf 12214796342)) (node (lf 1288047087694594070) (lf 15638012103) (lf 3326245) (lf 14630715482)) (node (lf 58827831894059) (lf 14832836821) (lf 3309933) (lf 58827831894059))) (node (node (lf 11745222791) (lf 7852204085) (lf 7047274535) (lf 12215148598)) (node (lf 101715094446217) (lf 68723839311901) (lf 942183) (lf 12885540928)) (node (lf 319523) (lf 128656552321162) (lf 3391803) (lf 16242221170)) (node (lf 3288702989) (lf 118211594469526) (lf 3219847) (lf 3288702989))))) (node (node (node (node (lf 1138823) (lf 11611234445) (lf 53332287332377) (lf 3506557)) (node (lf 11879424137) (lf 12685058227) (lf 15504007335) (lf 14362001443)) (node (lf 6789122479188201341064) (lf 103916399599773) (lf 712759) (lf 126456722931776)) (node (lf 1400995) (lf 7315496973) (lf 3375425) (lf 131956831289446))) (node (node (lf 13355786375) (lf 1450033) (lf 120960977617098) (lf 10201374744)) (node (lf 5570256915) (lf 101167352135846) (lf 1630362445917274154) (lf 100067235512366)) (node (lf 102814874558603) (lf 581699) (lf 3195139) (lf 1015875)) (node (lf 1026919682631073954) (lf 53331750412361) (lf 3490127) (lf 1026919682631073954))) (node (node (lf 2885804043) (lf 16174686381) (lf 121510666338508) (lf 126454307012636)) (node (lf 1237015) (lf 106115288719513) (lf 1974447) (lf 12214362166)) (node (lf 121508719730843) (lf 127008023060679) (lf 3522845) (lf 126458199326806)) (node (lf 11879653543) (lf 1089990970819895442) (lf 3514795) (lf 11879653543))) (node (node (lf 95118293049483) (lf 133602945163411) (lf 827491) (lf 827422)) (node (lf 963853893275631750) (lf 102816283967642) (lf 133605831098546) (lf 117660227125306)) (node (lf 53328528793629) (lf 14564270217) (lf 3162411) (lf 16107044960)) (node (lf 129205167038635) (lf 1761367) (lf 3457393) (lf 129205167038635)))) (node (node (node (lf 1335435) (lf 12684992653) (lf 103972048106303450790821912) (lf 10200793112)) (node (lf 792721504878035080) (lf 12416622741) (lf 1908841) (lf 1876131)) (node (lf 7969822190145161560200) (lf 851282596235411612) (lf 8121131065) (lf 12885884992)) (node (lf 434217) (lf 14832771277) (lf 3522881) (lf 131957099724906))) (node (node (lf 11208417415) (lf 62125695688745) (lf 120410617757850) (lf 131951596797976)) (node (lf 10403111059) (lf 100617260679318) (lf 15772442795) (lf 117659421818926)) (node (lf 120409073868939) (lf 630857) (lf 3350935) (lf 827470)) (node (lf 100616656707719) (lf 16174948553) (lf 3342675) (lf 100616656707719))) (node (node (lf 11476770955) (lf 16174817457) (lf 53332555735073) (lf 10469965852)) (node (lf 47830836387863) (lf 864792845495992488) (lf 131957100691630) (lf 12214599734)) (node (lf 6936696433977169445004) (lf 1646665) (lf 3473695) (lf 14362280022)) (node (lf 15637815465) (lf 7852466261) (lf 3309929) (lf 15637815465))) (node (node (lf 112711552966797) (lf 8929061900174174208146) (lf 1876195) (lf 16107044894)) (node (lf 84628054252200188107210760) (lf 35738222026781) (lf 112434528969722038816768052) (lf 126456320278586)) (node (lf 53328528777241) (lf 99739700883462732043010058) (lf 3506479) (lf 15435874405)) (node (lf 129204361715851) (lf 5839151127) (lf 3309941) (lf 129204361715851)))) (node (node (node (lf 1543626759) (lf 1433647) (lf 119311240331416) (lf 100065759117336)) (node (lf 936845490254889096) (lf 9002857885867424759956) (lf 66528037642313) (lf 15704809578)) (node (lf 50031738724379) (lf 1441187618913452064) (lf 66528306077785) (lf 14630469699)) (node (lf 1417379) (lf 14832738445) (lf 3260741) (lf 16107110512))) (node (node (lf 10268778631) (lf 106114751783085) (lf 68725987057755) (lf 10469228572)) (node (lf 14161240211) (lf 66524279136281) (lf 62129722712141) (lf 126455514972206)) (node (lf 981886983818403978) (lf 1745097) (lf 3383707) (lf 16107044942)) (node (lf 127005875298439) (lf 133605092925651) (lf 3473755) (lf 127005875298439))) (node (node (lf 13624270987) (lf 92487031301390908245950482) (lf 1585320401054597152) (lf 12214255646)) (node (lf 100615582834835) (lf 33539064422427) (lf 1657386792527724592) (lf 128655075131446)) (node (lf 8117414155484147122316) (lf 7047159881) (lf 3195173) (lf 126458467762266)) (node (lf 1400875) (lf 14832804051) (lf 3457387) (lf 1400875))) (node (node (lf 43432789794823) (lf 7852171315) (lf 1892455) (lf 11677319203)) (node (lf 101715094462601) (lf 68723570860061) (lf 991335) (lf 12483231802)) (node (lf 106113677893785) (lf 129207314768011) (lf 3473717) (lf 16107044965)) (node (lf 3288703019) (lf 118761685926086) (lf 3309943) (lf 3288703019)))) (node (node (node (lf 4764917767) (lf 1360113478899384334) (lf 1558296054712582170) (lf 10201186328)) (node (lf 1812127763) (lf 3691307031) (lf 1049465172316979368) (lf 16241680498)) (node (lf 50031738740763) (lf 106115490054320) (lf 1711436585662906428) (lf 15704342595)) (node (lf 1876137) (lf 1504246261309030414) (lf 3162443) (lf 1015928))) (node (node (lf 1138699) (lf 12953460911) (lf 68725987057741) (lf 10469621788)) (node (lf 99516339658901) (lf 94300641405253634983526424) (lf 1080994218402152652) (lf 11677925422)) (node (lf 103914654638235) (lf 1876181) (lf 3522841) (lf 119861129461846)) (node (lf 3825606697) (lf 120410953375891) (lf 3375457) (lf 3825606697))) (node (node (lf 7453250302387237781643) (lf 102816485367955) (lf 133606435250403) (lf 639006)) (node (lf 118209782161559) (lf 1414162721943142426) (lf 133605898215603) (lf 12214829110)) (node (lf 1288047087694594062) (lf 13490512009) (lf 3162407) (lf 14630748250)) (node (lf 58827026554891) (lf 16443449557) (lf 3342701) (lf 58827026554891))) (node (node (lf 95667109314694) (lf 4094074901) (lf 6913024071) (lf 12483584058)) (node (lf 119307280490633) (lf 106115557187765) (lf 942167) (lf 117660629778496)) (node (lf 352291) (lf 128657491845258) (lf 3473723) (lf 983141)) (node (lf 7315365933) (lf 1777753) (lf 3375485) (lf 7315365933))))) (node (node (node (node (lf 1204359) (lf 12685025453) (lf 66526963769417) (lf 3539325)) (node (lf 14026907785) (lf 12148170901) (lf 127008828350631) (lf 14362632278)) (node (lf 7969714099905612644488) (lf 106115557138589) (lf 13798705061769037660214) (lf 128655746220096)) (node (lf 1466531) (lf 14027432139) (lf 3408193) (lf 133056342933606))) (node (node (lf 10134610055) (lf 35737416622125) (lf 990912328639266970) (lf 15369175064)) (node (lf 5570453523) (lf 101167352135830) (lf 1630361895557480490) (lf 105564793733166)) (node (lf 120407060603019) (lf 614467) (lf 3227907) (lf 14362001486)) (node (lf 1368103) (lf 62128917192783) (lf 3539279) (lf 1368103))) (node (node (lf 2885902347) (lf 12953460905) (lf 121510666338460) (lf 128653330300956)) (node (lf 17044108140563) (lf 101717107875993) (lf 1925351) (lf 12214452278)) (node (lf 121508719763613) (lf 118210990497927) (lf 3359007) (lf 128657222615126)) (node (lf 12416524455) (lf 5973385299) (lf 3539297) (lf 12416524455))) (node (node (lf 112710479093899) (lf 133603213598867) (lf 860261) (lf 1875998)) (node (lf 963870385950048390) (lf 1548349) (lf 2007157) (lf 119859250413626)) (node (lf 35736342749209) (lf 8560262142083443769480) (lf 3359023) (lf 16241279072)) (node (lf 129204227498123) (lf 5973401683) (lf 3482023) (lf 129204227498123)))) (node (node (node (lf 1335443) (lf 15906349229) (lf 119311441764505) (lf 10200834072)) (node (lf 936836692953890952) (lf 16443187381) (lf 66528037642343) (lf 15435874339)) (node (lf 1269787) (lf 864795044384964764) (lf 8121032793) (lf 12885917760)) (node (lf 434221) (lf 15906513101) (lf 3547567) (lf 15704457322))) (node (node (lf 13355901063) (lf 62126769446959) (lf 1810525) (lf 133051108442136)) (node (lf 12013723795) (lf 1515577) (lf 1062978719843958954) (lf 119858445107246)) (node (lf 837755303000948874) (lf 696393) (lf 3482023) (lf 1876046)) (node (lf 127005875314855) (lf 131955422757064) (lf 3211609) (lf 127005875314855))) (node (node (lf 13624254603) (lf 8855301943827497320616) (lf 1585320401323098192) (lf 10469998620)) (node (lf 30238650327059) (lf 833265998702641304) (lf 1974385) (lf 12214640694)) (node (lf 8117288054694580748428) (lf 5973286983) (lf 3490079) (lf 14362312790)) (node (lf 12416524425) (lf 5973385237) (lf 3342697) (lf 12416524425))) (node (node (lf 1171471) (lf 8929061901273685835922) (lf 1908965) (lf 16241279006)) (node (lf 84122774184073) (lf 68723839311931) (lf 134706416615636) (lf 128655343566906)) (node (lf 53330676293661) (lf 99740291233316286277107722) (lf 3522863) (lf 15436914790)) (node (lf 129205167022219) (lf 5839052823) (lf 3342709) (lf 129205167022219)))) (node (node (node (lf 2617368583) (lf 26941189349391) (lf 1794139) (lf 102264782405656)) (node (lf 936845490254872712) (lf 1499191) (lf 66528037642281) (lf 16107044899)) (node (lf 32437673615379) (lf 1441187618913386528) (lf 66527500640313) (lf 786499)) (node (lf 1482915) (lf 8707854109071898132620) (lf 3293509) (lf 16107143280))) (node (node (lf 11342651529) (lf 11879702701) (lf 53332555816989) (lf 100066027552796)) (node (lf 14161436819) (lf 35737953542169) (lf 68726792478765) (lf 128654538260526)) (node (lf 981886983751221386) (lf 1876169) (lf 3244301) (lf 16241279054)) (node (lf 8486285992611741450374) (lf 118211795902611) (lf 3490139) (lf 8486285992611741450374))) (node (node (lf 11476885643) (lf 102816619602099) (lf 12986944727638820388896) (lf 12482723870)) (node (lf 118207768879251) (lf 1414163272303001642) (lf 1657386792259289136) (lf 131953610063926)) (node (lf 8117414157133615890572) (lf 14027399367) (lf 3260709) (lf 128657491050586)) (node (lf 58827026571307) (lf 16443416787) (lf 3506539) (lf 58827026571307))) (node (node (lf 43433863667727) (lf 4094107701) (lf 7047274595) (lf 11678277678)) (node (lf 119307280507017) (lf 68723839311925) (lf 991319) (lf 12483264570)) (node (lf 12953329821) (lf 128657491853515) (lf 3211577) (lf 16108003440)) (node (lf 4094009387) (lf 118761685926038) (lf 3449251) (lf 4094009387)))) (node (node (node (lf 9597689991) (lf 1360112928808026126) (lf 1558295504352788506) (lf 117657945423896)) (node (lf 3422740499) (lf 101717107957927) (lf 1080992018976014504) (lf 983075)) (node (lf 85232590957988797898440714) (lf 106115490054304) (lf 1711436585126035516) (lf 16107044931)) (node (lf 1482925) (lf 1504245711217672206) (lf 3359055) (lf 1482925))) (node (node (lf 1006739467) (lf 16174686383) (lf 68725987057693) (lf 117658213859356)) (node (lf 117108525703317) (lf 106115288719541) (lf 1080994218402152620) (lf 11677958190)) (node (lf 121506840682651) (lf 125358554317000) (lf 3244315) (lf 14362083414)) (node (lf 3288670217) (lf 133605092909203) (lf 3408225) (lf 3288670217))) (node (node (lf 1207006484530044938) (lf 133603213615283) (lf 1053968771944571042) (lf 14362001438)) (node (lf 118209782145171) (lf 103366643826858) (lf 134156727894226) (lf 105565599039546)) (node (lf 1288047087694561294) (lf 14564335817) (lf 3211559) (lf 1876064)) (node (lf 90068884532266470469812234) (lf 16443482325) (lf 3285391) (lf 90068884532266470469812234))) (node (node (lf 9597722761) (lf 7852236853) (lf 6912794663) (lf 12886237248)) (node (lf 119309428007061) (lf 106115557187757) (lf 942135) (lf 119859653066816)) (node (lf 417827) (lf 6241755211) (lf 3506491) (lf 1876088)) (node (lf 7315234829) (lf 66526963769431) (lf 3391869) (lf 7315234829))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe6225dc4690975 0xd7c19f479f874e 0x151e30485468f43 0x1e960ad87a38b0a) (w 0x18b23d3c40b0c51 0x1ea63ca87650816 0x5ac3d5c11d02b5 0x1eb63ad86710dea)) (q (w 0x1d822c6c5330b19 0x162a3d3c7890f4e 0x1ebe2a783190a62 0xcfa3d8c35f0829) (w 0x18242b347b38822 0x1ede2a385bc8f6b 0x18242bc47b982be 0xa9a3ddc5bd0af3))) (q (q (w 0xe1c3d047bd855e 0x1f0630485e08f7f 0x15423e1c397067d 0x98c15345518a66) (w 0x1f1e3da85e08f8b 0x19223e4c22f0631 0x15323e5c759086e 0x19223e6c56b0bce)) (q (w 0x36c1fc47cf85da 0x13d427b87448fa3 0x1e24280874c8fa7 0x4740ae47d58fa6) (w 0x1ab23ecc16b0faf 0x1b6a3edc6bd09ee 0x1b223eec4f70a0a 0x1f7e3ee874d09f2)))) (q (q (q (w 0x1f8627a84f90da5 0x1f8436d85030f11 0x1f8e028842a8fc3 0x135a3f2c1db0435) (w 0x178418c84550a2e 0x4228bc5850b7a 0x15c23f3c18704ce 0x64412a85530bf2)) (q (w 0xa3e14784f08ae3 0x1fa627582f10a35 0x1fae116849709a5 0x1fb61ab835f07f1) (w 0x1fbe0188345036d 0x5723f8c3570695 0x32c0af47f38f9a 0xa0c13447f582d2))) (q (q (w 0x1fe62bc85848fef 0x1fee18b87a302bd 0x1ff62ff86010b7d 0x162c3ffc5c50b85) (w 0x168a401c4531003 0x17142d245a38bce 0xe74402c56d0b4b 0x20263db8452900f)) (q (w 0x202e2ff86010b0d 0x203609181270021 0x16f4407c6090b61 0x204e298857e9023) (w 0x15242bdc6010af5 0x204e40985b6902b 0x203633e880d0dcd 0x494344c6890021))))) (q (q (q (q (w 0x203640681290242 0x4240bc80f0bf9 0x19fc00848198d46 0x1a2e34580108cff) (w 0x166233ec67d0021 0x206e2ad83310a5a 0xfd23d9c40f0f65 0x14bc2b5481d8776)) (q (w 0x14d42b3821c8ad7 0x4d400581328acf 0x4d634680108267 0x94416c468d867e) (w 0x1d3c27b879c903f 0x1ce427c86c69043 0x209605680e69047 0x15ba33dc67b0021))) (q (q (w 0x6cc156456f8a66 0x17fe30085fe904f 0x1552298c5310a9d 0x153e0c885770bf6) (w 0x15de39f84f70ed1 0x1a1e3a186870349 0x692414c5910661 0x1bd2351c7810d46)) (q (w 0x19c23c0c6e509ee 0x20b632f882b89ee 0x1954417c4f90ce1 0x644296855a9063) (w 0xcc413c85990a5b 0xc7410082de84f3 0x11cc270455b85fe 0xb8402b82de9067)))) (q (q (q (w 0x20de4008316906b 0x20e60c181870559 0x20ee38684f30e15 0x20f636184f90e19) (w 0x20fe36684f90ed1 0x16f4420c6090b3d 0x16ca422c39d1087 0x168c2a648478c02)) (q (w 0x30a425c39d1093 0xa4614883e10296 0x1d0a425c84b02bd 0x193a426c77f09ee) (w 0x57a427c2ef05da 0x153c15e47af8f5e 0x19dc00842bd8efa 0x19de41c80108a9f))) (q (q (w 0x30a341c6830021 0x11cc26f40c3850e 0x1f340af483988da 0xedc1fb4851843a) (w 0x60c0db43b7881e 0xbf412b82de836f 0x35413082a690a7 0x215e29785e490ab)) (q (w 0x216635683ff0d79 0x190c3b584390ea1 0x174630485d090b7 0xbd4304c1db05b5) (w 0x134029808c90bb 0x202e4058314809b 0xb8242fc1d106cd 0xb62430c2830516)))))) (q (q (q (q (q (w 0x1482431c3150ff2 0xc2a988658bf2 0x75c0ee88678322 0x148c290800283af) (w 0x148e2ff85e28a43 0x15a22f1c20103e5 0xacc31845698c02 0x1fe416d48698562)) (q (w 0x1bd40ed86bc8ff3 0x14ce299858090d7 0x167a2c0c5790bf9 0x14bc2c4459f8f82) (w 0x179c2ea452f8bca 0xb623e0c57d0bcb 0x1f0416d425384a6 0x18042e947c1894a))) (q (q (w 0x21be3e3821a90db 0x16a22b4c5690ba5 0x16722d4c5910bf2 0xdb42c8859d8bf2) (w 0x12cc28f436d8662 0xad615a870c8ba7 0x1352438c3bb0859 0xbd431d48738966)) (q (w 0xb401883fa90eb 0x21e61ed833e90ef 0xcfa43dc19905a1 0x71c0db487d87aa) (w 0x2206156887f854e 0x147a308c6110021 0x164229ac5350bfa 0x1646198800310ca)))) (q (q (q (w 0x219626584c908bd 0x532441c29309e1 0x42442c0650612 0x72c16741938326) (w 0xab2443c321063e 0x98c172488984c6 0x223617f82e29117 0xc7a40dc81b0321)) (q (w 0x117a447c323040e 0x20dc228445f88da 0x111c19c8448906f 0x11262e285e8888f) (w 0x1f422f4c3bb07ed 0xf7c26f47d18f66 0x224e1dc84291123 0x22561fd835907ed))) (q (q (w 0x225e1c683950121 0x10a244cc7b708a1 0x139244dc42d0712 0x18042a4489d84c6) (w 0x205640a82da913f 0x10a4212805906f5 0x228e17d83149143 0x14d620c85350b61)) (q (w 0xf8e1f983f107c5 0xe9c1cd8843089d 0xfce25984a087e3 0xd76012835d0075) (w 0x16ca2d8c175063d 0x10743d585b3913e 0x44c20e489f823a 0x179c2da48a586d6))))) (q (q (q (q (w 0xa4c16f45d58baa 0x1edc22a45e78512 0x56a454c15d114f 0x7c01d48ab8222) (w 0x114200fc0970126 0x22be20d88ad9022 0x134a224c4490b85 0x98c27045c38466)) (q (w 0x170e24b85c29163 0x137c272828909e1 0x115442183989167 0x22de453815a916b) (w 0x17245cc3a709a1 0x7bc44548bb80c2 0x1af427a86b4917b 0x23061d28454917f))) (q (q (w 0xc8a461c40b08a1 0x10d435f48c5848e 0x23262df8450918f 0x6b60d682c70555) (w 0xcc2465c3010b61 0xd408245998b32 0x233e1a583f4919b 0x228a3dbc7b702b5)) (q (w 0xc8a468c5c70b1a 0xbc1fb48d382f2 0x2344228402f87ea 0x22fe26388be91a3) (w 0x1352467c02f119d 0xb40db48d5874e 0x236615282a711af 0xa94153819b11ad)))) (q (q (q (w 0x236e408845291af 0xa9a46ec2c30549 0x142428c48df8162 0x1344291851891c3) (w 0x113a471c50f0a16 0xdcc25748e58b7a 0xb7608e82dc91cf 0x1052474c11d0839)) (q (w 0x23ae1fa83fb01ba 0xaaa2cbc5970661 0x16a419848ed90ee 0x211642284548b53) (w 0x233a2dbc5c50b6d 0x74418e48ef87ba 0x2ae05580c291e3 0x9b2061c18908bd))) (q (q (w 0x11cc277426d830e 0x11860c4846088bf 0x7ca135c18704d5 0x6140f841f3830a) (w 0x9be0c3826e83e3 0xa3a134c18704d1 0x11cc278428f88e6 0x126e237849a89df)) (q (w 0x12f224fc46f093d 0x11c425f44bd88e2 0x1276237849c88e3 0x178a25fc1870fed) (w 0x62443244f1830a 0x1fde1ef88828bc7 0xd0a3f7c1830fdd 0xc9c1b74343864a))))))) (q (q (q (q (q (q (w 0x77e0be81de86df 0x13b224cc4670931 0x5fc12a44ed88d6 0x12e623484b884ab) (w 0x6a21d9c3290765 0x60422d41a982f6 0xede06b83b688b7 0x15c20d6c0d90359)) (q (w 0x1a7c15e457182fe 0x75e0be81d6857b 0xa294c5290005 0x1494001452b8a56) (w 0xe29380028a4b 0x642293c5530321 0x155c0c845538aaa 0x6462ac81908aab))) (q (q (w 0xcc2140c5750501 0x165419845578b26 0x15662f985068663 0x1502283c5f50a0d) (w 0x17dc29d45418c02 0x150e2e285428a77 0x151229ec58f0a79 0x17e42e445458b1e)) (q (w 0x15762fc855c8aeb 0x14922b2c5f90ac9 0x17ec2a945258bf6 0x155e2fd85568aa7) (w 0x1552001c5f10005 0x177c19845558bbe 0x14a62dd85288663 0x158a2c7c5bb0b2d)))) (q (q (q (w 0x160c29545638b06 0x60e0c180108a57 0x420cbc1970021 0x61400841898312) (w 0x61e0c38010830b 0x420cac1950021 0x1a4400845838ca6 0x165634e80108b27)) (q (w 0x422cbc6990021 0x1a5400845bb8d42 0x2600481a48023 0x692006c00d0349) (w 0xcac22d400f801e 0x11b423041a588ca 0x118623685e288b7 0xf0a2e2c4730fed))) (q (q (w 0x172605b81870692 0x146a2efc8470b41 0x240c345e38b02 0x15c0f845f1801a) (w 0x1c05888808be7 0xb8410181f08beb 0x12922fcc2e50bef 0x69c15542d585aa)) (q (w 0x18061ea88908bf7 0xf5e27083d709c9 0xe7c329c84902b9 0x1a5617c852c8d23) (w 0x138a34cc45909c9 0xec434c469d8762 0x9443de469984a2 0x98c2fb888a8d43))))) (q (q (q (q (w 0x1ef61df83fa8bef 0xc823fbc34907f5 0x14d2432c22505ce 0x106a29ac4b306d6) (w 0x168c1cf48838b66 0x23ce3d183149123 0x176a47ac0c507f1 0x153a25cc4b90b1e)) (q (w 0x176e1fb802f015a 0x56a47bc4b309a1 0x14bc26b48f9821e 0x10e420d48fb8632) (w 0x2dc2fa48fd8226 0x23fe01583fa8beb 0x16b41a1832f0765 0x10c052852b0b36))) (q (q (w 0x1e7c20c841d0032 0x2962d483b28033 0xc52197c7ff089d 0xec41fa45a982e2) (w 0x24063cf84190682 0x106a481c4f30d79 0x93419049058762 0x12cc26386b6920f)) (q (w 0x1afc27a88e30d6a 0x242635c83a70d7a 0x242e27a84c30d69 0xfc2484c9090d7a) (w 0x131c35b836b0032 0x16f435a8841101e 0xe9c22784f509ee 0x240c35e86750d52)))) (q (q (q (w 0x242c35c40199212 0xfe200cc6bd0032 0x231c00c43f181ba 0x19d6183800c8033) (w 0x1fda463c38b011d 0x40c047490381c2 0x1054154838b0202 0xd6424387bf1142)) (q (w 0x13941fd83dd08ba 0x2cc06f807d09c6 0x1642ed89030a9e 0x1aec1dd84250852) (w 0x13e427986b50d4a 0x10bc35e86b309ea 0x40600c86af0fb6 0x1142154c52d0b9d))) (q (q (w 0x11422a7c51d0ffa 0x13422e7c3151002 0x22fc35b84b311c2 0x17042df88570bfe) (w 0x242c35c83a7089e 0x40635f86bd0202 0x1a9435d80dd0bd1 0x102c30984f909e6)) (q (w 0x1abc08083fd10b2 0xe6a00cc6bd0032 0xa3c46b410186d2 0xa4c27745db89de) (w 0x1ace1a483f88c27 0xb8a35ac80902b5 0x98c15246b7824a 0x1afe441815a8d73)))))) (q (q (q (q (q (w 0x1ac22f7c52d0bdd 0x110419f40198032 0x93419146b18886 0x114c3fe851e8fb7) (w 0x9b2400c43f05ea 0x216615682ab0506 0x1e82441c0e10d65 0xb6a3d0c3db071a)) (q (w 0x5dc18f48bf8222 0x2386177831491af 0xc5a484c1230851 0x2cc135490b85de) (w 0x20da135c2df05c6 0x204420e483785de 0x202e405851c921b 0x243e13181e505bd))) (q (q (w 0x2402488c3c109c9 0x16f4480c841101e 0x245606283fa9227 0x245e06c81b50555) (w 0xb8248cc38d067d 0xe9c47b491b84c6 0x247e034808c923b 0x2362490c2ff0639)) (q (w 0x56420d492384c6 0x15d62ba852682b3 0x14b2492c29305c1 0x15c2119c2310466) (w 0x17b4276492784e2 0xe2443c45ed8b1e 0x13b62f784ec8713 0x9fe13f83cd0bd9)))) (q (q (q (w 0xfda2f7c12d1179 0x1462494c3bf01be 0x10b213fc51f04fe 0x104a495c3c10256) (w 0xa14134492d86c6 0x24c613382e4925f 0x1344499c44908a9 0x24261e08908926b)) (q (w 0xb8249bc3d30789 0x204c16d49398fce 0x24ee12882a49027 0x175a00cc0190d55) (w 0x90419046ab8b4a 0xb40588182927b 0x20de21a8836927f 0x7ec1c183cf04f1))) (q (q (w 0x7ee09d8139037a 0x234213cc16b0ca9 0xaec36d43cf887e 0x250602b818491a3) (w 0x200e21a88031215 0x1b1a4a1c2f50a3d 0xaec2e7494580ee 0x46429549478816)) (q (w 0xbdc18a4117822e 0xc5413d851c9293 0x8ac293427b85ee 0xadc18a494b844e) (w 0x8ac0c8494d85d2 0x3433d494f844e 0x254600486d1001e 0x254e1ee83d309bd))))) (q (q (q (q (w 0x243608e890d089d 0x204622888110831 0x25424aac8430735 0x5a436649518da2) (w 0xb2418f49578caa 0x256e13382e092b3 0x25424aec307063d 0x55a4afc309060e)) (q (w 0x1b1a054c1530152 0x1f9c4884961874e 0x145428c49638cf6 0x25962de84508a2b) (w 0x254208ac11510b9 0x5724b3c2c90596 0x16042e941138226 0x21ba2c0c2f510ba))) (q (q (w 0x10a2437c87303b6 0xc5a4b4c33f07b6 0x24dc1fc47f98ff2 0x25b6057818692d7) (w 0x10b421583d51231 0x25be1ac834a9233 0x13924b8c3fb07ee 0xa2427249738776)) (q (w 0x219a144c3bb09be 0x9a427241f783ee 0x25a2134c3bb0512 0x6cc15549699136) (w 0x25de0ed821892eb 0xcfa2b4c5690949 0x112422b4979868a 0xd6c1fc445790e6)))) (q (q (q (w 0x14dc02f497b86c6 0xac4b7405f8006 0x25a229bc3fb07ee 0x25a61fd83f7068a) (w 0x24ea4b7c3fd07f1 0x14cc10c82d7034e 0x14043c2493b8ade 0x140c398497d8e92)) (q (w 0x140c3b0497f8d8e 0x140c3c249818d9a 0xe9c49a49838dae 0xe9c4aa8454926b) (w 0x2616035809692ab 0x261e28085030d91 0x261c3a285050da5 0x26260b4865e930f))) (q (q (w 0x1b8c32e81110c79 0x19b408886489317 0x10fc228498d8de2 0x1bec03b8658931f) (w 0x3400485949323 0x8d400449938ef6 0x2433e49958472 0xe6a33ec6eb001a)) (q (w 0x199c00649978bbe 0x266e33380089333 0x26664cd89990b05 0x266233ec00f0cf9) (w 0x19fa4ccc667001e 0x1c0c004800d001e 0x13841eb828e9337 0x267e14582de933b)))))))) (q (q (q (q (q (q (q (w 0x267a4d0c3d50785 0x71c111499f8506 0x10dc32749a38396 0x1184270464f886a) (w 0x1934205860a934b 0x1d6c2058620934f 0x26ae4bd849c9353 0x6924d6c4cb12e1)) (q (w 0xe622e5c52d0b96 0xdac1cd439986d6 0x26c61df8970935f 0x10641a088910b69) (w 0x26ce0d882ac9123 0x193c320843f0eb9 0x130426180c28c9f 0x1a76273869c936b))) (q (q (w 0x19aa42dc64f10b5 0xbc07149b78966 0x49c21549b987ee 0xb824dec3751377) (w 0xe9c22949bf80ae 0x270e24784d29383 0x5e44e2c039020d 0x272602c812e938f)) (q (w 0x127626c84c30939 0xcfa4e5c36b0839 0x4a421443ad875a 0x7441b1849e939b) (w 0x6a40c6825483a3 0x28c29485610ae6 0x86c16b82db002e 0x16143da85790432)))) (q (q (q (w 0xb6a0c6c1db0626 0x1ed42bc821b0086 0xc4c0c685850ac3 0x76c2b0418d83b6) (w 0x128e0ed84a28627 0x19822b0c5010cbd 0x267415349cf886a 0x13841eb84ee93a3)) (q (w 0x275602c813693a7 0x100e1ff84030c45 0x100c31884010ed1 0x1cfc205861e8807) (w 0x2766161832293af 0x100e20189d70e99 0x233a4ebc36b0f21 0x9b24edc3f506b6))) (q (q (w 0x277615582a5015e 0x277e18483071331 0x278627a84c70cd1 0x1b5a364c7dd0d91) (w 0x91c4a8496192c2 0xe9c22a49e38482 0x279e03b895493cb 0x17c24b3c2c512cd)) (q (w 0x3844d945f1801e 0x22ce41c88b29367 0x17b2052c3290149 0x5c44a345ed88d6) (w 0x19f6375867c928f 0x216247fc02711fd 0x1c09749e98362 0x1ffc228412f800a))))) (q (q (q (q (w 0xc724f6c43f13d7 0x20043a749ef857e 0x174a400c63f0e7e 0x60a4f8c5bf0bfe) (w 0xaa424c49f3801a 0x27d624284e08553 0x2654006800f0b25 0x16ea4cac239046a)) (q (w 0x27de004800d001e 0xdac20f49f98efe 0x27f605682e093f7 0x214c2f9c5f305c1) (w 0xc724ffc2fd033e 0x3741534a01849a 0x2816131899c9407 0x30a2eac5d5094d))) (q (q (w 0x1ae4503c9d3035e 0x26d45024a0984c6 0x248c0e286b89417 0x340078188838b) (w 0x17c2506c46d0012 0x3c0c14a0f84ae 0x193421c875a9423 0x28561dd84de9427)) (q (w 0x270250bc3bb005d 0x32429549f193e2 0x286e094842a9433 0x21ca50ec179063d) (w 0x283a291c5d30a46 0xc8250fc241048e 0x98c16f4a2182ee 0x1ae401682a69447)))) (q (q (q (w 0x91c18e4a2584c6 0x28a61198598944f 0xfdc1fd835910f1 0x28b61ac84149457) (w 0x28be01480270555 0xa92518c0df054d 0x6bc5074a338366 0x19c251ac2a70556)) (q (w 0x6bc51bc66909ea 0x28e617f82fd1332 0x1a7620d869d0a39 0xa9251dc4f50cd1) (w 0xbf44cc82c31472 0x13cc3384a3985fe 0x28e41318a3d8cde 0x24944584a399062))) (q (q (w 0x15c02d8870924b 0x34007861080b7 0x189e31380090c4e 0x421f7c3ef02bd) (w 0x1dcc007800d0012 0x3c00481848023 0xb0c50689d2947f 0x3400486829483)) (q (w 0x1902341c72f001e 0x290e0ae87d70222 0x15a60ed85690fc9 0xb640ed81110c8d) (w 0x290c2a4857b05ae 0x1f060ed87c0948b 0x291e395836b0ea1 0x1a2a43ec87d005d)))))) (q (q (q (q (q (w 0x2926006800f0012 0x2922525c4f30eb5 0x242c94a498ebe 0x29363b7800d001e) (w 0xe6a4c9c00f1325 0x10a2402c21b100a 0x293e1dd889b1456 0xd6e1ad83631039)) (q (w 0xd8e1ab835f1039 0x180440e848113b5 0x21c41ad833f0712 0xd6e1dd84291136) (w 0x12064e080770f71 0x1caa4edc077073d 0xc5a528c66300ee 0x1dc4284a53845e))) (q (q (w 0x117e1ee845e90a3 0x5440a6806b0889 0x295e0e5824e94ab 0x288a52cc4b30945) (w 0x138a52dc2ff03c6 0x2bc1fb4a5d84c6 0x118425681f094bf 0x21ee0cf887a94c3)) (q (w 0x63220ec8130839 0x13e427a82e90572 0x82c049418d89e6 0x5ac32f48138422) (w 0x163a531c6fd0e7e 0xaec2d44a658876 0xbde17b86948b53 0x174a022c04503bd)))) (q (q (q (w 0x10ec2cc41df889a 0x11410e444d887a 0x7bc2f340458432 0x1f1435c89d3127e) (w 0x28144588263113a 0x1f1620388c08d2b 0x172a460c43d14c9 0xcfa274c4e909d6)) (q (w 0x5c0d444eb9126 0xb8200bc2190436 0x115212ec12104ba 0xea61d484d106aa) (w 0xdb228ac515089d 0x10d421e843b074e 0x1ffc2e988730752 0x16242c585ff10ae))) (q (q (w 0xdb625983170b0e 0x274a2c4c0610299 0x157400b45cb8bce 0x13cc3a640178a4e) (w 0x166c1a14a658e96 0x142c28e43438a56 0x181428989ea8b37 0x173a4f5c51d1016)) (q (w 0x14364f5850d0a16 0x173e27283d70785 0x1a762ff88470d39 0x16c24f5c3090d0d) (w 0x27aa533c3070592 0x34429049eb860e 0x541a985908a43 0xe0c01f83d10132))))) (q (q (q (q (w 0x56c22884530a3a 0x17f409d813902ba 0x15e42a185310ffe 0x44421f82d90afe) (w 0x151c0ae403f85ea 0xe0e0bb831a8273 0x14721e8c0cf0a41 0x840464521886a)) (q (w 0x131c22d848a8a87 0x29a63e6821a8b23 0x1a7621a811d0d39 0xdba535c4cb0fa9) (w 0x7410f839f03b6 0x46408b859d0036 0x5740af844d1052 0x10ec39380770f8a))) (q (q (w 0x1ffc2868435087a 0x162c2a387b51082 0x1c4c0b583150b0a 0xbbc39f86850e82) (w 0x29ac356874d0dca 0x253a08bc65f0e9e 0x16f448587c51182 0x131c3a341198b0a)) (q (w 0xa9c12882d703b6 0x151c2bc815f018a 0x1c9c03b81190faa 0x5ac53586ad0a1a) (w 0x1a143a087130cbe 0x1b943a782ef0e7e 0x1d3408b82b9055e 0x207c34e41178fbe)))) (q (q (q (w 0xdac4744119823a 0xcc619885588573 0xdbe2ab85af0819 0x12cc189836d0949) (w 0xc5c2c285d103b6 0xeb2189c2ef045e 0x76c16b436d8756 0x63c13a84b90757)) (q (w 0x14741c083cd0bda 0xd4c2bc85ff0a3e 0x200c41b85850b0e 0x63e21a82ef062e) (w 0x249a13ac25b11b1 0x28e16d82d70146 0xa9208bc1170df9 0x1f5a16bc2850516))) (q (q (w 0x11dc269438180ee 0x1040ff805e875b 0x147c06380c9070a 0x17fc455813b05b6) (w 0x16fc2a885450a66 0x10608882f50b8e 0xb0c4f5893d0d0d 0x17e3ef8117057e)) (q (w 0xc7c191824713d5 0x1e6202fc11700be 0x1d6a09dc4f709fa 0x11520ffc79d086a) (w 0x7a435b43858f72 0xb94101830e879b 0x270439c443b85c2 0xc29f811e88ef))))))) (q (q (q (q (q (q (w 0x57c3e6821e8007 0x129603b873a823f 0x13ec3c444b982ba 0x11441f687b68a7f) (w 0xfac35f43ed915e 0xe721f6c3ed07ce 0x16f42a8884107de 0xfa442543ef8b8e)) (q (w 0xfa61f7845507d6 0x22321f5c84711f9 0x1eda1f7c9210402 0x251432a4545821e) (w 0x21a446886148b0f 0x21a415a86188b3b 0x17b603b815e856b 0x13cc31740cd819a))) (q (q (w 0x1ab6279877e8d3b 0x4c235bc00d147d 0x17c2098c00f001a 0xb7a35fc2450496) (w 0x1dec4c945f38be6 0x1f3611788d48f73 0x1e62401c1830549 0x11244e0453f8a7e)) (q (w 0x273c33944498f9a 0x1adc09882e4903f 0x212e21f850c8263 0x4e2468c5510225) (w 0x192a09cc585021e 0x13cc3b348d589e6 0xfb608e83ec91fb 0x1ce2493c1af13b9)))) (q (q (q (w 0x85c16d494589ee 0x85e2c5857f062e 0x264e31b84f90c99 0x1ae24e7c2511405) (w 0x1a40a949dd835e 0x4c62f88130947f 0x192a4a2c9450e4d 0x1c09b4a6d887e)) (q (w 0xb9c1094a6f800a 0xe5c05489d494e3 0x110405f814e94e7 0x29de05e810494eb) (w 0xfb2401c1871005 0x21ac3c743ed886a 0x29e6177879c90d7 0x214253dc2ef0e75))) (q (q (w 0x159a14cc2990536 0xa763d78585053a 0x1cda2b3c2990632 0x13e43654a7d89e6) (w 0x34e29c80d294ff 0x280a29cc4350a19 0x1b02540c2c104b6 0x1840474a8389f2)) (q (w 0x2a1e2798768950b 0x2992539ca7302a5 0x10d43c54a898276 0x1ccc25987349517) (w 0x2a3e4e08794951b 0x34004800f0b2d 0xc2c106814e9523 0x1c1427a870c9527))))) (q (q (q (q (w 0x2a5e27a8704952b 0xb7254cc1650c75 0x10dc31d42dd83b6 0x229621b88a49537) (w 0x1bf638684f70df9 0x17560ed85d511d1 0x1b4a54ec2010d6d 0x57254fc4ff09f6)) (q (w 0x13fc36d4aa18222 0x23442dc4aa389e6 0x290a452c8a502ca 0x1984320807702ca) (w 0x27e2320c6e70e52 0xb2c4b388d189f2 0x29fc3ad4aa58592 0x193408a875a94ff))) (q (q (w 0x2a9e37a878f0f3a 0x1934338811110b9 0x1902554c6f50f3a 0x76c3c641138226) (w 0x13e43ce4aab8de2 0xbfc49e4aad8dba 0x191c0b28850927b 0x195a557c7330cd6)) (q (w 0x1202558c6e300ee 0x18fc3938ab3887e 0x31406e87490e9e 0x22aa55ac0dd0cbe) (w 0x44c31c48ab82ca 0x1bd2521ca430227 0x2a9255bc6c109f2 0xfc31e4ab98482)))) (q (q (q (w 0x2aee388872d0e76 0x22aa55ec3750325 0x5a430c48ab818a 0x5c43064abf82d6) (w 0xe04306417182d6 0x2b0630e86210c2e 0x2b0e36b84f90f29 0x2b1630a85030c51)) (q (w 0x3c00680090d11 0x5a412086268d13 0x5a40b2860a958f 0x18340b686349593) (w 0x1ddc5484acb9592 0x3341d388a69523 0x18742058738959b 0x1d345668794959f))) (q (q (w 0x1bd2566c4030c62 0x1a22568c75b023a 0x102c37a46898ea6 0x2b3c560838115a7) (w 0x102c3ce4ac19352 0x2ac40894ad58c66 0x1a0402041138cae 0x2b4c30b4ad78e76)) (q (w 0x2b6621f864c95a7 0x2b6e31e843f0e75 0x2b763cb843f0c91 0x15441c08ad70c79) (w 0x2b643ce4ad78b8e 0x2b7e53e873895b3 0x1ee2570c2110121 0x5dc19147b989e6)))))) (q (q (q (q (q (w 0x1f52572c24715c7 0x1ea2573ca8913ba 0x11442298acf074e 0x1cf4280875495d3) (w 0x1d6c27b873c95d7 0x2bbe27b863e95db 0x13dc31f81150e8d 0x2bb44108781154e)) (q (w 0x1d2427b8794822b 0x1cec546851e95db 0x5742d989ca951b 0x1f542618acc8b67) (w 0xf944a284f70ce2 0xc245104acd81d2 0xc6a579c24115e3 0x5dc3ed4af58482))) (q (q (w 0x2b340b4882a8fb7 0x69c4bb866a959b 0x96c46c82a5098e 0xc1c3444977842a) (w 0x5dc4834af78612 0xc743ed830c95f3 0x227425685f695f7 0x2c2fa80ad1262)) (q (w 0x289415381af01ca 0x248a072c2630d72 0x1a522fac4c31416 0xbfc48745f788ba) (w 0x282e01388888d2b 0xfc18e83090c7d 0x1c4c3a086e50486 0x2bf6343874f0d0a)))) (q (q (q (w 0x13bc2e283391141 0x11cc2f88243063a 0x96c57e8a150776 0x130c06188d904a2) (w 0xf741fb4aff8982 0x1f5450a83bb051e 0x30c57f899d0542 0x18fa57fc4c30982)) (q (w 0x1b94447803f02ee 0x1d3c34287130e82 0x1a1612881690d0e 0x56c2a385bd15d1) (w 0x4bc4b880c50e83 0x1094087842f027e 0x3844764b01885a 0x223c5808375032a))) (q (q (w 0x1a141dd88390be2 0x131c46c825b04ca 0x3a40b48acd15fe 0xc44b84685842a) (w 0x1d02476c2ab07f6 0x1d06212810f085e 0x200411289eb0639 0x1dc25983a710de)) (q (w 0x1b9439387470e92 0x12142724b018e9e 0xaac24483fa9607 0x2c0e58182a48913) (w 0x112a3a0c7410859 0x13aa582c17707b6 0x2c1440e83450906 0x1d041b880591142))))) (q (q (q (q (w 0x96c2f8896d111e 0x20e424480c51606 0x133458083bb1206 0x1dc4c544eb842a) (w 0x22ca582c15f02b6 0xcd44774b0792a6 0x2bfc34284ea91df 0x8540748169159a)) (q (w 0x8944f58a208d0b 0x1d1c259886f1002 0x1d2403b84c7074e 0x1d3c37287270faa) (w 0xa3c1ef842493d7 0x28864ce84e30956 0x1ac44a984ab0849 0x25c40978347082a))) (q (q (w 0xa8452783fb07ee 0xeec41c84c71442 0xa3c1ee881c8957 0xeec4ce84e30906) (w 0x120c4a984149443 0xa841fd83f7068a 0x12ac2668a211613 0x85457f89eb0776)) (q (w 0x23be477828e8957 0xa3c19c83df1141 0x3a4255868493d7 0x2bea255cacd02d2) (w 0xb0c0cc819b0492 0x1a1626387d48493 0x21bc400822515c5 0xe9c34287470966)))) (q (q (q (w 0x1b94393874900ee 0x92416181690e9e 0x1d02342cacd0956 0x31407080df157a) (w 0xb0c1dd84c711da 0x1dc572898a9003 0x171c2a8815f02b6 0x164214842f15d2)) (q (w 0x2c0c062874112da 0x85426689030912 0x1a1440083bb0586 0x5a407484ab0492) (w 0x17e0bb805e8493 0x6640cd830d144d 0x1d1c26087488957 0x211c2de89cb1382))) (q (q (w 0x10d41c085490a8e 0x1d3c3728727023a 0x1eac32046858e7a 0x1cf62e385510226) (w 0x12bc107820b0639 0x10d4240474183ce 0x1a2434186a31522 0x61c15580c50e82)) (q (w 0x1d0610a88d9036e 0xc2418e820902a9 0x244106831c82ab 0xcdc2f882098482) (w 0x8c1fc84150f62 0x38451782ab0062 0x19f421a889e90df 0x2ba24b6c6890d46))))))))) (q (q (q (q (q (q (q (q (w 0x55439ec85b0e7a 0x2754062844512da 0x1d04155837306d2 0x30443781b7030e) (w 0x85446c825b09ba 0xed41df84c70982 0x194120821282ab 0x624062873d0612)) (q (w 0x19021b9c2151102 0x15444078a4302b2 0x1cf457485c70b7a 0x5dc52a415990b6) (w 0x12a4184837314de 0x13044ce8a41095a 0x1dba1b9c2bf0182 0x17c44fc874189ea))) (q (q (w 0x289e0bb815693ab 0x289c222839311cd 0x79e184806503ce 0x1b41088379095d) (w 0x5dc0a64211840a 0xc240f381370422 0x5641b984dd13aa 0xed40aa82bf0182)) (q (w 0x130407483b1077e 0x9245668685098e 0x5dc39e415582d2 0x96c2f880c5111e) (w 0x85446c88ed03cf 0x44c56b86408423 0x2ba419485c70aa2 0x244034885b02b2)))) (q (q (q (w 0x105419c83af0482 0xfec1fb834706ba 0x283415089710a6e 0xafc47784df09c6) (w 0x131c0aa88390422 0x92434280e90982 0x25b20aac169159a 0x1a24341801106d6)) (q (w 0x18e41f586e682b3 0x290c52285490dee 0x1ca41b4889e8423 0x1bc03b8ab100ba) (w 0x80c42d81330422 0xc741738309041a 0xaac06281590486 0x96c43781b7030e))) (q (q (w 0xec410a88d904a2 0x2bc20acc3b5077e 0x230c55342118486 0x15242a3857b0b7a) (w 0x474457437390b6 0xdcc56081130c82 0xdce0b480e910b6 0x274c270829311ad)) (q (w 0x22ba1bcc2a5090a 0x27e421a811d0816 0x5a434486a30cfa 0x12be0bb888e87d7) (w 0xdcc1bc825b07d6 0x14de12481550762 0x57c0378241112d 0xccc2e3803b0aa2))))) (q (q (q (q (w 0x289c217844515d2 0x314070819500ca 0x29042428309055a 0xafc06084c3133a) (w 0x17244bd848a8077 0x6840368065067e 0x9040bb801e80cb 0x289c222838d0666)) (q (w 0xa841f5830900ca 0x30401d84dd053e 0xefc0748537057e 0x1a141d88373076a) (w 0x9240aa8169159a 0xafc10889d4803f 0x13340618159133a 0x3a41d88373003e))) (q (q (w 0x5a4566868502aa 0x2c0a00fc2150492 0x1a14074848903ce 0x20e41248169159a) (w 0x290201dc4c3003e 0xfd2032c2bf0be2 0x138c24184ef07ba 0xec15f8b09133a)) (q (w 0x5a4566868501d2 0x233a01dc01f0492 0x30c459833512a6 0x1a140aa801f0076) (w 0x7e0b48acd0492 0x12aa01dc48707f5 0x7c16180c195ca 0xc7c18389f2803f)))) (q (q (q (w 0x1bd20aac4af02ee 0x10520acc6ed09ea 0x281c46e41e78672 0xafc52042118336) (w 0x22f42a888f88493 0x216c57481830b8e 0x200418e80df0602 0x131c49181c501ca)) (q (w 0x31451286b90982 0x98c34a8249054e 0x12c028808c81cb 0x1d2420189e48493) (w 0x151c07085bd0e4e 0x43c056815b0312 0x283417f8a5b05c2 0x27fc06285f513a6))) (q (q (w 0x30a1b9c26301ca 0xa9c4448a05090a 0x3941b983eb84c6 0x37c070818886e7) (w 0xdcc1618a088957 0x7c13180e513fe 0x2b340b480e9042a 0x85426388d8803f)) (q (w 0x262c2c0863c81cb 0x1b8c39d873515b6 0x191a266caaf10a2 0x1e44399878d1566) (w 0x10fc08885808a6f 0x17d63dc89f88b93 0x18c1ba87e30121 0xcc21783a1032a)))))) (q (q (q (q (q (w 0x16f40768ae908aa 0x3a42a585470a76 0x17d41208af3160a 0x13ec3cc403382d2) (w 0x18e074840b0f4e 0x17d40198af30e79 0x5a407484c700c6 0x190657985f48067)) (q (w 0x1a1627984f50f0d 0xabc15f84c10065 0x2a2406f80e101ca 0x19d2019c0c5003e) (w 0x2aa43c740e58612 0x1144536879a8d2b 0x16f434a840b09e6 0x2c142a485470af6))) (q (q (w 0x7c06281690fb6 0x2b6c1d387928e7b 0x1a54574845509e6 0x15242a3857b0b7a) (w 0x13cc3bd4787960a 0x15ec55447e38efe 0x2c143c385490816 0x1f8c0aa85378a6e)) (q (w 0x5a40748b0101be 0xb400f80c5159a 0xb601982a50e7a 0x15242bd86850d29) (w 0x130c2fa8af3160a 0x7c01980c502d2 0x1e1a34ac02d057e 0x2bcc56c46418c82)))) (q (q (q (w 0x1ea43bf89f70902 0x3a4320840b159e 0xb415f869502d2 0xb6062801f0066) (w 0x2b6c22a83a715b9 0x131c57480630067 0x3a458285470b7a 0x314126817702d2)) (q (w 0xa8c16b831f13de 0xa8400f80af04da 0xa845004063805a 0x2bc13682a305ae) (w 0x3a429b4641803e 0x18c320817702d2 0xa8c13682d7063e 0x31401680af0542))) (q (q (w 0x12240db402d803e 0x9b457e8007016e 0x944126831d050a 0xb410a82a70556) (w 0x18e0b48acd003e 0x1c05b84c312e1 0x1362151c859055a 0xfe41e987b115c2)) (q (w 0xc401488770486 0x6dc4d585f50046 0xafc53282a30986 0x7c016821500c6) (w 0x1932011c0e9159a 0x1a7c3be879d007e 0x2992031c6f50e46 0x1c05b84c712e2))))) (q (q (q (q (w 0x7c0168859055a 0xebc1044243959a 0x105419e83390be2 0xfec1fb835d0fde) (w 0x9b400580b700fa 0x13d43a2407d854e 0x13cc3c942098e9a 0x11541d38ada8547)) (q (w 0x5f455d433d88a2 0x87410c80771562 0x1ffc01984508433 0x5dc11282190ada) (w 0x944142831f063a 0x2b62019c2bf054e 0x866228833d0546 0x1e7456c80410c99))) (q (q (w 0x5a437a87230d3e 0xa8c4f38a7c86bb 0x10ac1b4821906ba 0x24579812f0896) (w 0x105419983370066 0xfe41fe83d3078a 0x1c018820910ee 0x90c0d384c7036e)) (q (w 0x2b3400f802d042a 0xc601180e902d2 0x964205815500c5 0x6d403e81a30066) (w 0xa9c1558251034e 0xb401182151512 0xce0748169003e 0x1e6c325843f0081)))) (q (q (q (w 0x13cc39086f30d36 0x2b62020c16906ba 0x10457482190816 0xcc15f85f515e6) (w 0x8c00f80e902d2 0x5dc34280628067 0x1c1368285063e 0xa9c1558251036e)) (q (w 0x2b6203ec21502d2 0x1e3a0aac4510d0a 0x269c0888ad90b02 0x2b4c56a840b0f52) (w 0x17d4579804102aa 0xc4019807d057e 0x5a4074802d0046 0x26f43ad4023803e))) (q (q (w 0x1e74217843515b2 0xc6342853e805b 0x66c4934033803e 0x8c16180310083) (w 0x130c0184023803e 0xe120aac01f00fb 0x1c9c104c077074e 0x95c4ff42438e92)) (q (w 0x9b650f892084b3 0x156c4f9435d941e 0x1f8c12c835d054a 0x151410c42a5842a) (w 0x17d417f8af305c2 0x37c15282bf0542 0x2b34062824301c2 0x8c263815502d2))))))) (q (q (q (q (q (q (w 0x1f8c1ae4243803e 0x74424542a5854e 0x78c33b83490d66 0xb841718261053e) (w 0x2b7c03b815d021e 0x2bcc10c85c70aa2 0xafc53285f505fe 0x131c22d8243054a)) (q (w 0x5a4566801f0046 0x26fc0cb41d182aa 0x86612b885305fa 0xca121c2a30f29) (w 0x13cc3ca403383a2 0x2b7c2a885ec83a3 0x90e121833d0b8e 0xe0a14fc4fb0f09))) (q (q (w 0x91c12182a38602 0x6740cc8a35018a 0xcc03e80310586 0xce00f81690046) (w 0x20342d181010855 0x10d456c854d1352 0xb4c240815f085e 0x4061d3807715aa)) (q (w 0x26a401e83bd0ced 0x2ba421f84350006 0x21042a885bd02ba 0xfe41a0839d0b4e) (w 0x31406380c907ee 0x220c03b83a70202 0x1c8c34f8795159e 0x5a40748ad50806)))) (q (q (q (w 0x102c1fe802305a6 0x7c01881550066 0x21ac45f864c8007 0x24508401f8dea) (w 0xeec2444023801a 0x4061b589e68067 0x5561fb8a2d07f5 0x28ea121c9ed0afd)) (q (w 0xc152c6710986 0xe0e279866e86bb 0x1fac0d282290ae9 0x12cc52c88730fd2) (w 0x13d427989e10cd6 0x174442b85ff0ce2 0x11542de85c10b7e 0x19441ae866d074e))) (q (q (w 0x197432b86730cca 0xb0c4ef41a58006 0x21ca114c7db120e 0xc6c11289770f8e) (w 0x146a1aec9df1332 0x17f448e83858a12 0xeac2be857910ae 0x84418d825105ce)) (q (w 0x19ac259835d048e 0x19b41d38673098e 0x19a425786710452 0xc32b867109ea) (w 0xb0c57989988453 0xe0c0018229057e 0x6940b08acb0ce2 0x696001865d01d2))))) (q (q (q (q (w 0xc0d2840b0ce1 0xa9c0568940834b 0x289451c82e105be 0xc0d28a3d04c6) (w 0xfac255882c8453 0x13cc3378a5b140a 0xb0c15f8999098e 0xc11481a50ce2)) (q (w 0x243c0618a0486bb 0xbfc1ae84f30cde 0xafc16189990ce2 0xe0d280030452) (w 0x69653383091521 0x2634324824310b9 0x1e5c378878d034a 0x299c18480108453))) (q (q (w 0xa9c2a888aa8487 0xfc22882510b8e 0x1dc41218647087e 0x1bbc3c8871d0d26) (w 0x189c1838aca86bb 0x17240bb860a8707 0xc7c18e824d0c5a 0xb6a1e9c4c70c56)) (q (w 0x10d408e84510f76 0x1dc1d383e88807 0x130c316861d09d6 0xf4c17384030c42) (w 0x185c319862b03b6 0x100a1e9c4c70006 0x2bdc33e86a303b6 0xfa61738a670612)))) (q (q (q (w 0x280c12883ab0225 0x171c2a88533022a 0xb9c1f4885b08a2 0x131c1e98a1d06ba) (w 0x11cc50a884c8227 0xde41848a0d0be2 0xcc580411594ce 0x2c1455484f7018a)) (q (w 0xcf42e385510a66 0x44c2618229022a 0x131c1e98a1d06ba 0x3041c140338182) (w 0x58418f8323040e 0x181c0ef88728227 0x1a8c0ed893b0bd6 0x299c12181a50cfa))) (q (q (w 0xc8c103822505ce 0x2bba08ac161063e 0x696186864d1502 0x584191824d0229) (w 0x81c08981a5048e 0x5840b2831f0646 0xce26380030066 0x1e543c785c90c99)) (q (w 0x45646a864c8227 0x299c2d883090be9 0x5dc4ae8626834b 0x18ac2e4860b095e) (w 0x77e30b86330c5a 0x69c15380c50999 0x90418682d7050a 0x5e418f8323044a)))))) (q (q (q (q (q (w 0xc26181df034a 0x8a60198041098e 0x69411481650229 0xc26384c303be) (w 0x2aa019c0330082 0x280c1fb810907b2 0x3040ef40ab81ba 0x30600184c3098e)) (q (w 0x12cc303850b0a35 0x2a444fc81db1276 0x91c008867d0d46 0x16c419182e7044a) (w 0x456257817914ce 0x44e3ce81130de9 0x18fc3a785c90dc9 0x44c1ff87470e92))) (q (q (w 0x3040bc81150156 0x131c261803307fa 0x2ae27a86288067 0x30601980030c62) (w 0xc8c12389d511b1 0x8540bc84af14ce 0x91c13a830c8227 0x44c18f8323111e)) (q (w 0x30410a803302f2 0x17c2019c0330062 0x280c54082ab035e 0x199c257882d01ba) (w 0x30601980030c1a 0x14cc1d589cf1059 0x130c33685d30c0e 0x30431a843f05ea)))) (q (q (q (w 0xc30684c70cd6 0x28f401986570ce6 0xce0198a370066 0xb0c15f8af30c4d) (w 0x3060018033058a 0x1ffc2fe859b08a1 0x10fc42e857f0af2 0x1174055411385ea)) (q (w 0x18ac279862f13a6 0xfc08882510226 0x18c40608ac90c16 0x186c30686170c66) (w 0xafc16286250c1e 0x18c2019c0030066 0x296c006403f8006 0x17dc3bf85bb04b2))) (q (q (w 0x30635c8a25035e 0x44e501826d1469 0xb143bf8a8901ba 0xb1442a80c10066) (w 0x30610a8033007e 0x98c4918a0315cd 0xfc0608031058a 0xdca01fc033042a)) (q (w 0x13cc27b862f13ba 0xc01f8033042a 0x306001803f0156 0xcc10a84f706e5) (w 0x1a7406082c3007e 0x150a060c003007e 0x1a40da8889004e 0x48456386270c22))))) (q (q (q (q (w 0xb8412c8211024a 0xc040b082630bee 0x304055869d1592 0xfc0198003042a) (w 0x96424289d28157 0x30626382630d72 0x2a243bd8ab50225 0x30446584f309ee)) (q (w 0x2ac2618215058a 0x2832089c033007e 0x27fc0c189d314b6 0x98c2fb86b90422) (w 0x78c092888c822b 0x165406e8a35034b 0x21542798a890ef6 0x71446941df858a))) (q (q (w 0x2ac1628113042a 0x5e446242298066 0x44c11480308487 0x8a63f9821a8227) (w 0x9b618081750635 0x22f213ac2ff15e9 0x71406181c90492 0x86408a89d31246)) (q (w 0x1ae451288550306 0x4560b082c504c6 0x2354162891703bd 0x85401f811502ca) (w 0xc401980ab0226 0x8540558113022a 0x245c10c403f8066 0x91c50f899911b2)))) (q (q (q (w 0x9d451c88550636 0x1834162866702f2 0x8540018033007e 0xce2e987588007) (w 0x11c425e838f1025 0x2ae27a86ec807f 0x4d4161819500c9 0x44e237835a80cb)) (q (w 0x45a08ac30304b9 0x1dbc4ca405f80be 0x60e05789fc826b 0xaa20e2c2571249) (w 0x60427441c988ce 0x62e0c5818c8303 0xf3a0c0c46b0301 0xac4b5418d82de))) (q (q (w 0x12a406141df91fe 0x92612389d88433 0x272212bc0030aed 0x1394214842504ca) (w 0x9d61838a4884bb 0x270a154c30713f1 0xc7a16bc1350966 0x8f400c42ff857e)) (q (w 0xcf60bb8644861b 0x621adc43508a1 0x1e2a12bc25714d6 0xb5c008435d89ea) (w 0x89411c8235060e 0xaa216bc323063e 0xc8c18f8239046a 0x1d8427a8768846b)))))))) (q (q (q (q (q (q (q (w 0x23d211cc0190006 0x214c4e942a98682 0x281413186b90442 0x8e426480c30062) (w 0x124c248881a86e7 0x1d5421a876086f3 0x174c28d84e7142a 0x64446087608707)) (q (w 0x125428d851905e6 0x1c6c3478509092e 0x6463f484f50eda 0x1d541c7c4e71429) (w 0xbd44a184390a36 0xf4e0ed893a879f 0xc1c09a83d98032 0x19140bb831f05ce))) (q (q (w 0x64426985eb079e 0x89425984f50dda 0xbd41e9830c8323 0xb9c1ec430d844a) (w 0x19140bb831f05ae 0x181c3018857061a 0x1bb406182250322 0xe0a0c8c4f50f06)) (q (w 0x5e43d342d78966 0x5843228761131e 0xb5c30287ff02ee 0x644191831d05ce) (w 0x95c27a878b0f06 0x64601883730186 0x64416bc4f50f09 0x6400187608323)))) (q (q (q (w 0x64415f84f5026a 0xf3c3fe898e826b 0x1d843d3833d061b 0x13d4376816109ea) (w 0x5b4186431d8966 0x191431487610f4e 0xc741908a4d0612 0x1e2c37687830966)) (q (w 0x30c12b813509ea 0xb1415f803106e6 0x4d616b81910586 0x250c28d838f1425) (w 0x27e20c8c64d05ea 0xc3615f82c315e6 0x1da40b08ad915d1 0x18e0318768863b))) (q (q (w 0x7a18ec1790639 0xc741918671047a 0x181c299864d05ea 0x12cc0c886050ffe) (w 0x1e7437a87950f1e 0x5b4574401f84ae 0x1da4318864d15b2 0x18143ff801f058a)) (q (w 0x12cc37a82570322 0x7e3ce87950f1e 0x17642f583ad14b1 0xb9c112801907a6) (w 0x5dc18f8323046a 0x1e743ca84b30dea 0x1e243c7801f061a 0xdcc0618031026a))))) (q (q (q (q (w 0x4d627a8760803f 0x7c26480190006 0x6400187688323 0x7c0c884c9046b) (w 0x6400188fc803f 0x1020c8c01f0996 0x296c03240418586 0x38406f89d3141a)) (q (w 0xfac10882590182 0x19626382630996 0xda4060c3bb0849 0x16043e0842f10b6) (w 0x1d8c17a81110966 0xc32186e90cc6 0x64426380650032 0xc3b28257003e))) (q (q (w 0x64001876b0032 0x137c24183fa80cb 0x64651089eb0542 0x19600f84cb00c9) (w 0x64626383bb0321 0x640018af31491 0x5dc18f82bf0586 0x192108c0650602)) (q (w 0xbfc4cc417782ee 0xc1c3dc423d93be 0xafc5244259863e 0x5dc020800304b2) (w 0x2bcc1088019003e 0x9d418f404180ca 0x21942b4425995e6 0x1dc08e836b0f82)))) (q (q (q (w 0x4434186890966 0x64433e8a910d46 0x2bcc11e8259057e 0x5dc02084c70492) (w 0x95c10880190006 0x7c2658065003e 0x4600f84cb046a 0x97400fc6011165)) (q (w 0x40d440418776 0x5fc2a985710abe 0x119423484a28003 0x7e413981b90002) (w 0x1f9416e82db043e 0x15ec436856b03b6 0x608e85490a9a 0x131400884c30471))) (q (q (w 0x41c040118022 0x984518400180ee 0x5de1328a3080cb 0x37c27183dd02a9) (w 0x5561df892904ca 0x19620bfc4f50b25 0x179a0c8cabf02e2 0x28144e986b90442)) (q (w 0x6e61318461134a 0x71606181c513a5 0x2222108c263117a 0x2202110c26310fe) (w 0x28da11ac26101be 0x11442e3855102b6 0x43c09681250c9e 0x1e9a0bfc17f0422)))))) (q (q (q (q (q (w 0x3140bf823989ea 0x6440dc81551102 0x1f54008803104c6 0x1cc43ff89e482ab) (w 0x18a417785a90b16 0x13d43c587050f0a 0x6440aa801102b2 0x19da0aac2390022)) (q (w 0x2814401417f81ba 0x3743ea42398312 0x55401881b90442 0x1d541dd89708373) (w 0x13d406e878b106e 0x2a5c11787d302b2 0x5ac51d423d8022 0x4454b823d0493))) (q (q (w 0x5540dc80310032 0x1d541dd89ac847b 0x13d428680dd086a 0xd7405582ef0fa6) (w 0xc411e8a970492 0xb5c00881550372 0x1d5421a880a8157 0x13d4289850b05de)) (q (w 0x2a5c124835d02b2 0x45c06e83f70776 0xc405583fd07fe 0x2ae00881550372) (w 0x1f220aac4350ba5 0x24cc26b41b98b1a 0x171c28881b8847b 0x6e61178455047a)))) (q (q (q (w 0x135c124c52f0f91 0x95e117850f0a26 0x96605d81730209 0x184212eca990cb1) (w 0x5cc0a6417f82fe 0x65c07482d084e7 0x5fe0bf88030326 0x18d213aca9b0dfd)) (q (w 0x97612e816f02d6 0xa8637d816b0cb9 0xafe382816b0cd1 0xb0e33f816b0b05) (w 0x1c1c37f89fb0df5 0xbfe1088030858b 0xbfc2dd82350fa9 0x1ffc0168476861b))) (q (q (w 0x242c189858b0f1e 0x8bc3be87230f3a 0x1bd43ca86bd005b 0x2ac008870d061a) (w 0x37c1328880861b 0xc342dd87d50062 0x222c018430d8156 0x3a18ec30d03d2)) (q (w 0x222443081e10356 0xc406f80651262 0x1dfc18e85bb0faa 0xde2032c30d0156) (w 0xc5c26b82eb05d2 0x203c482897083c3 0x270435a85bd018a 0x7b43c7431d874e))))) (q (q (q (q (w 0x107c1b4836b00ba 0x203c4b880610762 0x115445b85bd018a 0x215c0f041ed8e72) (w 0x7862a385850a9a 0xcf6204894d1451 0x5cc1fc87f10125 0x18419e863101ba)) (q (w 0x151c2c281e1044a 0x1e243be87230d3e 0x7861fe8739074e 0x16bc29580c70819) (w 0xd2c1a685570b32 0x1f5c062807507f2 0x7b41fe81e10f5a 0x1c343be87230d3e))) (q (q (w 0x1e24280803d0022 0x19342188433074e 0x1ce408e831d086e 0x1bd43ea830d0ce2) (w 0x2ac3ad879500ca 0x13ba01ec30d00f2 0x1961448a151126 0xf443883750186)) (q (w 0x244201ec7d50062 0x3fc16841e184ca 0xab405c81ab051a 0x9941df81771252) (w 0x16ec3ea803101be 0x2ac008830d007a 0x5de18e8738807b 0x19343ad84370faa)))) (q (q (q (w 0x1e54092812d0ce2 0x6ae01e810f0156 0x1f543ad81770ce1 0x2ac3ca803d021e) (w 0x7b62ef839882ef 0x1d6c0bb84350f39 0x10401841778156 0xb43ca42d18186)) (q (w 0xb426486bc805b 0x1f540bb812705a2 0x2ac38681ab0dea 0x1f52016c03d0022) (w 0x16ec05a80ad12e2 0xb6055803d005a 0xb401ec16b0ce1 0xb600880ab0e1a))) (q (q (w 0x5fa055c4f50ea9 0x7ac0e24177846a 0x1f520d5c26305ca 0x4401881ab02ee) (w 0xbbc286417785fe 0x1e2c11ac435038b 0x440ac84f50e0a 0x274a0bbc17705a3)) (q (w 0xbfe0c48197030e 0x237a0bbc1770155 0x84411c40b7816e 0x10a41dd87d48423) (w 0x2972186c1770062 0x84417083c10b8a 0x7143c5431d84c6 0x5640e2c4f50e0a))))))) (q (q (q (q (q (q (w 0xc34217831d067b 0x5de0bb80310022 0xc36387843f0c75 0xf0c0bf80570b95) (w 0x227445883d7016a 0xc40bb801104c6 0xb44055431d8186 0x2a2c3aa42d1863a)) (q (w 0x139218ec4f5067a 0x10219ec0b3016a 0x25cc44e8187024e 0xb4419e87d50776) (w 0x1060bb80310186 0x10602084c10059 0xafa0bbc3db119d 0x10400882d189ea))) (q (q (w 0x199c0b587028083 0x15ec1778118869b 0xde606f8a4e86e7 0x15fc18a86a105b1) (w 0x281451243838b16 0x77e00381de871f 0x10921d6c1e905c9 0x12ac3de43cf86e2)) (q (w 0x22821e9c45b0312 0xee445043cf879e 0x25e440e43b98672 0x7b60f689ca87b3) (w 0x1d5a15ac2b50d85 0x6f42aa40338066 0x9ec0fa846b0b56 0x14741e483b31216)))) (q (q (q (w 0x9c1fc43dd862a 0x47420d43e98056 0x1ce427a873087d7 0x1b54281878287ff) (w 0x1b2c28187548807 0x1b5427c878e881b 0xa86150872a8837 0x10de3b1816b0e0d)) (q (w 0x7b221cc16b0dfd 0x27c2b841ed823a 0x6f411882710536 0x242c18a87ab05b2) (w 0x181c2c685510a66 0x1bec08e82ef151a 0x197439687350e52 0x23a440b85d28463))) (q (q (w 0x1d8c523866305de 0xa6e38087650ea2 0x19aa21cc4390cc1 0x174c561443f886e) (w 0x115a225c80f0bfa 0x115e41b8709074e 0x1dd41e484b709d9 0x148428f81bd0d2e)) (q (w 0xbbc13d88e10ba6 0x174c25982d484f7 0x106422b827b0e12 0x171c2c689cb06d6) (w 0x17fc2de85d1101e 0xca13dc4510b7e 0x1812019c6ff05de 0xcc1d3832f865e))))) (q (q (q (q (w 0xa8411843c98eb2 0x8d432c42318e76 0x203c1b5827b11d2 0xf7213dc4510b7a) (w 0xfac17782db0142 0x1a4c383811d0f56 0x203c2ff827b0cd6 0x16fc2c685510a66)) (q (w 0x9ee22885c70b7a 0x19b41d3832f0ba5 0x2432197c2ef02d6 0xcbc3848659074e) (w 0xf2413d843f06d6 0xdac16a89ca84f7 0x63a16ac5d1101e 0xcd4222418f846a))) (q (q (w 0x1a6420c42358666 0xdac0ed83ab094e 0xcbe2e8880f0af2 0x1f5a19ac5030f15) (w 0x16e42db8551042e 0x28a10bc11d07d6 0x16142dc88e10a66 0x140c11582270832)) (q (w 0x63c1b581db065e 0x196c32e866b0cd2 0xec410b86630cca 0x130c26288cf0032) (w 0x8d426784db085e 0x14343ad40a385de 0x10bc17780a30ea2 0x63e26280188147)))) (q (q (q (w 0x272c2dc85510702 0x1bec32c8707023a 0x28e21780a30dfe 0x4741b581db0839) (w 0x131400c8a37086e 0xa8421782ef0986 0x11f41cf42178146 0x1c1400c89910baa)) (q (w 0x16d42d184c3098a 0x1c1c08e836b1396 0xa8421782170cb2 0x10e43a842178146) (w 0x13040518217065f 0x85e2638a948147 0x7a1c0c0770031 0x443f0401f88b2))) (q (q (w 0x28c1d5c4c3073f 0x1e2c27a879c8147 0x13d4261878a87bb 0x131c1ae441d8f3a) (w 0x28e051841c86bb 0xe62118c4db0461 0x17f41fa88410682 0xe9c29a85d30762)) (q (w 0x107641f8ac30836 0x20c420d844b0571 0x12cc1d388e28573 0x10de335866d0ce2) (w 0x5ac28685bf151d 0xa6c13d843706e6 0x136c1f282ef0462 0x238c13d4437885e)))))) (q (q (q (q (q (w 0x1c3438383a70966 0x10dc37d87010e12 0x10de26d842f07ca 0x180c42b850f1239) (w 0xcc3ad87570792 0x10dc3a887290eb2 0x208a019c0a3085e 0x1a7c0e443c98022)) (q (w 0x21cc1aa81c10a2a 0x17842fe844f09a2 0x11d425982d50b7a 0x106c17882f3074e) (w 0x107441f87e11586 0x28c21783c90022 0x4453f41c18066 0xc72019c0330382))) (q (q (w 0xb4c27a8761057e 0x5ac2df89c08383 0x1e54386867106e6 0x131c0e087690e72) (w 0x70601980a3085e 0x704178c4c7073d 0x131c05541c18066 0xce01981c10eb6)) (q (w 0x7062e988171395 0x152408cc57b0231 0x5a4065848085e7 0x10764db866c863b) (w 0x23a221bc4c90031 0x2ab2225c16b11b6 0xd0431983f901ba 0x270433981ed02d2)))) (q (q (q (w 0x1e441b589010b7a 0x10bc3b584c7074e 0x1cec05187970eba 0xce01983dd0066) (w 0x131c21784c30461 0x130c13d829a8147 0x136c21783e50146 0x28e01984c707fa)) (q (w 0x2322118c279107d 0x1da4338837302d6 0x2ac3ad42798e1a 0x4d416881c484f7) (w 0x9ec1fe842f04f2 0x20fa051c0a30066 0xf2405141c58022 0xa6e1d580a284f3))) (q (q (w 0x12cc1d382d511c9 0xa6c561841b0572 0x28c0e2801104f2 0x29fc217803307fa) (w 0x1d6213cc0a30022 0x9e214dc729074e 0xfca051c0a305e2 0x22b4474427986d6)) (q (w 0x1e441b5867302d6 0x1c3c3b5875d0e76 0xff4217879d06ba 0x2ab2019c0a30066) (w 0xcc05182b98022 0x28e1a387d08067 0x20fc1b589131381 0x198a168cac30836))))) (q (q (q (w 0x974380864302c6 0x97616b879482c7 0xb5605d80d7020d 0xb5e32e83a70cd9) (w 0x13621aec7410efd 0x1c221b9c49d11e2 0x98c2ed43ab8f9e 0xcd436e43c99162)) (q (w 0x115e52f89b8866b 0x1aca22dc3cd1271 0x5ac32b446581b6 0x11be1b5841a88d7) (w 0x7c223bc7e70bf1 0x224223ec06100d2 0x12261fb83f90762 0x12460da80e11111))) (q (q (w 0x246c02b81210309 0x73c04644939446 0x124c173850c892b 0x1b9c3ad8a7f0922) (w 0x1b7c23586e8892f 0x12760b5883088d7 0x132251c83f107a 0x130c3f041cf839e)) (q (w 0xe3c092817e894f 0x111c0ac84a70356 0x180401988b3077e 0x1f820bfc4c30186) (w 0x5fc0ac81ab8792 0x130c06186010066 0x2ff 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,18943669410329915909079727572120764447),(1,106115153797167),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,1581239),(11,411078048925814595148352666896638757109794),(12,1425454),(15,133605495554147),(17,1026919682631073959),(22,1080990366688133217),(23,118761685926023),(24,1982694),(25,1094496220117393467),(29,8523418197380820164758),(30,65977207758881),(31,1080994218401595534),(32,1035928528602734689),(34,747805852612901954708832616486),(38,792727553399939208),(45,1094495120404078731),(47,117660227706966),(49,6862891422935876370463),(50,1094498968963571866),(62,1982705),(81,8412683683695116361863),(82,282280555275775397087943393298),(84,8117414157133615882380),(85,126458467917914),(91,116010826260627),(96,1094495670428688586),(97,15705358563),(102,86441406191725022686732313),(105,118477903405421912725274630),(114,8412584596254762442891),(128,2292177233700854658721241505202207),(137,1094502817254269082),(138,102816485187731),(139,117660630597718),(140,1032515439619671655611281924127),(143,14206428078128464511811598),(151,102265051635847),(152,68916815340722098231640220),(153,119859250954395),(154,15436030048),(156,1445740694684819470),(157,1982551),(170,114852565058373787260248124),(172,15436562490),(177,12886179873),(184,83569393803297),(187,8486497687635838517448),(191,73451135926196073838338240),(192,37783396502000237560561704),(193,103366643605651),(194,94018043199622),(195,98416089710726),(196,124804368777350),(197,299613830707999702000601530415),(198,4612122915974116999197),(199,1974318),(200,105563317608481),(201,92918531571846),(202,95117554827398),(203,99515601338502),(210,869297544030822539),(212,10847144912192706764806),(213,8966153571996179849390),(214,100616656593031),(219,1035923583082487942),(220,299615645240530850851462701088),(224,309519165923766794971609792538),(226,1581152),(228,297137347494716228791800496162),(231,6826088034826538188939),(232,16107069552),(235,2170465435547780508135207559380998),(239,8929206034601757237383),(240,1094498968963309715),(243,119310770569368),(246,264946977058590268120166260767),(248,1053937981860438154),(249,1053944578930204810),(251,16616688737389691836617105506075492358),(253,212523165492200682788326650029407069528578917757329434),(255,119854821285981),(260,279803768576604364068803043350),(264,73450729886136374725329030),(267,15772155968),(268,15906685155),(272,73450729886136376067539078),(276,14508844018487257410519054),(280,100059920646177),(281,123616834470152191827386402),(282,14832845001),(284,8965959893568273334406),(286,34155991763778153507848224),(289,106115221495961),(292,13614206068893428342816),(297,11585073225236054728730),(298,11289920813158069854226),(299,36574175408367542557073440),(300,6789108968389319221384),(302,16108011632),(308,73450582456316567458594962),(309,8929070911221921120426),(310,7121285486749087408281),(311,1089973376620322962),(313,6936682921528952782988),(314,8043645193034236928064),(316,109412398870107956041179215),(317,15436824666),(319,517249969341432039186687935647780430217282),(320,128150416794022560659816468),(324,1094498968963571893),(327,16443408569),(328,121508719665298),(332,23878388113937700028153887),(333,1080983763846643793),(334,6510814431904284138174343830298638),(335,131956831314032),(336,12885540897),(337,869297544769175709),(338,1974302),(340,118761684787223),(346,864791194214334521),(348,1581180),(350,36269877760486248263516184),(351,1035933474257379361),(353,7084207325725359611937),(354,104580717454782197068726298),(360,4868357726104713638563379463970848),(362,65289927079803932852248712),(363,131947905556510),(366,94904624852840169098043423),(376,1925313),(377,710651029405472784137509625887),(379,123617277192009961460531234),(383,133600461799558),(390,864776896872423488),(393,20771479611373918284407259527203119136),(398,279803768724178321057532600345),(407,119859653066785),(408,19940732384038548716911702532657004598),(410,15436529788),(414,133605830647955),(417,2069018727022511956627962493747206),(422,125906967076897),(429,12987070831177367224352),(430,1884389),(433,1094495120404390089),(438,132506453704913),(439,2434136767347830231678982132613144),(441,72846488431842885293801648),(444,73450656243292862095245459),(448,95662813470735),(449,1059731987518848873676346228762),(450,14020088512500382638140),(452,1026942225639629000),(455,1094498966815826055),(460,12322906976431257542726),(463,1884353),(468,111234162421339913628229664),(469,8855301932278463569979),(470,842270998598467723),(473,12470512451469814947858),(475,118211795427475),(476,1094503367077224661),(484,73450730061792705326276782),(486,846779546028187787),(487,1053963273782313099),(488,117570471175457090184601610),(489,70730536237648054674604166),(491,133605831123122),(492,601708682971479263127449272524),(494,1884284),(497,73752592532275843088703636),(500,118761685377159),(501,12765561280206010277919),(502,37782510941182860168790047),(503,869297544769151130),(504,972895730301067417),(505,13356005721448725102666),(511,1884238),(513,128658296979562),(518,126458468417626),(525,15704965226),(526,1080992561818869790),(539,1925166),(540,981890278393331745),(541,7084391996402779259034),(543,128655746220065),(547,14832844956),(548,279807093454708262015361998880),(549,240188176272882659873069162527),(550,123315045737123898500644930),(555,7969961829223347151000),(557,73449180359629785277874310),(559,16443654361),(560,1859759),(562,1040450275608043655),(565,105565598990369),(567,1053942374470377547),(568,131957302050988),(571,73450877460084016599351430),(574,1053937981793214605),(576,279803768724178316658479456278),(580,534855082268526168386226962446),(584,8966158069546815512711),(585,8965964399369407144070),(586,6826088033726422433932),(587,2709854998754329650791527420589028356261363744),(588,13282196222757367775272),(589,131957033582792),(590,100062068219937),(591,131957033337000),(593,12886392865),(594,68172875292687),(595,1974454),(597,1022435325195247754),(599,106115221528733),(604,10552096082356328456218),(605,13429788191944845393964),(607,837771247731761298),(631,16443408564),(632,1053944579265749130),(643,14905509706191610757174),(646,37783396411922745173442592),(650,7708187196958688130282974519984208),(651,1020099166546597742856454406176),(656,14020088509750865256508),(657,37783101309053563100954672),(658,14499438098204019736582),(659,14315123789751604543522),(660,14942159955973048975366),(661,15089733908562725388294),(662,15089887040847405711394),(663,3023169),(664,3514655),(665,3547451),(666,309519165923766794971811274812),(668,37783396411922195417628704),(669,3449113),(670,3547417),(672,3416349),(675,3383583),(679,37783211944482009621430304),(680,3547423),(682,14794739135668052885538),(684,14757935753601934344246),(686,3186983),(688,14362140702),(689,3350823),(690,3186987),(691,195614173281016867888986054670),(692,32644945066125572801159182),(693,3481903),(695,3547439),(696,282280554095039643588122443794),(699,1753184),(700,3383611),(701,3416379),(707,100059182391311),(708,6936696433977169445003),(710,3547457),(711,14942313105852063088706),(712,1089998668676251814),(715,1080944184179867760),(716,15052993570294320398402),(718,100065759207481),(719,3023183),(721,3481935),(722,3514703),(724,11806461196059701379097),(728,869298094524833945),(729,264946977058585738679398121486),(731,3514715),(733,80273610948728),(737,13577348635934797078569),(738,16443482301),(743,8966135553199758000274),(744,3383659),(753,1418702609883955260),(754,3481963),(756,1094495120471548054),(758,10551893420373096783894),(759,8966176086144348250251),(760,1026919683100868776),(761,8633923006042299809964),(764,8633918497494601515146),(765,101167351906343),(767,3416445),(768,133605831188693),(772,11585037196439035699226),(777,16443408573),(809,1508723469435748366),(826,68915893012521213693763723),(827,824241204979908742),(829,819735405792378934),(830,837768498281513018),(835,963869287847886934),(836,981883686357368922),(837,80273610948704),(838,7822338331537795268742),(840,23879015370781403396653070),(849,98967590600828),(853,2974031),(854,1876083),(856,1026942225773822109),(857,1040450275608019079),(858,29319845686869884500394006),(859,1026919682631098536),(860,1094477526137757862),(863,1085492866602918065),(868,14362787894),(894,14362869824),(960,14362820666),(975,12322934001327489499206),(976,125359158403281),(977,2629919),(978,1445673074652561430),(981,10551947470165694996502),(983,19647110820264355939139598),(985,1026940026482163865),(986,3383599),(987,1589788262728417302),(991,1026940026280878283),(992,32644945066126123295170586),(993,584376615431939793531317059724),(994,12987052816778052313120),(996,11806425149669892284448),(997,8855419025868775497821),(998,111225344855148633803726895),(1002,1884374),(1003,10551947470165694996494),(1004,86441775180659589822799886),(1006,1491031),(1007,1753270),(1008,1884342),(1011,1094477525801844870),(1014,118211527385238),(1018,10551974489564368805902),(1019,1040449725516660871),(1020,19647258443765338347929626),(1021,19647258394216945615552526),(1023,3514721),(1026,24181431311148993462222862),(1027,1364634672860545038),(1028,1292586425543950368),(1030,707150362641645626),(1031,3383643),(1032,29319845736440270149992480),(1034,1292566082363932698),(1036,80273610948732),(1038,1094495120471548102),(1039,119853277749278),(1040,1753212),(1041,1491022),(1042,963870386218524806),(1043,1040432131183337622),(1044,14315123807345938333762),(1045,712734),(1046,1753118),(1047,450590),(1048,1490974),(1049,133606032556210),(1050,103366643826827),(1053,16241918016),(1054,12886392896),(1055,1491040),(1056,3383631),(1057,2892111),(1058,29319698112943135964528654),(1059,3416411),(1060,2744607),(1061,37783396411907901430693917),(1063,85766269542459),(1064,23878056036510077672480790),(1067,3481969),(1071,65289669010057027776749704),(1072,102816753819802),(1073,19647258443769736931311642),(1075,2028404384168011861222355525255174),(1076,83567246254135),(1077,1053944579064004651),(1080,1094495120404332698),(1082,7084252354570109820987),(1083,118211594215559),(1084,1026942225639637192),(1085,105565532823704),(1086,68916926151810173283926151),(1090,58337054090517623562469515),(1091,7121289989249471611032),(1092,1094477526070509718),(1093,1094477526070542490),(1098,118211594494102),(1099,995408229403050120),(1100,1292586425544015904),(1101,120410617782426),(1102,1094498968359362743),(1104,1053963273782313164),(1105,11806479192865420607517),(1106,32342344752912628957028366),(1107,1292586425275514912),(1108,29319698112917294823981070),(1112,1099011914909311159),(1113,133605831114962),(1114,29319698112943136233275424),(1115,29319698112917294823981078),(1116,13577312604388730871887),(1117,7453250304037310546059),(1118,8966176068551893532811),(1120,122408351372412926619615298),(1123,7674768884197953224840),(1125,869297544769020057),(1126,6789122479188201341063),(1128,98967590600759),(1136,11806479192865622130720),(1141,7933054830278254051511),(1145,1292568831210225696),(1147,13577366650333239771216),(1149,34155991687204313848217632),(1151,118211594018951),(1153,1040449725516931207),(1156,1094495670428213395),(1157,11806479192865622065184),(1159,8966176069101918019757),(1162,118211594469399),(1164,8412701700842472407194),(1165,1094478076094898330),(1166,111225787599529900205940815),(1167,6494033124652764741768),(1169,73450729886136926427529384),(1173,1094495119531794579),(1174,128107669012692),(1175,851282596369686674),(1178,34156139369260888915304480),(1179,1089990971155439762),(1182,106115422855328),(1183,116009685147786),(1186,1753166),(1187,4464548965583463874585),(1188,11806479192865420779552),(1189,117269494144196338226946082),(1191,122105197422654854925770786),(1192,819754099772031030),(1193,133605831155925),(1194,34155733468823776722681870),(1195,100059182276633),(1196,869298094323531929),(1197,1094478076094660755),(1199,7121294492848293650486),(1200,1080963972637270070),(1201,601707171482019217629267410998),(1202,1855536378965327904),(1203,869296444452053046),(1204,69823878784448976383066262),(1207,118210788769881),(1208,1035946125889290374),(1209,1094498968963571890),(1210,1040432681274695830),(1214,131956832125040),(1215,15436529742),(1216,15436529760),(1217,131956831862896),(1218,7674768869354546372744),(1219,15436791990),(1220,963823652342865945),(1221,102265051004955),(1222,1080966175620202523),(1223,12987070831177165439005),(1224,105557411618831),(1225,12215091228),(1227,1562793056464879630),(1229,864790096045736000),(1230,133605830893746),(1231,102816753819818),(1232,995415378779332754),(1233,833262149740863630),(1239,12322906976431257542670),(1240,8966153565944704819334),(1241,968374537145409671),(1242,1974499),(1244,7969961829223346929810),(1245,990912328102027403),(1248,12987016787981905813536),(1250,7969898751338826875028),(1251,7969898769480768733332),(1252,914332989407846546),(1254,990912328639144093),(1256,1094498966547349654),(1257,133605830852786),(1259,1053910488633172043),(1261,12322780866295170981919),(1263,869298643206905886),(1265,869294795721678902),(1266,12987016787981637378080),(1267,279803768576604378913216659487),(1268,73146875099735434166681735),(1272,309519165923789313519502458912),(1274,1099011915244781735),(1276,98967590600824),(1277,12765628834200420999194),(1281,968375087236792473),(1282,1094498966815842487),(1285,8965959893569615552647),(1286,124806650757288),(1290,1099011914909573335),(1291,1094495120471548039),(1292,1012654900665982928595003260938),(1293,990912328102273181),(1297,1094478076094898346),(1298,1094477526137757831),(1301,8412710711340798935190),(1305,1040432681274720431),(1307,1884190),(1311,8117414164280642871450),(1315,119853948862539),(1316,98967590600800),(1317,14630674522),(1318,1035926881885814886),(1319,8966144560948835467414),(1320,6442835983),(1321,11806425149670160719904),(1323,8855301948225745174700),(1328,124806113878154),(1329,117660629778465),(1332,1292559484488859662),(1336,8707655931444491026493),(1337,39216688545572550453213186462837874828),(1338,66196547657538609962229900),(1339,55617266144289887205113992),(1340,65975060242491),(1341,42885316059195),(1343,14631223386),(1344,1094492919233421465),(1345,102266796187706),(1346,7674566196924746129544),(1347,942176),(1348,1982678),(1350,14020606488578863251516),(1353,4462605538907061055616509398958228),(1354,15436611648),(1358,1026919682966642856),(1359,15436529779),(1360,10551803340134145040398),(1361,1491059),(1362,106115288629401),(1365,8855491099955487432747),(1366,1491068),(1371,12483739706),(1372,106115288670361),(1375,864774697848676383),(1377,16107618416),(1378,126456052252696),(1384,981886981401468955),(1385,837753100084912186),(1388,85769960824925),(1391,1982542),(1396,12987588775371487281184),(1397,126458468679770),(1398,16107880560),(1404,132504104698013),(1411,133605831155922)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570493,get4 s2570493 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570493 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a0a254c3b11021 0x131400c86e90006 0xcc37a803302fe 0xe4c1268372896f) (w 0x180411a8445071a 0x12dc18084c30186 0x6020bfc44702fe 0x17f413c85190b86)) (q (w 0x16d440788570bca 0xdac29a841905f2 0x145448e41818966 0x17443ff85e10bfa) (w 0x9361d384b30bae 0x1ba4126801f04f1 0x1bc437a81810762 0x1b8c37786f70dbe))) (q (q (w 0x124a00fc475085e 0x60624888b10b8a 0xb42126c1210311 0x208c41f883d093a) (w 0xbe60bf842f04f3 0x106c561836b12a9 0x20f424e883100ee 0xbe41fe8823107e)) (q (w 0xbe60bf84cb0032 0x222c5068a57039d 0xc140a383d30d72 0x120c24281450606) (w 0x132c17c84910926 0xcc223817f003e 0x12742378810828f 0xff4411883f107a)))) (q (q (q (w 0x22cc1d8818104f2 0x10bc00f81470c02 0x7e0bf84470066 0xb7a0a3c0370219) (w 0x6063f38121030a 0x9320e7c3cd08b6 0x2c2fc424d824a 0x60213cc9b908ae)) (q (w 0xb7e23b8181824a 0x10bc3a88439092d 0xcc00f86ff0eba 0x2a94443401f888e) (w 0x11dc171886103c6 0xbe6180831f0302 0x1ba400c8003156d 0xb2c123826c86e7))) (q (q (w 0x105213cc279079b 0x137413c83db079a 0xb4213cc30105c2 0x124c17c42d182c2) (w 0x105416842f98602 0x180441182f902ea 0x124c0c0842f04f2 0x13e44a842798602)) (q (w 0x78c249827913f2 0xb8412f82df05c6 0x132c1b983010302 0x7c019817f046a) (w 0x840474181888e 0x21f435983e9071a 0x36c20a4021846a 0x9e601783fb07b6))))) (q (q (q (q (w 0x10544658ab90641 0xe54180813f0042 0xd2413c83d5088a 0x5d41674021846a) (w 0x664100832107de 0xb8c17081f104be 0x124400283010042 0x111419d803306e6)) (q (w 0x8d4265827907aa 0x6041a4801f088e 0x1abc0018a7e8043 0x7c01087510996) (w 0x215c48e86e8803f 0xdac24784190b6a 0x1bdc37886f50dda 0x8621786e30dde))) (q (q (w 0x4fe061838f0fc1 0x73c0a282110fc1 0xec401083bf027e 0xcc223817f1166) (w 0x6ac00f80c30c02 0x180445983b10042 0xcc0bf801f0186 0x4fe165826c8043)) (q (w 0x7e00f802104f5 0x562010c1e90309 0xce019801f098e 0x5da0bfc4c9003d) (w 0x131c3f0417787aa 0x274a0d5c01f0303 0xb841728303095a 0x12b40a28a22839f)))) (q (q (q (w 0x111c0bb83c9039e 0x98c00f84c7046a 0x7e019817f0356 0xce324816f0ec9) (w 0x106201ec03d0ed1 0x288a0a2c36b132e 0x1e6202bc91b00ae 0x19c20b7c4f909fe)) (q (w 0x944431406380c6 0x6cc4ba82ad055e 0x5fe1b5856882ef 0x135c26a81fd0391) (w 0x73e01381de8357 0xa64117829d0f91 0xe720efc077045e 0x1840a742018552))) (q (q (w 0x101420485988423 0xdac0ed8804846b 0x9ee265801884f3 0x8040af429994a6) (w 0xa762a388410403 0x1c2a154c0770e6d 0x5bc36c8003045e 0xf9c05242cf8ece)) (q (w 0xe9c39b40a5878e 0xb7e03b839c85a3 0x64170c4cb0061 0x5bc36c870b0006) (w 0xe1c1d740038ece 0x19bc0c887ae85f3 0x5bc36c80c501ba 0xc4600183110ece)))))) (q (q (q (q (q (w 0x57a19dc16b0cdd 0xaa435d437394d2 0x1d9a154c66f05c2 0x1d2a1c7c0030676) (w 0x101419843958276 0xdfc20584090663 0xdfe1cd845508a6 0x253a198c40b0661)) (q (w 0x16a418880eb04fa 0xc34d85070576 0x152c29d82e10d76 0xe941d183310b0a) (w 0x168c2a385bd06fe 0x19bc062815f0a9a 0x11d439b838f0552 0xf9436c80dd0c5e))) (q (q (w 0x1c840b78767072a 0x23043cd43118ef2 0xe8c19884510622 0x11d439b837f074a) (w 0xf943b387210ef2 0x1b641ca80dd0c5e 0x16f42a685a302de 0x314154815f0a8e)) (q (w 0xaa6018866f071e 0x11c00d81bb03ed 0x57410e821b013a 0x9dc2a8856f02be) (w 0xc6418b85a70037 0xa741a0858505be 0x1a6c390877907f2 0x1d2c1fe82a90006)))) (q (q (q (w 0xb8435d80770276 0x210c22940478cde 0x76c48584ba8277 0x7de12b81b88377) (w 0xb4c02284b30f35 0x17ec17086bb059e 0x15942ee81bb0de6 0x6ac293852d065a)) (q (w 0x9dc0e181fd002e 0xc6418b84d5055e 0x17042c6856f10ae 0x1de411e84550b8e) (w 0x1d9c0b786d90d36 0x1e4c16782a90006 0x5e17086bb00fa 0x5a022c1c30391))) (q (q (w 0x1f43c9876705a2 0xb440dc401788ea 0x1e4c0018767002e 0x5e17086bb00fa) (w 0xb3c3b383a7008d 0xb8435d807d0f26 0xc5a00bc737002e 0x6e2c683190036)) (q (w 0x31c075809b02b5 0xcec00b8030808f 0x432001c7670006 0x25a00bc14f0f42) (w 0x55a03ec1070f42 0x3f404b409b8112 0x6ae035816f829e 0x21120dcc0770d21))))) (q (q (q (q (w 0x2b417241bb874e 0x167c1cd41c984c2 0x8f616082a683fb 0xad212bc99f04d5) (w 0x194c1cd42618b3a 0xa76087815c84d7 0x23ea154c42f08a5 0x5b439f42b5845e)) (q (w 0x5b631f82cb0c3e 0x197c31f81650e7d 0x262439f405f80be 0xbf418f82c90c3e) (w 0x5b2167c05f02c2 0x91c19083230602 0x17c49e82cf0d0e 0x159a02fca6302c2))) (q (q (w 0x67c127416d80ee 0x10d44e0424f8336 0x108c05a83c2859f 0x9f443342d187aa) (w 0x3ac0df801303f2 0x57c0768319008e 0x10944e484288027 0x4840928596808f)) (q (w 0x4e009831481d7 0x23ca076c4cb04b9 0x1e9418a415f85ce 0x7e60b58764837f) (w 0x6cc49f80c31139 0x6ce0f481eb0d72 0x7ae06f80e10b2d 0x8ca13ecabf0e01)))) (q (q (q (w 0xec420f42df85d2 0xb9629787cc85c3 0x231a0fec1fd09a9 0xb945294311870e) (w 0xc7e0b989c485cb 0x414084836510f1 0xc8e090814c8643 0x25a045c08b0135)) (q (w 0x59c13e409b82f2 0x6460c886230cc6 0x9f63cb822f0e1d 0x276a196c81f0cc5) (w 0x842198c5ed1092 0xcee0b08163024a 0xbe21a6c34d0ebd 0x58404642f986c2))) (q (q (w 0x6e60dc801886cb 0x173c1eb828f016d 0x2de13188b1113a 0xdfe0e388610d6d) (w 0x140433483ed0ec1 0xe3e2808aeb0f16 0x283431e83050925 0x1bec15782c7031a)) (q (w 0x12441ff43958022 0xeec4e643af928a 0x251c21784350e52 0x63431e849305ce) (w 0x4437d840b0576 0xe54243896e8787 0x280c06e89d3055a 0x1041e1861d1502))))))) (q (q (q (q (q (q (w 0x1cec39c8945075e 0x282a1cac2630e56 0x80c0c143af8052 0x283441943c38392) (w 0x98c445820306fe 0x6121bfc28b038e 0x22720c1ca230306 0x72405883c314c2)) (q (w 0xdfc48d40b18016 0xdfe13182a7055a 0xcf423084850441 0x1c05882ad06fe) (w 0xec06140b184c6 0xc6a01dc9730776 0x1daa1e1c2470596 0xf0a1e4c70f02d6))) (q (q (w 0x15c0c143c382f2 0x28e19980a28307 0x28a0d5c1730355 0xb2400440a3866e) (w 0x129408f43378596 0xeb609683ac879b 0x55c11d80bd1539 0x20521e9c173011a)) (q (w 0x19a21edcaa10222 0xe1c1bb43e78ac2 0xbbc17987d886ef 0x4cc025815685e7) (w 0x2a4c0a8404b826e 0xfb60bc81088267 0xfbe31884f90c29 0x1392202c11d13f5)))) (q (q (q (w 0x1f0a133c3bf04ce 0x14409b436786ce 0x10564eb875c8813 0x108e0b0815302c5) (w 0x1e5201ec03d0e19 0xace36b87090566 0x111625086ab0735 0xb5212cc0d704b1)) (q (w 0x1dc39a44478f66 0xc6441e44578cda 0x2e222dc5c70b1a 0xbec37b40b981ae) (w 0x542237c84f0c72 0x443ef404b8096 0xe942264117822e 0x7ea226c45108aa))) (q (q (w 0x7c451141fb86a6 0x289411041f180ae 0xc8e05d83228443 0xa36085828d020d) (w 0xd4e31e82ed0df5 0x135223bc055072d 0x8145114487845e 0x7ec228420d841a)) (q (w 0x16f418b831508a6 0x15242a385410b0a 0x21c400f42ed85da 0x125e00389b0891f) (w 0x99613280ad104d 0xfda24ec45d0679 0x23fa250c3b5081e 0x10d40a244a58776))))) (q (q (q (q (w 0x12de08e841e828b 0x1eaa0fcc1f90cd9 0x27a225dc8e10f46 0x89453844bd800e) (w 0x29da266c319062a 0xe4c0a944cf8582 0x264a036c06d0426 0x15c23742138022)) (q (w 0x2c1c017439385ce 0x129e14b84a6805f 0x13461838309001d 0x88c4d182370be1) (w 0x18a111c2830efe 0x225c04683d302c2 0x28c250833f006a 0x7cc101820510f6))) (q (q (w 0x2224128822309e2 0x6c407089b30556 0x18e008877f000a 0x1ce40d8c4050eb5) (w 0x6f42b88973014e 0xc540ec825104e2 0x161416d82d9062e 0x15242a3857b108e)) (q (w 0x1c3414b87990efa 0x1e3c00886710186 0xec41dd81b0814f 0x18c1c189710b6e) (w 0x1c3439c80770032 0x1bc3c780110ce2 0x29c0ae815b018a 0x18e018867109b6)))) (q (q (q (w 0x43c08e80650eb5 0x19453c806280cb 0x4438686710186 0x1961808af880c7) (w 0xe6a053c17302dd 0x10a41b4842f0276 0xaa4212413b885a 0x9ac2a383690b7a)) (q (w 0x4ee09d810f02ba 0x5be00884cb0d4d 0x7a0d8c2511465 0x20a20ecc461142a) (w 0x188a0f9c4310866 0x25cc001417182e2 0x186400883ee8407 0x464001417182e2))) (q (q (w 0x81627280028233 0xb62111c4970005 0x22ea141c11d05de 0xeec00142a980f2) (w 0x96e12d80028557 0xa12fc25f0005 0x137c001438389c2 0xf4e27180028777)) (q (w 0xa1f7c45d0005 0x136c1e244258fce 0xed61da8002878b 0xa1e0c3c10005) (w 0x136c13743bf877e 0x98e131800284df 0xa22ec4db1075 0x22cc001449790e2)))))) (q (q (q (q (q (w 0x137645e800289a7 0xa26fc8890005 0xf5c00144e18c02 0x138e40e800287af) (w 0xa272c9230005 0x254c00144e99256 0x13b6484800289d7 0xa134c2690005)) (q (w 0x258c00142898512 0x14064ad800289e3 0xa283c99d0005 0x274c0014509940a) (w 0x145650b80028a23 0xa28cca150005 0x22c4001451b944a 0x147e51180028a3b))) (q (q (w 0xa293c6b90005 0x243c001405b80b6 0x44e08980028a5f 0xa1b1c3630005) (w 0x27440014537949e 0x14fe54080028a77 0xc22a1c4db1511 0x136c56f403189b6)) (q (w 0x152e4fa80028a8b 0x73a0f0c1e10005 0xbfc00141cf89b6 0x8e611c800285ff) (w 0xa1bcc3790005 0x7c001433d867a 0x12462488002803f 0xa1dcc3b90005)))) (q (q (q (w 0x15c00140c18182 0x124e249800280af 0x16421ecc3d90005 0x222c001455389b6) (w 0x95e26d82568aaf 0xa0d9c1b30005 0x136c22f4395872a 0xdfe1bf800288bf)) (q (w 0x24da0c1c1830005 0xec001455b89b6 0x2c605880028077 0xa1d7c3af0005) (w 0x7c4001448f891e 0x99e133800283e3 0xa110c2210005 0xbcc001420d841a))) (q (q (w 0xe4e1c9800285e7 0xa24ec49d0005 0x136c25e406380c6 0x136e2f78002897b) (w 0xa2afc5e90005 0x99400144a18942 0xbe017800284cb 0xa05bc0b70005)) (q (w 0x76400144a5894a 0x7661d586f08007 0x86280802105c5 0x8de11d82370019) (w 0x54a11dc3b10809 0x22d21d5c0a9026e 0x59432a4501874e 0x79e19981e68ac3))))) (q (q (q (q (w 0x229a2b2c0fd011d 0x1b32066c0cd0802 0xc82200c6370ac2 0x1f7a1f0c33907c2) (w 0x584368810d0f66 0x159e11886c28ac3 0x15b605e856993c6 0x23c04a806b0ac2)) (q (w 0x159a2b0c40102c2 0x10040b081490636 0x4343d986c88ae3 0xe440b086d10ae2) (w 0xc1c4f140898112 0x4343d0808b0ace 0x15b420081610da2 0x5842b08089011a))) (q (q (w 0x51436a408b8802 0xfec26386cb0762 0x24b4551849b0182 0x74c085836105f2) (w 0x1b74014802b004e 0x1b1c36683a100de 0x1b0c18d840112be 0x1b52015c1610462)) (q (w 0x10d408e81c10302 0x19ec02a842b0d96 0x52c0a086c10056 0x1b0c18d82a305ce) (w 0x1b1c36b86550462 0x1b7405f80bb06da 0x1004366808b0106 0x19ea015c6d102c2)))) (q (q (q (w 0x20e02880ad004e 0x2240158017020a 0x22c20081610da2 0x19ec12c87de8057) (w 0x58408280270802 0x2a8c24740898116 0x15402880e7029e 0x9c044800b00c2)) (q (w 0x22c2008161020a 0x5842b88096804f 0x2f42b480270056 0x55a013c401004e) (w 0xb2c4f1895f00fa 0x10040b086d10592 0xf4a015c0ff01f2 0x1a401540898166))) (q (q (w 0x9c200856712ce 0x1a44b385668057 0xc2a045c0270802 0x20c0a64145840e) (w 0xb2c4f1895f011a 0x3c420081610592 0x20e013808b0ace 0x278c04683e90fbd)) (q (w 0x22c14682310d86 0x52e01581610106 0x1b419f87ed0fbd 0x52c33d805300a2) (w 0x278c4af8097011a 0x8c436182cb12ce 0x41c14680bf0176 0x9c015808b0106)))))))) (q (q (q (q (q (q (q (w 0x9e20081610da2 0xcfc33d805300d9 0x1b440a680bf0176 0x159a015c40102c2) (w 0x1004015806d92be 0x9cc18385668057 0x10040158951017a 0x40c1fb87de8057)) (q (w 0x2b405a895f0636 0x144118867b0d86 0xe420081610056 0x1fc0408037006a) (w 0xa2c166402b804e 0xdc036840080ff 0x13cc00f406d804e 0x2140a688250103))) (q (q (w 0xd407a80ef0636 0x58436d82310d86 0x1b4420086b100da 0x12fa041c0270072) (w 0x13841e9824d0166 0x24c1c6833f07be 0x58436889670482 0xf84209408b8802)) (q (w 0x1b44168808b07da 0x7c0b08401029a 0x1b401580351546 0x100435882310d86) (w 0x20c01380390da2 0x1a44b383208057 0x584368802b00d6 0x20c11886c30802)))) (q (q (q (w 0x3ec4f1831a8057 0x20e2008161017a 0x1a404289670635 0x1b0c041802b02ae) (w 0x584013806d0462 0xdac0fe40278802 0x9441e9402b8966 0x9c4ab861480db)) (q (w 0x1f7c551801e804f 0x91403480968107 0xb24165800c8117 0xcf4057853681eb) (w 0x242057c2690406 0x1b441d386d70d7e 0x1b743db898e8123 0x10a431b810f0caa))) (q (q (w 0xfec0628027139a 0x138c36683fd0556 0x134a0a5c6d1015e 0x22d20e0c4e10556) (w 0x1b1c366838b0122 0xff427587bf067e 0x129428a8347004a 0xda4096834109e2)) (q (w 0x70406084290296 0x9c1018289015e 0x2282012c2ab0da2 0xd243f0409187de) (w 0x2420a5c2ab07f6 0x36c0c080c303ce 0xaac01285150296 0xd64241834a8123))))) (q (q (q (q (w 0x19ec05683fb0abe 0x30421480590122 0x1b2048c0250556 0xbd42a782d909ce) (w 0x1b636e80270d82 0xd2435284c90185 0x9c1a081bb0b0e 0x195435a89150d8e)) (q (w 0x1b4274812d0312 0xe2431b848f021e 0x10bc01282ab0d62 0x27942e38533074e) (w 0x1b1c36880910d9a 0x1b52036c02707fa 0x1b741f987e107de 0x174401286d708b2))) (q (q (w 0x1b1c36689e50b7a 0x52e36b802707fa 0x123c08786b50ca9 0x28ac062814b06d2) (w 0x1b5c1d3806d0666 0x1b3421782ab004e 0x26d436386d10122 0x1204366406d804a)) (q (w 0x118436b86a50caa 0x157c06286c7136a 0x94048842f00da 0x7fc3b44025804e) (w 0x4412b831a80db 0x11bc43a870e8123 0x68427d8a4c8297 0x70626581a3033a)))) (q (q (q (w 0x74e36884f90efd 0x12f20f3c4c306b9 0x131c1ae41fd81c2 0x916265835c8463) (w 0x91400c834d0625 0x1bac35182310ee6 0x6744cd871908c6 0x1ddc3af81a10346)) (q (w 0x1ab428e423183ce 0x916118847308da 0x1dcc21a84b30891 0x131c3a9872f0d46) (w 0x1d0c3b78519069a 0x1b4427f85050a06 0x11cc2368019048a 0x6840d1819d1336))) (q (q (w 0x6760f387770ebe 0x1b4428184cb0edd 0x11b40ce81c10a3a 0x74a0cec23108e6) (w 0x1a2a0cec19d0022 0x1640a741a18586 0x5cc108404f809e 0x52c23786de80b3)) (q (w 0x58402781628297 0x91c33a804a809f 0x12bc047808d071a 0x494093805100ce) (w 0x6743d98175033a 0x34123809a80a3 0x53400b83070612 0x3dc3d9806700a2)))))) (q (q (q (q (q (w 0x5d407380f301f2 0x674008800501c6 0x1401b80e2802f 0x67407240518022) (w 0x26e1e2801e80cf 0x5d402880670b11 0x146008800501c6 0x144086888501e9)) (q (w 0x4400280e302ea 0x32028c19d002e 0x2f407884af0786 0x4400280e300a2) (w 0x90c03340e5833a 0x38c02880f101ca 0x51a028c011000a 0xc24033814101ea))) (q (q (w 0x12a033c19d02ea 0x49c0ba80f10106 0x5c0288067024a 0x16c4008800501c6) (w 0x38c00b805100ce 0x16ea00bc011000a 0x36c008867b09f2 0x110c04d4051802e)) (q (w 0x67419f40678672 0x3960ce87be8107 0x3a073c19d0f65 0x674006400f833a) (w 0x260ce8008801b 0x1ac2079c19d0f41 0x67448c40f7833a 0x4360ce85f081f3)))) (q (q (q (w 0x28aa0a3c19d12d1 0x67429b4175833a 0x7060ce86b68347 0xf620e9c19d06f1) (w 0x6741b641e7833a 0x1f60ce807c8423 0x8a098c19d0261 0x67419b4023833a)) (q (w 0x9160ce83668463 0x8da12bc19d09a1 0x6742234237833a 0x3d60ce80f484d3) (w 0xc52057c19d015d 0x13e4391419d85ee 0x3dc09181508547 0xca419384b68587))) (q (q (w 0xb463cf8716859b 0x1c941f985d70b4a 0x168c16842f58e3a 0xbde27b872285a3) (w 0x1c7c192832705e9 0x13d438d84c70656 0x1aa217ac7110e46 0x1a4403b82f9898a)) (q (w 0xbd41938325021e 0x4437c865b02d6 0xc8638b82a30d8a 0x68c062833105f1) (w 0xc9432d816b0642 0x1b1400886f9064e 0x1c4417a87170546 0x1c6c27a872285eb))))) (q (q (q (q (w 0xbd427b871285f3 0x130c17c42f58e46 0x1c6c1f7871c85f3 0x16d42f284f507e6) (w 0xdfc29d810f083e 0x1c7c194832b064e 0xa8c362826305f2 0xbd438a87250e46)) (q (w 0x1aa4265871a8643 0x196c0b3833109ea 0xc8406280dd0c36 0xc9417b8713072a) (w 0x1b1400886f9064e 0x16d2151c7230546 0xc9c19282cd05a2 0xa8c37082f50e2a))) (q (q (w 0x196c17c871f0e22 0xa8c27987228547 0x1cc08d815c8547 0xa8c0638a188237) (w 0xd440248342818f 0x6ec454809d003a 0xe9c03b89e70412 0x72c24a401d8546)) (q (w 0x12600483af0a36 0x12409281210471 0x4f40a18303060a 0x20540ad40498a3e) (w 0x50e0368450827b 0x1c220ddc4911585 0x4b42cb420983f2 0x74424e412d8256)))) (q (q (q (w 0x115c550423984ba 0x2aac16d857f0a62 0x1bc4336810f093a 0xcc09581d90c92) (w 0x74400c81230e12 0x78411c80c28067 0x4ae4c1878509f6 0x2b0a0ecc0111585)) (q (w 0x2b40ec8033104e 0xdea019c12b0166 0x226c21680ad87de 0xcc00583c103c2) (w 0xef40f581468257 0x4ac27e81478e92 0x4ae019800b0dae 0x2bc24b889b0159))) (q (q (w 0x141427f87490782 0xcc005812b052e 0x260c14f81d2815b 0x1b5a095c03312fa) (w 0x51e27f84fd028e 0x51a056c0ad0255 0x51e09580330016 0x8141f780ed0bf1)) (q (w 0x1c0a384250782 0x2b409580330016 0x2b606b81748067 0x75a095c3bf0171) (w 0xa8c29441478546 0x75e151852a82eb 0x16620f0c2a30b1d 0xa8c29241eb8546))))))) (q (q (q (q (q (q (w 0x9fe151827e8473 0x62a14fc2a31181 0xa8c189418b8546 0xb4615183d0859b) (w 0x8d200dc2a30035 0xa8c00942358546 0xbd6151836e8027 0x11320fdc2a303f5)) (q (w 0xa8c17642f78546 0x7ce15181f285db 0x754024c0490aad 0x3140c1811f061e) (w 0x8840d3819b0332 0xabc28d852709ca 0x1c240b380ed0032 0x57c2f6411f8022))) (q (q (w 0x57e06280e10306 0x57c18a813906fd 0x88609681a28273 0x4c3fa804302b5) (w 0x171c2c685510a7a 0x1b5c316845110d2 0x31407080db085e 0x1a5c3ba81a30852)) (q (w 0x5ac28a83fd0556 0x98c07082ac8027 0xacc0c687968087 0x1c2400981290c92) (w 0x14541fe876503b2 0x19b415588770086 0x842e280028027 0xfd41a083310032)))) (q (q (q (w 0x19b40fc80e301ce 0x16c1b485570e6a 0x10b4214889b018a 0x4c09682210b2e) (w 0xcc15581d90e12 0x4e0dd825c8007 0x115c3e585b30cd9 0x6408780eb0f1a)) (q (w 0x974076837f098e 0x1d6439a80131586 0x76410487650006 0x155423a85588007) (w 0x89c15b811f0576 0x59c3fd8139037a 0x18b4336845705ce 0x38406e81830032))) (q (q (w 0x1cd4561829701da 0x7643848003018a 0xe1f286970eea 0x5a009c2d3022d) (w 0x26c4d040178016 0x10e0b480cc8043 0x10a2009c38f0025 0x99c057405b8556)) (q (w 0x33601a83108137 0x1dac0b582b90e1d 0x13cc3ce40e38ce6 0x87423f839c81d7) (w 0x17ac2f0856f1082 0x11e4403821c81db 0x3b607684d708f6 0x137a08fc0110791))))) (q (q (q (q (w 0x2082096c6f7090a 0x4443d812d01ba 0x4b637b85090186 0xe5209cc4cb0185) (w 0x20840e384df02be 0x640f8828b0d46 0x1c3c339812d0272 0x1bdc28482af0022)) (q (w 0x14241f783dc825b 0x12e2096c6f7025a 0xabc18a85850a8e 0x64008870f09ca) (w 0xc5c261827c8273 0x3140ad85470b0a 0x43c09c812d054e 0x67c0cc83050876))) (q (q (w 0x64008870f04c6 0x152a09cc2e705a6 0x149c0d786a30526 0x7541e6415f84c6) (w 0x3140cd830f0092 0xa9c0af81a7036e 0x4e409685270a36 0xb4c00c801104c6)) (q (w 0x146c0c182a68273 0xb4c096415f84c6 0x81209cc13902be 0x1324061841505c2) (w 0xeb42a4875d108e 0x724087881902b6 0x28cc06281b30aae 0x4e4131851b054e)))) (q (q (q (w 0x19cc39d82d3025a 0x4b408f8672825b 0x12640f085cc823f 0x19cc0b5870e825b) (w 0x59e279803c8273 0x1f5a0c6c3a70275 0x1120cfc4351012 0xc644f2827706aa)) (q (w 0x1162c285bd062e 0x1b7a0d7c23f0031 0x34a0d9c6ff023a 0x1f5c3d580750472) (w 0x13fc01340758236 0xa3208dc01101a7 0x4e20dbc0db006a 0x4455141bb886a))) (q (q (w 0x9c0b4882e8393 0x5a60e281710022 0x1840a682871069 0x5c0c94171860e) (w 0x4642df419381b6 0x1e743ad86f5089e 0x13e43b4867103fe 0xe841c380f909fe)) (q (w 0x29c1fe841101ce 0x50408582910292 0xb9c12c8193020a 0xf0c01b82cb027e) (w 0x440138169048e 0x1fb434640a782c2 0x25407a823100d6 0x3ec078891f011a)))))) (q (q (q (q (q (w 0x3c618d804b017e 0x3d618383090d45 0x6540ab80ff07d1 0x13fc05740f980d2) (w 0x4401380af941a 0xc1c18480ae820b 0x2be0538011004e 0x5840578aa50635)) (q (w 0x3dc07c411982d2 0x65401a80a3123e 0x3ec3f680968147 0x49c0a9814d01ee) (w 0x46403480a3002e 0x584057831b02d2 0xb0c20889c681f7 0x2bc07d80d70176))) (q (q (w 0xfda057c16102d2 0x9cc03e80b50206 0x2ec00780690756 0x8203ec00b01ae) (w 0x3ee02583f707aa 0x39c08180f31309 0x283207dc04b01f6 0x3c42888409147e)) (q (w 0x3fc1fb83c50042 0x1f425f80fb017e 0x144008831b0592 0x5a418d82c900fa) (w 0x8605780a702c2 0x14650684ff0a21 0x94c29084e70705 0x16e440785330bfa)))) (q (q (q (w 0x19f408e8a0d07d6 0x95c497805080fb 0x9c01083070612 0x141a010c0a70022) (w 0x28340e0810d0122 0xd40e7891e80a3 0xc0404881e3030a 0x247c00f80f88123)) (q (w 0x9b40488195006a 0xc8c0518301034a 0xb240288069034a 0x5a4010826d0602) (w 0x9a010c0a702c2 0x904028c01111a2 0x28e06d88cc8123 0x28c0cb812502e1))) (q (q (w 0x58404882c9017a 0x2460b48021014e 0x29c0488115001d 0x7a007c0210482) (w 0x534059829508be 0xe404282c30152 0x2f406b82590212 0x9bc22f8294810b)) (q (w 0x5340ab8127003e 0x65c00b80610212 0xb2405e80a3010a 0x5a400780510022) (w 0x8412080a702c2 0x1f41d88204801f 0x41434484350236 0x24bc07a8a0d1492))))) (q (q (q (q (w 0xc0418389df04ae 0x84120800f05ce 0x3e0088027014e 0x84a00bc1650389) (w 0x9c4178017001e 0xefc044400f8022 0x6240c38510802f 0x2541c8808c8043)) (q (w 0x1f606184d280a3 0x3040c880cd01cd 0x129428a800f02c2 0x3dc2088190810b) (w 0x3c0b18515010a 0x217a042c00f02ce 0x1a40418009068e 0xfa4047406980d6))) (q (q (w 0x3c0c88161006a 0x24600781908113 0x42c08380bf00d1 0x24406d8035036e) (w 0x3c0b181610112 0x22615f876080d3 0x133c051807f02ad 0x22c1258009017a)) (q (w 0x58401a809701b6 0x1a40b180e700d6 0x5141d5407f801e 0x25c1278005075e) (w 0x1ac0b0808f00f6 0x82c238407b82c6 0x224263837d072e 0x1fc03d80270a06)))) (q (q (q (w 0x1447f81cf00ce 0x23c04b8085000e 0x39c0358161006a 0x644034800f02c6) (w 0xd40c84067801e 0x13d401e4035801e 0x1acc03dc08900d3 0x1fe007819101b6)) (q (w 0xf41a484f50111 0x3c0344085801e 0x291c1b5843880d3 0x127c2458459088a) (w 0x1440cc806f0052 0x2f425981450616 0x4dc263814f087e 0x58c01a83a102c2))) (q (q (w 0x824150839106be 0x14071840f0422 0x19c07980690112 0x1fc0738085000e) (w 0x302014c00f0322 0x3cc014803589e6 0x1fc20780e5007a 0xa600780670322)) (q (w 0x1244028c4f9004d 0xa401e84f50112 0x156c3fb4069801e 0x286c27a80690112) (w 0x36c0b180070052 0x103c072803d01e6 0x3c033819100fe 0xf140af80508053))))))))) (q (q (q (q (q (q (q (q (w 0x13d4044834907f6 0xf406d80071436 0x55c07f840f01ca 0xe440b080f30052) (w 0x1fc0b1806701ce 0xeaa003c00f0322 0xe440148007006a 0x103c073803d01ca)) (q (w 0x6440b1807f01e6 0x3c0b0800500ce 0xef40918426800b 0x1c4dd81a0800f) (w 0x1e0078163000a 0x6840938167091d 0x1c0078163000a 0x3dc073831e8053))) (q (q (w 0x110c01480d70176 0x3c0b18191000e 0xa609c876a800f 0x1640a980bd0289) (w 0x10841fa403580c2 0x23c0468357006a 0x29d407380830072 0x584030805506e2)) (q (w 0x19e00781630322 0x110c07b803904d1 0x544142813280d3 0x2ec1de80b900d2) (w 0x140b080670342 0x19e00781630322 0x19c09381230341 0x140078163000e)))) (q (q (q (w 0x10141968418800f 0xe641b585a1108e 0x1a6263843e80cf 0xcbc23583a100ce) (w 0xd2c1a082a1000e 0xec40078357000a 0x12cc1c288f680cf 0xf401482ef0412)) (q (w 0x168442085ff0bc2 0xcbc23583a10732 0x8441a082a1000e 0x37403383f7081e) (w 0x3c034800f0322 0x128c1ab80050696 0x1f0413d4067801e 0x12cc29a832d023a))) (q (q (w 0xcbc263843f06d6 0x22400780290762 0xa4177820909ea 0x8441fd800f007a) (w 0x1fe0078191081e 0x1c03f80dd00a1 0xf403382a108d6 0xfd203fc00f0322)) (q (w 0xfc42514085876a 0x19c007807f0322 0x53c05a83f680cf 0xc7c0438083071a) (w 0x2ec06b816105aa 0x10fc0dd81ec80ff 0xd2c22e849d010f 0x11ac1d080050682))))) (q (q (q (q (w 0x1c38082a1065e 0x53c20880670cb2 0x584073839101e6 0x3c0b181910176) (w 0xe440a780b507f6 0x2ec03f80e701e6 0x58c0c8816101ae 0x3c22e407f801e)) (q (w 0x9e403480888117 0x8dc00c899109ea 0x3f42048365044a 0x5840258423017a) (w 0xa84197846b0322 0x5ba034c16300c2 0x14cc16d883d03b6 0x131c21f82c50b72))) (q (q (w 0xb601687e0811b 0x2341d888eb1079 0xe8403482e7005a 0x1c0d9870108d6) (w 0x68403382110cb2 0x3cc208800500fe 0xb60078191007a 0x169c0b785330c11)) (q (w 0xb9c21f8399107a 0xcbc2358069098e 0xf432c81b30542 0x3cc01683410696) (w 0x1c0c883a10822 0x1403f81a100ce 0x131c043402d801e 0xe841a083570696)))) (q (q (q (w 0x1c04150832f08d6 0x140338659000e 0x19c41e4069801e 0xb4007819107e2) (w 0x37441e402d80d2 0x19c016808b0942 0x1ea016c00f0322 0x102401a4067801e)) (q (w 0x24a01ac097011e 0x12c02c81450812 0x18401a406980c2 0x3c0b3801e806b) (w 0x104418f407b800e 0x64132805080ff 0xdac1cb84b10f82 0x2c24e843f06fa))) (q (q (w 0x13cc150832f021e 0x55c173846b007a 0x20c03d806b029e 0x1c007816100fe) (w 0x19c1db80d7005a 0x2e00781630176 0x424025828b00d1 0x3741fb83c5017e)) (q (w 0x58c016800702c2 0x3c002800b0342 0xd2028c0d300f6 0xf8c042403581de) (w 0x1fe3e081ae80d3 0x20c1cb84b1007e 0xa4c145810900d2 0x81c21f800d06d6)))))) (q (q (q (q (q (w 0x24c26380370072 0x43c20482e7011e 0x5840a7804f0096 0x1c197846b005a) (w 0x68403080670542 0x3c0b180050016 0xd201fc05100f6 0x684003802d02c2)) (q (w 0xfc03d80050016 0x42a01ac00f02c6 0x12e01b80970396 0x51410784770125) (w 0xd14041804b001a 0xb40b0803507f2 0x2c0d0806100ce 0x2fc05e807b000a))) (q (q (w 0xd60078163007e 0x34041820b14e5 0x23c04980370072 0x2fc01a84230812) (w 0x18403d803f017a 0x3c0b081630342 0x2c0168007000a 0x55c2048564806b)) (q (w 0x2040b181610846 0x18401e8007005a 0x58c002800b0342 0x5fa01fc00f006a) (w 0x6ac21f84b1044a 0x13cc00f84c7072e 0x1e420482a10032 0x19c016806f00aa)))) (q (q (q (w 0x20c003832f08d6 0x18401e840f0822 0x58c002800b0342 0x11c2025c00f006a) (w 0xe5c1b584b100fe 0x164027843f021e 0x184197801f098e 0x13cc00782a102c6)) (q (w 0x23c04980fd040e 0x18401f82e70096 0x11ac0d08083007a 0xd4207841102c6) (w 0x1400781610016 0x644033802d000e 0x1545424007801e 0x3dc0d0803906c6))) (q (q (w 0x16c24b889b015a 0x140b081290556 0x1c00781630322 0xb600f81528017) (w 0x109409080bb0255 0x64400380050342 0x222002c00f02c6 0x137401384c70a06)) (q (w 0x3c0b18005024a 0xd140444035800e 0x39c0418503048a 0x58404b8397039a) (w 0xcec05f8049004e 0xc14181800d006e 0x494005801f0846 0x1c0b1800500c2))))) (q (q (q (q (w 0x1c0201cc00f0322 0x168411785ff02aa 0xe41d089af0056 0x10fc197820908e2) (w 0x1bc1548019006a 0xa418282e70542 0x2c02e801f0846 0x1c0028061024a)) (q (w 0x25a015c00f02c6 0xdc01582110496 0xc1418180bf001a 0x58400f84230676) (w 0x1c092800b0322 0x3c0b1800500c2 0x2f4181814c8057 0xcb429180288073))) (q (q (w 0x2014211807705ce 0x824150801f06d6 0x23c112824b0742 0x640068037009a) (w 0x7540f181e900a6 0xd421f800b065e 0x1409280610072 0x1c007819102c6)) (q (w 0xddc047402982c2 0xc140164037806e 0xac02a8037001a 0x18401a80390052) (w 0x5840058005024a 0x3c0b18191000e 0x140078166800b 0x1e1658242800b)))) (q (q (q (w 0x62005c0110835 0xc5a006c5510bda 0x5ec10f400f85d6 0x1414013402982fa) (w 0xae0bb8018804f 0xb638682f30f39 0x1402f84f70079 0xde0628176806b)) (q (w 0x12ec14182af0361 0xdc3d585490af6 0x1bd201bc11d05de 0xdc075403989e6) (w 0x1e741d3819e807f 0x12e03b84f303a2 0x1514025803f0031 0xe45258a870986))) (q (q (w 0x142a140399546 0xe622e8039007f 0x1e34025c00104f5 0x1cd423a84f9098e) (w 0x130c3ca87590de2 0x7dc13d404d8072 0x1bd437483a7009f 0x11426b40518dc6)) (q (w 0x11d40254045874e 0x131c3c74053852e 0x1e4202ac73900a6 0x7dc0298019006e) (w 0x1d8a01bc4c7074e 0x11d426380370096 0xde0288055052e 0x14e2c28a7b0531))))))) (q (q (q (q (q (q (w 0x27c12a81750ae5 0x8bc03882dd0316 0x131c39984cb0032 0x15e43eb87ab002a) (w 0xdc34080530a8e 0x5614b805100aa 0x47441f806d0d69 0xd3c4f24037956e)) (q (w 0x203c2d185bd0732 0x16b41d984050b6a 0x1cc16881d703e6 0xdac225826b0862) (w 0x131c06880cf0f1e 0x1df434f86db006e 0x208c41f83a70fba 0x7aa01bcab7023a))) (q (q (w 0x101c28b81bf05be 0x151c21884330a26 0x4743d586b5116e 0x1f1405080a480a3) (w 0x211c2de840513ca 0xa02029c5490a8e 0x8cc3cf82e90b46 0x7ac1a0809f0132)) (q (w 0x101c1fc88fb00ea 0x143c28585130816 0x14406284f907fa 0xe9c22584330862) (w 0x203c11d83fa80ab 0x279428085bd0682 0x112c219805300aa 0x31426386d506d6)))) (q (q (q (w 0x13e4367867900a2 0x1f7455b83a7006e 0x5441f88230fbe 0x1d4414d804e802b) (w 0xe426180150eb6 0x131c3834015809a 0x11d414b816f0002 0x1bec41e86df0dfe)) (q (w 0x15da000c0150072 0x400ac16b000a 0xe600287de806f 0x13600284f700bd) (w 0x600080370e1a 0xde1d1843d08a5 0x14b4027c23505ed 0xaf4028c037056e))) (q (q (w 0x1162f0804480a7 0x11202ac4f7022d 0x86a007c585001e 0x1dc117800f0f6a) (w 0x1bd43b4879510d6 0x3e00c869f0e72 0x131c23a84cb09e6 0x11a445c40458986)) (q (w 0xfc022405988ce 0x132c007404588ba 0x131c01e84750986 0x1bdc0a5884a801f) (w 0xf6374800f0c72 0x1144265800d0b8d 0x31406e842f15a6 0x240c40681a300b6))))) (q (q (q (q (w 0x1e0437184170556 0x1ba40008045007a 0xf3c0c484d2801b 0x17b201ec3b909da) (w 0x79c06283fd1132 0x3dc2208443112a 0xaac481803d085e 0x2a8421782ec80bb)) (q (w 0xcc324898d008e 0x4ec1d386970eea 0x8bc3fc403380ee 0x262c1a9873503b6) (w 0x2a32019c0330e66 0x15442ff85ed14f6 0x37457485c70b7e 0x10bc07b8895018a))) (q (q (w 0xaac4818033007a 0x132c00c84f7022e 0x3c0228001098e 0x68a019c4c3001a) (w 0x8a42bb80c5021e 0x29440ed822f06e6 0xcc3b1876504f6 0x131c000800d0986)) (q (w 0x92006c015008a 0x343ef401589f2 0x3c0228001002a 0x543ef400d801a) (w 0x52c1ed863a801f 0x1c04000804500ba 0x131c38386df03b6 0x340b789910df6)))) (q (q (q (w 0x134006870d00aa 0x3441e800d0e1a 0x640fe80408003 0x560008030801b) (w 0x102019c00107b9 0x1160d1803d81c2 0x1e54117807701d9 0x132403140478e72)) (q (w 0x1e241d380470032 0x8f2023c7390f2a 0x11c3b4404d84b6 0x3041b48690808f) (w 0x22541fd80f70682 0x104022803d025e 0x6343b4403d8556 0x1dc0c740558f2a))) (q (q (w 0x11c3ad8769005a 0x1ce400a86f50002 0x1bd400980010fc2 0x14e409a40138002) (w 0x4c0ac80ab05de 0x562009c0010066 0xdd403e402d8002 0x11e32685bb0882)) (q (w 0x38402380450269 0x74c0d1849700b6 0x4443ea810f0556 0xb400980150002) (w 0x6f40fa8052808b 0x16f416c890b04e2 0x15242a3857b0b0a 0xbbc0ad81bf027a)))))) (q (q (q (q (q (w 0x6e2023c69f0efa 0x30c06084c906d2 0xbc09780f70682 0x68c4b8889507f6) (w 0xaac14b8047018a 0xe02023c7690e72 0xffc061803d0992 0x1d841558041005e)) (q (w 0x1143ea804709ea 0xcc00a8001005a 0x2a5400087e10026 0x143ea40138002) (w 0x6a000c0010026 0x88a009c56f0052 0x1544100401581be 0x6e2de88410b8e))) (q (q (w 0x139c08785e305b1 0x8141dd842904a2 0x9ac03b827a805b 0xe9c263878f06d6) (w 0x208c53f8ac315a2 0x440e284a709f2 0x131c02586d48067 0x1b0436386cb08ea)) (q (w 0xce0e480110066 0x129c3ef82ab00a9 0x132c00c8077001e 0x208c01984ff0022) (w 0x943ef403d8022 0xcc01e81c9008b 0x4401340338022 0xcc013c00500be)))) (q (q (q (w 0xf61a085528067 0xce00880330fc1 0xcc0088655105e 0x11e10a84e48067) (w 0x11f200cc9b30031 0x8542f9404b842a 0xcc000865680a7 0x8e0e3802280ab)) (q (w 0x20ba01ec1a70079 0x114202ec0330002 0x432a405f84fe 0x196202ec05d0066) (w 0xe72031c0330002 0x19c201ec21d007a 0x198c1d3806783ee 0x18c000865d0cda))) (q (q (w 0x632034c4370066 0x7449a406d8556 0x9ec0068116803b 0x433186711056) (w 0x19ca006c05d0066 0x19ac006806f859a 0x4332866d0cc6 0x1a4019805500c6)) (q (w 0x1560198000801b 0x43c255802b0185 0xaac02d83cf005a 0x9ec1f3402b85de) (w 0x27c4217832d0056 0x19ac339841d05de 0x196432e866d0cc6 0x1a401980550cae))))) (q (q (q (q (w 0x19aa006c00d00ba 0x1964336866300de 0x3402a86570cca 0x28da006c03300d2) (w 0x20b2015c0330002 0xcc000800d000a 0x4261802a8003 0x1601b804e8003)) (q (w 0x2006c0410d15 0xbf4000402b84be 0xce0f28000805b 0x2020c1ef0001) (w 0x494000404f8252 0x176180800080ab 0x2031c1210001 0x98c000406985c6))) (q (q (w 0x1c6182800080df 0x2039c4df0001 0x14240004047808e 0x1e628e800080eb) (w 0x203dc51f0001 0x14bc000407d8a4e 0x20649e800080ff 0x2041c4910001)) (q (w 0x15c0004085849a 0x21e249800080af 0x2044c1310001 0xdfc000408b872a) (w 0x23e0c18000811b 0x2048c20d0001 0x136c000406580ca 0x25605b80008127)))) (q (q (q (w 0x204bc51b0001 0x124000405380a6 0x26605880008093 0x204fc11f0001) (w 0x57c00040038006 0xa2401780208003 0xf3a010c2ab0136 0xaac01084ef09c2)) (q (w 0x30c010c2890a32 0xbe4c38a9f086e 0xc403782030fa9 0xbe21b802f0186) (w 0x1cb2006c00d0b75 0x184c02b405980b2 0xf5c00c8015001a 0xc4037809500f2))) (q (q (w 0x1f8401784370186 0x6621a8964802b 0xf200ac27b0029 0x161424687b51082) (w 0xbe11787c9056a 0x122201ec147043d 0x6c167405787fa 0x26e2638030812b)) (q (w 0x12d40e183550259 0x114c24384d70796 0x171c2f5802f08aa 0x1df43b48013074e) (w 0x8bc03b84f30f1e 0x4422e854508ea 0x26c00a8aa30062 0xb5c033401383a2)))))))) (q (q (q (q (q (q (w 0x2a8c00886590cc6 0x4e00a80130cda 0x89c11580510339 0x16142de802f800a) (w 0x6a40ee821e80a3 0x19e0648563018e 0x252c2ae81a90079 0xadc4a4403d8456)) (q (w 0x142e3858d007a 0x274064822b00ce 0x1442a3815d0bda 0x1602887b500ee) (w 0x6201ec3a505e9 0x276c244884107fa 0x4a00cc07706d6 0x1da2009c0310986))) (q (q (w 0xfc00940318286 0x1c0413a89c08027 0x23201fc7090df6 0x17b40ae80c5021e) (w 0x1dc009808b002a 0x19e009808b002a 0x1b7204dc04f00b5 0x1b3c3668615005e)) (q (w 0x2b143b68050805f 0xbc28183351302 0x15ac2c285bd0052 0x1ebc2f6854d0a8e) (w 0x184c000402980ee 0xfbc03c807507ae 0x122017c01300de 0x69c187821f03aa)))) (q (q (q (w 0x1f4000819b0332 0x11e00a8013008e 0x1cc04780e10fa9 0x1ec0ea821f034e) (w 0x11c157831505ce 0x15342a3856b0b0a 0x4c045807700ce 0x28da03cc02f002a)) (q (w 0x64410b8079005e 0x151c3fa40798302 0x1df4318869f00a2 0x1ee03b84f902da) (w 0x1b2c205845b06b5 0x185401286db000a 0x2ab403d86790d9e 0x4c130883f0836))) (q (q (w 0x1e44118475002a 0x163ef883d0322 0xa615880cb0051 0x151c23f805110a1) (w 0xfea028c5ed0662 0x12241a083fd0952 0xdac02880c50032 0x94369840d086a)) (q (w 0x2b1401486790d9e 0x1dc20183351302 0x1e44bf8013002a 0x261c002883d0322) (w 0x9243e64005800a 0x4c00a841d0006 0x1600288308033 0x87415781a700f9))))) (q (q (q (q (w 0x4c00a822f0f92 0x1bfc217809a8053 0x263c1ad84510c76 0x1c0430c870d0816) (w 0x151c2de8013013e 0x146002819100ce 0x161401484c30005 0x19c2a6856b0a8e)) (q (w 0x4c045801500ee 0x141c023407b8322 0x1e4028807b0186 0x22c00a807700de) (w 0x19c2a6856b0026 0x1bf4028c0050322 0x1f62618aec80f7 0x1ec014808f8faa))) (q (q (w 0x151c2b5858500a2 0x5403380770a9a 0x4c00281910116 0xabc173800080a3) (w 0x1074001801905ca 0xa94009808b002a 0x20b43318013013e 0x1e40c880510cb2)) (q (w 0x16140144001800a 0x1dc2a685470ad6 0x4c045801500ce 0x20c0438634800b) (w 0x200cc2e705f6 0x1262014c4c7073e 0xa7c26a85cd045a 0x1641d3891d0752)))) (q (q (q (w 0x16f42a68857063a 0x12cc06585ed0a8e 0xb3c036862080a3 0xf9400e83fd0036) (w 0x5403b860f0026 0x254365401b874e 0x1f7c00e802507fa 0x4c00a83a70086)) (q (w 0x1b5c25986cd0cf2 0x1b1c30a86dd0daa 0x13e4028401d8b0e 0x9600881c5155a) (w 0x18cc31184b30035 0x130c23a8003004a 0x54000800b0026 0x401480110fbe))) (q (q (w 0x7400080111046 0x11d400a80290022 0x4441880010986 0x400887e10002) (w 0x14a000c001004e 0x270200dc02b005a 0xc543808709061a 0x28da00ec5850b7a)) (q (w 0xb9c00e854700ce 0x234004804f00fe 0x3640d682af0582 0x264260800d012e) (w 0x131c0c0808b0126 0xfa004c0010026 0x24403f8071099a 0x1d45068219095a)))))) (q (q (q (q (q (w 0x11c15782c70582 0x151c2b585850b7a 0x5403380770a9a 0x4c017808b0002) (w 0x240c0802f146e 0x3601c80098982 0x406a80d90309 0xa9c0268022803b)) (q (w 0x104019801d00e6 0x4009806f0092 0x260048163001a 0x3606281a30fbd) (w 0x20f456181df1045 0x25840fb401d802a 0x1b0c36686db0dae 0x3200ec015003a))) (q (q (w 0x12c402f400d853a 0x44c02d84d9085e 0x151c2de85490bfe 0x263c0fd88a28047) (w 0x13c4c98ad905f6 0x16142de8023021e 0x2ab42a485470a82 0x894007869f0efa)) (q (w 0x342f6400f8742 0x4ec1d183a5001e 0x20fc411816d00ee 0xaac00e8015107a) (w 0x4c02287df0026 0xdc1e3803c801b 0x16f420c839b0062 0x15342a388470b46)))) (q (q (q (w 0x3e3be84350a92 0x122410881ab01cd 0x3c2f680c50942 0x16cc112864d021e) (w 0x1dc0b6836b114a 0x40748013002a 0x208c21a84f907ca 0x20fc20d8a7f155a)) (q (w 0x74009801f107a 0x3e3ef8009001a 0x2ec33d80e708c9 0x54c0a8806100d6) (w 0x1b1c2d9810f02e6 0x10d400080150b0e 0x1f7c3658013003e 0x143417382fb0c6e))) (q (q (w 0x1b6c36e86cb086a 0x3c36186cd0daa 0x20c43f08009001a 0x37401d8072801b) (w 0x3e009806f0002 0x1f5437e800500f9 0x37402b401d801e 0x1bf41ad836b086a)) (q (w 0x8e38087070dfe 0x5c18a83930ced 0xa3c06181b5010a 0x1cc04684a1055e) (w 0x14fc06e8a030a22 0x23c009806f0002 0x27c00e8023000a 0x1dc2a385850b7a))))) (q (q (q (w 0x22c004800100ce 0x1600a8013001a 0x1432007c00f1059 0x207c51b882d0032) (w 0x198c338800f013e 0x4c00680050cb2 0x2832002c0350012 0x5400380810036)) (q (w 0x400281790026 0x1400980110042 0x1426380110fbe 0x2600280110fc2) (w 0x204044802d12b1 0x40028179000e 0x361788004800f 0x1a007c065000d))) (q (q (w 0x12c0a940078012 0x40bc801500d2 0x29fa00bc00500ba 0x11941fe88230202) (w 0x5c02a806305fe 0x440008003003e 0x1f7c0098015000a 0x2400688310016)) (w 0x71400380050022 0x1400887e1000a 0x3 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1966112),(2,192),(4,219),(7,16175022273),(8,1581239),(28,1490977)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570493 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (w 0x2001c00f0009 0x1400880030072 0x12 0x0)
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h72 h79 h95 h97 h103 h112 h119 h124 h125 h126
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u128 := (R u127 (R u119 Z3250 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2570493 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u82 Z1103 82),Z2230,Z3875⟩,⟨(R u72 Z385 72),Z1311,Z2623,(R Z3993 u103 103)⟩,⟨Z610,Z1529,(R u63 (R u59 Z3035 59) 63),(R Z4070 u112 112)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1917 34),Z3596,(R Z4152 u126 126)⟩⟩,⟨⟨(R u65 Z116 65),(R u119 Z1168 119),Z2307,Z3930⟩,⟨(R u1 Z421 1),Z1370,(R (R Z2721 u55 55) u61 61),(R Z4014 u124 124)⟩,⟨Z650,(R (R Z1656 u95 95) u128 128),Z3317,Z4097⟩,⟨(R u82 Z912 82),Z2011,Z3682,(R u82 Z912 82)⟩⟩,⟨⟨(R u1 Z200 1),(R u72 Z1222 72),Z2362,Z3951⟩,⟨(R Z509 u66 66),Z1423,(R u127 (R u119 Z2834 119) 127),Z4034⟩,⟨Z703,Z1746,Z3452,Z4116⟩,⟨(R u18 Z983 18),Z2109,Z3761,(R u18 Z983 18)⟩⟩,⟨⟨(R u72 Z275 72),Z1273,(R Z2539 u97 97),(R Z3971 u79 79)⟩,⟨Z558,(R (R Z1496 u95 95) u125 125),(R (R Z2960 u123 123) u125 125),Z4051⟩,⟨Z777,(R u98 Z1837 98),Z3505,(R Z4135 u112 112)⟩,⟨Z1051,(R u98 Z2161 98),Z3826,Z1051⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z1114 82),Z2241,Z3881⟩,⟨(R u72 Z395 72),(R u82 Z1323 82),(R u119 Z2639 119),Z3998⟩,⟨Z614,Z1540,(R u59 Z3073 59),Z4075⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1936 98),Z3617,(R Z4156 u124 124)⟩⟩,⟨⟨(R u65 Z126 65),Z1186,(R (R Z2325 u111 111) u125 125),Z3934⟩,⟨(R u65 Z437 65),(R Z1391 u123 123),(R u119 Z2727 119),Z4020⟩,⟨Z654,(R u34 (R u1 Z1668 1) 34),Z3325,(R Z4104 u103 103)⟩,⟨Z941,Z2028,Z3697,Z941⟩⟩,⟨⟨(R u1 Z212 1),Z1226,(R (R Z2379 u112 112) u126 126),Z3957⟩,⟨Z517,Z1432,(R u127 (R u119 Z2847 119) 127),Z4039⟩,⟨Z714,Z1792,Z3462,Z4120⟩,⟨(R u82 Z999 82),(R u34 Z2125 34),Z3765,(R u82 Z999 82)⟩⟩,⟨⟨(R u72 Z287 72),Z1282,(R u34 (R u18 Z2560 18) 34),(R Z3975 u79 79)⟩,⟨Z565,Z1501,Z2966,(R Z4056 u112 112)⟩,⟨Z784,Z1852,Z3538,(R (R Z4139 u112 112) u124 124)⟩,⟨Z1063,(R u59 Z2178 59),Z3831,Z1063⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1121 82),Z2258,Z3921⟩,⟨(R u72 Z402 72),(R u82 Z1331 82),Z2653,Z4006⟩,⟨Z621,Z1606,(R u59 Z3080 59),(R Z4079 u103 103)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1944 98),Z3632,(R Z4161 u126 126)⟩⟩,⟨⟨(R u65 Z130 65),Z1197,Z2330,(R Z3938 u124 124)⟩,⟨(R u65 Z447 65),Z1400,Z2753,(R Z4025 u112 112)⟩,⟨(R Z666 u79 79),(R u34 (R Z1729 u2 2) 34),Z3337,(R Z4108 u103 103)⟩,⟨Z960,Z2064,Z3733,Z960⟩⟩,⟨⟨(R u65 Z231 65),Z1235,(R (R Z2458 u47 47) u64 64),(R Z3961 u79 79)⟩,⟨Z529,(R Z1446 u124 124),(R (R Z2880 u55 55) u64 64),Z4043⟩,⟨Z720,(R u34 Z1802 34),Z3467,(R Z4124 u112 112)⟩,⟨(R u82 Z1011 82),(R u34 Z2137 34),Z3801,(R u82 Z1011 82)⟩⟩,⟨⟨Z314,(R u18 Z1290 18),(R u98 (R u82 Z2586 82) 98),(R (R Z3979 u79 79) u124 124)⟩,⟨Z594,Z1507,(R (R Z3017 u124 124) u126 126),Z4061⟩,⟨Z796,Z1887,Z3553,Z4143⟩,⟨Z1072,Z2205,Z3854,Z1072⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1151 u31 31) u55 55),(R (R Z2297 u47 47) u61 61),Z3925⟩,⟨(R u1 Z408 1),(R u59 Z1350 59),Z2671,Z4010⟩,⟨Z632,(R (R Z1631 u31 31) u64 64),(R (R Z3198 u61 61) u64 64),Z4088⟩,⟨(R u82 Z906 82),(R (R Z1979 u47 47) u55 55),Z3641,(R Z4165 u124 124)⟩⟩,⟨⟨(R u72 Z185 72),Z1213,Z2339,Z3945⟩,⟨Z455,Z1407,Z2776,Z4030⟩,⟨Z694,(R u98 Z1739 98),Z3424,(R (R Z4112 u103 103) u124 124)⟩,⟨(R u18 Z971 18),Z2096,Z3741,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1264,Z2488,(R Z3966 u79 79)⟩,⟨Z546,(R (R Z1470 u31 31) u61 61),(R Z2911 u128 128),Z4047⟩,⟨Z735,(R u98 Z1827 98),Z3495,Z4129⟩,⟨Z1032,(R u98 Z2152 98),Z3809,Z1032⟩⟩,⟨⟨(R u72 Z329 72),(R u18 Z1302 18),(R u59 Z2602 59),Z3983⟩,⟨Z601,Z1515,(R u63 (R u59 Z3025 59) 63),Z4065⟩,⟨(R u72 Z820 72),(R (R Z1900 u97 97) u103 103),Z3589,Z4147⟩,⟨(R u18 Z1087 18),(R (R Z2221 u111 111) u123 123),Z3866,(R u18 Z1087 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1107 82),Z2233,Z3877⟩,⟨(R u72 Z389 72),(R u82 Z1316 82),(R u119 Z2632 119),(R Z3994 u103 103)⟩,⟨Z611,Z1532,(R u63 (R u59 Z3036 59) 63),Z4072⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1918 34),Z3613,Z4153⟩⟩,⟨⟨(R u65 Z117 65),(R Z1176 u95 95),Z2309,(R Z3931 u112 112)⟩,⟨(R u1 Z423 1),Z1381,(R (R Z2722 u55 55) u61 61),(R Z4016 u126 126)⟩,⟨Z651,(R (R Z1657 u95 95) u128 128),Z3318,(R Z4099 u124 124)⟩,⟨(R u82 Z914 82),Z2013,Z3684,(R u82 Z914 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1223,Z2364,(R Z3952 u112 112)⟩,⟨(R Z510 u66 66),Z1425,(R u127 (R u119 Z2837 119) 127),Z4035⟩,⟨Z705,Z1770,Z3456,Z4117⟩,⟨(R u18 Z985 18),(R Z2112 u97 97),Z3762,(R u18 Z985 18)⟩⟩,⟨⟨(R u72 Z276 72),Z1274,Z2541,(R (R Z3972 u79 79) u112 112)⟩,⟨(R Z559 u79 79),(R (R Z1497 u95 95) u125 125),(R (R Z2961 u123 123) u125 125),(R Z4053 u103 103)⟩,⟨Z780,(R u98 Z1839 98),Z3506,(R Z4136 u112 112)⟩,⟨Z1057,Z2166,Z3827,Z1057⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1115 82),Z2242,Z3918⟩,⟨(R u72 Z399 72),(R u82 Z1325 82),(R Z2644 u123 123),(R Z4000 u112 112)⟩,⟨Z616,(R Z1548 u126 126),(R u59 Z3074 59),Z4076⟩,⟨(R u18 Z887 18),(R u98 Z1938 98),Z3618,(R Z4157 u126 126)⟩⟩,⟨⟨(R u65 Z127 65),Z1187,(R (R Z2326 u111 111) u125 125),Z3935⟩,⟨(R u65 Z440 65),(R (R Z1392 u95 95) u123 123),(R u119 Z2738 119),(R Z4022 u103 103)⟩,⟨Z663,(R u34 (R u1 Z1669 1) 34),Z3327,(R (R Z4105 u103 103) u112 112)⟩,⟨Z948,(R u72 Z2053 72),Z3703,Z948⟩⟩,⟨⟨(R u65 Z225 65),(R u72 Z1227 72),(R (R Z2381 u112 112) u126 126),Z3958⟩,⟨Z518,Z1437,(R u127 (R u119 Z2850 119) 127),Z4040⟩,⟨Z716,(R (R Z1795 u97 97) u103 103),Z3463,Z4121⟩,⟨(R u82 Z1007 82),(R u34 Z2128 34),Z3774,(R u82 Z1007 82)⟩⟩,⟨⟨(R u72 Z288 72),Z1285,(R u34 (R u18 Z2561 18) 34),(R Z3976 u79 79)⟩,⟨Z588,Z1502,Z2978,Z4058⟩,⟨Z787,Z1866,Z3540,(R (R Z4140 u112 112) u126 126)⟩,⟨Z1064,(R u59 Z2180 59),Z3832,Z1064⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1126,(R (R Z2270 u112 112) u124 124),Z3922⟩,⟨(R u72 Z403 72),(R u82 Z1332 82),Z2654,Z4007⟩,⟨Z622,(R (R Z1628 u31 31) u64 64),(R u59 Z3081 59),Z4081⟩,⟨(R u82 Z901 82),(R u98 Z1948 98),Z3633,Z4162⟩⟩,⟨⟨Z141,Z1200,Z2331,(R Z3939 u126 126)⟩,⟨(R u65 Z449 65),Z1401,Z2755,Z4027⟩,⟨(R Z667 u79 79),(R u98 Z1735 98),Z3339,(R Z4109 u103 103)⟩,⟨Z961,Z2088,Z3735,Z961⟩⟩,⟨⟨(R u65 Z232 65),Z1248,(R (R Z2459 u47 47) u64 64),(R Z3962 u79 79)⟩,⟨Z536,Z1447,(R (R Z2881 u55 55) u64 64),Z4044⟩,⟨Z721,(R u34 Z1810 34),Z3488,Z4126⟩,⟨Z1021,(R u98 Z2145 98),Z3803,Z1021⟩⟩,⟨⟨Z315,(R u18 Z1293 18),(R u98 (R u82 Z2587 82) 98),(R (R Z3980 u79 79) u126 126)⟩,⟨Z595,Z1509,(R u63 (R u59 Z3019 59) 63),Z4062⟩,⟨(R u72 Z814 72),Z1888,Z3560,Z4144⟩,⟨Z1074,Z2211,Z3855,Z1074⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1153 u31 31) u55 55),(R (R Z2299 u47 47) u61 61),Z3926⟩,⟨(R u1 Z411 1),(R u59 Z1351 59),(R Z2694 u124 124),Z4011⟩,⟨Z633,(R Z1653 u95 95),(R (R Z3199 u61 61) u64 64),Z4091⟩,⟨(R u82 Z907 82),(R (R Z1982 u47 47) u55 55),Z3651,(R Z4166 u126 126)⟩⟩,⟨⟨(R Z191 u66 66),(R u72 Z1214 72),Z2341,Z3946⟩,⟨Z486,Z1413,Z2778,Z4031⟩,⟨Z695,(R u98 Z1740 98),Z3434,(R (R Z4113 u103 103) u126 126)⟩,⟨(R u18 Z972 18),Z2102,Z3756,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1265,Z2512,(R Z3967 u79 79)⟩,⟨Z547,(R (R Z1471 u31 31) u61 61),Z2912,(R Z4048 u124 124)⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1828 98),Z3496,(R Z4131 u124 124)⟩,⟨Z1038,(R u98 Z2154 98),Z3816,Z1038⟩⟩,⟨⟨(R u72 Z332 72),(R u18 Z1303 18),(R u59 Z2603 59),Z3984⟩,⟨Z605,Z1516,(R u63 (R u59 Z3029 59) 63),(R Z4067 u103 103)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1901 u97 97) u103 103),Z3591,Z4148⟩,⟨(R u18 Z1088 18),(R (R Z2222 u111 111) u123 123),Z3868,(R u18 Z1088 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1108 82),Z2236,Z3878⟩,⟨(R u72 Z391 72),(R u82 Z1319 82),(R u119 Z2633 119),Z3995⟩,⟨Z612,Z1534,(R u63 (R u59 Z3037 59) 63),Z4073⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1924 34),Z3614,Z4154⟩⟩,⟨⟨(R u65 Z118 65),Z1182,(R (R Z2323 u111 111) u125 125),Z3932⟩,⟨(R u1 Z424 1),(R (R Z1389 u95 95) u123 123),(R (R Z2724 u55 55) u61 61),Z4017⟩,⟨Z652,(R u34 (R u1 Z1663 1) 34),Z3319,(R Z4101 u126 126)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2016,Z3686,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u1 Z206 1),(R u72 Z1224 72),(R (R Z2376 u112 112) u126 126),Z3955⟩,⟨Z512,Z1426,(R u127 (R u119 Z2841 119) 127),Z4036⟩,⟨Z707,Z1780,Z3458,Z4118⟩,⟨(R u82 Z997 82),(R Z2115 u97 97),Z3763,(R u82 Z997 82)⟩⟩,⟨⟨Z281,Z1277,(R u34 (R u18 Z2551 18) 34),(R Z3973 u79 79)⟩,⟨(R Z560 u79 79),(R (R Z1499 u95 95) u125 125),(R (R Z2964 u123 123) u125 125),Z4054⟩,⟨Z781,(R u98 Z1840 98),Z3517,(R Z4137 u112 112)⟩,⟨Z1058,Z2170,Z3829,Z1058⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1119 82),Z2247,(R Z3919 u79 79)⟩,⟨(R u72 Z400 72),(R u82 Z1328 82),Z2647,Z4004⟩,⟨Z617,(R Z1551 u126 126),(R u59 Z3075 59),(R Z4077 u124 124)⟩,⟨(R u18 Z891 18),(R u98 Z1942 98),Z3619,Z4158⟩⟩,⟨⟨(R u65 Z128 65),Z1189,(R (R Z2328 u111 111) u125 125),Z3936⟩,⟨(R u65 Z443 65),(R (R Z1393 u95 95) u123 123),(R u119 Z2739 119),Z4023⟩,⟨Z664,(R u34 Z1719 34),Z3328,(R Z4106 u103 103)⟩,⟨Z951,(R u72 Z2056 72),Z3706,Z951⟩⟩,⟨⟨(R u65 Z226 65),(R u72 Z1228 72),Z2450,(R Z3959 u124 124)⟩,⟨Z519,(R Z1442 u124 124),(R u119 (R Z2855 u103 103) 119),(R Z4041 u112 112)⟩,⟨Z718,Z1799,Z3464,(R Z4122 u124 124)⟩,⟨(R u82 Z1009 82),(R u34 Z2131 34),Z3799,(R u82 Z1009 82)⟩⟩,⟨⟨Z293,Z1286,(R u98 (R u82 Z2577 82) 98),(R Z3977 u79 79)⟩,⟨Z590,Z1503,Z2989,Z4059⟩,⟨Z790,Z1874,Z3542,Z4141⟩,⟨Z1065,(R u59 Z2186 59),Z3848,Z1065⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1129,(R (R Z2275 u112 112) u124 124),Z3923⟩,⟨(R u72 Z404 72),Z1337,Z2664,Z4008⟩,⟨Z628,(R (R Z1629 u31 31) u64 64),Z3085,Z4083⟩,⟨(R u82 Z902 82),(R u98 Z1949 98),Z3637,(R Z4163 u124 124)⟩⟩,⟨⟨(R u72 Z172 72),Z1210,Z2332,(R Z3940 u79 79)⟩,⟨(R u65 Z450 65),Z1404,Z2756,Z4028⟩,⟨(R Z668 u79 79),(R u98 Z1736 98),Z3341,(R Z4110 u103 103)⟩,⟨Z963,Z2093,Z3738,Z963⟩⟩,⟨⟨(R u65 Z233 65),Z1259,(R (R Z2460 u47 47) u64 64),(R Z3964 u79 79)⟩,⟨Z541,Z1455,(R (R Z2883 u55 55) u64 64),Z4045⟩,⟨Z722,(R u34 Z1813 34),Z3489,Z4127⟩,⟨Z1023,(R u98 Z2148 98),Z3806,Z1023⟩⟩,⟨⟨Z318,(R u18 Z1297 18),Z2594,Z3981⟩,⟨Z599,Z1510,(R u63 (R u59 Z3023 59) 63),(R Z4063 u124 124)⟩,⟨Z815,Z1898,Z3568,Z4145⟩,⟨(R u18 Z1077 18),(R (R Z2217 u111 111) u123 123),Z3856,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1154 u31 31) u55 55),(R (R Z2300 u47 47) u61 61),(R Z3928 u103 103)⟩,⟨(R u1 Z417 1),(R u59 Z1361 59),(R Z2697 u124 124),Z4012⟩,⟨Z634,(R (R Z1654 u95 95) u128 128),(R (R Z3200 u61 61) u64 64),Z4093⟩,⟨(R u82 Z909 82),(R (R Z1983 u47 47) u55 55),Z3661,(R (R Z4167 u124 124) u126 126)⟩⟩,⟨⟨Z194,(R u72 Z1216 72),Z2343,(R Z3949 u103 103)⟩,⟨Z497,Z1418,(R Z2800 u126 126),(R Z4032 u124 124)⟩,⟨Z700,(R u98 Z1742 98),Z3439,Z4114⟩,⟨(R u18 Z981 18),Z2103,Z3758,(R u18 Z981 18)⟩⟩,⟨⟨Z244,Z1267,Z2525,(R (R Z3969 u79 79) u103 103)⟩,⟨Z548,(R (R Z1473 u31 31) u61 61),Z2958,(R Z4049 u126 126)⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1829 98),Z3498,(R Z4132 u126 126)⟩,⟨Z1039,(R u98 Z2157 98),Z3817,Z1039⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u18 Z1305 18),(R u59 Z2608 59),Z3986⟩,⟨Z606,Z1527,(R u63 (R u59 Z3030 59) 63),Z4068⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1904 u97 97) u103 103),Z3594,(R Z4149 u124 124)⟩,⟨(R u18 Z1094 18),Z2223,Z3873,(R u18 Z1094 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1113 82),Z2240,Z3879⟩,⟨(R u72 Z392 72),(R u82 Z1322 82),Z2636,Z3996⟩,⟨Z613,Z1538,(R u59 Z3042 59),Z4074⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1932 98),Z3615,Z4155⟩⟩,⟨⟨(R u65 Z125 65),Z1184,(R Z2324 u111 111),Z3933⟩,⟨(R u1 Z426 1),(R (R Z1390 u95 95) u123 123),(R (R Z2726 u55 55) u61 61),Z4019⟩,⟨Z653,(R u34 (R u1 Z1666 1) 34),Z3321,(R Z4103 u103 103)⟩,⟨Z917,Z2019,Z3688,Z917⟩⟩,⟨⟨(R u1 Z211 1),(R u72 Z1225 72),(R (R Z2378 u112 112) u126 126),Z3956⟩,⟨Z513,Z1428,(R u127 (R u119 Z2843 119) 127),(R Z4038 u103 103)⟩,⟨Z713,Z1781,Z3460,Z4119⟩,⟨(R u82 Z998 82),(R u34 Z2119 34),Z3764,(R u82 Z998 82)⟩⟩,⟨⟨Z282,Z1280,(R u34 (R u18 Z2557 18) 34),(R Z3974 u79 79)⟩,⟨(R Z564 u79 79),Z1500,Z2965,Z4055⟩,⟨Z783,Z1850,Z3536,(R Z4138 u112 112)⟩,⟨Z1059,(R u59 Z2173 59),Z3830,Z1059⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1120 82),Z2253,Z3920⟩,⟨(R u72 Z401 72),(R u82 Z1329 82),Z2652,Z4005⟩,⟨Z618,(R Z1552 u126 126),(R u59 Z3079 59),(R Z4078 u126 126)⟩,⟨(R u18 Z894 18),(R u98 Z1943 98),Z3620,(R Z4160 u124 124)⟩⟩,⟨⟨(R u65 Z129 65),Z1191,Z2329,Z3937⟩,⟨(R u65 Z446 65),Z1394,(R Z2751 u125 125),Z4024⟩,⟨(R Z665 u79 79),(R u34 Z1720 34),Z3335,(R Z4107 u103 103)⟩,⟨Z952,(R (R Z2058 u103 103) u112 112),Z3726,Z952⟩⟩,⟨⟨(R u65 Z227 65),Z1230,(R (R Z2456 u47 47) u64 64),(R Z3960 u126 126)⟩,⟨Z524,(R Z1444 u124 124),Z2859,Z4042⟩,⟨Z719,(R u34 Z1801 34),Z3465,(R Z4123 u126 126)⟩,⟨(R u82 Z1010 82),(R u34 Z2132 34),Z3800,(R u82 Z1010 82)⟩⟩,⟨⟨Z300,Z1287,(R u98 (R u82 Z2583 82) 98),(R Z3978 u79 79)⟩,⟨Z593,Z1504,(R (R Z3012 u124 124) u126 126),Z4060⟩,⟨Z793,Z1877,Z3543,Z4142⟩,⟨Z1069,(R u59 Z2190 59),Z3849,Z1069⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1132,Z2276,Z3924⟩,⟨(R u72 Z405 72),Z1341,Z2665,Z4009⟩,⟨Z630,(R (R Z1630 u31 31) u64 64),Z3091,(R Z4085 u112 112)⟩,⟨(R u82 Z903 82),Z1955,Z3639,(R Z4164 u126 126)⟩⟩,⟨⟨(R u72 Z184 72),(R u72 Z1211 72),Z2333,Z3944⟩,⟨(R u65 Z452 65),Z1406,Z2762,Z4029⟩,⟨(R Z670 u79 79),(R u98 Z1737 98),Z3375,(R Z4111 u103 103)⟩,⟨Z966,Z2094,Z3739,Z966⟩⟩,⟨⟨(R u65 Z237 65),Z1262,(R Z2461 u64 64),(R Z3965 u79 79)⟩,⟨Z542,(R (R Z1469 u31 31) u61 61),(R (R Z2884 u55 55) u64 64),Z4046⟩,⟨Z723,(R u98 Z1826 98),Z3493,Z4128⟩,⟨Z1027,(R u98 Z2151 98),Z3808,Z1027⟩⟩,⟨⟨Z320,(R u18 Z1299 18),(R u59 Z2596 59),Z3982⟩,⟨Z600,Z1513,(R u63 (R u59 Z3024 59) 63),(R Z4064 u126 126)⟩,⟨(R u72 Z817 72),(R (R Z1899 u97 97) u103 103),Z3582,Z4146⟩,⟨(R u18 Z1081 18),(R (R Z2219 u111 111) u123 123),Z3861,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1155 u31 31) u55 55),(R (R Z2302 u47 47) u61 61),Z3929⟩,⟨(R u1 Z420 1),Z1369,(R Z2699 u124 124),(R Z4013 u124 124)⟩,⟨Z643,(R (R Z1655 u95 95) u128 128),(R (R Z3201 u61 61) u64 64),Z4095⟩,⟨(R u82 Z910 82),(R (R Z1984 u47 47) u55 55),Z3680,(R u82 Z910 82)⟩⟩,⟨⟨(R u1 Z195 1),(R u72 Z1218 72),Z2345,Z3950⟩,⟨Z498,Z1421,(R Z2801 u126 126),(R Z4033 u126 126)⟩,⟨Z701,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3445,(R Z4115 u112 112)⟩,⟨(R u18 Z982 18),Z2106,Z3759,(R u18 Z982 18)⟩⟩,⟨⟨(R (R Z270 u2 2) u8 8),Z1268,(R Z2537 u97 97),(R Z3970 u79 79)⟩,⟨Z554,(R (R Z1495 u95 95) u125 125),(R (R Z2959 u123 123) u125 125),Z4050⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1836 98),Z3500,(R Z4134 u112 112)⟩,⟨Z1048,(R u98 Z2160 98),Z3823,Z1048⟩⟩,⟨⟨(R u72 Z380 72),(R u18 Z1306 18),(R u59 Z2614 59),Z3988⟩,⟨Z607,Z1528,(R u63 (R u59 Z3031 59) 63),Z4069⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1910 34),Z3595,(R Z4150 u124 124)⟩,⟨(R u18 Z1095 18),Z2229,Z3874,(R u18 Z1095 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
