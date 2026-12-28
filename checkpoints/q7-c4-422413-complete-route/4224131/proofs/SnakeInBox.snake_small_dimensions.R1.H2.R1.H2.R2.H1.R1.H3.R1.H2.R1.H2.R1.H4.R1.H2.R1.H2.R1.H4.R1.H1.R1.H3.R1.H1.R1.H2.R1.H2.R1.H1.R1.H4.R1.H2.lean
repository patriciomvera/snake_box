import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 548871) (lf 106115557187765) (lf 9298240007368016167116) (lf 15369420854)) (node (lf 1279072875734867994) (lf 15772377291) (lf 16980484317) (lf 15369715802)) (node (lf 58827026571307) (lf 53332287332377) (lf 3342661) (lf 58827026571307)) (node (lf 12416622771) (lf 106994141352965631956762658) (lf 15369175064) (lf 12416622771))) (node (node (lf 13892837519) (lf 21475369020) (lf 134706483716275) (lf 128655343566906)) (node (lf 87971601793166) (lf 113813011087502) (lf 1135043461647171776) (lf 15436914790)) (node (lf 7315234859) (lf 1558296054712582170) (lf 3318163) (lf 7315234859)) (node (lf 101717107859607) (lf 7047274535) (lf 15369207836) (lf 101717107859607))) (node (node (lf 47832447049751) (lf 1679561) (lf 139104664576181) (lf 13825065027)) (node (lf 10773348927599370633250) (lf 133055269994707) (lf 3522847) (lf 138554169589866)) (node (lf 96218744414351) (lf 68725987057749) (lf 3457387) (lf 96218744414351)) (node (lf 66524816023577) (lf 132506789404841) (lf 126454441230366) (lf 66524816023577))) (node (node (lf 50029859676187) (lf 15638012103) (lf 8121131097) (lf 128656685744206)) (node (lf 100067236446375) (lf 5839151175) (lf 3211577) (lf 100067236446375)) (node (lf 1080969475564863656) (lf 139103322218653) (lf 3375485) (lf 1080969475564863656)) (node (lf 103916399648923) (lf 1062978719843958954) (lf 11677491246) (lf 103916399648923)))) (node (node (node (lf 1269901) (lf 139100906021045) (lf 1974385) (lf 133053121708086)) (node (lf 121508719763613) (lf 893005) (lf 139104127525053) (lf 133055537627226)) (node (lf 10994736881380184383522) (lf 123709622509769) (lf 3359055) (lf 10994736881380184383522)) (node (lf 12685090997) (lf 133056343867619) (lf 133051108442136) (lf 12685090997))) (node (node (lf 3422773267) (lf 12953559201) (lf 134156727763122) (lf 12885450816)) (node (lf 123705863954589) (lf 794703) (lf 3350935) (lf 16242221170)) (node (lf 15906218155) (lf 120960977617098) (lf 3514795) (lf 15906218155)) (node (lf 101167352037526) (lf 128108608413863) (lf 133051376877596) (lf 101167352037526))) (node (node (lf 118209782210711) (lf 1876173) (lf 991335) (lf 15435874371)) (node (lf 1482925) (lf 5704933397) (lf 3326245) (lf 136355683172466)) (node (lf 96768768655502) (lf 123709890977997) (lf 3342701) (lf 96768768655502)) (node (lf 136901614297269) (lf 9150634525732254580904) (lf 136350046027806) (lf 136901614297269))) (node (node (lf 50031738740763) (lf 50033081294923) (lf 16712114409) (lf 138552290541646)) (node (lf 3825541159) (lf 119311441649815) (lf 3506491) (lf 3825541159)) (node (lf 102816619602099) (lf 8265136760400524181660) (lf 3506557) (lf 102816619602099)) (node (lf 102816283967642) (lf 62129722712109) (lf 126455514972206) (lf 102816283967642)))) (node (node (node (lf 1663119) (lf 106115557138589) (lf 16175145137) (lf 12482797626)) (node (lf 8117414155484147122316) (lf 15906611405) (lf 2072801) (lf 15369764960)) (node (lf 12550774955) (lf 136903762043033) (lf 3359063) (lf 12550774955)) (node (lf 1499191) (lf 893029) (lf 100066027552796) (lf 1499191))) (node (node (lf 116560313385109) (lf 869298094524989600) (lf 68727329415253) (lf 123158187999296)) (node (lf 1008911880453079196) (lf 925793) (lf 3383707) (lf 128658296356966)) (node (lf 15906218125) (lf 120410617757850) (lf 3309923) (lf 15906218125)) (node (lf 35737953558569) (lf 127558852591782) (lf 102265185058846) (lf 35737953558569))) (node (node (lf 117659959279767) (lf 118211393167559) (lf 942167) (lf 16643981379)) (node (lf 1368103) (lf 16443416787) (lf 3309867) (lf 1368103)) (node (lf 106114751783081) (lf 121510733455517) (lf 3482023) (lf 106114751783081)) (node (lf 136901614297241) (lf 1630362445917470794) (lf 13825064995) (lf 136901614297241))) (node (node (lf 12550643867) (lf 120410416455883) (lf 1121530463204868280) (lf 15369683030)) (node (lf 12416524455) (lf 118761685827734) (lf 3408193) (lf 12416524455)) (node (lf 102266796671155) (lf 9298167940976408625308) (lf 86871619387416) (lf 102266796671155)) (node (lf 35738222026781) (lf 110016382146554406048989228) (lf 102266795671606) (lf 35738222026781)))) (node (node (node (lf 909820593553129612) (lf 1581121) (lf 7852679251) (lf 123157785346106)) (node (lf 157232243359766) (lf 113813078204559) (lf 2040001) (lf 133055940280416)) (node (lf 15772016811) (lf 9150593986187708924056) (lf 3391835) (lf 15772016811)) (node (lf 3691405351) (lf 1941733) (lf 113260167282716) (lf 3691405351))) (node (node (lf 17044108140551) (lf 811075) (lf 139104933028083) (lf 131954281152576)) (node (lf 417827) (lf 133605092925651) (lf 3359007) (lf 138553901154406)) (node (lf 20267261994) (lf 53332555816989) (lf 3342697) (lf 20267261994)) (node (lf 35737953542169) (lf 66528037642281) (lf 117658348077086) (lf 35737953542169))) (node (node (lf 972878685320454294) (lf 117661570236615) (lf 712759) (lf 123159127523406)) (node (lf 100617059377319) (lf 16443482325) (lf 3457327) (lf 100617059377319)) (node (lf 132504104607913) (lf 139103322218709) (lf 3252619) (lf 132504104607913)) (node (lf 1414163272303001626) (lf 130307900137643) (lf 16107044899) (lf 1414163272303001626))) (node (node (lf 14698143899) (lf 14698520779) (lf 1711436585662906428) (lf 133055269191766)) (node (lf 15637881001) (lf 66526963769431) (lf 3178821) (lf 15637881001)) (node (lf 7852171315) (lf 15101304993) (lf 113259898847256) (lf 7852171315)) (node (lf 68723570860061) (lf 132507057873069) (lf 117659958689846) (lf 68723570860061))))) (node (node (node (node (lf 1161964990027153414) (lf 106115557187757) (lf 9298240007368016167084) (lf 126456051843126)) (node (lf 121506840682651) (lf 1053962173398221003) (lf 16980484285) (lf 126458467762266)) (node (lf 58827831877675) (lf 66526963769369) (lf 3162443) (lf 58827831877675)) (node (lf 12685058227) (lf 106994141370980030466244642) (lf 126454038577176) (lf 12685058227))) (node (node (lf 13892968591) (lf 21475369016) (lf 133605898215603) (lf 131953878499386)) (node (lf 87971601760398) (lf 6510207053) (lf 3162371) (lf 15705350250)) (node (lf 7315365933) (lf 1558295504352788506) (lf 3375457) (lf 7315365933)) (node (lf 100617327796375) (lf 6913024039) (lf 126454307012636) (lf 100617327796375))) (node (node (lf 100615985504407) (lf 1745097) (lf 9298262528114529304756) (lf 14362001475)) (node (lf 1417385) (lf 133055538430163) (lf 3178789) (lf 133057014022256)) (node (lf 792729753094504590) (lf 68725987057741) (lf 3506539) (lf 792729753094504590)) (node (lf 94300641405253634983526424) (lf 136904835915977) (lf 128653464518686) (lf 94300641405253634983526424))) (node (node (lf 50029725442067) (lf 15638143177) (lf 8121131065) (lf 131955220676686)) (node (lf 126455515512999) (lf 5839151127) (lf 3359035) (lf 126455515512999)) (node (lf 1466419) (lf 139103053717661) (lf 3391869) (lf 1466419)) (node (lf 103366643826858) (lf 129207784521898) (lf 113261375242286) (lf 103366643826858)))) (node (node (node (lf 1663117) (lf 103916399599773) (lf 202317723697256) (lf 136351656640566)) (node (lf 121508719730837) (lf 7315628109) (lf 1139544861982818492) (lf 136354072559706)) (node (lf 102816082665643) (lf 136904298930391) (lf 3457359) (lf 102816082665643)) (node (lf 12416622741) (lf 133056612303075) (lf 136349643374616) (lf 12416622741))) (node (node (lf 5570256915) (lf 12953526449) (lf 133605831098546) (lf 113262583201856)) (node (lf 123705863954585) (lf 925775) (lf 3482023) (lf 16643981413)) (node (lf 12685025453) (lf 990912328639266970) (lf 3539297) (lf 12685025453)) (node (lf 100617260679318) (lf 127008828350631) (lf 136349911810076) (lf 100617260679318))) (node (node (lf 100066162573463) (lf 1876181) (lf 991319) (lf 15704342595)) (node (lf 1876141) (lf 7852466261) (lf 3162407) (lf 138555109113976)) (node (lf 96218677297294) (lf 139103322218715) (lf 3375473) (lf 96218677297294)) (node (lf 106115288719529) (lf 9150666052578913616040) (lf 138549069316126) (lf 106115288719529))) (node (node (lf 50031738707987) (lf 58829979639883) (lf 16712114361) (lf 119861129461846)) (node (lf 7046766631) (lf 118211661586583) (lf 3522875) (lf 7046766631)) (node (lf 133602945179827) (lf 9298167940976811344028) (lf 3539325) (lf 133602945179827)) (node (lf 1548349) (lf 68726792478765) (lf 131953073193006) (lf 1548349)))) (node (node (node (lf 1400987) (lf 106115557073053) (lf 132506990739632) (lf 113262180548666)) (node (lf 8117414157133615890572) (lf 1062970472097464460) (lf 2072769) (lf 126458870415456)) (node (lf 129205167038635) (lf 136903762026649) (lf 3424599) (lf 129205167038635)) (node (lf 3825655859) (lf 958565) (lf 102265050841116) (lf 3825655859))) (node (node (lf 116560313417877) (lf 581699) (lf 68727597867093) (lf 15369502784)) (node (lf 1008911880453062808) (lf 1728595) (lf 3375389) (lf 131956831289446)) (node (lf 8707709976289488486540) (lf 1810525) (lf 3342691) (lf 8707709976289488486540)) (node (lf 35737953558553) (lf 127008761233574) (lf 105563719991326) (lf 35737953558553))) (node (node (lf 48932092846103) (lf 127007486189767) (lf 942135) (lf 16912449603)) (node (lf 30239724216359) (lf 14295916693) (lf 3326251) (lf 30239724216359)) (node (lf 132503030849705) (lf 139103053766861) (lf 3539313) (lf 132503030849705)) (node (lf 9150449853405299277976) (lf 1630362445917470762) (lf 14362001443) (lf 9150449853405299277976))) (node (node (lf 14698127515) (lf 129206509478091) (lf 2072701) (lf 126458199326806)) (node (lf 15637749927) (lf 118211594469526) (lf 3473729) (lf 15637749927)) (node (lf 133053122248883) (lf 1843297) (lf 100065759117336) (lf 133053122248883)) (node (lf 68723839311931) (lf 110016824868412175078228012) (lf 105565330604086) (lf 68723839311931)))) (node (node (node (lf 11611119757) (lf 175926223011896) (lf 64329148424243) (lf 12483076154)) (node (lf 19193389082) (lf 13893189830) (lf 1974497) (lf 136354475212896)) (node (lf 15772115115) (lf 1794139) (lf 3473755) (lf 15772115115)) (node (lf 3691307031) (lf 2007269) (lf 117658213859356) (lf 3691307031))) (node (node (lf 30238650343447) (lf 630851) (lf 136905641320661) (lf 133053792796736)) (node (lf 811043) (lf 133605361361107) (lf 3408159) (lf 131957099724906)) (node (lf 20267261990) (lf 68725718605909) (lf 3359083) (lf 20267261990)) (node (lf 66524816023605) (lf 13282196222757368004648) (lf 119857371365406) (lf 66524816023605))) (node (node (lf 972878685320454292) (lf 126457663258823) (lf 13798705061769037660214) (lf 13825253454)) (node (lf 127005338443943) (lf 1761367) (lf 3506479) (lf 127005338443943)) (node (lf 1080961229026328744) (lf 123709890928797) (lf 3449251) (lf 1080961229026328744)) (node (lf 1414163272302936090) (lf 129758144512202) (lf 16241279011) (lf 1414163272302936090))) (node (node (lf 14698373275) (lf 129207314800843) (lf 1711436585126035516) (lf 136353804124246)) (node (lf 1044936280432255142) (lf 53332287348761) (lf 3195205) (lf 1044936280432255142)) (node (lf 4094107701) (lf 15101272225) (lf 117657945423896) (lf 4094107701)) (node (lf 68723839311925) (lf 139104127639757) (lf 119858981978166) (lf 68723839311925))))) (node (node (node (node (lf 2617434119) (lf 106115557187741) (lf 9298226494919463764140) (lf 128655075131446)) (node (lf 121508719730843) (lf 6241755211) (lf 16980353213) (lf 128657491050586)) (node (lf 58827831894059) (lf 123709622509781) (lf 3244363) (lf 58827831894059)) (node (lf 12148170901) (lf 133606435250403) (lf 128653061865496) (lf 12148170901))) (node (node (lf 113811198828687) (lf 175926223011896) (lf 134156727894226) (lf 136351925076026)) (node (lf 87421510402190) (lf 7583948877) (lf 3293443) (lf 16107044965)) (node (lf 11879686315) (lf 121510733439179) (lf 3408225) (lf 11879686315)) (node (lf 101167352135846) (lf 128108608643271) (lf 128653330300956) (lf 101167352135846))) (node (node (lf 118208171548823) (lf 1876169) (lf 9298276040562678857908) (lf 14630469699)) (node (lf 1482921) (lf 133055538446547) (lf 3195173) (lf 136355548954736)) (node (lf 96768768688294) (lf 68725987057693) (lf 3539307) (lf 96768768688294)) (node (lf 106115288719541) (lf 136904835915945) (lf 131951999451166) (lf 106115288719541))) (node (node (lf 50031738724379) (lf 127557845983430) (lf 8121032761) (lf 133054732320846)) (node (lf 126456052383911) (lf 12617969311018801217558) (lf 3391803) (lf 126456052383911)) (node (lf 32439284441139) (lf 139103053652125) (lf 3416479) (lf 32439284441139)) (node (lf 103366643826842) (lf 1941613) (lf 117659421818926) (lf 103366643826842)))) (node (node (node (lf 1269903) (lf 139100906021037) (lf 16175177961) (lf 138550679928886)) (node (lf 6936696433977169445004) (lf 14832738507) (lf 2072825) (lf 138553095848026)) (node (lf 11745468587) (lf 123709622509721) (lf 3539279) (lf 11745468587)) (node (lf 16443187381) (lf 827491) (lf 138548666662936) (lf 16443187381))) (node (node (lf 5570453523) (lf 12953526433) (lf 2007157) (lf 117660629778496)) (node (lf 123708011454623) (lf 7584096333) (lf 3514795) (lf 16644874360)) (node (lf 15906250925) (lf 120960977617050) (lf 3162467) (lf 15906250925)) (node (lf 1515577) (lf 127558852821190) (lf 138548935098396) (lf 1515577))) (node (node (lf 117658348617879) (lf 125358554317000) (lf 991287) (lf 16107044931)) (node (lf 1876149) (lf 14564368595) (lf 3309863) (lf 1876149)) (node (lf 106114751783085) (lf 123709890977949) (lf 3408241) (lf 106114751783085)) (node (lf 101717107875993) (lf 1925227) (lf 12214255651) (lf 101717107875993))) (node (node (lf 10671595675) (lf 12175256455500821782594) (lf 16712016057) (lf 123159664394326)) (node (lf 7046897705) (lf 118761685926086) (lf 3350935) (lf 7046897705)) (node (lf 133603213615283) (lf 9298167940976811278492) (lf 3383707) (lf 133603213615283)) (node (lf 35738222026805) (lf 68727060930637) (lf 133052584837166) (lf 35738222026805)))) (node (node (node (lf 1663131) (lf 9298023808194401697964) (lf 1990771) (lf 117660227125306)) (node (lf 1302559) (lf 1695823) (lf 2040049) (lf 128657893703776)) (node (lf 12550791339) (lf 136904298930377) (lf 3539287) (lf 12550791339)) (node (lf 3825655847) (lf 1876195) (lf 105563585773596) (lf 3825655847))) (node (node (lf 1237015) (lf 614467) (lf 68727597867061) (lf 126456722931776)) (node (lf 319523) (lf 102158438002440724053245970) (lf 3391773) (lf 133056342933606)) (node (lf 1433647) (lf 53332555817045) (lf 3178857) (lf 1433647)) (node (lf 66524816023607) (lf 1908841) (lf 10603749406) (lf 66524816023607))) (node (node (lf 972865490711134356) (lf 127008023060679) (lf 843863) (lf 117661569302606)) (node (lf 56628540203047) (lf 14832836821) (lf 3359023) (lf 56628540203047)) (node (lf 132504104607919) (lf 121510733389981) (lf 3309941) (lf 132504104607919)) (node (lf 1531963) (lf 1630362445917274154) (lf 15033172003) (lf 1531963))) (node (node (lf 120409073885339) (lf 13893214411) (lf 1711436585663037532) (lf 128657222615126)) (node (lf 12416589993) (lf 1777753) (lf 3506497) (lf 12416589993)) (node (lf 133053390684339) (lf 193520556802136) (lf 102264782405656) (lf 133053390684339)) (node (lf 68723570860085) (lf 139104396091627) (lf 12214362166) (lf 68723570860085)))) (node (node (node (lf 13758603405) (lf 175926223011896) (lf 7718330451) (lf 15369453626)) (node (lf 19193389078) (lf 13893189774) (lf 1974465) (lf 138553498501216)) (node (lf 1417261) (lf 1558296054712647754) (lf 3490139) (lf 1417261)) (node (lf 101717107957927) (lf 1892455) (lf 119857237147676) (lf 101717107957927))) (node (node (lf 47830836387863) (lf 696387) (lf 136905641320629) (lf 136352327729216)) (node (lf 368681) (lf 133605361377491) (lf 3473695) (lf 133056611369066)) (node (lf 166029410254886) (lf 68725718605901) (lf 3391851) (lf 166029410254886)) (node (lf 35737953443865) (lf 136905372803303) (lf 123155906297886) (lf 35737953443865))) (node (node (lf 1269787) (lf 126458200129735) (lf 2039929) (lf 15369617486)) (node (lf 127005875314855) (lf 5973401683) (lf 3522863) (lf 127005875314855)) (node (lf 1080969475564880044) (lf 139103322218701) (lf 3187075) (lf 1080969475564880044)) (node (lf 1414162721943142426) (lf 129758144512170) (lf 16643981347) (lf 1414162721943142426))) (node (node (lf 981886983952629915) (lf 14698537163) (lf 16980549869) (lf 138552827412566)) (node (lf 1400875) (lf 66526426882073) (lf 3227973) (lf 1400875)) (node (lf 7852204085) (lf 1859683) (lf 119856968712216) (lf 7852204085)) (node (lf 68723839311917) (lf 139104127639725) (lf 123157516910646) (lf 68723839311917))))) (node (node (node (node (lf 1171597) (lf 103916399665309) (lf 9298240007367613317292) (lf 131953610063926)) (node (lf 103914654638221) (lf 761933) (lf 139104664395965) (lf 131956025983066)) (node (lf 10994736874783114616866) (lf 136903762043093) (lf 3293515) (lf 10994736874783114616866)) (node (lf 16443154611) (lf 128658297356515) (lf 131951596797976) (lf 16443154611))) (node (node (lf 1812127763) (lf 12953559217) (lf 134156727894194) (lf 138550948364346)) (node (lf 88521357631641) (lf 7584096335) (lf 3326211) (lf 16108003440)) (node (lf 12684992683) (lf 121510733373595) (lf 3490145) (lf 12684992683)) (node (lf 101167352135830) (lf 128108608643239) (lf 131951865233436) (lf 101167352135830))) (node (node (lf 118209782161559) (lf 1745101) (lf 991347) (lf 15033172035)) (node (lf 1876137) (lf 5973385299) (lf 3309861) (lf 138554572243056)) (node (lf 96768768688270) (lf 123709890978005) (lf 3309933) (lf 96768768688270)) (node (lf 101717107974297) (lf 8855486620552901755048) (lf 133051511095326) (lf 101717107974297))) (node (node (lf 50029859659795) (lf 1663051) (lf 8120901689) (lf 136353267253326)) (node (lf 1384489) (lf 119311441748119) (lf 3473723) (lf 1384489)) (node (lf 92487031301390908245950482) (lf 9298167940976811344076) (lf 3473789) (lf 92487031301390908245950482)) (node (lf 103366643761306) (lf 68727060930667) (lf 123156980039726) (lf 103366643761306)))) (node (node (node (lf 1400975) (lf 139100906021021) (lf 16175177905) (lf 105565599039546)) (node (lf 8117414157133615939732) (lf 15906480331) (lf 2072817) (lf 15033213024)) (node (lf 129204361732267) (lf 136903762043081) (lf 3162451) (lf 129204361732267)) (node (lf 16443220149) (lf 860261) (lf 86871887822876) (lf 16443220149))) (node (node (lf 15944596496403) (lf 12953460897) (lf 68727597867123) (lf 119859653066816)) (node (lf 123705863938201) (lf 794701) (lf 3547567) (lf 16913309820)) (node (lf 15906349229) (lf 120960977551514) (lf 3195235) (lf 15906349229)) (node (lf 35737953558581) (lf 127558852821158) (lf 100066161770526) (lf 35737953558581))) (node (node (lf 117659959230615) (lf 1630279) (lf 942183) (lf 16241279043)) (node (lf 125356406571176) (lf 14832804051) (lf 3162411) (lf 125356406571176)) (node (lf 132503030849709) (lf 139103053766869) (lf 3457393) (lf 132503030849709)) (node (lf 136901614297257) (lf 59930564976683) (lf 12482723875) (lf 136901614297257))) (node (node (lf 102815008792731) (lf 12175328513094859710530) (lf 16711884985) (lf 14362124374)) (node (lf 11879653543) (lf 118761685926038) (lf 3375425) (lf 11879653543)) (node (lf 133603213631667) (lf 9298154428528259072156) (lf 85772107743256) (lf 133603213631667)) (node (lf 35738222026797) (lf 68727060930605) (lf 136351119769646) (lf 35738222026797)))) (node (node (node (lf 1663147) (lf 9298023808193998979228) (lf 7852679267) (lf 119859250413626)) (node (lf 157232243359766) (lf 183623744045126) (lf 2040033) (lf 131956428636256)) (node (lf 129205167055019) (lf 136903761928345) (lf 3359067) (lf 129205167055019)) (node (lf 3825655831) (lf 1908965) (lf 10469531676) (lf 3825655831))) (node (node (lf 17044108140563) (lf 680003) (lf 112434528969722038816768052) (lf 128655746220096)) (node (lf 352291) (lf 120410953392339) (lf 3490077) (lf 136354877866086)) (node (lf 166029410254886) (lf 68725987057755) (lf 3211625) (lf 166029410254886)) (node (lf 66524279136281) (lf 66528037642343) (lf 113260301500446) (lf 66524279136281))) (node (node (lf 7969822190145161576596) (lf 127008023109831) (lf 843831) (lf 119860592590926)) (node (lf 88859811120682653817520134) (lf 16443449557) (lf 3408175) (lf 88859811120682653817520134)) (node (lf 132504104607917) (lf 139103053766813) (lf 3211639) (lf 132504104607917)) (node (lf 1414163272303001642) (lf 1630361895557480490) (lf 15435874339) (lf 1414163272303001642))) (node (node (lf 12550660251) (lf 129207314784459) (lf 1711436585663037500) (lf 131955757547606)) (node (lf 15637815465) (lf 53332287348821) (lf 3522881) (lf 15637815465)) (node (lf 1482805) (lf 15101305049) (lf 105563317338136) (lf 1482805)) (node (lf 68723570860077) (lf 132507057873101) (lf 113261912113206) (lf 68723570860077)))) (node (node (node (lf 11745353871) (lf 175926223011896) (lf 7718330419) (lf 126456320278586)) (node (lf 87971601793174) (lf 13893157006) (lf 1843393) (lf 15435874405)) (node (lf 4094009387) (lf 1558296054712647706) (lf 3539291) (lf 4094009387)) (node (lf 101717107957911) (lf 7047274595) (lf 123155772080156) (lf 101717107957911))) (node (node (lf 47832447000599) (lf 1459221260487196738) (lf 139104664576213) (lf 138551351017536)) (node (lf 434221) (lf 119861130461395) (lf 3490079) (lf 136355146301546)) (node (lf 97318524477583) (lf 68725718605853) (lf 3441003) (lf 97318524477583)) (node (lf 66524816023593) (lf 132506789404873) (lf 10604027934) (lf 66524816023593))) (node (node (lf 32437673631771) (lf 14564270279) (lf 8121131113) (lf 126457662455886)) (node (lf 127005875364007) (lf 5973401623) (lf 3162419) (lf 127005875364007)) (node (lf 1080969475564880040) (lf 123709890863261) (lf 3219847) (lf 1080969475564880040)) (node (lf 103916399648939) (lf 129758144315562) (lf 105564793733166) (lf 103916399648939))) (node (node (lf 10478164998020038606868) (lf 15772278987) (lf 16980549821) (lf 123159932829786)) (node (lf 32438747504683) (lf 66526963769429) (lf 3293509) (lf 32438747504683)) (node (lf 7852236853) (lf 106993846205060452603936802) (lf 123155503644696) (lf 7852236853)) (node (lf 68723839311901) (lf 132507057627309) (lf 12214640694) (lf 68723839311901))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfca366c2bd05d9 0xa9c33343f38722 0x182a367c6c50d36 0x15b425c46d188ae) (w 0x264369c4ef0973 0x1b5e007829c8dab 0x13ba36cc3030b05 0x1b4c11046db8ada)) (q (w 0x1a5c18185868dbb 0x1a404c46df8d8a 0x1a4c224869a8dc3 0x13de25784f68dc7) (w 0x1b6434946e58446 0x12b427a46d98d6e 0x1862373c4bf0446 0xe141d646e980d2))) (q (q (w 0x1bb62b684d48dd7 0x1bbe36284490d65 0x274378c4b90a45 0x1b4622486d08de7) (w 0x180a37ac4490d89 0x1b4636886b7089a 0x138a37bc27f0535 0xac435944e38ada)) (q (w 0x1bee15885c48df3 0xf7a37ec4570c0d 0x9cc23e86ff8dae 0x9ce1cd8251049a) (w 0x1bda380c4490d25 0x19ca139c43f04e6 0x1b6c26a46f78892 0x11f413f83da8e07)))) (q (q (q (w 0x1c141c286f68e0b 0x9ce24682730cf6 0x69a37bc2eb0535 0x95c14d4705835a) (w 0x1c2607983ca8e0f 0x1244385c2b10d29 0x9ce24782730d76 0xa7a386c56d0a95)) (q (w 0x3414e470f8022 0x1c4e13e832f0e23 0x130237fc27f0dfd 0x45c0a544c1895e) (w 0x1c5e158869a8e2b 0x1244247848d0d8a 0x1c6e0b781a68e33 0x9ce139844b0e31))) (q (q (w 0x1c6625884d50271 0x1c7626c85510979 0x1c7e30c82b10c45 0xac4390c44b0d89) (w 0x1c96225869a8e47 0x6aa393c035034d 0xac431c472981a2 0x112422586728e57)) (q (w 0x1adc22a867a8e5b 0x1a404d472d8e5a 0x17bc22585e48e5f 0x112c22c860a8e63) (w 0x19ec22685f88e67 0x41409c47358e66 0x1a241c286828e6f 0x137a344c4470892))))) (q (q (q (q (w 0x3040b384c30aba 0x137e02480a482cf 0xae417782d70849 0x1cee0f9821c8e73) (w 0x11da39ec18d0889 0x102a0fac43503ea 0xec04e473f8772 0x1d0e0c081708e83)) (q (w 0xeba3a2c4e309dd 0x18d41de874781be 0x18f431c85df0be6 0x1d26369809c877b) (w 0x114051474b8442 0x149e29485268e9b 0x1544285474f89ea 0x158c2b284f08ea3))) (q (q (w 0x145a3aac2210ea7 0x1d6629187578ada 0x13923adc4ad09d1 0x1d7e25d875d8aca) (w 0x15823adc75b0a39 0x12a428047618eae 0x9323b1c4c9047e 0xcba1acc35d06b2)) (q (w 0x13623b2c35304e2 0x13cc09d84d98956 0x12c426a813a8ecf 0x1da60b181d889ab) (w 0x1442289c55b0a25 0x112c36545118ada 0x11342fb455b8cfa 0x11642f9476b8cce)))) (q (q (q (w 0x11642dc476d8c5a 0x12bc26e476f8b5e 0x17e40da867a89bb 0x116430647718c5a) (w 0x1dd606f81aa8ee7 0x182a3bbc3530499 0x1de62fe85f905f2 0x12fa3bdc5650ac5)) (q (w 0x157c26244ad895a 0x19b225fc0c109c2 0x19c406744c58e4a 0x1c9635780ce89c3) (w 0x1df630a844b0c49 0x1dfe2dc844b0b91 0x1e062d7844d0b91 0x12a606084a90991))) (q (q (w 0x52a264c0230295 0x9f41974783801a 0x1e1e00f80a08f0b 0xe543c4c39b084d) (w 0x1e3600981e28f17 0x3c0f4478f83ca 0x1e4e3a782208f23 0x1e56010801f0bc5)) (q (w 0x2923cbc1170289 0x1e6e03b8799803e 0xf7a3cec0210c55 0x94052479f822e) (w 0x18f4223863a8f43 0x17cc226863c8f47 0x17f4226869a8f4b 0x10e621c84268f4f)))))) (q (q (q (q (q (w 0x8823d4c38507b9 0x15b428447ab8ece 0x1eb62b285188a13 0x12f23d7c257053d) (w 0x8c14f47b18ea2 0xa7c008829a8f67 0x1ede06f814a8f6b 0xa7c14e825d002e)) (q (w 0x7c42d647b98046 0x7c42d147bb83e6 0x1b9c04e47bd8c3e 0x1aac25f81c28f7f) (w 0x12fe0c280328387 0x1f061ca839b0849 0x8c3e1c115028d 0x4ec38e809c8f8b))) (q (q (w 0xffe1ff84128f8f 0x1f2622a844f0cf1 0x187c2e0805f0b45 0x1f36255854e8f97) (w 0x167c34e833f0cfd 0x49c09783de8f9f 0x15b62b6853a8fa3 0x1f4e0fc810503b5)) (q (w 0x14ea3b3c7670445 0x1c361e9840b0e1a 0x87a29dc6db0a75 0x15b42b047d58ea6) (w 0x6040c481e48faf 0x87c3a281d88fb3 0x130c2ae84a28fb7 0x404251c0c10006)))) (q (q (q (w 0x1f7e27782208fbb 0x8823f0c1ff0441 0xa723f1c1390e06 0x1dec2a647e584fa) (w 0x13942b284d68fcf 0x1fa60f9822089cb 0x1fae0d981b50b15 0x76a3f6c745043d)) (q (w 0x4142f747458e8a 0x12bc27547ef8c4a 0xe261ca8388895f 0xf8a275c4e30ac1) (w 0xf723f8c013002a 0x1fce23b80fd07ca 0xf8a3fac2ab0d2d 0x198a3fbc00f0022))) (q (q (w 0x12ac27947f98562 0x1fee07e814a8957 0x12ae11184ab0a9d 0x19622a7c34f0eed) (w 0x94414d47778ff2 0x15062a885408ffb 0x4ac0a344e789ce 0x3bc0a347ff824e)) (q (w 0x200e08283d49003 0x139e1ea84e703b5 0x143a29ec5650a79 0x140a287c4f90aba) (w 0x8fc13684f90aba 0x201613d83308a07 0x18f2403c3e708f5 0x94417841b7836e))))) (q (q (q (q (w 0xaac31c48098612 0x203615e83309017 0x203e07180f1034d 0x932408c2570541) (w 0x7e42ca48138692 0x205e16a824c902b 0xbba40cc0250539 0xc24126481b84be)) (q (w 0x30c0e9481d860a 0x2086167824c903f 0x18ac411c49b1015 0x209e1a38812904b) (w 0x5760af80c302b9 0x18aa0afc3790141 0x4640a54829853a 0x20b626c81389057))) (q (q (w 0x6aa417c0f101c5 0x158423d4831901e 0x63c22244b18962 0xaac3434487890e) (w 0x20d60b781aa9067 0x30241bc16f03d1 0xe541c347638ec6 0x20e612f8258870f)) (q (w 0xdb23c9c79306e9 0xbba1b5c36b048e 0xaac2f5436d857a 0x20f616c84249077) (w 0xbca41fc2bb065a 0x12cc040481b9036 0x210e37883749083 0x2116198828d0659)))) (q (q (q (w 0x12ea423c16f0855 0x5419448498aca 0x7fc10f484b865a 0x10161488404909b) (w 0x12c618e84b10a2d 0xdd2427c3e707a1 0x7cc306485185be 0x214e24c848d0be6)) (q (w 0x1b84424c8490a31 0x88a42ac0690642 0x18419048578382 0x63c0f1485984d6) (w 0x17c04c485b830e 0x1a74246869a90bb 0x218619b832090bf 0x85a400c8010295))) (q (q (w 0x1c42431c49f0922 0x1d641ba4711802a 0xf6a432c31f0eb3 0x5bc213486787f6) (w 0x21ae08d883690d3 0xf0606e83c1075d 0xdd2280c501047d 0x158c2b2886d8a4a)) (q (w 0x21be22485e88ac7 0x292438c71103cd 0x1d4c23d48738042 0x21de22485ee90eb) (w 0x17aa43cc2b10bd5 0x2622f5c2ab0936 0x142c14b487b8de2 0x13dc426450b8aa2))))))) (q (q (q (q (q (q (w 0x125443c45518a56 0x15462a8837490f3 0x21da43ec25b05d9 0x6922f4c5e9092e) (w 0x314071487781c6 0x157427c487f834a 0x69227cc23f0a5a 0x4c19748818396)) (q (w 0x3741d7488387c6 0x109a443c3c5110b 0x8fa444c43d02d6 0x1d6418e44fd89fa) (w 0xeb438483b28eb3 0x222e23184768e13 0x63c0f2488d843e 0x224636b83e2911f))) (q (q (w 0x22561c2889384fe 0xf1a44bc06903b9 0x13fc11f43c781e6 0x10ac0c3844489ff) (w 0x143c11f4899884a 0x1476294851c8a1f 0x145a44dc07b0661 0xc1443e45178db6)) (q (w 0xf7400b83da8db7 0x227e06881a4913b 0x26a450c25705d9 0x14642b288a38976) (w 0x110e1cd84428a33 0x111239ec39b0e79 0xe5c1e544458736 0x101e1cc84068797)))) (q (q (q (w 0x100a200c3990801 0xe5c1e444038732 0x121e16c84868793 0x9ba083c0b7020d) (w 0x8d4136426f846a 0x42605b810884db 0x10da1ddc38f0775 0xe441f844378726)) (q (w 0xad611b82b487e3 0xe0206bc0b501ad 0x2ec1bf43818176 0xe0e05d838286ff) (w 0x59a452c01f1055 0x17740e140b98172 0x70e05b87dc82cf 0xa252c4a50005))) (q (q (w 0x130c0604003894e 0x30626380c0894f 0x116a11fc4fb047d 0x159425a445b8aae) (w 0x12de29484b6896b 0x132a261c55d0a59 0x157426744c78aba 0x133e2af852e8997)) (q (w 0x13f211fc55f047d 0x148428344fb8ab2 0x129629084a489fb 0x134a27fc52109fd) (w 0x13b400144d389da 0xe0611c83808007 0xe0a1bfc23906fd 0xe341c043838472))))) (q (q (q (q (w 0xdfe1c6837e8703 0xe2a1c1c38d0705 0xe6c243438b872a 0x121e27b8220871b) (w 0xe141ed80170f51 0x141e0cf874289db 0x20f213cc279065d 0xb442154521859e)) (q (w 0x142c28d4529884e 0xa5c3d8809a8a17 0x14be0fe84a88a5b 0x19423d87610641) (w 0x1d8a2abc1f9067e 0xcfc42c45598772 0x157e12b87b48abb 0x17ac2f184970e62))) (q (q (w 0xdf421545658bd2 0x17ae3f384768bd3 0x26a3a1c16f0f1d 0x1f9e27787dd8972) (w 0x20f603481f3043e 0x17a2453c2b30851 0x1c122f4c1630566 0x147418f470582c6)) (q (w 0xf9c13584b09153 0x22b6424831e9157 0x101a457c6d3043d 0x22ce1f188b18252) (w 0x1c9a45ac03505e1 0x13fc2a3472782c6 0x13bc42b48b787e2 0x1d36055874c90af)))) (q (q (q (w 0xfb61f783ed0ec5 0xc7a45cc2b305dd 0x13fa45dc061067e 0x143c15a48bd8676) (w 0x143e135831c856b 0x93245fc04505dd 0xdd2460c36306ca 0xefc1d648c38a4e)) (q (w 0x9541d648c584aa 0x23261c288c4918f 0xf6a465c3851131 0xae421248cd870a) (w 0x13e41c0443f887e 0x1106220842689f3 0x233e1fb827707b5 0xf42468c1fd0441))) (q (q (w 0x14e2142c28b050a 0x954176428b8952 0x23562b1847891a7 0x1d3e10f874f06e9) (w 0x203246bc0350139 0xa0419748d980e6 0xa0444148db80f6 0xecc13083ae9107)) (q (w 0x111439e887e91bb 0x237e0f8879290ff 0xdd2470c18f0889 0x60c0b948e3868a) (w 0x23960f4817383ce 0x46c473c07103cd 0x23ae02e876891d3 0x179a476c1bf0e75)))))) (q (q (q (q (q (w 0x20ee41d82a90936 0x10cc1f681bf0439 0xfb623d8479086a 0x262477c16f0349) (w 0x6b410f48ad915a 0x23ce1a8824c91e3 0xa4445848f586aa 0xeba458c3db07c6)) (q (w 0x6040ba48f781c2 0x93247cc1ab0352 0xeb2183c30f060e 0xf0c463430f8786) (w 0xc5c189824c918f 0x9de13b88668627 0x1e4a18bc2b3117d 0x1f5423c486783e6))) (q (q (w 0x23f60b781e491f7 0x23fe21e816d0851 0x21da480c2bf0849 0x1b9428f487782de) (w 0x130c2534903863e 0x95c1d644c38706 0x1c3e3878706920b 0xcba2f3c8790bcd)) (q (w 0x94c14d487991ea 0x242613e8706920f 0x11c2485c24306d1 0xed4205490d85ce) (w 0x13fc2aa8436921f 0x15561468816886f 0x5fe0bf82cb086d 0x1092488c27f0539)))) (q (q (q (w 0x11d2489c2b90876 0x1cba0bfc47b02fe 0x179c2f748439086 0x17be13a87068bcf) (w 0x20ec2f1855f10dd 0x10437045e38bce 0x11ec1f284129077 0x11742f1873090df)) (q (w 0x9443da45e38bce 0x1cc614688208bcf 0xb0a410c163084d 0xf0c1324915859a) (w 0xc3e129830e84cb 0x178a48bc0ef01c1 0x1d6c0ed45e38aca 0x246e12886cc9233))) (q (q (w 0x69248ec25105d9 0x19418f491f82c6 0x1c261c287089243 0x11f422280c9080d) (w 0x249615485f69247 0xac42fe49278bfa 0x7ac0f385f09253 0x183410785909257)) (q (w 0x181a496c3370672 0x24b43c9492f8562 0x51a496c1e703d6 0x219a498c3df081e) (w 0xce446f4933866e 0x1cd412b86d0926b 0x183419b8792926f 0x1b42429c48d10a6))))) (q (q (q (q (w 0x17c442987350abe 0x5413e85fb125a 0x4540f34853802e 0x84429829c925b) (w 0x214c15385f690a7 0x24ee42989249273 0x182c10f846308f1 0x125427b877b0c1a)) (q (w 0x181c2958525091e 0x17c40f8893906ea 0x1e42fd833900ee 0xc7a49cc06d0b22) (w 0xc0c3ab8573062e 0x125430587791082 0x1c442fb82a70c0e 0x7c419c893905ea))) (q (q (w 0x1e42c885f10bf6 0xdcc02e806d00ee 0xf9c1ef8604862f 0x1fa4495484187ca) (w 0xaac303492b8442 0xaa42fe89398936 0x3f409c493d8bee 0x250618682f0927f)) (q (w 0x17f24a1c2ab0bed 0x13bc3f449458552 0x1cce24b8732928f 0x1cd44a4c495125d) (w 0x15424a5c5fd05b6 0xd143c94551868a 0x24a4303494d83fe 0x253e15386069253)))) (q (q (q (w 0x17f4497c49d125d 0x12543684951893e 0x25560e0860a92a7 0x250a4abc44f0c05) (w 0x256624d86070042 0x24924adc0450ae5 0x25664ac85fd0042 0x8824aec11703d1)) (q (w 0xc0c4ad495f83e2 0x1de61b9860b0ef2 0x18324adc38507c5 0x1244306496183fe) (w 0x258e19c833f0bfa 0x17ca4b2c1f908f5 0x1fa218bc317125e 0x17c4420892f90ea))) (q (q (w 0x181c03b8013002a 0x1e42fd89630936 0x183424f85f303fe 0x164418b85fd0922) (w 0x125c39a431780da 0x258e08d81e89083 0xaac2fb8937053d 0x256424b849b0c0e)) (q (w 0x107415682b492cf 0x213c16382dd0056 0x1d5c2b68861063a 0x1834495833709de) (w 0x1de424a848d0c0e 0x5c13e88530bf6 0xc5c05285ff0bea 0x17f44a885f312b2)))))))) (q (q (q (q (q (q (q (w 0x256414e826712ce 0x10744888604883b 0x123c4a7441d92b2 0x24ae0e0821e90a7) (w 0x256405287791275 0x17cc18b89670bfa 0x12544a7431792a2 0x17f420e85f7062e)) (q (w 0xa405c431792ce 0x1076011829c8053 0x24ee18181c10e9d 0x33a4acc7030271) (w 0x1fa24b3c20b040e 0x8824b4c1f30e8a 0x19c252496b83d6 0xd7c1ad824c80cf))) (q (q (w 0x25be0c181e892db 0x25842c8497183ce 0x12a21aec35f06ba 0x4fc48b4961837e) (w 0xb5c1668424922f 0xb3415f42d7870a 0x2004072814a92e7 0x204e16a881281cb)) (q (w 0xeba4bac4950c0d 0x2a4050497781b6 0x25ee0b681e292f3 0x22ce46683851165) (w 0x25f60b6843d084d 0x1f4a4bfc0db0289 0x18404d498180ca 0x1d94129824c9307)))) (q (q (q (w 0x261e24785c4930b 0x26262e282b10b79 0x7e43e984eb100d 0x262e2a7832c89d7) (w 0x7c43a2c7450441 0x263e0c18216931b 0x61c0b849918256 0x11da4c9c42b084a)) (q (w 0x97c12d499587d6 0x19624cbc2f305de 0x266e34b89998556 0x10aa4cec2bd0855) (w 0x267e15e8425030e 0x10aa251c11f0945 0x268615e899f02e2 0x6a24d1c11511c9))) (q (q (w 0x79430a49a581be 0x3924d3c1eb03e6 0xa7c14e8257002e 0xecc07980e09353) (w 0xa4420340e1875a 0x139627281d6875b 0xeca4d5c2630761 0x95412649ad84ae)) (q (w 0x26c612b80e0935f 0x3140788175034d 0x202071c8f901c6 0x12de0ec84e9096e) (w 0x26ce13383e507bd 0x129a2f5c5eb0815 0x241435044a78996 0x4da265c395072e))))) (q (q (q (q (w 0x99c1eb47038e06 0x26d6458832e920b 0x4f24dbc12f080d 0x95417844e589ca) (w 0x26ee17a82f09373 0xcba4dec2b10c31 0x26fe44d82c1059e 0x4dc0eb80d1123d)) (q (w 0xb024e0c4dd095e 0x35434942c1859e 0x27164ac82229387 0x271e12682bb1315) (w 0x1fa49fc6ed127d 0xf8a017c063005e 0x184a031c3dd051e 0xa9c315428f8556))) (q (q (w 0xa9c31849c98c62 0x273615386389397 0x270e15389c30bf9 0x17f24e7c1ff0b3d) (w 0x27462fb8607054e 0x274e34982a70d65 0x184c2db805f0b31 0xfe61fc83dc93ab)) (q (w 0x16dc4ebc2a70b79 0x272431c49d98b8a 0x2776158863093b7 0x1be434949df8c72) (w 0x278e15385b693c3 0x18c1ee89b703cd 0x5440a680ce936f 0x279e006814693cb)))) (q (q (q (w 0x184a4a7c94f0bed 0xac434849e98552 0x27b603b81e693d7 0x16da4f7c9e703cd) (w 0x1f5440349f18556 0x17124f9c1ff067e 0xaac31549f193e2 0x27de31980ce93eb)) (q (w 0x1cf621385290e79 0x18aa4fcc2a90c61 0x27f631889fb8552 0xeca4ffc8dd04b1) (w 0xe141d74a01870a 0x28160c481e29407 0x27d4503c48f0c71 0x3c40a24a098c7e))) (q (q (w 0xb3c15f4a0b81ea 0x27a64f48618941b 0x19a2507c2b10d4d 0xaac3624a118552) (w 0xf7250ac6671427 0xaa430c4a1787fa 0x42c3ff81e69433 0x28160c08a049437)) (q (w 0x50e07a80f10285 0x169a3fcc2a90ff1 0xce42d64a1d8562 0xa9c3434a1f866e) (w 0xa3e14786229443 0xe02511c49d0ff1 0x1a4a512c4a90a66 0x93c2854a278552)))))) (q (q (q (q (q (w 0x284434e450b863a 0x1ddc3fc87f49453 0x28ae04880b28feb 0x15e2516c2a90cad) (w 0x199a517c303054e 0x28be5178a318552 0x1b7a519c3450d19 0x28cc2ce46df945e)) (q (w 0xac43624a1f943e 0x28400781e6945f 0x444064a3380ee 0x28de1558578946b) (w 0x1952453c42d114d 0x28b433f4a398552 0x1a1c1558656945b 0x904121836e9477))) (q (q (w 0x1f3e50f87ce947b 0xbba51fc3e70b85 0x1cc1974a418096 0x3c0a44a438502) (w 0x291607a80f11416 0x16da1dbc3b70815 0x9ac2dd4a478552 0x292e13583209493)) (q (w 0x872526c0750659 0x1c624acc10512b2 0x4141e94719820a 0x294619b85ba949f) (w 0x294e131825f0dd5 0xf8a52ac0dd02e1 0xf141d74a5784fe 0x296e1e588f694b3)))) (q (q (q (w 0x16f252ec2ab0b89 0xaa42e28a5f8936 0x225644a85b70556 0x26da530c1a902e1) (w 0xefc1264a63892a 0xbf42bf4a6587ee 0xbec34d42fd85f2 0x15ea17ec2fd0b16)) (q (w 0x15c2533c66d0606 0x299c33d4a698606 0x28c434d42fd85fa 0x29ae13586c094cf) (w 0x29b62bc82fb0ca9 0x29be176826110f9 0x29c634a82fb0b09 0x512539c01f09bd))) (q (q (w 0xa9c2e24a75801e 0x29e60ba81a494ef 0x5224d4c0231351 0x22542e34a7594ea) (w 0x111c53ec5c114f7 0x3cc0a44a7f8892 0x1dc26f4a8181ee 0x1f0e00f87c29507)) (q (w 0x2a16199832d0f9d 0x131c11f800101ad 0x3ac1dd85350a6e 0xc244094001871e) (w 0xb9e1738972847f 0xf1a184c3990809 0xe6453243c7872e 0x131e3e08898880b))))) (q (q (q (q (w 0x10da15ac2370569 0x111421344378726 0x96437545358a52 0x48e09187628a6f) (w 0x155a409c27b0539 0xe6444e489984d6 0x2a1e12d82f094cb 0xf2a544c01313cd)) (q (w 0x197a545c3af11ba 0xaac3334a8d8556 0x2a461588692951f 0x9e2549c7f91331) (w 0xe2213cc9c70a9e 0x10c04f49c78846 0xa2e14583ba952b 0x2a5e1ee8063080d))) (q (q (w 0xeca54cc6ad019d 0x9ac19149ff93fe 0x2a7619b863e9537 0x2a7e45d876108f1) (w 0x16f2550c2010f1d 0x11c0d34a47948e 0x2a960b7873c9547 0x2a9e29a80dd070d)) (q (w 0x2072554c16f11de 0xaac3324aab86be 0x2abe1ca80ce955b 0x110a558c169019d) (w 0xcfc3454ab385a2 0xaf42124ab58b56 0x2ae601c8002956f 0x226a55dc075065d)))) (q (q (q (w 0x82c5584abd8502 0x78a55fc1e903ce 0xaa42de4ac182de 0xbcc12f88169587) (w 0x7ac0f1481785de 0x5bc0b48442958b 0x7a400687fe8887 0x243c1d74ac783c6)) (q (w 0x2a5c09683dc9593 0x2b3607b8a8a9597 0x692567c1690349 0x3744ff4ad181be) (w 0xc7c453847895a7 0x2b560a8897e914f 0x2b5e2e388950b85 0x2b665028a0b155d))) (q (q (w 0x2b6e0e481cf155d 0x21a256ec20903c9 0x5c406488f911e 0x125c2c54adf8026) (w 0x2b8e24d858695c3 0x33a572c4910b19 0x19740674ae78b02 0x139e08284e695d3)) (q (w 0x2bae32c826b0cfd 0x1ad2576c26b10a9 0xec2bd4aef88ae 0x1a42c74af18082) (w 0xf42fc4af380ca 0x1cba578caf10ae6 0x33a57ac1390e3a 0x3543e34af78d22))))))) (q (q (q (q (q (q (w 0x2bee13383d495f3 0xcb257ec10515e9 0x2bfe15e8845102e 0x98e13082630d99) (w 0x1b341d2827d14dd 0x98c12685550a42 0xaf41968845101a 0xfce1f9840a84c7)) (q (w 0x46c1f189c703d1 0x11022aac89b00f6 0x44c50b49c782da 0x2a942358868942f) (w 0x2c060898ac094df 0x2b2a581c0fd026d 0x11da565c3dd081e 0x14cc21684a907de))) (q (q (w 0xe0e1be8383084e 0xeea083c10703ad 0x12f21ddc3a101d6 0x116433c482d905a) (w 0x21d439d4b0588a6 0x2c1e1f38a4e90eb 0x2c2610181111581 0x2a7e0ff833f153d)) (q (w 0x207a585c16f0851 0x2464190481f8192 0x7b40dd89589233 0x147c260872e961b) (w 0x126c1db8676961f 0x2c4e158866c9623 0x2c5e33b8b15892e 0x10d42614b19892a)))) (q (q (q (w 0xd0427f44c3885e 0x14be0fd852e9637 0x27ba58ec39d0e59 0x7cc30a81171596) (w 0x48a58fc47303d6 0x2c4a091c40b055a 0x2c4a590c67d0922 0x4bc4f74b23893e)) (q (w 0x45c1ee8a971596 0x2bee07e8afa964b 0x21a40b7847f0f1d 0x1dc62498771164f) (w 0x216a255c4ab0815 0x2c6458e4b298026 0xd0c1a085009633 0x20862168820963b))) (q (q (w 0x75c08e80fd152d 0x46454b4107820e 0x23b40dd84a9023a 0xdf42e9866f0e76) (w 0xdfc299867508e6 0x125c33d849b1632 0x10cc14384fe9657 0x22741f2847708f6)) (q (w 0x11da596c4f10ef6 0xa041f14b2f8a5e 0x19bc3218b2c9663 0xdfc298867506fa) (w 0x2cce24b867b1632 0x3fc23b89c10ad5 0x118c25485e507de 0x23b459581ad0376))))) (q (q (q (q (w 0x18540f98b330e76 0xdfc29985d30cde 0x1cd424d86771632 0x216a1f7c4970cf6) (w 0x21a40b785350236 0x111c33c83ef1657 0xdf424b867b0e6a 0x2c6a1f7c67508e6)) (q (w 0xf9444e4b1b8686 0x138408783dc9667 0x11dc07383e5166b 0x594216843d0706) (w 0x107c33c845b084e 0x125433b810702c6 0xdf42e9866f08ba 0x134c267867508e6))) (q (q (w 0x138c58c837f0a66 0x1794278877b09de 0x52414c89fe820f 0x103420883b307b6) (w 0x128439a874701be 0x19cc1be85e5020e 0x41e33a84731632 0x107c20b87f303ad)) (q (w 0x1dec27784e306fa 0x32454b416589e2 0x58c0eb817101fa 0x2c0c1ee4299884e) (w 0x11dc1d783e501a2 0x64414c842d08d2 0x11cc22e849508b6 0x130c07384e08707)))) (q (q (q (w 0x75c07e80ff07f2 0x10b4213816302d6 0x19d41be85d30cde 0x10345998476881b) (w 0xe0c33d84a10e6a 0x1dec08381650cf2 0x13bc27886ed09c6 0x19d4239867306fa)) (q (w 0x185458c837f099e 0x86430a81f30fd2 0x2964270410787de 0xf7409d811301a2) (w 0x19d4339837d07ca 0x23a42cd41659632 0xe0e11081eb03fe 0x4ec0e48169113d))) (q (q (w 0x105c2fc847702ca 0x125459285e508a6 0x10361be867508e6 0x25f40b28b1b08f5) (w 0x2c942f2840d0cf2 0xdf43378643092a 0xdfc298867508e6 0x2cac33c440d9632)) (q (w 0x107e33d8735088e 0x17e40b2846d159d 0x34406984ab075e 0x12a409d80e901d6) (w 0x2c940fd81fd0bca 0x107c24a840d0cee 0x13bc27886ed0ef6 0xfbc33681070706)))))) (q (q (q (q (q (w 0x19cc1be85d30cde 0xdfc299867508e6 0x37c53a40d39632 0x59658c8673020f) (w 0xdfe21784351449 0x88c20580ed0515 0xe0e1f385d30cde 0x41c3a380df1599)) (q (w 0xd0420b84f887df 0x1dec40384770686 0x190c206c22109e2 0x34c1f38b190cde) (w 0x10d61f78734885f 0x116e20b817d1449 0x10d424b842f0cd9 0x19dc58c867306fa))) (q (q (w 0x251a217c61503e6 0x1794069846d8e32 0x17e2217c615085e 0x116c33c81b110d2) (w 0x174c337842d082e 0x79a20bcb1906fa 0x19ac03a832f15f6 0x105c23a8333066e)) (q (w 0x152c2a6856d0ef6 0x10d220bc2230706 0x2c64339837d162e 0x10361f3840c886b) (w 0x3ac09b80fd11cd 0x1bb43e6840b0516 0x174c33784ef09e6 0x166c20b83e71632)))) (q (q (q (w 0x7ac0fd81ff03fa 0x117424b866d081a 0xf9c58c866f0c86 0x10d42f2842f01a6) (w 0x63c3c7440d8cee 0x105e434816f0a6a 0x19ec39a84470cf2 0x11cc1be842f081a)) (q (w 0x1d1c2088164881b 0x59658c867306fa 0x2704254856b1329 0x25640d68463037e) (w 0x19bc08281f3161a 0xe0429980d30ba6 0x111c0b285e51632 0x103424a87350cf6))) (q (q (w 0x34c20b861481a7 0x19ec39a84470cf2 0xdf4239840d092a 0x19cc1be83ee81a7) (w 0x596246848f1632 0x58c0eb80fd14ad 0x7b432a840d884e 0x4e407f84a9054e)) (q (w 0x109c0b584e101ce 0x138c27683fd08fa 0xdf42e9866f0dda 0x19e4248866d0ce6) (w 0x19dc39a81650bca 0x111c1c08533091e 0x34c33e848d0cf6 0x258220bc6151632))))) (q (q (q (q (w 0x88411181ef03da 0x105c39b867483db 0x18540f684ef0dda 0x5942f285d30cde) (w 0x111c1c085330e6a 0x19f4246867b1632 0x24fc277438181a6 0x5bc111847f03c6)) (q (w 0x17941c0877110d2 0x1cd422381650cf2 0x34c33e848d0cf6 0x2c4c33b40d386fa) (w 0x18b424f849d02cb 0x2ccc20540d381a6 0x105e1d783b50703 0x364270442f81be))) (q (q (w 0x109c235843d034a 0x3f408781d702c6 0x1036216840c821f 0xf9415384770caa) (w 0x19cc3e4810f07ba 0x138c3bd87cd085e 0x88427784f109e6 0x10245928b1f0c2a)) (q (w 0x125c336848d0cfa 0x8c3fd83d2821f 0x102c2a589ff0ada 0x10be3a380df076a) (w 0xd0c1a082a70a05 0x213c21ac807066e 0x251c278856d0ef6 0x2b1a22dc1f30fd2)))) (q (q (q (w 0x36427084ab822a 0x25f40b78a6f034a 0x19cc22d86150f92 0x43c33a83e7085e) (w 0x125c246866d0cfa 0x43e069866f0c86 0x102408783ef0e59 0x36c59a410f8c5a)) (q (w 0x10f423b83af07ca 0x19cc14c842d08d2 0x138c3bd8457160a 0x185411084ef09e2) (w 0x17e42048b25163e 0x116a14cc48d0cfa 0x19b4069866f0c86 0x10be246867d092e))) (q (q (w 0x884278877b0869 0x79c038859a886b 0x3f421a81eb03fe 0x190c42783d308b7) (w 0x18541f380d30cde 0x6bc0fe828a88d3 0x88c110840b0362 0x15142b684f70a96)) (q (w 0x174c337839d08d2 0x115c33941b187ce 0xa6433a842f0362 0x125c246866d0cfa) (w 0x15620d8c5f908ba 0x7d420581030866 0x1f341e9828508ee 0x13c4279856d0ef6))))))))) (q (q (q (q (q (q (q (q (w 0x7cc39d887509de 0x6c439a428587ce 0x1f8a087c62d021e 0xebc33941b183e6) (w 0xa6606883b50742 0x1bb43e6840b0276 0x19aa219c4ef09e6 0x99c02e807510c2)) (q (w 0x19b423983e314c6 0x130e3ab893f092e 0x13fc23a82cb06e9 0x3b415680c11636) (w 0x148c2a585610816 0x7f430a859b0986 0x8843f481fb03fe 0x19b459984330446))) (q (q (w 0x174c3378643092e 0x2cb406044338bca 0x1cfc278877b03ea 0x26da0fac4f30f9a) (w 0x7d430a84c3802a 0x3f41f18a97023a 0x19cc20b80d1026e 0x190c27987cd1622)) (q (w 0x179420485d30cde 0x17aa08ec67b08e6 0x8740fac46508c6 0x19ec44e83e5023a) (w 0x10cc20f861503e6 0x11941c0411d88e6 0x1bb4277854b043a 0x107c30a81f3023a)))) (q (q (q (w 0x1024219867b0942 0x476239810f0c5a 0xe0620584870aa5 0x11a208ec11d0ce9) (w 0x10ce24b866d085e 0x1f24234c0fd1581 0x7f414c828b026e 0x102c07681eb03f6)) (q (w 0x13742a582230442 0x10cc2a2856d09ee 0x19bc22e842f0c2a 0x14d2219c3e70ba6) (w 0x3f4434816f10b6 0x34c58383d30c2a 0x1852267c3e708e6 0xa1409b81eb08d2))) (q (q (w 0x117c232829908ee 0x13742a585610816 0x19e426785450ada 0x190c219867b088e) (w 0x18b406985d30cde 0x4741f3810f0bca 0xf4c22d86148533 0x19bc321884f160e)) (q (w 0xe0a219c3e701a6 0x152c11181af11a2 0x10cc2a2856d09ee 0x1cd422684970cda) (w 0x47414c85f908ae 0x47608785e50c5a 0x1b842bd80430b71 0x88c01a866b0382))))) (q (q (q (q (w 0x93427b81a90576 0xebc46e855301f2 0x5ac27080dd082e 0xff423e8427084a) (w 0x19c430a84ed07f6 0x111c33c872d0e6a 0x6be25c848d0cf6 0x7bc232854907e5)) (q (w 0x88411181ed055a 0x18540d784ef0a96 0x1cd42238679164e 0x18b42e9866f0cea) (w 0x123433d84910cda 0x18520d7c11d0cfa 0x111c33c8719164e 0x1cd4246867b0bca))) (q (q (w 0x47433e848d021e 0x9b41eb41ed835e 0x13f409c84d70a7a 0xcd430a80c1020a) (w 0x48c1ba877107d2 0x119423386790816 0x6fc15682a7088e 0x190c11182210376)) (q (w 0x19b406985d30cde 0x13bc246867b0922 0x6bc0f6854b0a46 0x43c2f2811d0cfa) (w 0x464264410f8c5a 0x269c03a859a823b 0x2c5433d412383fe 0x1cb20d7c679088e)))) (q (q (q (w 0x19d40d78385162a 0x6ee07e87e2835f 0x1cb422383850cf1 0x6bc08741ed8cf6) (w 0xf9c0fa8284835f 0x10bc33d41ef83e6 0x174c337864303de 0x7d630a8b2101a6)) (q (w 0x153427b877b1119 0x1f5423b426d8aa6 0x102c22f8465050b 0x1cd456081eb04da) (w 0x26c2dc426d8cf6 0x79c2cd805d00de 0x19b421a81eb03fe 0xf4c07e826d092e))) (q (q (w 0x19bc321884f07ce 0x9b61e6838b01a6 0x2c8214cc0fd1209 0x15b40d781f504da) (w 0x7d6087862d0972 0x8840fd81fd0705 0x13bc22e848d0cfa 0x22f4060426d8a96)) (q (w 0xa1c0fd81fd0cd6 0x5bc23a84770246 0x102c30a845f0772 0x19bc32183e703de) (w 0x1cd459080d30ba6 0xe1c1ce826d0cf6 0x15840d783cd0716 0x18b408781f50a96)))))) (q (q (q (q (q (w 0x1fdc08c81468183 0x30659180c0821f 0x43a091c023028d 0x30433b889d081e) (w 0xbfc15a831c821f 0x24cc19b806b0512 0x9ec07e866b12d2 0xf941ed83dd04ce)) (q (w 0x19ec24d866d0cde 0x1fa42778757092a 0x1274316848f0cfa 0x1552035c0c10cee) (w 0x103423b41af8502 0x13bc27884e30ef6 0x7cc20a87e900d6 0x123c33e849d0c5a))) (q (q (w 0x247a035c0c10cee 0x43a0f7c0df035a 0x118423c410f870a 0xfe406741f58f26) (w 0x5ac0eb80fd15a6 0x1cd4338842702c6 0x13bc271872d00d6 0x18543f484470cf2)) (q (w 0x1274316867b083e 0x12540f6848f0cfa 0x6c2035c0c10cee 0x10b423b83f101fe) (w 0xd0c58d854700d6 0x43c3bd85e503ea 0x19bc32187e909e2 0x126c336872d0cfa)))) (q (q (q (w 0x111c33c849d0c5a 0x7b420f86150cf6 0x19dc24784950cea 0x119c461406b8182) (w 0x43e23c88fb0ad2 0x19ac51c827d0839 0x19f424d866d066e 0x7b60608677091e)) (q (w 0x25a40eb81bf0051 0x2c34082895907d6 0x18540f685e5149e 0x1ac22380d30cde) (w 0x7d4277856d09c6 0x113411084f10ef6 0x127431684950cf6 0x126c336848f0cfa))) (q (q (w 0xcba014c0c10cee 0x5bc03a81e90532 0xd14335859b0052 0x1dec0fa8333066e) (w 0x88427784f10ada 0x1cd4247867d01a6 0x1274316849b0cda 0x125433d84470cf2)) (q (w 0xa603580c10cee 0x43c23184610e9d 0x7cc3a1861480d7 0x111c33c802903d6) (w 0x19f4316867b0e6a 0x19dc247849d092a 0x45456c40298182 0x36c52c40c1903e))))) (q (q (q (q (w 0x43e27b88f081a7 0x6fe3ef84b90e5d 0x12b439741ed83e6 0x1e82136c4e903eb) (w 0x14a415f429980ba 0x1eb445342ff8856 0xaac32a43358ef6 0x17c1a284b68687)) (q (w 0xb2415a438383f2 0xee642488588593 0x248210dc6d50435 0x64c0ec43e98672) (w 0x6640eb43f1843e 0x9ec44843f3826e 0x1bb427183f287f7 0x64c0ca84e487e7))) (q (q (w 0x7cc1f984ef0e76 0xebc1f2890e8327 0x103657885b887e7 0x105e19b80690669) (w 0x105a20fc73d034d 0xf7a20bc0690ed2 0x13ba217c125025a 0x75a219c2210e32)) (q (w 0x5e445b8435820a 0xa241658437017e 0x138c3bd847b08f2 0x88449984ef09e2) (w 0x1b8205fc33703e6 0x1c9c0ec4179806a 0x13bc25c84e30dc2 0x19e221bc0690442)))) (q (q (q (w 0x3e4442445b888e 0x11060b5844088bf 0x692230c4650815 0x1fa20c1c1830312) (w 0x251a232c56b09ee 0xcfc04044698972 0x11f613588028103 0x18aa25bc0d914f1)) (q (w 0x114436444cf939a 0xcdc34544d38896 0x45447344e58d96 0x13f60388abe89f3) (w 0x85a27fc2b10d8d 0x140e0f281e9024e 0x4f604e871d0279 0x21941ba82e310f5))) (q (q (w 0xb7416f88ac8a63 0x7ac3a542df8a62 0x14ce19b84788a63 0x260a2a3c1ff0b31) (w 0xf141d845498982 0x116422a86028a9b 0x1fac4aa85728aab 0x1fac0db85768ab3)) (q (w 0x2bc401f8570836f 0x82457b403f85b6 0xfd435f4569841a 0x1f04354457b8d8a) (w 0x7a40f581ba8bcb 0xa9c36241e583ca 0x19b624787f88bd7 0x2182337c80b0c55))))))) (q (q (q (q (q (q (w 0x29442e5467184d6 0x169c0ff86c68cf3 0x169c03086868dab 0x1c761dc89828e33) (w 0xaa434d47278672 0xb7e03482de8e9f 0x1dc632b80650b31 0x6a23eac0dd14f1)) (q (w 0x4ec11180d1035a 0x1fce0f886dc8fd7 0x16443fdc44d0b55 0x21ee06e88ee9007) (w 0x22160678ab115b9 0xb7a446c187019d 0x1fbc35f42df866e 0x6540cb87c69123))) (q (q (w 0x13bc0cd84d4832b 0x66e2238664832f 0x12e43ae84ef07e1 0x5ac55143f18976) (w 0x8d429644d5838e 0x20b404d489f8466 0x22b61538622914f 0x116e269845b0cf5)) (q (w 0x134e22b845314f9 0x198a33dc3370d71 0x19a245ec66107ce 0x1dcc33e48c3854e) (w 0x19cc22b85f891a3 0x114435a45558aaa 0x17022fcc7c90ce6 0x1d8a339c5c90892)))) (q (q (q (w 0x1d8e2ec86a50c9a 0x1f2636083370d09 0x225a473c72f0b65 0xce42ca4897820a) (w 0x23ee4e5863891e3 0x255a482c125019d 0x2bbc304490f88a6 0x152428f491f921e)) (q (w 0x189408286be8a93 0x1a2c22685fa927f 0x16ac4c0868a928f 0x255631286bf0d96) (w 0x16ac2e4805f0fa5 0x1aea4abc6250d96 0x1b2a4b0c623020a 0x15724c0c60d089a))) (q (q (w 0x113c35845498a92 0x26561cc80ce8abb 0x1b1a269c4d30b5d 0x18924d3c6690556) (w 0x28962f889ff889a 0x19fa51cc44b0ccd 0x11343624a4f95fa 0x115c2c14a518c0e)) (q (w 0x1a9c0674a578ae6 0x15e4181866694b3 0x1a040674a638552 0x29f6181862494f3) (w 0x2332531ca6306e9 0x1b2a563c95b0252 0x15d2566c58d0606 0xd142d54a7d94fa))))) (q (q (q (q (w 0xdd419b8a10959f 0x298c19b8acc95a7 0x163417d867c959b 0x2b3e56786ca95bb) (w 0x1382566cacd15a5 0x260c2d644e18896 0xdcc36f837495a7 0x195651c86548dbf)) (q (w 0x28e633584550d05 0x2bbe33e84550d71 0x19ae345844b0cd5 0x2bee2d5844b0b35) (w 0xa9c581c8bd0cd1 0x6745454b078816 0x1c863908676833b 0x2c3633488bd08f5))) (q (q (w 0x12742258499145d 0x2c4e1c28b2a9623 0xcbc19884231161 0x1ce40d1899c962b) (w 0x1f041c28a8b1196 0xeac1794739857a 0xac437a86f8962f 0x187c22486248deb)) (q (w 0x1ed412b86f49633 0xa424c849d1446 0x2a9c4404a239622 0x24443fc4881818a) (w 0x14d45848aae954f 0x111c22486b49613 0x255e4ab86be8d6b 0x16aa588c0730655)))) (q (q (q (w 0x2c6e31286cb0706 0x2c7e31381050d81 0x1ad4364844f0d6d 0x1ade06287d48d6b) (w 0x1b123eac4490d41 0x66c3334b21888e 0x2c8e22786b28337 0x157435e4b278d86)) (q (w 0x2cae22786b88d7b 0x22d2596c11b07c5 0xac459348b584aa 0x6760ce873c9667) (w 0x2962174c2e91071 0x112c0144b358562 0x1c8e3918028966f 0x227259cc4470b15))) (q (q (w 0x8441098aaf132a 0x15c16984be8423 0x15e0238aa305de 0x2b2a109c4490df1) (w 0x844118815b024a 0x846153866082b7 0x8c642e86e10b39 0x2c4c4408aa11611)) (q (w 0x37407b83ae897f 0x3f402e88a68df3 0x265622885b89103 0x2a8635884550ce9) (w 0x2c2613e80210539 0x1fe259dc8070d0d 0x29c433a4b3d853e 0x1acc22a867694e3)))))) (q (q (q (q (q (w 0x168c22a859a967f 0x15d417d86148b37 0x2d0e22486b89683 0x1b404f4b458d96) (w 0x2d260108910968f 0x2d2e04f800d0145 0x1eba0cec3850339 0x1f0457f4b4d8042)) (q (w 0x1afa5a7c2bd00f2 0x1245a54b518892 0x98e1cb826296a7 0x279201fc191007d) (w 0x5a44474b558d42 0xa2e1c7828a911f 0xdfa1c7c391116d 0x31455440bb8176))) (q (q (w 0xe461c2842486ff 0x21d205dc3930175 0x1dc04f487583e6 0x4a609480ce813f) (w 0x168a270c4e11531 0xf9c34a48b78892 0x2d5e51184c49553 0x2d5a1a1c3430ced)) (q (w 0x1f341db4b57893e 0x2d662238698876f 0xaac32a4b5b8d36 0x2a5e0978a9696bb) (w 0x2d7e2d180650d05 0x2a2a3cbc0d90f2d 0xbe430c4b6181be 0x2c6c2e446158c2a)))) (q (q (q (w 0x244601189109637 0x266225bc0c5096d 0x2d8e0568697169a 0x99c5b2c2bd0651) (w 0x13ac27383330f9e 0x1a540fc805f07ce 0x139e2cf86190b7a 0x13ae0fc805f03b1)) (q (w 0x139e34e84e70d2d 0x266457e89090cfd 0x234c12649998d2a 0x1aec57e868691a7) (w 0x2d663fc8b5896cf 0x1a7245cc2f51171 0x14842634b699446 0x1a525b5c2bd1096))) (q (q (w 0x2852527c5bd149e 0x2a343594b6d8892 0x18543124a8d96da 0x2db60328a4a8c2b) (w 0x2d6a5b7c4470d35 0x1b8a5b8c49f1446 0x12fc5b9c49f1446 0x12fe2498b7102de)) (q (w 0x25925b1c49d16c5 0x12ec44e877b07ca 0x13aa5bac0350462 0x2dd40d3816304da) (w 0xe145b5867f0f9e 0x1a5a136c4e70b3e 0xfca273c6191332 0x12f4068889d0f9a))))) (q (q (q (q (w 0xfce01a809d0f8e 0x1ce426d81f50cfd 0x6a406880dd0276 0x16f4273838507e6) (w 0x2d5c249822d16c6 0x288c30c849d0d2e 0x2dc424f84bf0bc6 0x9b430c41f596e6)) (q (w 0x7d45a985bd16d2 0x2d5c24e8b7316e2 0x178c511849f0926 0x139c2f1422d897e) (w 0x12741f9869684db 0xfce511849f070a 0xfcc0d480dd02b5 0x16f4116826d070a))) (q (q (w 0x2dcc5b881f516a6 0x127c2498b57093a 0x56e25f85e31446 0x56c0e5819d09cd) (w 0x2dcc0fa8b530b7a 0x178c5118b5716e2 0x127c24e8493097e 0x2d542248a9882b7)) (q (w 0x2cf20cec151029a 0x10ac0d282eb027e 0x1cb40ce816b034e 0x1ad424e815b070e) (w 0x5340b58b34833b 0x4fc553415182a2 0x1ad40ce8151034a 0x51a09fc15b093a)))) (q (q (q (w 0x1fe4011829d002e 0x12740ad813f02a3 0x56c24e8150827f 0x67606c8a7482a3) (w 0x2b7c0a389e71469 0x127c09f86e28397 0x2345ac8b1a827f 0x229408e8007001a)) (q (w 0x12fc24f84931056 0x614113822f02c6 0xe544f2816b0716 0x37c1f781a5020e) (w 0x2d6c09f849d02b6 0x41c1ca89e502d6 0x4fc06f81a507de 0x2360ad849f093a))) (q (q (w 0x1b8c046822b02a1 0x2341158107093e 0x223c29a408d82b6 0x5bc4358387027f) (w 0x5bc407883482a3 0x616039887882b7 0x7d60f3820d1109 0x33c06c814311dd)) (q (w 0x7a4104820d001a 0x50e0b781151582 0x7d60fa81111109 0x89e12887650499) (w 0x344115c7030441 0xbe41778028845b 0x1a4481425185ea 0xfce08c8b3084db)))))))) (q (q (q (q (q (q (q (w 0x18aa25fc8f10c5d 0x136e31b862f1536 0x1e4a273c1f11275 0xb3454347038666) (w 0x1b5a161c2c30486 0x123c0a842cd802e 0x51a36bc6f50d6a 0x1a0a39cc7f71596)) (q (w 0x123c09f47658892 0x5bc0f48117070e 0xb0e1618996827f 0xcdc3c9c1f300d5) (w 0x1ae424786f4901f 0x2c642248635101e 0x1b5e36b882b811a 0x1ce2435c1530339))) (q (q (w 0x3640a247398232 0x1b5c3b2488582a6 0xcb415e872c8daf 0x1ae236bc6d70d6a) (w 0x2c6422486350f26 0x1b5c1998151114b 0x1bd424786b5011a 0x18fc1a285948daf)) (q (w 0x216c247853491e3 0x1bd40b788690026 0x240e1c386b50dae 0x20ae481882b0ec9) (w 0x1124452867b0d05 0x123c5b5872c8cf7 0x1ad437a83871056 0x31450288769057)))) (q (q (q (w 0x1c43c787d1042e 0x5bc24780150026 0xf7c1fa867a9207 0x20ac48180150026) (w 0x23437a86d70d6a 0x3400989309207 0x1b5c4818931802a 0x21f2481c82b0dea)) (q (w 0xdc412182d51026 0xfdc39682bd0652 0x4c03983df07ea 0x1b5c1b98015001a) (w 0x240c35a882b0dea 0x170c52585b68653 0xdce290836686e3 0xfd63ae81f3082d))) (q (q (w 0x76220bc5191495 0x13d4274821f0e0a 0x1b5e08a81e88a33 0x26fa018c0310121) (w 0xd404b470580f6 0x204e0978862812f 0x2a0c0b780770f21 0x1ade22f86b68f23)) (q (w 0x1032415c27d0e09 0x2b1423b403f807e 0x94c132440d81fa 0x131c39888b084cb) (w 0x250c30347318a42 0x250e0ff88069207 0x189a4ccc9af0d99 0x164c31086231286))))) (q (q (q (q (w 0x2a6e08a80e4937f 0xca553c6a70499 0xce02a80590316 0x17ca02ac44d0c09) (w 0x292c3464059836e 0x1a120dbc6c10cd2 0x6dc18f8ac59676 0x17ca0dbc77b0f5a)) (q (w 0x2be62d9863515f2 0x18fc44cc3e71131 0x165431786370c56 0x22642e24b1b8c72) (w 0x16ec2db85c30b1e 0x2cc6034831e9133 0x2cd633384490cbd 0x2cee37088491661))) (q (q (w 0x18ac2bc81c110e9 0x24ea43ac8bd0cce 0x115c31a4b3d83e6 0x1245434b558be6) (w 0x18bc59e857c950f 0x19fa59ec67f0d16 0x147428c4b578ff2 0x7e448c4b59806a)) (q (w 0x2c325adc26b00ca 0x158e31581f30ac6 0x2b125b1c9331399 0x1afa5b4c62f03e6) (w 0xa9c30c405580aa 0xa44290836e96d7 0x2d6a5b8c4ed070a 0xe545324b73820a)))) (q (q (q (w 0x1da63b4833494cb 0xd9a05fc80f017d 0x2d1a5bac2410486 0x2de60538b77808a) (w 0x1254333893b0af2 0xccc32c862b03e6 0xc725bdc49b06d6 0x41421a83d70bd2)) (q (w 0x15b43ab84e304d6 0x1a5432580be886b 0x1dec23c8393086a 0x10543f484ef09e2) (w 0x2b3434d40bf83e6 0x1cec27a8527089a 0x29cc1c9c3170ab2 0xdaa041c083014e))) (q (q (w 0x2d4c1c9443596ee 0x20e1b58083086a 0x10d61b580a70869 0x20e24a849b0105) (w 0xccc04180bf0bc5 0x20e5bd849b0812 0x20c33f806b0d15 0x7cc24a849b0666)) (q (w 0x224413589188107 0x1b454a40bf8d7e 0xc0c2bb8409814e 0x12417782b30eb2) (w 0x9ac31e86310f4a 0x125404186370c5e 0x126c1b5833316f6 0xa44276825a8107)))))) (q (q (q (q (q (w 0xbbc17882cf06ce 0x2cf41c98b750092 0x126c24a8333086a 0x127424d89fd0106) (w 0x96e24d8a288107 0x1ac33340838106 0x13c43f443938cb2 0x2c3c598443587ea)) (q (w 0xe1414883728bd3 0x138c3b4437389da 0x1fa43b4c4ef09e2 0x291c587c069159b) (w 0x126c04181f30666 0x291e24d89fc8107 0x126c51640838106 0x2d6452540838106))) (q (q (w 0x1a434a87a715da 0x20e24e8082945b 0x17ea561c49b1585 0x20c12d4b3d88ae) (w 0x18ac0f98b0c8107 0x2d4c055887484b7 0x16dc333844d0bee 0x2d661558a5090eb)) (q (w 0x2d665ac837916a5 0x21d2469c7c111a5 0x2d66199808316b2 0xbb41ad835f135d) (w 0x155c15988030f82 0x15413583e71156 0xccc3d28a5103e6 0x22ac15988d28aaf)))) (q (q (q (w 0x170c1ad835f03e6 0x2d6444c85c50b66 0x1f06041833310ea 0x2e416c81770889) (w 0x58c01682b30852 0x76c0ec8b310206 0x13dc257875711da 0x7cc226856b0ac2)) (q (w 0x1984315866704b6 0x1a420a83330cb6 0x2e6234809a805b 0x2ec2f180e716c1) (w 0x11f423a81f706fa 0x15042b088ab07a2 0x234c28d87570566 0xd7c13583e71496))) (q (q (w 0x18e431e863706b6 0xb42ab81ed1636 0xccc1ce87c100d2 0x28f4543402d8106) (w 0x5de0548b468207 0x11e2081c0490206 0x18d20fbc1d91042 0x7cc12dc63d0892)) (q (w 0x1d5c257856103ee 0x19cc0348b310a3e 0xacc368810303ef 0xb41c38521098e) (w 0x11945b4402d8666 0x20c199802d0c5e 0xf461538a50805b 0x203c4cd44458f4e))))) (q (q (q (q (w 0xb45ab89db142a 0x119624f802d8106 0x1a6a234c08d0889 0x11a43bb447d8bd6) (w 0xb6016808308ca 0x119624f82a70cfd 0x11a615982670961 0x13dc54f84630e75)) (q (w 0x2484081851f14fe 0x1b442d186350566 0xccc51e8b7110fa 0x11a2231c02d0892) (w 0x232c234c8b307ca 0x18e435981f309da 0x234a258c3330d4e 0x11a619984ed08d2))) (q (q (w 0xc7c159817905dd 0x15ac2b084c10eae 0x175c324869f07da 0x1a43b4863500d2) (w 0x11a4368810314fe 0xd6c1af84b10666 0x20c016844908c6 0x3240d1853482f3)) (q (w 0x95420388dd05e2 0x18d44b684ed070a 0x5e40f986330f4a 0xb4224846306be) (w 0x19456641798106 0x18f40f983330b56 0x7cc58743ed82f2 0x40c2e4833308c7)))) (q (q (q (w 0xd6c1af84690da2 0x5e431e81f307da 0x1a4a081c02d0106 0x1b3c0ea84490cf6) (w 0xb4041810306e6 0x11243a74103893e 0x40c1b98b35144e 0x4ec2f14103805a)) (q (w 0x37c23d856b09ba 0x1cc446e83e501a2 0x251c224868309da 0x1a0419981f30d12) (w 0x119432b41798d16 0x1a1c01681790c5e 0x1fd2016c1030106 0xb40418103892e))) (q (q (w 0x197c22b85f6805b 0x1ac422b860482f3 0x119601a8b3a87db 0x292a234c1d11545) (w 0x1712258c8070ec2 0x1bf43594557947e 0x20c01689a68cbf 0x1962041c377005b)) (q (w 0x199c31581f300d6 0x1a2621181aa8cf7 0x7cc0358a2d0b79 0xfd443646fd93f2) (w 0xfd631e869b0b92 0x19ec17a8b790dfa 0xc641b9836b0666 0xb40418b7505aa))))))) (q (q (q (q (q (q (w 0x18bc17a87028cf7 0x19ec317867f03e6 0x196233dc083005a 0x2aa434b45638ac6) (w 0x1c0e510867e8dfb 0x1c0c3b0cb631335 0xdcc33d84950ac6 0x20c01682f50666)) (q (w 0x1da60538b468cf7 0x7de3b4838703ed 0x7dc3b4c7650d15 0xe1c26382b305ce) (w 0x3c05141f78632 0x29e02280a707be 0xb9e38081d51149 0xc623e0c2a70d35))) (q (q (w 0xfd2053c2d5014e 0xbd419980a705ce 0x7dc3b4828d0522 0xd9c5ba836b0666) (w 0x19ec041802d05aa 0x7de24a8562814f 0xb9e17a833310cd 0x29c0fb84950ec1)) (q (w 0xccc01682f50106 0xfd424a870287eb 0x20c17a833303ee 0x170a0fbc02d014e) (w 0x219c31543f58a1e 0x108c394450f8cb2 0x17f402489970f56 0x158e0f9869308ae)))) (q (q (q (w 0xf82394c11907bd 0x1ca42f185630376 0x27321f0c63103e6 0x143c1f082e7092a) (w 0x29c0fb833305ea 0xd9c148828d0cf6 0x29e01682d50106 0x19fc31884630b79)) (q (w 0x239c31741f78666 0xdd429584c105ce 0xbd419980a703ee 0x266a016c02d0106) (w 0x2343b540a7893a 0x127401641f7805a 0x29c04681f707a2 0xb424c8083005a))) (q (q (w 0x29e135884e805b 0x18320fbcb3d0d05 0x20c51442e788ae 0x1fb40ed402d805a) (w 0x19840f881c1020a 0x199c3b885990af2 0x1244c940838c56 0x11242d543d185de)) (q (w 0x118e3de81f107c3 0x143e36881d50a32 0x158e32b8b3b0b6d 0xb233dcb510d61) (w 0x14741f446b18922 0x22fc0ed82b309d2 0x198404181f1020a 0x195c31587710b32))))) (q (q (q (q (w 0x2db402a40838cb2 0x1ca63ab89471006 0x23da3b0c5590445 0x1fb61ca80c7072e) (w 0x124135850b05e1 0x1da419986d10cf6 0x2086247802c901f 0x1dac53980130f6d)) (q (w 0x4e04185e30f2a 0x20e06f868907dd 0xfbe22280b316a5 0x1a2603281f11231) (w 0x1a542cf8aeb020a 0x178c47d87f90f2b 0x22fc02284450106 0x4c381801307de))) (q (q (w 0x90454386d08027 0x4c1c3843f06d2 0x2084358802d0666 0xbc4024876a8027) (w 0x20e32e88c104aa 0x230455382a70d21 0x111402482f104aa 0x1ac4041836506c6)) (q (w 0x4e01680131042 0xf44159880f1669 0x4e0ea8013070e 0xacc421846704d9) (w 0x1dac2bc804705de 0x16642db81f11276 0x20e32c862b0cce 0x167c2de81f11459)))) (q (q (q (w 0x139c2c2426d8c62 0x1d5c52585a50d7e 0x87a1e8c6df0a46 0x169c36281f108ce) (w 0x219428f84f7054e 0x11c17782b3063e 0x111413689cd07a2 0x20845ab808315e6)) (q (w 0x20e00986b10666 0x16f446088b515d9 0xccc34886590d2a 0x158c45a88c084db) (w 0xfd21e8c3330cba 0x26e455343ef9662 0x148c36f82a7008e 0xf4422283ef0eae))) (q (q (w 0xd8c46982b304da 0x9b6199802d06ca 0x2cd4367844913a5 0x4c358826d06c7) (w 0x20845ab88210106 0x120427640138d62 0xacc23282f08107 0x9b644a88d304aa)) (q (w 0x2d7a1b2c8a90a1d 0xacc1b2806507c2 0x1b4412d804905de 0x4c01683330106) (w 0x10fc136824c86cb 0x13b41c283990522 0xb22136c02d0666 0xc8403f802f04d2)))))) (q (q (q (q (q (w 0x13c43ab84b5063e 0x160c0e0821f09de 0x112434f85a30f7a 0xbc164432183aa) (w 0x12ec13484b500fe 0xbbc01a823110aa 0x16ac0f885e90566 0xb6c19086ab0b16)) (q (w 0x754231402f882a 0xbbc023802e80ff 0x96c59a85e90566 0x2bcc13686d10ce6) (w 0xbe009833306ca 0x1a6c00980830e01 0x4e017802d06c2 0xe14148843f06d1))) (q (q (w 0x123c419402f89da 0x4e009802d0cae 0x281a041c2411215 0x4a118c62b054e) (w 0x1ab2009c02d0cda 0x115c2fe42698faa 0xb4246801284db 0xb2612a80e08027)) (q (w 0x124c0094321870a 0x1e543184013805a 0xdd4394852286cb 0x43c28f43698ed6) (w 0x11c3498a4b134a 0x112403281f10bc6 0x167c1b287a70632 0x1a6c34a86590c62)))) (q (q (q (w 0xddc16a83330106 0x149c28c410f8026 0x1dc42cc81f106ea 0xda402382a90c56) (w 0xc6417a8333021e 0x4c1bb82d50106 0x20c01783628107 0x4c01683771042)) (q (w 0x19fc46f859c805f 0xccc1bb802f0c5e 0x266a009c01305ea 0xb400983611042) (w 0x4c41087f88027 0xb4246802d0926 0x21a40b7887e8027 0x1afc42c85c8805b))) (q (q (w 0x11343ab86670b56 0x1564111835d09de 0x126c1b5402f8666 0x131c1be80a68107) (w 0x22ac2b082b30ada 0x183c31181ff137e 0x184c31086270b26 0x29444a18802821f)) (q (w 0x13c43bd898100aa 0xc663d28559043e 0x13c419a805d03c9 0xee456943638442) (w 0x19a42d686c10b96 0x16cc03084b086cb 0x18ac31c86370b2a 0x28ca1b1c36506c6))))) (q (q (q (q (w 0xd965a9831903d6 0x26021b4c5470cd1 0xbc18c43b983fe 0x218a017c3330f4a) (w 0x1e3c06f84ab0306 0xc641b185648633 0xbc0b7878f03d6 0x20c087836f06ca)) (q (w 0xdac1bc83330026 0xd8e5a986d08633 0x5444348b290a69 0xe1c1b1802f02de) (w 0x20c087836f0632 0xdac1bc83330026 0x2ac022809e805f 0xc661bc836a813f))) (q (q (w 0x260402a84b114a1 0x18440143638ed6 0x1fea1b1c78106c6 0x1e941b1835d0772) (w 0x107a1aec36b0666 0x11c0d582f10756 0x27c186835d02de 0x2a9402b435d86d6)) (q (w 0xc641ae83870da2 0x43c017830d06de 0xccc1b580830026 0x29c3eb8942805f) (w 0x189c2c9860f0c46 0x290202bc6130c42 0xee4401410f86ca 0x43c04f87a506c6)))) (q (q (q (w 0xdf402b8b0b0632 0xb3c16c8521060a 0x4c1998083005e 0xb3c36d402f86d6) (w 0x2dc40098b1880af 0x46c1ef4083805e 0xa441468083013f 0xdac5b8805706de)) (q (w 0x20ca017c02f147a 0xdac01786570936 0x1daa017c36b093e 0x20e52880578556) (w 0x43e2c381b30c0d 0xbe1b58497005d 0x1dac182c2a90f4d 0xd761ba87a68633))) (q (q (w 0xd8e309849b1431 0x126c18c43658026 0x11c0608aa486d7 0x5bc06f81ab11de) (w 0x12541b2836b0183 0xdbe3c8831886cb 0x5bc0f2805d082d 0x1a5431885bd0632)) (q (w 0x220456043b98cb2 0x16dc1c981eb03ca 0x27ec50882a902de 0xdbc2f183b90632) (w 0xccc1b1849b092a 0x142a18cc3650026 0xd8e17782f10566 0x251c3a181eb00d5)))))))))) (q (q (q (q (w 0x19fc24a86170d16 0xc64346862f0936 0x4fa18cc0130666 0xbc58c836b00e2) (w 0x1b4209fc3190026 0x2c641c3802d805a 0xe1c2908013027e 0x9b4349413f8632)) (q (w 0x127424a813e84db 0x11d439f80ba827f 0x1f342a08561014e 0xc740fe851b0eae) (w 0x2ee1f3826b1156 0xd6c1af8aab11a5 0x2ec1598b6b0633 0x189c30786230c4a))) (q (q (w 0xccc30e86130c42 0x15040534365873a 0x9ac18e8a510a36 0xdf43b5898100aa) (w 0x13e2053c2b30666 0x25b446e80db12ce 0x1a9c05d86ac86d7 0xdac05dc6a30c66)) (q (w 0xacc053876b1302 0xccc060837711a6 0x3061af835b073a 0x13bc586821d1015) (w 0x4e426b86ed0ef6 0x33c07e837f035a 0x81c10585e303d2 0x29c3a1807103d6)))) (q (q (q (w 0xccc1ca83190846 0xb244b640a78182 0x260405d80a70182 0xacc1ce83330ed6) (w 0x2ee1ad80a7098e 0x2ec434838d0e85 0x4fc1b284a1014e 0x188a053c013005e)) (q (w 0xf4a05dc61316d6 0x3063348661117a 0x1a72164c0db0a99 0x1d5440343198dfa) (w 0x4fc08180a686b7 0x1862053c13f1476 0x11143b543659446 0x127c1b282050e86))) (q (w 0xbc0538013027e 0x146a053c13f0206 0x9ac1f3831d076e 0x189c31186250c3e) (w 0x81619986130c42 0x148426382b309f2 0xbc09f80a7070e 0x3658026)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,36271648864107700827897895),(1,1842008533760098310),(9,8966113035201688485947),(20,1753174),(22,623996742166801337554170241198),(23,76171292748756839694975132),(24,544757697290793402271590973580),(25,7969948290934929301654),(31,7896026205551489114135),(42,136355146809450),(43,136353267761265),(44,9150449851754151936057),(49,129207784546474),(51,122407096840658888262115334),(53,4612231007314788229180),(63,9150620974240502358075),(64,10478313633852252463130),(65,136355549659318),(70,16644579511),(75,157240296464410),(79,129758144315579),(83,623995230677489926792181113038),(92,562985691508891674),(93,1080987069697179706),(95,337598991677406690229001257338119525982234),(96,896344759624742151614636867626),(105,1121523315976298665),(107,10847144912192706764806),(112,1040455772025569454),(113,8929260061856581927062),(114,1035927981598785678),(129,16712073422),(131,127005875372207),(132,1342130966965354539),(135,8855256894083166642233),(142,129206509232294),(145,113811266068650),(148,1067478468093370536),(158,211692274780987414),(159,623995230935757854622996947150),(161,9335147001363360571567),(168,76171477315283363783172250),(173,8966153550553756844182),(174,131954281685166),(175,1013431422864801934),(178,131956429471830),(179,614054529363309102598229131288),(185,8929066404873313271962),(187,123705729720470),(188,126457663111246),(191,63140865398124028221031242144504447042),(193,103916131229862),(194,1026941125121343645),(201,4611978784842451378218),(202,31339772764191),(203,176475307630615),(205,136355683876942),(206,100617126535337),(215,129208053096635),(216,562985691509022762),(219,69291121041790809157195973726378098714),(221,94012606742575),(223,409863304245633055),(225,2170465435547780508135207559380998),(229,1094495120404119727),(242,842270997188452399),(246,562999985562935327),(247,1040432130981044275),(250,9335079424828693086362),(251,126458468417626),(258,343045836792533033899317098591625241313338),(264,1053955570086527073),(265,131956831363169),(269,2398346976348290105366),(275,626466576730762747728709083290),(277,292766964282376230),(278,752136875925692458),(280,1139523968308092992),(287,8412728729038447386839),(296,945838393240854617),(301,136354878455872),(305,1094502817254269082),(306,1121523315305472201),(308,16644882661),(310,126458871070816),(311,1486246156383649867),(313,1139545412208287850),(315,1139539913509396685),(316,9335147001365508194458),(322,4612208495362153349176),(325,36271648864090106494255138),(327,131955221282874),(332,932341340804661275),(346,34458075595187426402336786),(352,133055739773139),(353,8929260079450915717270),(356,1121523314097250473),(358,1695915),(363,1094503917571219669),(367,4612122917624860860447),(371,138550679928935),(372,119310837670039),(382,1117015867252736089),(383,1094498968896454834),(386,136354475720783),(387,1121521666105204940),(388,1135037413930541228),(391,1121523315976560841),(393,1121521666105114777),(395,12215115830),(396,9298240005718076661856),(400,73450914551753090765602990),(404,1117019163706990689),(410,1032515441575152628765896966170),(417,131955758317654),(428,1139536065151606984),(429,4612194984015327404092),(430,12987624843756629098584),(433,65289927034732198289334346),(434,343045836853380259990078375809507367706715),(436,9298086840439994327101),(438,1094495120471548054),(440,856725236946700783730016108570),(441,76171292811814381907845338),(448,508966138500620348),(449,4612122900030191558685),(451,15705358563),(452,16242229475),(453,16242262243),(454,136355885326525),(455,33853944816845430664478764),(456,1099011915513651410),(470,1135039063399309484),(477,197920146923559),(478,559606930624056423382736355374),(480,1085494518957400233),(483,1080992019110232231),(484,1117020816129196200),(485,1117024664621220008),(500,12765583798204147130397),(502,128658296979562),(504,10588723865274370416666),(505,129207784661167),(508,1085496717980573866),(509,129207784661199),(511,1085495067303870637),(512,1135039063399416012),(513,1135039063399415980),(514,8892398125847945208020),(515,1135039063399170220),(516,100615985537177),(518,114854852747382799903588395),(526,13893189807),(527,76171477315281164491440278),(535,129206173704365),(537,481920898283561007),(538,73446855664506345747865631),(539,55617339620467223978008607),(540,1139547611231699122),(543,1139544311555875029),(544,1139544311555612853),(545,9298262511619103187123),(546,1117024664017092687),(557,16644980950),(559,1040455771153162409),(560,1657391190910009401),(564,1121514516997619865),(566,563008781655957551),(574,1117024664016584783),(579,29058670652),(593,2028404386888390116774549011972102),(594,1823994135250616326),(595,11031603344631304355874),(596,15089887040847405711394),(597,102816284008621),(598,3514655),(599,3547451),(600,309519165923766794971609792538),(603,8929061902373466005673),(604,3383583),(607,8043645193034236928064),(608,3547423),(609,76171182131347189461901482),(610,136354475982944),(611,9298276039463033012434),(612,113811198918822),(613,125908511481958),(615,1080977173152276544),(617,129204831371294),(618,1094492919233421465),(620,3481903),(621,856725237389638869256136818714),(622,3547439),(623,968374535870169230),(624,1117010367413059752),(625,3383611),(626,9298276025712023183453),(629,11585118260681968443421),(635,3547457),(636,103366643802269),(637,1787984033285242946),(638,8412557571358597644445),(639,138554572243041),(640,1837523629186318402),(641,76169411027718040785748122),(643,102266997989527),(644,3383631),(648,3383639),(649,3449175),(651,2842945),(652,129361814882671981649944602),(654,3514715),(656,133605831188693),(659,3514721),(660,133605831123122),(662,355825057190371354),(663,123617277192009961460531234),(664,103908211154966),(665,14020088509750865256508),(666,9298276039463032750258),(667,73450914556265487358607560),(669,2974017),(670,3416427),(672,3481963),(676,4612167953620597465117),(679,1139536064883155144),(680,4612122915974116999197),(682,15436791990),(683,8855491084563197567006),(684,1116992773347090489),(685,138555109851260),(686,128658296430698),(687,15503909071),(692,9335061411529963667552),(694,3383659),(701,9335169524304802873450),(717,126458199769116),(753,1425454),(754,15369650290),(755,14430101705),(757,1117024657037074511),(759,127008023109837),(764,16242229462),(778,9150593984536695742522),(810,136353804828750),(815,131956831862896),(821,136354073329754),(823,131955221332032),(824,104576695564622343550132250),(825,136354878177310),(828,9298140884736309698590),(829,136355147202666),(836,27808651491859996669722653),(858,16644980966),(859,8929264587446643253417),(862,133056612319338),(870,1094495120471548102),(872,16644882614),(873,2629919),(874,9298239962829606625341),(875,102816284008602),(876,9150621011629736509529),(878,19260776508),(880,1288079525166702614),(881,136354878718048),(882,29058670648),(883,19260776504),(884,8264979067335235330075),(885,1094503917638443206),(886,3383599),(887,136355549855856),(888,2892063),(889,23689682966),(890,136355549855841),(891,968389932254576791),(892,1040455771018895529),(893,131951999328286),(895,15839617231),(898,1089991520709853371),(899,127008023109834),(900,614091710584585833374241325254),(901,128657893761130),(902,4169450608248966889514),(903,127008023109830),(904,1695899),(905,14765744335),(906,1058448728514674830),(907,136354475212913),(908,8855419025868774957083),(909,1094477526137757846),(910,3948017612972643049501),(911,131956429242426),(912,136355549724784),(913,136355549724769),(914,1135006073687965820),(915,3948040130970779901981),(917,131954281029696),(918,16644882646),(919,157236270161951),(920,5111781311830805532666432163913928),(921,15100985431),(922,16644751542),(923,166033436925999),(924,138554237534383),(925,1441220604597854264),(926,9298276039463032791218),(928,157233854013465),(929,133603280773303),(930,292766965087682586),(931,1044962122311065775),(932,21542199318),(933,35738154688534),(934,1013428124329910414),(935,136354475212879),(936,3481935),(937,3121473),(939,3383643),(940,3579082731499056414794),(941,2842939),(942,3416379),(943,2580767),(944,1441288232415461441),(945,72539681625894415052931112),(946,126458467917914),(947,35737886384166),(948,136354878668890),(949,136353267761230),(950,117660630564928),(951,117659959279646),(952,8043708243427744768027),(953,138550679928919),(954,1040432131183337622),(955,131956429406286),(956,74960116147105199498666038),(957,3416445),(958,136353804664890),(959,136353804435486),(960,136351656951838),(961,96218677297307),(962,120960977592474),(963,96218006151322),(964,133606032556210),(965,16309330098),(966,103366643826843),(967,12617998514),(968,1094492919501873311),(969,4612231007314788229179),(971,8670811988390934077609),(972,96217939001494),(973,102816082550934),(974,864778549226750016),(975,1062978718233223343),(976,932341340804694166),(977,136355683762240),(978,136352328237120),(979,136354475720800),(980,1094504467595583658),(981,35738154819622),(982,3416411),(983,127008023109774),(984,2744607),(985,13893157039),(986,1695942),(987,1040432130981970062),(988,963884133134033071),(989,1134992872366907451),(991,35737886253078),(992,1117015860944183375),(993,102816149790879),(994,113812004274351),(995,25841073643542),(996,9298212975316300472413),(997,8486340030308973068315),(998,3481969),(999,1135030266030686301),(1000,129206173802669),(1001,94905289007684416478355482),(1004,102816753819802),(1005,2398346977999235465242),(1006,27716214810),(1007,27649384508),(1008,175930249584669),(1009,35738154819626),(1010,14698537102),(1011,21542199322),(1012,175930249584699),(1013,11807276394876959727663),(1014,127008962429102),(1015,9150422825756194070571),(1016,15772434587),(1017,157784281145373),(1018,16107962574),(1019,15772434575),(1022,118211393175753),(1023,103915594293390),(1024,96218677321870),(1025,136351656935452),(1026,1058466323049865370),(1027,14020088508102268911676),(1028,1013428127551529110),(1029,131954280882240),(1030,1094495120404332698),(1032,1040449725315760270),(1033,1067476819429982364),(1034,7084252354570109820987),(1035,8412710711340798935190),(1036,113813010899103),(1037,118211594494102),(1038,1026944424662982860),(1039,1116998273120706712),(1041,123707943673920),(1042,123708884123712),(1043,1026944424931451080),(1044,909832687375204416),(1045,1089991520709894331),(1046,19260629034),(1047,126456253759655),(1048,1035928531555958934),(1050,1094477526070509718),(1051,1094477526070542490),(1052,119311374598343),(1053,10551947485560669921311),(1054,4612095881731566403615),(1055,1094498968963555482),(1056,15101247670),(1058,120410617782426),(1059,1094498968359362743),(1060,2842911),(1061,14765744338),(1062,1441220604597829661),(1063,13356005721448725102666),(1064,1585320401323089943),(1065,1139510767793070134),(1067,226507516026905),(1069,134702725243050),(1070,1288061931101593622),(1071,123153624793184),(1072,12765709902292852490266),(1073,1013413832088191132),(1074,3579082731499056414746),(1076,1099011914909311159),(1077,132503433502889),(1079,114856845238965178563526716),(1080,113812071473322),(1081,113810125045910),(1083,73450729886136926427529384),(1084,8412701696994047139994),(1085,8966158054153451397289),(1086,8486475169637500305608),(1089,129207784669403),(1090,1085468127255675049),(1091,1121523315976364201),(1092,1121529913046130869),(1093,14020088512500382269497),(1094,1103507265045233832),(1095,8966135536155247419546),(1096,9150639005139001606187),(1097,15772434639),(1098,1094503917570736158),(1099,94904624852840169098043423),(1101,120410617757883),(1102,15839617250),(1103,43435205845018),(1104,1040450275608510671),(1105,27917541402),(1107,25841342079002),(1109,309519165923766794971811274812),(1110,1080966171660509242),(1111,157784281153592),(1112,9298240006267967611082),(1113,76171292834334579537576138),(1115,126454307168284),(1116,118207567044691),(1117,12765709898993713274909),(1118,8855491110951476633678),(1121,1135020364117450849),(1122,1085494518957662409),(1123,1121523315976626377),(1124,8966203116541158547657),(1125,623996742166823858302160109778),(1126,1094504467595583690),(1127,1085496717980950733),(1128,138552827887740),(1130,4612208489316651565116),(1131,19194372127),(1132,1094495120404332701),(1133,129207382007995),(1134,127008761258150),(1136,1135043461982617789),(1137,1585335794821431325),(1138,1089973926376063130),(1140,129205234262173),(1141,1414228699687387195),(1143,1094477526137757862),(1144,9298023790046486437952),(1145,8412710713539419504797),(1146,1026942225773822109),(1147,8560329705972183711912),(1148,1089973376687325334),(1149,1080987068756779072),(1150,1094478076094898330),(1151,1121529911972421813),(1152,9003105606939157643476),(1153,131955221250102),(1154,1026919682966642856),(1155,127007486197961),(1156,127008291610831),(1158,75264635327071961598066839),(1159,15436529779),(1160,15772278959),(1161,1121529913046393045),(1162,133055538471123),(1163,100067437764751),(1165,8966104026902922125513),(1166,972895731106570441),(1167,16242229430),(1168,12765561280206010277917),(1169,9150688574425945243852),(1170,113261912268854),(1171,123159128227894),(1172,131956429209654),(1173,1441218405574606873),(1174,103366643802266),(1175,4612172457769041363003),(1176,132506923163803),(1177,4612122917624928018491),(1178,3579078226248617910301),(1179,136353335009462),(1180,123707272585270),(1181,4464548965583463874585),(1182,13825916982),(1183,9150639005135377129515),(1184,1013428126947156118),(1186,123157516771382),(1187,136354073067610),(1188,136901412266038),(1189,123157516836918),(1190,563003285641371677),(1191,1080977172481187894),(1192,12953501750),(1193,16175120566),(1194,6369300612288459218998474782474287),(1195,6369300612288459074867893543829551),(1196,3947895998738931843119),(1197,1094503917571096746),(1198,1058448728716075162),(1199,175926223003677),(1200,8855491099955487432747),(1201,129205167079578),(1202,14020088505352482938909),(1203,1026924631440031901),(1204,562985691508981786),(1205,21476384833),(1206,1026944424931295389),(1207,851283146058317978),(1208,102816485294234),(1209,119861331804371),(1210,136901412388918),(1211,1044962122311000233),(1212,1013397337870123150),(1213,1094478076094881962),(1214,1121529913046163637),(1215,1040428282691272873),(1216,138555109589116),(1217,157236269932573),(1218,626467483757186866425871523994),(1219,139098825031710),(1220,131956429013022),(1221,9335079442422691332250),(1222,292766414190911514),(1223,9298023808193931870364),(1224,9298023808193931911324),(1225,1094498968359354550),(1226,117658348314654),(1228,601708682971479263127449272524),(1230,1094498968963571890),(1231,1094498968963571893),(1232,8966135553749580988598),(1233,1089973926376104090),(1234,1040432681274695830),(1236,118211393011887),(1237,1040450824424702118),(1238,1040455773166624934),(1240,8523413693780991590574),(1241,129204025663563),(1242,76171182131347190535766170),(1243,76171182131347188388020378),(1244,1040450275608436886),(1245,118210788769881),(1246,123157785485370),(1248,130873009199294454394380330),(1249,69521499588903459315114023),(1250,35737886384170),(1251,1139544311555645621),(1252,1008919579114479680),(1253,1008911877231206464),(1255,8264843975289668640829),(1256,1080987069697146934),(1258,7600896314770914394139),(1259,1008893185533534238),(1260,1080987069696950302),(1261,1080987069697228864),(1262,123158188138560),(1263,131956429291584),(1264,131956832206950),(1265,927828392241012766),(1266,1026926829993599151),(1267,96768768688283),(1268,123159128260666),(1269,15369764977),(1270,103366643761311),(1271,846779546095444138),(1272,131955221053470),(1273,37783101309053012338475037),(1274,113262583488576),(1275,864790096045736000),(1278,123159128309824),(1279,136351924568119),(1280,1094503917571063974),(1281,1094503917638443174),(1282,102816753819818),(1284,113262583578688),(1285,101716571013289),(1286,121510666354899),(1287,16108003425),(1289,136355548954703),(1291,1139539913509134509),(1292,123157785206842),(1293,842269349196808334),(1294,131951865110556),(1295,1135026963334570077),(1298,136351925583930),(1301,4543804502870635784723267683778700),(1303,136355548954721),(1304,136353267253345),(1306,1094495120403939471),(1307,113259899133976),(1308,126458468679770),(1309,131956026753114),(1312,7969961829223346978968),(1313,129207382007965),(1314,12416573609),(1315,132504977145920),(1316,8043492043707663343646),(1317,12765628834750780792858),(1318,990912328639144093),(1319,70730425570672415227732015),(1320,136355549462640),(1321,1094503917571219657),(1322,8523233530552564129959),(1323,126456052252696),(1324,1080962878159519856),(1325,614090803558139179633424580776),(1326,131951999180830),(1327,132501755133982),(1328,6863017556719449718934),(1329,12987624833859011223644),(1330,1925349),(1331,136354475917432),(1332,5829855740962542395422),(1333,9298212923638247186507),(1334,7896134288640320413774),(1335,9298253512116429856951),(1336,8634085150470546735193),(1337,968374536943952026),(1338,11812593830),(1339,1080950778497720350),(1340,981883686357368922),(1341,1058472916629209118),(1342,9150422813660022513722),(1344,128104850071694),(1345,968376736504078478),(1346,9298167934925336166493),(1348,11812593819),(1349,9150666051479267508390),(1350,136355549855950),(1351,136353267253361),(1352,126458870505574),(1353,131956429406321),(1354,824246703410593945),(1355,76171182140359338062487722),(1356,1116991675178483832),(1357,1035930730847658126),(1358,9298023757610624966720),(1360,128658297241706),(1361,968375087236792473),(1362,76171477315281164759933111),(1365,8412728729038313152669),(1366,133054732320881),(1367,124806650757288),(1368,8412557571359201657000),(1369,1135041812513841332),(1370,9150566931049000927325),(1371,1099011914909573335),(1372,123615100178952994213257234),(1373,990912328102273181),(1374,129207314825403),(1375,68915671624569631903293594),(1376,1094478076094898346),(1377,132501754994718),(1378,940906974040123966614305194044),(1379,1094503917571096749),(1380,13577844094020107509868),(1381,1135036313881682090),(1383,9298275991627162722397),(1384,1040432681274720431),(1386,1040437628540108969),(1387,1040418382992457758),(1388,8375664084311025746090),(1389,1121521114201645228),(1390,9298122867041077305433),(1391,133605361377451),(1392,123705259655192),(1393,123705259589656),(1394,123705259687960),(1395,810742502202212376),(1396,927840490828922958),(1399,138553901891708),(1400,963870386016215063),(1402,409860004838195231),(1403,1008905284121591904),(1404,69520318997307479908802582),(1405,136353804419100),(1406,481935191867514911),(1407,8966144560948835467414),(1408,8966176069101918019757),(1409,9298240005716868702286),(1410,16242098231),(1411,911200040096166714914433204321),(1412,14698537119),(1416,990912328639266973),(1417,76171477315286115515064503),(1418,623995230898868868974619549850),(1419,8523418197380820164758),(1420,136354878406714),(1422,15053106169082507141186),(1423,9298212957725321977899),(1424,136355548913776),(1425,131956831314032),(1426,9298240006267967332527),(1427,133057014972528),(1429,138553901154419),(1430,129207784521915),(1431,8296446400106602086429351135739938),(1432,12765561280206010277919),(1433,133057014972513),(1434,136354878570574),(1435,1753209),(1436,136349643333656),(1439,131956832125040),(1440,7896044216647773003834),(1441,138553901154425),(1442,138555109982332),(1444,15772278943),(1445,10738720918),(1446,127008023109791),(1447,1094495120403980438),(1449,118209782218911),(1450,126456723587136),(1453,309517351981630540618521722909),(1454,136353804828785),(1456,74962256293718160435437736),(1458,1094495670428688586),(1459,72544183234950541930258463),(1463,136354475171936),(1465,309517351981630540618521763869),(1466,1135030266232520905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe1c1c688690da1 0xdac1b2802c86d7 0x148426382b3040a 0x4c09f80a7070e) (w 0xb624b80a70ed2 0x5bc3a180850dad 0x4fc01687f4814f 0x126c1b98b18805b)) (q (w 0x4c1478013005a 0xb3c16a887c827f 0x1be0378786840b 0x29c211805b1481) (w 0x82c4db81e915b2 0x1bc27c80850116 0x126c532881d06f2 0xb408b802f06be))) (q (q (w 0xa44146879e80df 0x2141028366810b 0xb40378b7506e6 0xc84398406f827e) (w 0x126c36883850fda 0x542037c02d00de 0xbc0378b1300e2 0x27a017c13f005a)) (q (w 0x8141b38291051a 0xbc016837316ea 0x1be24b802f827e 0x184c30c84951159) (w 0x46c037802f0026 0xd9c148828d07be 0x1bc1b98b75040a 0xbe248802d805a)))) (q (q (q (w 0x4e00986131432 0x1be2ca871d0c6d 0x1efa042c44d0d59 0x123c016408b8076) (w 0x1ddc226847c813f 0x17f204fc09f005e 0x27c2fb80a790a6 0x13e2017c02f005a)) (q (w 0x8c4318409f841e 0x54652485c2827f 0xbe016848d005d 0x4c0b784850f1d) (w 0x1b22009c02f005a 0x182a016c44d08a6 0xbe0168609088e 0x6ac0d681630fb5))) (q (q (w 0x16ba102c0df134a 0x247a01fcaf1007e 0x83e58281910abe 0x65e11181970f7d) (w 0x83e361820f1559 0x83a0cbc195032d 0x1a62016c02d092a 0x6cc045420f8552)) (q (w 0x8c618085008117 0x2d2a040c0610101 0x1ad412b82f106f6 0x116c01686090092) (w 0x126c3618aad092e 0x2ac407380d6851b 0x6a40d584cd103e 0x1bb409d80d1094a))))) (q (q (q (q (w 0x13bc01a80370072 0xe2a073c2230f7e 0x2ac407a845f0f2e 0x37c4d281ab103e) (w 0xb5401a87be85ab 0x16240e080e70bc6 0x1b242ed864f0d52 0x23431d86b5073a)) (q (w 0x171c0168609092e 0x126c36140e7851a 0x11c4a08257155a 0x16240e086e685ab) (w 0xb4304808d0c76 0x23e2190c4970d92 0x34447c435f81be 0x88c27786ed0276))) (q (q (w 0x70435a835f0bda 0x1824046863b0b12 0x235c24b86c9005a 0x1f9c4af43218642) (w 0x39c190435f80be 0x1ad416a828d0b8e 0xb4304849708b6 0xb1c16e82b4805b)) (q (w 0xb4158869881cf 0x61c559428d8d86 0x61e24681a705de 0xb6332802d041d) (w 0x2afa107c05f0135 0x3d425b42b580ea 0xb56416809c858f 0x9c00280e90945)))) (q (q (q (w 0x27404d813b0272 0xc860bd84c109ba 0x4ec01380050005 0x12e4376809d0136) (w 0x12542af845a8007 0x125435a402d805a 0xa2a016c28d005a 0x882076c40b01da)) (q (w 0xa2e27b82230642 0xa3627b84dd0fd5 0x6a20c3c18708e1 0xbc40c38261078e) (w 0x258a190c31103a2 0x125431c436580ee 0xdbe24a863c86d7 0x202a1b9c3290c79))) (q (q (w 0x7ac403437b892a 0xe4e24788fa86ff 0xede4008a1b019d 0x18ac15488230c61) (w 0xede08a83b68773 0xeca1bdc37b0c79 0x26440a343b381be 0xf86424832287a3)) (q (w 0x1c4416680230031 0x156402c43ef84fa 0x2743d8829680b3 0x1a41f0872e87eb) (w 0x7d603b81f4882f 0xcd222fc75f03b5 0x10340604335867e 0x19a445e85450ad6)))))) (q (q (q (q (q (w 0x103617180988183 0xd4231c6dd0131 0x119e19b837488cb 0x11f633a84590c09) (w 0x42c101814d13dd 0x120601f87be829b 0x1202249c917053d 0xc5413244a380b2)) (q (w 0x124437a869684cb 0x69a18ac0df091a 0x1a9c5588a590312 0x1f9c42644b581b2) (w 0x1dc2e281a7035a 0xc54363805d03c2 0x82c2d382030c72 0x20dc5934203896a))) (q (q (w 0x37c25a81270406 0x2c9a18ac92d0407 0x42c1018ac101be 0x12d4558878c896b) (w 0xc5410180d90d4e 0x296218ac1a90407 0x6240a28a0b0256 0xc5408a8203096b)) (q (w 0x52c006892c862b 0x80e1018115062a 0x88a046c4990119 0x12de02e83158fce) (w 0x29d2273c0770dad 0x7ac45744ed81ea 0x684276450b813a 0x29d2287ca590406)))) (q (q (q (w 0x80c0d0854782c2 0x71628781c5018a 0x71408584b503c5 0x69410181a1033e) (w 0x8042318638838b 0x7ac35387ff019e 0x364006805d0b8a 0xd427381e9038a)) (q (w 0x1d2c2e241c58406 0x279400f84b58c72 0x5a40d1814b028a 0xd435381eb038a) (w 0x68c3c141c58406 0x80c0e281e303ce 0x114433b41c5822a 0x18940da860e8407))) (q (q (w 0x1a1c034862289cf 0x1e9c02484c48a1f 0xd9408d81728a9b 0x4bc244830882e7) (w 0x12260a9897e8613 0xf8a2b0c44f0059 0x8822b1c27f0232 0x3bc38a45658fce)) (q (w 0x27b2077c117028e 0x1d2c31a41478236 0x15842e045858ac2 0x5bc49681eb0b0a) (w 0x7c046800d006a 0x110c12384068b0b 0xe2c174847107be 0x161406982c9078a))))) (q (q (q (q (w 0x67c0b780c3110a 0xba60118011022a 0x24b453a812b0a8d 0x3417484950346) (w 0x53c06742e9811a 0x5a444281450887 0x8843a985328b0b 0x168e228802c8b13)) (q (w 0x171e0b785c38052 0x1322edc4510c59 0x171a189c3070626 0x1b5411045c78092) (w 0x88431a45e98c72 0x182633c85bc8bdb 0x68c08a82e90295 0x273c31842e9891a))) (q (q (w 0x125c24a87f48c9f 0x1a52336c2cd0ccb 0x1a5c42f863106b6 0xac401a84b48d33) (w 0x1c440f381eb0d32 0x1ae44d68028896b 0x1f3a354c5610b46 0x1af2358c07b00e2)) (q (w 0xa420589ad07ce 0x88427985a30f9a 0x9f455d46bd8716 0xccc478862f0d87) (w 0x1a1c36185a68d93 0xcdc1a286c90d7a 0x1af431846c38666 0x79c0f586c30d2e)))) (q (q (q (w 0xe2c25a86a90d62 0x1264246849708ba 0x4bc0f344b5876a 0xf1415080cf001a) (w 0xf7c5968389074a 0xe5c33684b504fe 0x12540d1816902de 0x21c225ac6650b8e)) (q (w 0x57407d466d8236 0x19b43e880cf01f7 0x46c13f83df0732 0x12540d1819f02d2) (w 0x12d424c82e90cca 0x126407d8abe8cdb 0x1f3c599869881f7 0x125c0cf845d01f6))) (q (q (w 0x123424a82e90932 0x5bc336838b075e 0x7840f581a3096a 0x1c14559890c81f7) (w 0x1a9a0f0c48d1136 0x78407d82e993d6 0x12d424b819f02d2 0x17b207dc16f092a)) (q (w 0x5a62b584f70ac2 0x1f2419b83e70d0d 0x5a423c84770632 0xba41898471085a) (w 0x7ac07d827d04ea 0x12d41d78497033e 0x1234336838b0d52 0x12542e386650932))))))) (q (q (q (q (q (q (w 0x79a07dc16f0346 0x5a63328711059a 0x3ee0b481df01f5 0x167a0b4c7f1136d) (w 0x1a5434e865916e6 0x67e3e786190cfe 0x12e4030840d1175 0x22542ab40618eae)) (q (w 0x13c43bd847b00c2 0x77e19f85a309de 0x1fa40f587430b25 0xba63a481e18442) (w 0x15bc2ca858f007a 0xf62d184590b22 0x17040ff849503bd 0x13bc03085c90b66))) (q (q (w 0x183a0efc44b08aa 0x2040f581f90e86 0x17cc2d980610966 0x168c22c81df0fc2) (w 0x2061f3836a80c3 0xb4c16780150121 0x77e1c283911202 0x99c2d982b3082d)) (q (w 0x2641718322859f 0x13a425680998a3a 0xb3c215816303ba 0x44e089860f00d2) (w 0x99c4438889019e 0x1ea4466838501fa 0x168c1f280810c6e 0x11642f9844b0c7a)))) (q (q (q (w 0x115431a85b30c66 0x16cc07e81128103 0x18cc0678ac704ce 0x18f41c28889110e) (w 0x18d422c85f30896 0x14b2089c5a308aa 0xc3c375862b049e 0x10ec034824d0786)) (q (w 0x4bc58081df0c1e 0x44c1ee80630262 0x22240678ac704ce 0x168c16d8385110e) (w 0x17cc225863d0636 0x18d42d9863308b2 0x130404c411388aa 0x2661ea85450a86))) (q (q (w 0x5c04c826b1051 0x17cc31b87b701fa 0x26622a863508b2 0x136c13582e1052d) (w 0x1eb43a880230c56 0x26404d84bb097a 0xc6c0348afd0bbe 0x73c43d40998c6e)) (q (w 0x1e3c10389f68263 0x77e105874283bb 0x183c0b7813103ba 0x18d404081130132) (w 0x18f42ca85f30b66 0x112c22a85a308b2 0x77c2d1408180c2 0x69c25c80968133))))) (q (q (q (q (w 0xf40f081d109de 0x2642c7850300ba 0x324040806108e6 0x16aa01ec5a302de) (w 0x184225803d03be 0x1414137403d8b46 0x5fc27d831d07ce 0xa9c15682f705ba)) (q (w 0x147c295856b06ea 0x17fc2fa844b08a2 0x252a04bc33708b2 0x182c24b8459007a) (w 0xf62258459007a 0x2664be80d3019d 0x14943bd837f1259 0x27404d885100ba))) (q (q (w 0x17f419b80970982 0x18144ba84590e66 0x182c2d18099070a 0x180416d85550896) (w 0x125c2fe409988b2 0x16bc14580970227 0x17342fa844b0c16 0x178c4ba84590bfe)) (q (w 0x112c30585af0132 0x5bc17f409788b2 0x3f40f5822c8133 0xd4174858e8263) (w 0x168c0b781a700e2 0x2b6c03885aa82ff 0x168c04c844b02fe 0x1d242e4417f85b6)))) (q (q (q (w 0x6b456d8035043e 0x33a0eec8ef106a 0x178a0f0c0f10fb2 0x7ac0ee81150262) (w 0x2640bf88fd106e 0x168c16d803d012e 0x204030831b0896 0x18624b89bc807b)) (q (w 0x188a040c44b0c4a 0x112c3128081092a 0x125c349403d807a 0xb6c396845505be) (w 0x20da040c4550b82 0x6740674097859a 0x28e404086b88133 0xb542e5408188aa))) (q (q (w 0x106c2994131963e 0x1eb43bd81d91662 0x1cbc03484bb0eba 0xea41e3417f866e) (w 0x77607d81a8833b 0x81e06880350f8d 0x154455781df0b31 0x23431581ad039a)) (q (w 0x77e24a8654839b 0xcdc32b82bd1499 0x1d0c0f5893b0666 0xc0c0e085510b32) (w 0x26ea10fc08d0c56 0x14d40d581cd0756 0x15e426a8aa3008e 0x199c0ef8329043e)))))) (q (q (q (q (q (w 0x126c0b786590cd2 0x25a0e6c495091e 0x7360e680978e22 0x33a0efc20b0b31) (w 0x20bc59a81c90956 0x87e078865d02de 0x29b43a1894d03bd 0x21a433483ab05e2)) (q (w 0x7442468659019e 0x125c0e4846f08d6 0x68410f80f10cba 0x19520efc08d0c56) (w 0x74c10684a11282 0xeac3a18189019e 0x684078865d10d2 0xdf406041a1811a))) (q (q (w 0x1ea410e8a6f09ee 0x4440f5847f025e 0x234315816f0e86 0x634067842d035a) (w 0x3c410f81df0342 0x16da060c1cd0cba 0x7a402e807708c6 0xd4046862b02de)) (q (w 0x45411585e28223 0x7ac08881a181fa 0x69c068808d0c56 0x5bc3c7816f0182) (w 0x7363f185e28183 0x3f40938ae909da 0x1e3c0f581890222 0x18ac060883511de)))) (q (q (q (w 0x1e22060c16f011a 0x20dc09381e1155e 0x4460c480f102de 0x302093c44b0c79) (w 0x44447e4097812e 0x3060b781a70356 0x692088c2f906e9 0xadc4c541a583ba)) (q (w 0xe6409441dd8486 0xaf458b83868253 0xcfc5ad41df933a 0x77612581dc83c3) (w 0xca210fc077076d 0x7c10f422d88ba 0x92e0238320843f 0x8261068209155d))) (q (q (w 0x14aa137c07b0dad 0x17c22f42cf8516 0xaac39042e1841e 0xba622385c885c7) (w 0x16e20cec2610339 0x187a130c5c108aa 0x1ba040c4550102 0x18bc318862b097e)) (q (w 0x15f401d85fa80df 0x1f4004809285f3 0x1a3457e862680fb 0x25fa049c5cb0d82) (w 0x184a187c97701ee 0xc4e2db865700d2 0x1a3218dc3391275 0xb9c35c432194d6))))) (q (q (q (q (w 0xca60e0857e85cf 0x1daa1b5c4e70be1 0x1d042bc437f854e 0x115c30f43b78bee) (w 0xb3c23343c78be2 0x173c308861b14fa 0x23ba167c45d0c2e 0x103606c879701ea)) (q (w 0x1e9220dc3370cd1 0x117e29584f70446 0x1eec2c981ff0c4d 0x1c006809088d7) (w 0x1f603e808e88df 0x195a047c8570b19 0x54c221441b8836 0xcbc16083308887))) (q (q (w 0x11de0f9892e8583 0xf8a08ec0df0239 0x612094c3db0252 0xdcc318418584fa) (w 0xf6e14088d886e7 0xdd21f1c28116c9 0xccc437447f963a 0x12ae15e8263065a)) (q (w 0x12ce2b881c10b91 0x6b40d38aa30092 0x1f34230821c896b 0x8762b5856709ee) (w 0xd661b085a106b1 0xd862cc81f10c55 0x16aa230c1050cc1 0x203400944bf916e)))) (q (q (q (w 0x4ec0cc85fc89b7 0x1d7426c808d09d6 0xd7c25d84bd0c62 0x1a742cf85bd041e) (w 0x148c47186c68333 0x1bec10784b90562 0xe3a273c199143a 0x3fc32682cb055e)) (q (w 0x76c158896508f2 0x17c0fc83450fa6 0x83c25d877b0eba 0x139c50e86fb09fe) (w 0xaa426240ff8332 0x1cb41c287f08333 0x4140c942af88b6 0xd1638888728597))) (q (q (w 0xdea1c7c4470c79 0x124060863b088e 0x1fda1bdc4df0f3a 0x115431a84e7870a) (w 0x13ac51a862c89d7 0x125c12d44eb801a 0x1cac24a825a89db 0x25ea276c4ed0c62)) (q (w 0x294c12642018402 0x1a419142d785ae 0x187c23686b889f7 0x13fe0148aa108aa) (w 0x141639d86d30dc1 0x2a6a040c0810051 0xac42cf451f8046 0x14ce24a85a7092e)))))))) (q (q (q (q (q (q (q (w 0x155e50f82bd1509 0x87a10ec21d1115 0x158608a807712e2 0x256c241801503cd) (w 0xa742cc44838f52 0xaf457d45678556 0x3419884470b52 0x159e29985ab0ace)) (q (w 0x256c2c98afd0b49 0x111c2c885a9106e 0x163c29985ab089a 0x8c01085e3116e) (w 0x14cc2d5800d001e 0x159c2ce82ab0b32 0x159e1558599053a 0x2bea25fc533097d))) (q (q (w 0x159c00884bf0f5e 0x12fe29982ab0b32 0x159e0f5874308d5 0x287c2ab801516c9) (w 0x16a42b3806b0666 0x16ac223880315f6 0x16b424d859f0a66 0x169c24e8595091e)) (q (w 0x10441d744bf897e 0xebc07c8a8a8823 0xebe54b83dc81f3 0x264c55b838d03cd) (w 0x12821c6c2bd065a 0x12140af89910826 0xc240f482630452 0x4405080890502)))) (q (q (q (w 0xcb456f81e70662 0x116401482bd00f2 0x18f2044c453005a 0x1fbc0e5822f0ec2) (w 0x148c27b856d07ae 0x1afc13380450a56 0x2b7c1c6837d0502 0xcc400880a10112)) (q (w 0xb45a782bd00f2 0x64422c802908a6 0x298c3d34089889a 0xcb4199804502be) (w 0x1e4198801104fa 0x114c0168b4f057a 0x2240c884590052 0x2fe05f86248113))) (q (q (w 0x264a0afc44d1461 0xb2117c0e105d6 0x644368845309ce 0xe143f880a48613) (w 0x199c153885e814b 0x158c23984910af6 0x2941178739113a 0xe1418483cd089a)) (q (w 0xa4229802d0da2 0xc12052c19108b2 0xc2633383058936 0x46c241827f136e) (w 0xe142268077165a 0x6443688453005a 0x26a44d840a5814a 0x87c08a896e87bb))))) (q (q (q (q (w 0xf74547421f925a 0x64422c80290da2 0x199c182844d0d8a 0x116401486d107ba) (w 0x57a182c44d0322 0x116401486d10f5e 0x126c3d3415f8322 0x26020afc19102be)) (q (w 0x200c4f983dd8922 0x1d34054863d00b2 0x251c22c8029015a 0x29435f81910112) (w 0x2b6226815f0d8a 0x2b43d3815f145d 0xf72056c44d0322 0x104e1358191109e))) (q (q (w 0x14745258ab507b9 0x199c22284130a86 0x17403680151022 0x57c36280ad0142) (w 0x1164014830506fa 0x64404489470da2 0x22622680a50d7e 0x113404480210611)) (q (w 0x199c50980a58322 0x11342e480890042 0x29624a80a48113 0xcb440e833306b9) (w 0x1a42938947108a 0x1fa405c84f500ba 0x1ab40c884590052 0x2602056c2f5089a)))) (q (q (q (w 0x18f4056815f891e 0x12542e4819102aa 0x1e92056c0a5089a 0x123c4c082cb093a) (w 0x12542f186bf0322 0x1134229802d070a 0xc2657a8946860b 0x251c03480b902bd)) (q (w 0x554056863d057a 0x64422c8029060a 0x114c01680a50b92 0x23ca056c44d092a) (w 0x1b34422832d04aa 0x1a42d58947057a 0x18f405c805d00be 0x172422c802902aa))) (q (q (w 0x114c01686ad014a 0x123c4c080ad089a 0xc220afc4950322 0x26645ba430591ea) (w 0xc1412082430936 0xb40c884590052 0x1d744ab86ad08a6 0x1afc2e4873709ae)) (q (w 0x7540528495089a 0xc145b28308860b 0x135c29e83d704ce 0x57c2f188910e6e) (w 0xe1435f80ad091e 0x64422c802906fa 0x17240ea8453005a 0x2b6052844d092a)))))) (q (q (q (q (q (w 0x57e07e8acb1121 0x2a6457a899f128d 0x64c3d2815902ae 0xa4247898102be) (w 0x114c016819108b2 0x113424a85c903aa 0x55e2f180ad014a 0x56612b84931359)) (q (w 0x123c1f881f31301 0x267c4a380690136 0x53c0aa8a990c7a 0xa4056815702a6) (w 0x114c016819108b2 0x29422684950b92 0x1cbc0f983f0815b 0x113431e85c900d2))) (q (q (w 0xa415e884a82ab 0x55e229802d08b2 0x127424781551301 0x29424a8157128e) (w 0x157c00941558322 0x10a447584aa82af 0x149421684af0ef6 0x7cc1ba88d50a56)) (q (w 0x123c31e87a71302 0x2b417a849d0936 0x5540ab82bd0666 0x1164014844d092a) (w 0x2b6229802d0322 0x200c31e87f310b9 0xd412a88f5093a 0x1724056836d0d9a)))) (q (q (q (w 0x1ab40aa8157014a 0x1164014844d092a 0x254c229802d0322 0x125c4f040a58322) (w 0x115c0c886d1014a 0x55619b8692815b 0x29424b87af0fe9 0x2b404a8089003e)) (q (w 0x1d620abc4590052 0x2ac54a415f85f6 0xc1628e831c8327 0x83a184c16b05fd) (w 0x12443fa435d8ebe 0xf760e881a686fb 0x21821f8c1810ee9 0x2b62209c7e90a2e))) (q (q (w 0x1dc1bd44458256 0x28144fb437b811a 0x1614244814f15a2 0x37c0a2808d0c66) (w 0x2b4422281e2890b 0x27d2222c0df028a 0x121431c80df0992 0x582242c08d022e)) (q (w 0x2341ef842f081e 0x2b4450580df028a 0x58608c87b70022 0x24144fb812d0f51) (w 0x280c0b5810701ee 0x58406f808d0c66 0x151c24a87a281ef 0x4b604680f701be))))) (q (q (q (q (w 0x58409680c902e9 0x41c24280f7058e 0x272a07bc08d0bbe 0x1074046862b092e) (w 0xe740c8845d077a 0x2342ef80f70716 0x4b604680170f46 0x27d20b0c08d0f45)) (q (w 0x58422e83bd0046 0x3dc1c5839d0322 0x2342ef812d0f6e 0x23401185de825b) (w 0x5d6225862c82c3 0x2034237849b00dd 0x71c3ba804d09b6 0x33c0b581830316))) (q (q (w 0x29d4008800d029e 0x16cc07b863310d6 0x177c06f812d003e 0x110a037c08d02c2) (w 0x3de568810702d6 0x4b42ef863300de 0xd2c197406f811a 0x18ac037880a8307)) (q (w 0x18aa037c08d02c2 0x1edc31c82ab059a 0x58604685df00de 0x5c40888190099) (w 0x18cc07b81c7148e 0x54c4fb816b0eea 0x5243db812502c2 0x177c09680df00de)))) (q (q (q (w 0x11242c5406f811a 0x20742f785830616 0x2b8c15585810af2 0x4b6223802c824b) (w 0x2b820a9c021146d 0x54c5418573089a 0x2220b0c49b0b0e 0x62e2b98095092e)) (q (w 0x1d5c490833f15c9 0x15f42b7895f09de 0xbbc03c806d0566 0x15dc0c5804909be) (w 0x54c09281610aea 0x2ce20a9c49b0b0e 0xdb20b0c02d092e 0x1cbc04e857d006a))) (q (q (w 0x16343f484ef0972 0x54c2b885770922 0x49609281610aea 0x4b42c382ab012d) (w 0x125c2c5844d0ae6 0x49624f849b024a 0xb2096ca010059 0x41416a4153933a)) (q (w 0x4920b0c5930b4a 0x22320c5c03f0076 0x10ac01642c78736 0x20dc3db86b48617) (w 0x147c3d78734877b 0xef63888023077a 0xaa4362849b0d35 0x103e01186670556))))))) (q (q (q (q (q (q (w 0x107603481f303b1 0x2c420bfc1f302fd 0x209a215c27d11ea 0xb2217c7130bce) (w 0x29a42e4446f8f52 0xaf615e802c890b 0xb20b5c16b0059 0x10f4016416d82da)) (q (w 0x109e213802c887b 0xb2212c4250059 0xe1401644298852 0xe2e20a838a870b) (w 0xb2210c4210059 0x9cc01644238846 0xae615c802c84e7 0xb1215dc2bb0059))) (q (q (w 0x5bc01642c5882a 0x10ee21d802c82df 0xe22249c80d0059 0x211c0164389882a) (w 0x12be41f802c8957 0xb2263c4c70059 0x232c01644e7906a 0x10fe21f802c8a2f)) (q (w 0xb2292c8c90059 0x148401645338dd6 0x14a6294802c8a43 0xb22a3c9130059) (w 0x1b340164557919a 0x15d643b802c8adf 0xb22bcc7090059 0x2684016457b9236)))) (q (q (q (w 0x38e20a80e28b03 0xb22c5c41511f1 0x25f4016458d9166 0x166620a89a28b27) (w 0xb22d0c73d0059 0x2a9401644398872 0x14d629a802c8b47 0xb229bc5370059)) (q (w 0x9e401645a5956e 0x16a6434802c84f3 0xb22e3cac10059 0x23fc01645cf91de) (w 0x179e4c9802c8bbf 0xb22f6cadf0059 0x223c01645ef8e36 0xdb61b6802c8c37))) (q (q (w 0xb2131c2630059 0x271c016463395fe 0x1996537802c8c77 0xb2220c4410059) (w 0xbfc016466d9112 0x1a664ad802c85ff 0xb220fc41f0059 0x105422d44d589aa)) (q (w 0x17e620a85f888b7 0x1ad2354cac70059 0x10540cd46b5882a 0xe461c8802c8337) (w 0xb235ecb150059 0x1054161415b82b6 0x50e0a1802c8587 0x1ada0e5c1cb0059))))) (q (q (q (q (w 0x1e4401646b7882a 0x1b1620a882a8d87 0xb2017c415005d 0x2d9401640138026) (w 0x1b363a1802c8d93 0xb2367c9990059 0x10540c346d3906e 0x92e20a824a830f)) (q (w 0x5ca36aca030059 0x25c0164173882a 0xcd619a802c812f 0x2392060c0c10059) (w 0x105448a46d7882a 0x77e0ef802c8db7 0xb0236fc78b0059 0x10542e142c1882a))) (q (q (w 0xf8e1f1802c882b 0xb226dc4db0059 0x103401643db87b6 0x10d621a802c881b) (w 0xb2241c4830059 0x80401645678ace 0xc26184802c8403 0xb216bc2d70059)) (q (w 0x8bc01644eb89d6 0xe361c6802c845f 0x18da016c0f70059 0x18bc2d9860f112e) (w 0x1e1c114892c81ef 0xf9423d422980ee 0x1bae17a84708b87 0x166415e85e5043d)))) (q (q (q (w 0x1ce237dc07714e6 0x39450d8aaf0906 0x25c42cc801f01de 0x5641414599822a) (w 0x1f0c07283950492 0x29cc2cc86fb0ac2 0x1e1c0f380870032 0xf4408a801f00ee)) (q (w 0x79c0f4801f0452 0x2b9a00cc077022a 0x15a44fb8a790636 0x12fc400821f0d5a) (w 0x27c106848d10c6 0x25c437d81eb0032 0x7c08a822903ce 0x663cd804500ee))) (q (q (w 0x1652043c06d0f31 0x27e31b862b03c2 0x3962278a911645 0x56634d83e90b55) (w 0x8520f0c33306e9 0xd3400942158256 0x8a659288f68027 0x1c3a124c3851649)) (q (w 0x180c141c735126e 0x182c49c85f70892 0x294512431b892e 0xd661ac848a87a3) (w 0x1a2a091c10d0245 0x26aa032c5ab00ca 0xc1c368425f84be 0xfa615e88450c02)))))) (q (q (q (q (q (w 0x17f41a58497098d 0xfa42bd85f70552 0x12bc1968845049a 0xfa63008387057a) (w 0xaf42c0807b0659 0x1b3c55e83e88917 0x160415e8845060e 0x1ec2c043e98c02)) (q (w 0xfa42f6838c8ac3 0xe3624585610a42 0xaf436480150659 0x180411f894487d3) (w 0x9f4245c5f707d2 0x158638884928a43 0x2012245c48b0a42 0x22841c385218e22))) (q (q (w 0x15a6245838d057a 0x2594306834b014d 0x21741f284bb0ef6 0x17c42d7859107be) (w 0x2af403c83db0bda 0xd41f48333064e 0x122c2b485f706da 0xa0424940a7857a)) (q (w 0x12543bc40a7814e 0x217415385af0c0e 0x11e446a856b0982 0x17dc1b680350666) (w 0x7e441385fd0ad2 0x153c30688f50b22 0x15bc1c6838704aa 0x7e61f486010916)))) (q (q (q (w 0xe0c193c3170b5d 0x7e4216842902c6 0x23d42c882bd0be2 0x153c30688270bfa) (w 0x15bc1c6838704aa 0x29c1f486010916 0x7e613383f4814f 0x29c18b85af1136)) (q (w 0xd42b7824f057a 0x15a42fb848b06da 0xdb64a485fc814f 0xa321c1ca81019d) (w 0x139434d428d806a 0x11ac40a863e871b 0xfa622386ac87b7 0xe541cd85a9092e))) (q (q (w 0x7c41ac86ae87eb 0xe6c12281eb03e6 0x8744ac42458732 0x1c9435686a307ce) (w 0x178c2488497113a 0xe641cb83950e8e 0x31c4fb861d048a 0x1a9c1fa80cb019a)) (q (w 0x87624b82690936 0x1802122c1210211 0x87424b86ad089a 0x9a624a83e8843b) (w 0x16a430084950109 0x2161cd839504d2 0x9a624a84490d59 0xcdc135830509d1))))) (q (q (q (q (w 0xacc340865d03ae 0x17942d284cb02c6 0x41422384e10dbe 0xe6c2f1889d0d46) (w 0x7cc10e86910732 0x1c944fb80850c3a 0x1ab406680cb018e 0x31e1ca8269092a)) (q (w 0x31c3a380a50c01 0xe5c1ca82690d42 0x21624780850c3a 0x11c0e88311030d) (w 0x1a440428a0e814b 0x12745074085843a 0x127c34840c7810a 0x1bda042c085018e))) (q (q (w 0x4c2063c2610022 0x4143f181f3091a 0x25c53d8ad70b62 0x2342d989950efe) (w 0x31c38385e3006a 0x31e01182950022 0xa5404b86c50589 0x33612187b88197)) (q (w 0x27042a94187857e 0xed41f381f30816 0x125423885cb0b8a 0x4143bf81d1091a) (w 0x2b5c04685b30bc6 0xafc16282d1030e 0x32c2d8826112e6 0x9f4063829c830f)))) (q (q (q (w 0xa7a0c3c04d030e 0x31e0c382eb018e 0x61e370806907c1 0x1cb434c889105a9) (w 0x183a0ebc0290896 0x58409887e101fe 0x1254129882711ea 0x1fa430f40ff810a)) (q (w 0x3fa098c6b90c6a 0x75c24681310d32 0x178c25c845509de 0x234011800f013a) (w 0x9f414e802904fa 0x32c01484510e26 0x1ed417580c7006a 0x13a4256809c81ff))) (q (q (w 0x58604681268263 0x7c457d80af00f9 0x12e4277822103d6 0xa40b0809d0efa) (w 0xb4c50684970196 0x99c0c3407d857e 0x178c335877d03ae 0x90c15987b9059a)) (q (w 0x58614a8096815f 0x7ac277822101ed 0x27400d81330972 0x2c406781630802) (w 0xbfc44985e302ba 0x1ee4166805b0612 0x125423883a5078a 0x58405781d1091a))))))))) (q (q (q (q (q (q (q (q (w 0xb4412e813100fa 0xb14121824705a6 0xd407f8973057e 0xbac02680c7011a) (w 0x14400dc0850f6a 0xf6c235860e80b7 0x2be491842680fb 0x16bc058c4570b81)) (q (w 0x3de05683c6818f 0x16c07fc2eb0f69 0x4c604a808880b7 0x16c18b849700b6) (w 0x224403289688267 0x49c225877d0ab6 0xafc4bc82430f72 0x2c2401080cb0e22))) (q (q (w 0x124424b8b490052 0x16c0998049011a 0x16c02480288267 0x3343f282be82bb) (w 0x33602d8049004a 0x2d0456e846d0aed 0x277a0b0c2fb14e2 0xdd43e7809112d6)) (q (w 0x145428884f70a46 0x1c8a048c16105ca 0x2c1698091091a 0xa7412782bf141a) (w 0xd414f8b090e22 0x10c04681330566 0x32c01085e302ba 0x33402d8b490092)))) (q (q (q (w 0xf5429d87e88123 0x153424683190d3a 0x18c4010829d04ce 0x32c30c8105011a) (w 0x1a5406685e30092 0x4cc02d8b490122 0xb9424a82fc8123 0x13bc288829f049e)) (q (w 0x28aa065c0210566 0x2834050800b05a6 0x2c24388829d057e 0x32c11081eb0042) (w 0x10c0998035011a 0x16c024809102ba 0x123c54e815e8197 0xacc133827d0c5e))) (q (q (w 0x32c2bb829d011a 0x16c021808d0042 0x1532065c09102ba 0x16c0658091092a) (w 0xc9450640918266 0x24407f804e8197 0x336158865e809f 0xc5a07fc089062d)) (q (w 0x114048802908b2 0xa2022c05b009e 0x334136404f88b2 0x246022891c80b7) (w 0x153a066c0850499 0x21440e4133810a 0x57e042851682bb 0xc1a067c085019d))))) (q (q (q (q (w 0x21447a4161810a 0x75e0428578830f 0x2ac210ec0851309 0x21413c424d810a) (w 0x9a6042881684bb 0x21e213cc0850c65 0x214113429f810a 0xb1604286ce844f)) (q (w 0x2aaa168c085104d 0x2144b642d3810a 0xad604282b485f7 0x259a0fac08503e9) (w 0x2144824305810a 0xc9604284fc860f 0x161204cc0850131 0x2140c24359810a))) (q (q (w 0xe560428442830b 0x87a16bc08505ad 0x2140a1421f810a 0xb6042802c8287) (w 0x10ba1cbc0850855 0x21411f4399810a 0x2160428382847f 0x19421c1c49d0fe9)) (q (w 0x1254328439b888e 0x8d427d43a5889a 0xb641f143b5846e 0x149446785a5019a) (w 0xa642da42d9870a 0x8dc11a83b50646 0xf1e15486468533 0x191a1eac48d0ca5)))) (q (q (q (w 0xe141fd43db854e 0xfa61c289b087c3 0xe941fac2b10c99 0x193424883da874b) (w 0x285c18780ce8803 0xe1412481170c76 0xc3e20b85b48493 0x19441d284970c8d)) (q (w 0x227c32043a5889a 0x17403c82710b6a 0x57411f88450d92 0xb44425415d857a) (w 0xaf40ae856f04aa 0x9c6225865082bb 0x18442cb81051319 0x18a402e807b00e6))) (q (q (w 0x192c1d285f5011a 0x10ae24b8650882f 0x5760ae86430896 0x57432484490855) (w 0x10ae1c2889282bb 0x7cc42784870a89 0x2343148239046a 0xf5432683a50bea)) (q (w 0x25c308842b0c96 0x19441d285f50c82 0x190c22a86490896 0x110e0ae83da885f) (w 0x1932217c64d085e 0x148c1ba44438886 0x10bc15e852088af 0x1782235c4430c82)))))) (q (q (q (q (q (w 0x124c00483ef082e 0x110c320846b04fa 0x9f42b04009885e 0x19040ae83c6882f) (w 0x1e413c415d882e 0x125400443c78092 0x57422586428013 0x574004865082bb)) (q (w 0x57619b806a8013 0x126c366864703d6 0x234314848f0ca6 0x125432880090c8a) (w 0x191a20bc3a50bea 0x574322442f8936 0x23431481f30012 0x194c21783a50bea))) (q (q (w 0x194420b8611091e 0x125c1ed4417892a 0x17d420b864d012e 0x9c613883db874a) (w 0x213c32483850c95 0xc8c28d85410892 0x8d4060841f00ba 0x105c32682370472)) (q (w 0x19441d285f502de 0x24322865307b6 0x1b3429885b487b7 0x190c1ed80350092) (w 0x17d4046862904e2 0x105c2004271874a 0x25c2fa427184e2 0x158a138c271074a)))) (q (q (q (w 0x43406743db870a 0x221c33680230f6e 0x1baa200c3a50bea 0x5ac21082e5010a) (w 0x26945688513006a 0x4341eb8adb0a7e 0x8cc01187b701fa 0x192411b8239046a)) (q (w 0x10041d285f508aa 0x115432483db0c96 0xf9c1ea40858c86 0x152c09b80010816) (w 0xf5c2a2856d09ba 0x8ec11c8235020a 0x19441388611047a 0x43620b864d074a))) (q (q (w 0x19b4443827f0251 0x4343258233870a 0x115432480850bc2 0x17d4321844b0ca2) (w 0x1902042c641074a 0x84187410d853a 0x191411b82350477 0x190413886110012)) (q (w 0x8f413f810c847b 0x137c2da410d8c82 0x147419183b500ba 0x4141eb823d0a86) (w 0x8e411a810d0c96 0x19141388611046e 0xe942fa80850012 0x165c0f88518821b))))) (q (q (q (q (w 0xa64043805d0a3a 0x234314804914e6 0x2432282710c22 0xe942fa80850c82) (w 0x192c42783d483e3 0x105c3268239046a 0xed428d85411222 0x9c430881f10b6a)) (q (w 0x178432080090c8a 0x1ebc324410d821a 0x194404286410892 0x8dc11a823b021a) (w 0x9c430880090c8a 0x105c32682ab0c82 0x194424a83f48013 0x2163238009088e))) (q (q (w 0x21400484970735 0x38424887388013 0x90c0af4085870a 0xfe41fe849703ae) (w 0xe14212830b058e 0x11bc096853301e6 0x125c1fc81d6821b 0x90c15c8309019e)) (q (w 0x4b429980f3070a 0x2ba0ebc085021a 0x101417883c30346 0x4340eb82bf019a) (w 0xe14237806305ae 0x2be0428533025a 0x10141e582410b19 0x5ac33684410a52)))) (q (q (q (w 0x2bc00b85570252 0x4b429980f3070a 0x125c0af4085810a 0x33412a82bf0922) (w 0x2be042838500c6 0x30c1e5827f0a6d 0xae424d80f3880e 0x90c031869908de)) (q (w 0x43624b8385015e 0xf2c0d182290bcd 0x3cc06182ef1516 0x1a64237849b080e) (w 0x14a4121806305ae 0x43424b8385015e 0x5c2ab40af8922 0x126c2c640f3815e))) (q (q (w 0xf642488247021b 0x23da096c0af01e6 0x75e1c280c502d6 0x1b540eb8a550251) (w 0x31453041d7870a 0x75c0ce83cb01f2 0x31452d419d870a 0x46c0ce8535083e)) (q (w 0x57c12c82eb0e72 0xe1406683f7092e 0x3cc1ec8491010a 0x432042c12d015e) (w 0x3cc1ec84910482 0x10ac04240af815e 0xdc55c4085815e 0x27c50440af8012))))))) (q (q (q (q (q (q (w 0x27e14a83cd020a 0x33a079c2b70199 0x45c0778a1b12e2 0x3ce079826881df) (w 0x7ac34e84f90c9d 0x45e01a8530821b 0x4b606682d71371 0xb5c09682b905dd)) (q (w 0xfdc04287f4825b 0x18c00b85571126 0x18c2f68385025a 0x130a031c385025a) (w 0x4b608d8699070a 0x17a20b4c11b02d1 0x86404d84b909de 0x1b74107419d8b8a))) (q (q (w 0x446378811083af 0x1b1a0f8c35f0b4d 0x125c528420f8922 0x8a618682ee8433) (w 0x70a0cec7190339 0x2425241c38012 0x8de0048500846b 0xa2a033c00900cd)) (q (w 0x2411842398012 0xe00480028463 0x87a004c00908fd 0x157c33b421f80ee) (w 0x8f627882208477 0x1b32121c0710da5 0x1f72134c0350a16 0x89406084ef00ba)))) (q (q (q (w 0x81c0d3427184d2 0x7ac13881ad0b9e 0x178c36186cd0b8a 0x2340e2816f0c72) (w 0xa2e379837484e3 0x86214cc0970cbd 0x157c14c421984e2 0x86610c87f5052a)) (q (w 0xf4207bc19101ed 0x46c24142718322 0x62e04a818a8533 0x1df2163c00d0fc9) (w 0x75e57d877f03ae 0x183c2ca810505c1 0x1f40eb86370b66 0x87424a8253030a))) (q (q (w 0xa5404b808d0d32 0xa6c16684931612 0x8c2f183310576 0x18d20ebc27d053a) (w 0x115430f421d88aa 0x984014859b06be 0x1cb210ec029043a 0x9f424981d7092a)) (q (w 0x75c046872a83af 0x18d2130c08d0c62 0x112c22a863d04ca 0x124c014832f05a2) (w 0x986130808d04fa 0xa5404b890709fd 0x1af441842658bc6 0x1f9401182650b1a))))) (q (q (q (q (w 0x75c00d849306ae 0x9f4197833104c2 0x87200dc2411612 0xa5404b808d120e) (w 0x2c2413e84930036 0x2c7c1ad870a8037 0xcbc19987e312c2 0xa4437f85e304fa)) (q (w 0x61406687b900fa 0xa5404b801b04ba 0xaec13081d70926 0x23413e832f0662) (w 0x61612987b48037 0x6c1a682d1043a 0x23413e832f0926 0xb1c5848295012e))) (q (q (w 0x189c1ad86208037 0x10520ebc60f0c46 0xb0210ec01b1212 0x6c13e82db0e22) (w 0x38c00e83ee8483 0xe5c02282b7019a 0x7613e87fd0036 0x2c242e087cb0ac9)) (q (w 0x18d435c81f3003a 0x904014844f0c3e 0x7610e801b011a 0x264406183c907fd) (w 0x3cc0f381e9131e 0xa740228187001e 0x226c24a832f0ffa 0x87400e86c500f6)))) (q (q (q (w 0x38e00d808d04fa 0x3ce31885650b79 0x87631f85650b95 0x2caa120c35f0b55) (w 0x157459189dd06b6 0xe6400781e703d6 0x38c199808d053a 0x6c3628707035e)) (q (w 0x7403d827d065e 0x774113829a803b 0x7400d827d0582 0x614168401b8e22) (w 0xcc25185f2803b 0xde424f80c708b2 0xa4028849706ee 0x741a3834d0036))) (q (q (w 0x1ff43f280210f0a 0x7613e878505a2 0x124c00d8707121d 0x252449b403384fa) (w 0x7414d84590bfa 0x9f4019801b0052 0x7624a85c88037 0xcb200dc7110035)) (q (w 0x6b418a4033857a 0x38e0e7872480a3 0x5bc0d684b703c9 0x616313808d0c7e) (w 0x6142f782070b9d 0x2d120c2c5e30c4e 0x156a0d7c5a3070a 0x42c22241dd8d86)))))) (q (q (q (q (q (w 0x168c1c3816f030a 0x61631381dd0b96 0x1c94078826909cd 0x172c0c286cd0312) (w 0x6b4046863f03ba 0x3c631381af0c4e 0x8720c2c0d10f55 0x324105850300ba)) (q (w 0x7ac04a808d02de 0x3c40c480e2835f 0x62601a874a81c7 0x7ac0d780e3034e) (w 0x754046863f02de 0x1dc28140e38d9a 0x5bc04686cd0416 0x3c40e481cf0e4a))) (q (q (w 0x3c607185cb03aa 0x7ac03b81a103d1 0x3c42e786cd01a2 0x18fc0b780e30b96) (w 0x1b403e40e3811a 0x125c39640f180ee 0x6be11884668343 0x4a20eec3850bcd)) (q (w 0xd409e4129955e 0xfc44d241e581a2 0x41e08385e2840f 0x6060c681810851) (w 0xbca092c1250afd 0x131a0c6c2f10db6 0x3d4183421d870e 0xbb207ac1490296)))) (q (q (q (w 0x24440441498572 0x1a344a6867e8123 0x178a113c59d0c5e 0x5342f1414f829e) (w 0x42e08585e2829b 0x178a129ca1b0bc5 0x3bc2f1425d8592 0x92612485e281df)) (q (w 0x2d82130c6e90cfd 0xa3404e42658d6e 0x2dc05a813684d3 0x9f607a89a4816f) (w 0x20ea146c4350d95 0x17f2088c3370222 0x81c13e429188b2 0x5fc365427d81be))) (q (q (w 0x1a6c312848f0537 0xade223838f0d16 0x168215cc2a904c1 0x9641c280630a0e) (w 0x37c01683b311ba 0x5743d34259870a 0x1e94305898103e6 0x1bc028802c82bb)) (q (w 0x123c15c8a1902ba 0x14613882b7026a 0x189c0318047059d 0x183c312877d144a) (w 0xa3431e42bb8c32 0x23e21a808e851b 0x15dc31f830308cd 0xa40318047011e))))) (q (q (q (q (w 0x23e291828d0896 0x20f402381c10249 0x131434d869d00c6 0xaec0ae808f0c62) (w 0x18643388620811f 0x1afc3e4879282bb 0x57457e86950c6e 0x12e43d6808f0126)) (q (w 0x123c15c809b0976 0x25413880510bc6 0xe5453a4051856e 0x37c04e8035040e) (w 0x6b411284ef0972 0x1a3430b81f3005a 0x12e4277892a811f 0xd4023809d0afa))) (q (q (w 0x18c21986848127 0x7cc04785e30126 0x19ac4a3848f0d1a 0x144317868b0c2e) (w 0x6241024051856e 0x24e01a8204811f 0x1072028c49b00a1 0x12ec3ae850503de)) (q (w 0x1a40f980930dc2 0x1a6c14d862482bb 0x126c2478447071e 0x18dc0f686c08313) (w 0x19a420d806a8383 0x18ac0f6866883df 0x9c624780510c26 0x9fc18486a90251)))) (q (q (q (w 0xe141e0855f070a 0x9fe2af82708253 0x126c30c861508cd 0x1df2146c6e50a56) (w 0x5742ad429b84fe 0x70215bc13500de 0x9fc15b85e315fa 0x123c13881290536)) (q (w 0xdac14641898312 0x624247860f0c4e 0x9c616f869a8383 0x1412146c2df0bf9) (w 0x9c414681b50082 0x44431840418ee6 0x1042f9863f0c7a 0x624014848f0936))) (q (q (w 0x1a2a020c27f0382 0x95c3d94111888e 0x6d632b866b0313 0x178c08281cd0c5d) (w 0x4440948685036a 0x195c247868d03e6 0x104317861700a2 0x1fd4020c041128e)) (q (w 0x446020828e80a3 0x19a20dac4471425 0x6d40f681c18922 0x28ec02880410222) (w 0x1c5c59041118082 0x157c01441cd888e 0x9fe2af845a84e3 0x83a088c38f0222)))))))) (q (q (q (q (q (q (q (w 0x294457e85e302ba 0x1a1c02880850d76 0x14608880410c46 0x1420aec0411526) (w 0x8a40e9428d8556 0x1dd407c8a450846 0x3e606f89a5040e 0x178a0e0c1f30381)) (q (w 0x76c01a810501f2 0x13bc25c84e30dc2 0x195433081c10442 0x25414686130626) (w 0x4440ae80850082 0x14402b80411476 0x15e2af872080a3 0x15a07cc44b04e1))) (q (q (w 0x3e402080510e2e 0x157c3be405780a2 0x7cc24886ca82bb 0x57407c81bf0383) (w 0x19aa02bc05100ae 0x14602880570abe 0x272a02bc1f3041d 0x1bc57e8637010a)) (q (w 0x18ac3d2860f0c5e 0x10402886390222 0x14407c863c8083 0x1d3c0cd40418082) (w 0x37c2c54051888e 0x5762e183de8223 0x12a40dfc2310011 0x59c0edc2a30372)))) (q (q (q (w 0x10416c877c82cf 0x81e30c88ad00a2 0x12bc066818511b9 0x7cc1578385119e) (w 0x123c12c86cb0bc6 0xa4103844b05b2 0x1cd4028804105b2 0x616028804105b2)) (q (w 0xb5c59b843f0589 0x1284020838504ee 0x6160c280510bd6 0xd402383290f7d) (w 0x1e9c34d84c500c6 0x19520c2c051030a 0x98a103c04105b2 0x54c0d186d50fe2))) (q (q (w 0x1fd2107c38500c6 0x6c0288185040e 0x81e1c781858082 0x10410382d9166d) (w 0x18c426781850c7a 0x13ac14e4229830a 0x614114827b040e 0x17c23241858082)) (q (w 0x9542d5807d05e2 0x104168834d0696 0x290c12042078c4a 0x1040c28625040e) (w 0x1b2c02e80b8840f 0x81c11f8491065e 0x1040c286250502 0x126c0c24207888e))))) (q (q (q (q (w 0x81e103845a8453 0xd1c45880cb02bd 0x8a42488883070a 0xe140208185041e) (w 0x1cd20afc2070197 0x81c1c2815f0b02 0x32c1c7815f8082 0x2c82065c15f0f4a)) (q (w 0x57e223819b0f82 0x162a0c2c2a90335 0xd4088420785d6 0xa5c28684c1013a) (w 0x93c103832b04ce 0x23c1d980df00ba 0x178c44887e2811f 0x6c020408f811e))) (q (q (w 0x299a103c0510223 0x86a107c0410036 0xb40d684bf00be 0x123c03e874a8453) (w 0x148c0f086c88483 0x26c29684b904ce 0x9e402e820f04a2 0x90401a82f3049e)) (q (w 0x7861038041057a 0x178c128c1050e89 0x7843308361040a 0x90401a827900ba) (w 0x81c02089e90196 0x11c039827883c3 0xb4522818103a6 0xbd41454073857a)))) (q (q (q (w 0xd5440d82c5006a 0x212c199818706a2 0x1040f08181857a 0x24c11441d3840e) (w 0x178c1ae87d28127 0x7cc2cf805f0126 0x206c0f283b08127 0x61c08283bf04aa)) (q (w 0x24c039884b0bc6 0x74c34a848f0d3a 0x81c02080cb057a 0x1ce1078b3713d2) (w 0x4cc1a7825f0589 0x24e15e884b06a6 0x7c2099c0df166e 0xd841284187854e))) (q (q (w 0x2540c3866113aa 0xaf41ab884a830f 0x4cc2f18b37030e 0x81c25080cb0082) (w 0x4ce03989e9041e 0x24e06f80930989 0x131401a805d04f1 0x61e08282d5114e)) (q (w 0x61c2f180930941 0x27a403981330d2a 0x1ce10380cb0082 0x1cd2049c44d014d) (w 0x81c020809300e6 0x1cd2039c073041e 0x6c03940938126 0xb842ca40738082)))))) (q (q (q (q (q (w 0x81c247818100fa 0x183c08286310082 0x1cc03780cb0c6e 0x133c039863d166e) (w 0x10400d80730c62 0x23a039c0730f4a 0xb4424786cb03e6 0x66c22d838b118a)) (q (w 0x1f8a047c4470c4a 0x9942f188910382 0xe2c2238625011e 0x4ce24d8072811f) (w 0x32c020808f00e5 0x8fc162408f871e 0xaf442583470692 0x60417186548303))) (q (q (w 0x10404780730266 0x44409980830222 0x1ce1b087448083 0x1ad2041c3390d11) (w 0xb4c048408f8082 0x10458c409185f6 0x4ce248869a8223 0x4ca0c0c31b0bf9)) (q (w 0x4ce365848f145e 0x112410984910d25 0x2d0c099848f0082 0x1a2a099c0410266) (w 0x61e099862503da 0x1a658c80690ec9 0x61c03480b91631 0x872034c0410266)))) (q (q (q (w 0x2e62d583510502 0x1f2c34980910025 0xcc05c822d0892 0x1cb402e82bd0926) (w 0x23c239804100be 0x4cc088809500d2 0xf8c19984788027 0x54c2148387085a)) (q (w 0x1d743bd81d902c6 0x1cb40f988a3057a 0x23c02081110026 0x10436880690266) (w 0xc7c45c84668027 0x12ec25c87ad0a46 0x10d42fd405f866e 0x5ac06c80ce80d3))) (q (q (w 0x96a047c1a70352 0x11ea009c0410026 0x125400940419366 0x137405b82388123) (w 0x2e604887f4816f 0x2542088c49f0705 0x442099c453011a 0x44624c808d0506)) (q (w 0x44404684990da1 0x54e22882708223 0x5ae17e855f0db1 0x178a06cc0d90bc5) (w 0x5142f141198232 0x52e0a585e2828b 0x178a08ac1150bc5 0x7c2f140df81be))))) (q (q (q (q (w 0x5060a085e2803f 0x178a011c0230bc5 0x36c2f14025804a 0x61e3e285e281b7) (w 0x15d20d3c8010bc5 0x4d441841c1826a 0x38609a80e083a7 0x178a0f0c1351361)) (q (w 0x282c2f141e593ce 0x7c638a85e283db 0x178a102c7a10bc5 0x2b642f142078f6e) (w 0x84e5b085e2841f 0x178a10ec9110bc5 0x72c2f142298f0e 0x8fe49885e28397))) (q (q (w 0x178a120c86b0bc5 0x2a242f140d381a6 0x9664ae85e284a3 0x178a0e2c1c50bc5) (w 0x12242f1425f8ac6 0x99613785e284c7 0x178a04cc0990bc5 0xd642f1426f95a2)) (q (w 0x47608e85e284e3 0x178a13bc4c90bc5 0x4d40ad427b872a 0xa2e20685e282b7) (w 0x8ba05fc135017d 0x55c2f1422f826a 0xa3628f85e282af 0x178a10fc21f0bc5)))) (q (q (q (w 0x103c2f1428f888a 0x50e0a185e28537 0x178a157c3bd0bc5 0x48c2f1402d805a) (w 0x6600c85e28247 0xfa2043c0870bc5 0xfcc2f14135826a 0x43608685e2856f)) (q (w 0x178a07ac0f50bc5 0x9f42f142b995aa 0x23e04785e284fb 0x12c20c4c1890bc5) (w 0x4444ef42bb867e 0xb1627187de8583 0x44407b80cb0111 0xe1411780628197))) (q (q (w 0xb1e1f280ec845f 0x13a12fc38504bd 0x114c0c8825f026a 0x44405c425f81ee) (w 0x114c1e68ad704be 0x8bc02742c981ee 0x55c12f80ba845f 0x3dc229822f0592)) (q (w 0x2ee06584970322 0x32412384071139 0x77417f8171057e 0x3261c2848d0036) (w 0x1e614080791369 0x2ee06584950175 0x3b2065c4970025 0x27fa0b8c3e703fa))))))) (q (q (q (q (w 0x222030c62300c2 0x1234044c1110026 0x2e62af80b883bb 0x116401482b10b8a) (w 0x18408880f702ae 0x2b405c85bc845f 0x8bc148802902ae 0x2b603081910222)) (q (w 0x3dc0ee855f1185 0x84205cc4590052 0xa405c82cb0abe 0x2b4160806108b2) (w 0x1aea05cc0f70176 0x18405c86c70596 0x2ec05682c103ba 0x1a54165869c8173))) (q (q (w 0x18405d80ad0172 0x222030c2c103ba 0x222030c061092e 0x24a4030c061092a) (w 0x2b600986728113 0x1bd437140b98222 0x3de03083168177 0x55e08880131311)) (q (w 0xb3410341dd81ee 0x55c01281dd040f 0x29c03440bb8176 0x48c04c40698aaa) (w 0x25a41e784768133 0x1b1c28783370826 0xac431c86bb0d0e 0x492091c9890222)))) (q (q (q (w 0xcec11b821b015e 0x11dc0d681d1050e 0x1a7413081f3086e 0x1754347867f0632) (w 0x262438f81230c62 0x87400d848d0222 0x6c04080890176 0x3dc040c0bb091a)) (q (w 0x10ec1b38030815f 0x10c0d184290166 0x81410a814b008a 0x26400b800b04ea) (w 0x19b414e87110452 0x123400d821d070e 0x3940408025015e 0x81a005c0bb0222))) (q (q (w 0x2e00580890046 0xc601282cd0295 0xc9c00581110195 0x125c056408180c2) (w 0xd12044c00b0222 0x20404481a10092 0x4c3bf40898016 0x125c044855f0222)) (w 0x20406f80310016 0xb8112 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,36271648864107700827897895),(1,1860211499386290207),(4,15054128499942016950360),(5,131955288391726),(9,136352328269855),(12,118210050646062),(13,1794255),(14,132501755330590),(15,10671480878),(17,13892706350),(18,113810124955694),(20,1753174),(22,8892371076209278074926),(23,16644489331),(25,990912328974418034),(30,7084261361771176714298),(31,963870386419859479),(32,114856623598785077390696508),(34,14161666199),(39,1753143),(40,136354475917427),(42,136355146809450),(43,8855450526873756868667),(44,1116998272919207993),(45,131956832207030),(47,86748360332910008484978714),(48,1523767),(49,1058472920454709362),(50,9150566931048664883227),(51,14942272545964605792262),(52,4665404856797322233418800507043871),(53,4612231007314788229180),(55,127005874454574),(57,510089330380653642965227749402),(60,9298240006267967594655),(62,1135012671697158205),(63,9150620974240502358075),(65,29319808766378283138105373),(66,1058472921126355058),(67,87421711728686),(69,35737819144217),(70,1581239),(71,6789226072424991047726),(72,132504037572639),(73,1117013116325929074),(75,102816619053134),(76,932345740260671534),(79,475416127140564098874016751663),(82,9187523502030688821363),(83,986406528108871734),(88,126454440845342),(91,1950113618595274783),(92,136354878406814),(95,41210814413729612334257904226591432730),(96,842273745968218226),(99,126456052301854),(100,5050914273561038180100467171180658),(102,14228750536),(103,12081004712),(105,1121523315976249390),(107,10847144912192706764806),(108,100616656707630),(109,127004935774254),(111,127005875298350),(112,1040455772025569327),(113,1135009922716500082),(115,4206308057702352912402),(118,7464223873909382567510261274869794),(119,1058448727105191982),(120,1135012669885210685),(121,8265006123018195795994),(122,833264898251276334),(123,12483739807),(124,15503843449),(125,1121499123834839191),(127,136351656960030),(129,16712073422),(131,127005875372078),(132,1342130966965354539),(133,102815948431406),(134,76170591641860599120896046),(135,8855256894083166642233),(136,193),(137,136901412257846),(138,12550758446),(139,103913982795807),(140,15771983918),(142,1058472919918108718),(147,136352327458880),(148,72846451641947425848352882),(150,9298240006268302876786),(152,16644300855),(153,1581171),(154,71032915266509249379713071),(158,211692274780987414),(159,1139533864853045312),(160,94019452526638),(161,1139513522343788590),(162,96768433111086),(163,129205234262175),(164,972895731307823218),(165,93469629595694),(166,106115422855214),(167,132503030833198),(168,8634058098081557733406),(169,15503843443),(170,8486511148949247336539),(172,856729468851143229779579912251),(173,8486344547652093231151),(174,114856623742925006692909116),(175,1117024664017289331),(176,136903762043084),(178,131956429471830),(179,263420325755663203587176585871987283332944964496982050),(180,1135039063265132731),(181,9150593980686123450457),(182,102816485367922),(183,102816619585650),(184,500916415729224516758209594190558925324322),(185,8670811987840037240947),(186,117660630065216),(187,123705729720470),(188,126457663111246),(191,37783175050993310903001119),(192,12214599734),(193,1139534415481356442),(194,136353267212385),(195,113812004274222),(196,127008023109678),(197,8301854571868054609943),(198,981902929555538035),(201,1013410532143874201),(202,31339772764191),(203,35737819275295),(204,136354475982927),(205,136353267212366),(206,623994323392500606947553714207),(207,5111746643766496111482519551737903),(210,1121499123901980838),(211,93469830922286),(215,1010265462141132823407605940249),(216,562985691509022762),(218,136355548913743),(219,69291121041790809157195973726378098714),(221,94012606742575),(223,123323420671525002857250841),(224,69520134538887692943245359),(225,264949393471234821048244518918),(226,1080966727187955758),(229,986406527706218542),(230,136355549806707),(233,1035928531555762223),(235,623994323982949556184922161210),(237,479138343840596640478417246265181223534617),(239,70730241089731879131857010),(240,8523413693780991590447),(242,96768433020974),(246,101716235460654),(247,623987673857604203093976162364),(248,1058448727910498350),(250,1139513522344231071),(251,126458468417626),(252,914274159763382294),(256,869297544567799922),(257,131955757572208),(259,1040445325658144814),(260,1139535512979595432),(263,8375664084310824402990),(265,74962256293718160435380270),(268,1080982120619196528),(270,15772278830),(271,12550660142),(275,76170591758956942238367832),(277,292766964282376230),(278,126456119107681),(280,15052993577442018426905),(281,9187537021627274813554),(282,222653386473478),(284,15975330763532491046943),(285,1080990918054379606),(286,27917819964),(287,132506922999854),(288,132503433453614),(289,842273747042017394),(290,1342132619454136363),(292,8855495628299160141870),(293,75264487744112170787610739),(294,842273747646120104),(296,11812429870),(297,842268248410013742),(300,1058448728715903022),(301,136354878455872),(302,1121523314097201198),(304,8265123232001669980187),(305,1085494515199189038),(306,120409074057262),(308,15976168497935576064031),(310,126458871070816),(311,1040432681274720302),(312,72844680538322124657705006),(313,1139545409791606890),(315,113810863341614),(316,986406526230118514),(317,132503232192558),(318,1040432129304018990),(319,136354945687667),(321,136354945687734),(322,4612208495362153349176),(325,8670811988390463815726),(326,1035941726299537454),(327,69823841746828046554710062),(332,1139539913844678770),(333,136349039394862),(335,986399382491603098),(343,1117006519592108078),(346,8080516178031825715357),(347,129207784661038),(348,1040437628204556334),(349,309519165923762284773637333018),(350,120410953375858),(352,16107962432),(353,8486484176836486152307),(354,21139824700),(355,7464513553994379998260925821190178),(362,25841342078998),(371,138553901629564),(372,136350045986846),(380,8043600154838469697559),(382,1117015867252736089),(386,103916399558813),(388,8338910223695510675570),(394,35737886253082),(395,12215115830),(396,9298240005718076661856),(397,15100985398),(400,9298212975317508284491),(402,842273747042107549),(410,1032495794575179479080858001434),(417,131955758317654),(429,4612194984015327404092),(433,65289927034732198289334346),(434,129205167079583),(436,9298086840439994327101),(438,136904231534646),(439,132504037032000),(440,856725236946700783730016108570),(441,9150621011632421527616),(445,968376736504078400),(446,16980508878),(447,1117005969500282977),(448,508966138500620348),(450,129208120270962),(451,15705358563),(452,15436898419),(453,15705333875),(454,9298276029017134923869),(455,136352327688256),(456,1099007517198532722),(457,1139533863912595520),(470,1135039063399309484),(471,9298240006267967348906),(475,10552465451750861160479),(476,13825998912),(477,197920146923559),(480,1085494518957400233),(483,986406528176349298),(494,1121496924475826326),(496,1058472920723611762),(502,128658296979562),(508,1085496717980573866),(509,129207784661199),(513,1135039063399415980),(516,100615985537177),(520,1085494518957351078),(522,1753203),(525,9298140911124588765262),(528,134705409581170),(529,124808731189362),(531,134155586650226),(532,134154512908402),(538,37783138157505163483897887),(540,1139547610090455154),(542,136905640812658),(555,226505905635416),(557,16644751475),(559,1589907020790022200),(560,8634004010904221769771),(561,292766963208503318),(563,1585335794821455960),(564,1121514516997619865),(566,563008781655957551),(567,1062978720179241074),(571,563009333223759931),(574,128657223237738),(576,64684246675877799494352927),(578,9150296712870456139806),(595,11031603344631304355874),(597,1017928977057505394),(601,9150296712868308394014),(602,74961333740315296645193758),(604,3383583),(607,1277980),(608,3547423),(610,136354475982944),(615,1080977173152276544),(617,129204831371294),(618,968374537346556018),(620,3481903),(621,8154429267762761384050),(623,968374535870169230),(627,842273746773524594),(630,15436611648),(644,3383631),(659,3514721),(660,124259109585010),(663,123617277192009961460531234),(666,9298276030114096889970),(670,3416427),(675,1121520566459342962),(676,4612167953620597465117),(678,1117015863561740384),(680,4612122915974116999197),(682,15436791990),(684,1116992773347090489),(685,138555109851260),(686,128658296430698),(687,15503909071),(691,9297983257650980724797),(708,4612208489316584267836),(713,1121520564580032626),(724,1099002566443196530),(739,846779546565165170),(743,842274297670320242),(749,117660630016064),(751,1121511768487010418),(758,120410953048178),(764,15436791923),(772,9298167939323516395550),(781,8338770595064497520754),(810,136353804828750),(818,9298176929482153582706),(821,136354073329754),(823,131955221332032),(825,136354878177310),(828,9298140884736309698590),(829,136355147202666),(856,1135030263950303325),(858,16644882547),(870,103366643867762),(872,16644882614),(873,842273747041992818),(875,842273197286178931),(881,136354878718048),(883,19260776504),(886,3383599),(887,136355549855856),(892,1040455771018895529),(902,4169450608248966889514),(904,1695899),(911,131956429242426),(912,136355549724784),(913,136355549724769),(915,3948040130970779901981),(918,16644882646),(921,15100985431),(922,16644751542),(930,292766965087682586),(933,35738154688534),(939,3383643),(941,2842939),(945,72539681625894415052931112),(947,35737886384166),(949,136353267761230),(950,117660630564928),(951,117659959279646),(952,8043708243427744768027),(955,131956429406286),(957,3416445),(958,136353804664890),(959,136353804435486),(960,136351656951838),(967,12617998514),(978,136352328237120),(979,136354475720800),(981,35738154819622),(983,127008023109774),(991,35737886253078),(992,1117015860944183375),(995,25841073643542),(998,3481969),(999,1135030266030686301),(1008,175930249584669),(1009,35738154819626),(1016,15772434587),(1018,16107962574),(1019,15772434575),(1029,131954280882240),(1033,1067476819429982364),(1039,1116998273120706712),(1042,123708884123712),(1052,119311374598343),(1056,15101247670),(1069,134702725243050),(1074,3579082731499056414746),(1081,113810125045910),(1097,15772434639),(1109,309519165923766794971811274812),(1122,1085494518957662409),(1123,1121523315976626377),(1128,138552827887740),(1133,129207382007995),(1136,1135043461982617789),(1137,1585335794821431325),(1140,129205234262173),(1153,131955221250102),(1159,15436529779),(1170,113261912268854),(1171,123159128227894),(1172,131956429209654),(1177,4612122917624928018491),(1178,3579078226248617910301),(1181,4464548965583463874585),(1182,13825916982),(1183,9150639005135377129515),(1187,136354073067610),(1191,1080977172481187894),(1193,16175120566),(1194,6369300612288459218998474782474287),(1196,3947895998738931843119),(1200,8855491099955487432747),(1208,102816485294234),(1216,138555109589116),(1217,157236269932573),(1219,139098825031710),(1220,131956429013022),(1224,9298023808193931911324),(1226,117658348314654),(1238,1040455773166624934),(1249,69521499588903459315114023),(1250,35737886384170),(1252,1008919579114479680),(1256,1080987069697146934),(1259,1008893185533534238),(1260,1080987069696950302),(1261,1080987069697228864),(1265,927828392241012766),(1272,131955221053470),(1274,113262583488576),(1278,123159128309824),(1282,102816753819818),(1308,126458468679770),(1319,70730425570672415227732015),(1320,136355549462640),(1323,126456052252696),(1326,131951999180830),(1327,132501755133982),(1339,1080950778497720350),(1341,1058472916629209118),(1350,136355549855950),(1360,128658297241706),(1361,968375087236792473),(1374,129207314825403),(1377,132501754994718),(1378,940906974040123966614305194044),(1380,13577844094020107509868),(1383,9298275991627162722397),(1399,138553901891708),(1403,1008905284121591904),(1404,69520318997307479908802582),(1405,136353804419100),(1409,9298240005716868702286),(1411,911200040096166714914433204321),(1420,136354878406714),(1423,9298212957725321977899),(1424,136355548913776),(1425,131956831314032),(1430,129207784521915),(1431,8296446400106602086429351135739938),(1434,136354878570574),(1435,1753209),(1439,131956832125040),(1444,15772278943),(1446,127008023109791),(1449,118209782218911),(1450,126456723587136),(1454,136353804828785),(1459,72544183234950541930258463),(1463,136354475171936)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2c08880910b5d 0xc6030831700c2 0x44400985c9045a 0x2c088801314be) (w 0x1ad2040c00b092a 0x262044c00b092a 0x2c12080cf029e 0x28c04380b28123)) (q (w 0xc24012804909aa 0xe1c24d801b0122 0x2040058111043a 0x474040c0310112) (w 0x26b422d40898062 0xc406f80890716 0x22600584950102 0x24413e81c70099))) (q (q (w 0x2240c4802d0046 0x2e04080310016 0x2040058025040d 0x2d2405c400b8062) (w 0xb6088825a804b 0x174036807f0e89 0x1cb4082804910e6 0xb433d80b91632)) (q (w 0x9600580250da2 0x4c012855f0efd 0x1fc4439402d8222 0x12841398391008a) (w 0x941e68111070a 0xb2018c1cd005a 0x92022c061062e 0xf84094404d8abe)))) (q (q (q (w 0x13422d406d804a 0xc6018804500da 0xb45a687230989 0x1d6c0ac404d804a) (w 0xb740b5840912aa 0xb4012839d0016 0x156c33589330896 0x18f4026848f0036)) (q (w 0xa4262877d0896 0x4440188045169a 0x212018c02d004a 0x3e4012404587c2) (w 0x157c22d8044809b 0x156a022c031004a 0x24fc2488b4d0362 0x134312863d008a))) (q (q (w 0x9400581110062 0x1a43064025805a 0x17c4012890f091a 0x18408885f30b5e) (w 0x54c09a80c8805b 0x2c012802d0063 0x1162468024805b 0x181423680610c1a)) (q (w 0x4442f885f3005a 0x94089800b00c2 0x1254012402d80c2 0x187a016c02d009b) (w 0x113c31a4069889e 0x5fc35c406d8222 0xe241fd844f0d06 0x20622785c080ff))))) (q (q (q (q (w 0x1fc044c44f0d25 0x1a403680450102 0x1b608884ec80d3 0x98434e81f301e5) (w 0x6c03681110562 0x1a1a03fc0450e3e 0x1fc34b86c7086a 0x1c7c034801b00da)) (q (w 0x54c034c989008a 0x9401680690466 0xb424b8024805b 0xe841d1870c805b) (w 0xac45274069826e 0x2c016801b0e3e 0x2c00d871f16ce 0x5c2016c989005a))) (q (q (w 0x125c016406d82f6 0xb60128495004a 0x2d24016407f81ee 0x3c419b81d68123) (w 0x6c01484df0c2e 0x186431384550042 0x11401681110c3e 0x76204cc09100fe)) (q (w 0x1740788163058a 0xb0402484df03a6 0x11404c802d0042 0x1fe088800b00fe) (w 0x11540f9815506b5 0x2cfc5508aef1472 0x26400d807f0052 0x1fe1608091008a)))) (q (q (q (w 0x1fc01280310015 0x12400d818c8063 0x1fc228802904ae 0xc41198031005a) (w 0x1d8a018c07f004a 0x3a40be828907d6 0x256423b858905ee 0xcdc0f989330456)) (q (w 0x1a1c36389610d76 0x6c00582b10c46 0xcec00040918052 0x8ac23b8381067a) (w 0x19fc34e810503e6 0x186434b83190d2a 0x6c3d782c10122 0x117403080450042))) (q (q (w 0xc403f839d005a 0x125c02680250016 0x863fa800b804a 0x1cc00584610c25) (w 0x2c08886130ee2 0x7e00f827c804b 0x2c4f8402d8092 0x27d2018c1110026)) (q (w 0x2a32022c00b0222 0x13601084970016 0xe14042849100f1 0x2d72039c04d0042) (w 0x2c07b801f0092 0x1c8203cc031009a 0xc403c8607005a 0xc6a016c04d00c2)))))) (q (q (q (q (q (w 0xaac0cd407980c2 0xc4039807f8016 0x96155802480e7 0xf1c01280a916a5) (w 0x1fc0398b5d0042 0x840058079008a 0x1f8a012c031005a 0xf1c042896100ae)) (q (w 0x18e43118b210e42 0xb401880250c0e 0x13401080610222 0x2b0c010c021092e) (w 0x444009800b0b6e 0x82009c021092a 0x2c4fe4025892a 0xa8c0df402d8222))) (q (q (w 0x2c03089268063 0x2dbc0058184808b 0x9601280210936 0x13600582a91669) (w 0x15e0098049010d 0x8424d804d0dc5 0x1860cc8654809b 0x941e380738016)) (q (w 0x18203cc013008a 0x15e022800b00ae 0x7ba030c04900c5 0x184c333866903e6) (w 0x21e154807f8016 0x186434e846d0d29 0xb40398061010e 0x134012848f00ae)))) (q (q (q (w 0x1e400980450042 0xbf449a8afa805b 0x10c024866b0efa 0x4c037801f0a9a) (w 0x18dc0308028803f 0x18f4317809f0896 0x2c088860f0c56 0x1ca02bc0250026)) (q (w 0x4e009802500c2 0x96312806b0c4d 0x1a341908b1f0105 0x19405f40618b5a) (w 0x94030806b0d16 0x15c009819f00fe 0xb403e87cf003e 0x444022848f00f2))) (q (q (w 0x126c010804d0016 0x2e01084950042 0xa34005401383aa 0x860b6800a803f) (w 0x2a012c11b0015 0x1d4005402d80f6 0x13603b800a808b 0x2a02bc0710015)) (q (w 0x79c005406183c6 0x1be0f4800a80cb 0x2a038c0130211 0x42c005407382de) (w 0x1de08a800a80eb 0x2a03cc20d0015 0x61c005407b8416 0x1fe255800a80fb))))) (q (q (q (q (w 0x2a041c78f0015 0x216c005408789ce 0x26646d800a8123 0x2a04fc8e90015) (w 0x164c00540a38382 0x2b60f8800a8153 0x2a057c2530015 0x93400540b3940a)) (q (w 0x2ee55e800a8173 0x2a05fc5a90015 0x173c00540c98b8e 0x3962ef800a8197) (w 0x2a078c61b0015 0x83c00540f38cca 0x3e6366800a81ef 0x2a082cb2d0015))) (q (q (w 0xd9400541098da6 0x45612c800a8217 0x2a08dc2b50015 0xc14005411d83ea) (w 0x4960e2800a8247 0x2a094c14d0015 0x4c01e414d82e6 0x556192800a807b)) (q (w 0x2a0a3c1470015 0x9940054097812e 0x566104800a82af 0x2a0b1c1a50015) (w 0x9c400540fb81f6 0x306060800a82d7 0x2a0b6c6d70015 0x56c005416f8d62)))) (q (q (q (w 0x5c6145800a82b7 0x2a0b9c2990015 0x87c005417d8402 0x6161bd800a82ff) (w 0x2a0c3c28f0015 0x50c005418992e2 0x636157800a8287 0x2a009c0130489)) (q (w 0x92400540198032 0x67e121800a8333 0x2a077c0ef0015 0x4b4005410d821a) (w 0x5a60b4800a825b 0x2a071c0e30015 0x69c067400b8432 0x3640b140af815e))) (q (q (w 0x6c3fa40d9839e 0x68e36884950343 0x4640848389056d 0x3c429a41a5805a) (w 0x1ad424a848f00e6 0x68424a81a5070e 0x1fd2078c02d0346 0x128200fc953003e)) (q (w 0x3243f88159047e 0x46435a810902e2 0x23820acc01f011a 0x2fc29480f90286) (w 0x5641c386b500e6 0xac40924143803e 0x56600f8143092a 0x50406781c902c5))))))) (q (q (q (q (q (q (w 0x2220a0c0d900ea 0xcd411e408982b2 0x38c25f805d03d6 0x123408a80c9033e) (w 0x22aa08ac0730232 0x1d4086810902de 0x1fc57b80e30566 0xe1c34a80a90872)) (q (w 0x56433f8631022a 0x1cc06c808d01e2 0x22424a8125012e 0x1cb200fc01f0286) (w 0x62405740198032 0x1fe470842680eb 0x182044c491003d 0x125c368407f80fe))) (q (q (w 0xe243fb40af803e 0x46405780ef0212 0x19cc231825a81df 0x4ac07b808f006a) (w 0x32424b81eb04a2 0x7c04687f10712 0x3bc02e8119015e 0x1cc294807e811f)) (q (w 0xe1c05780890d6a 0x7c24b8077011e 0x6600f84970032 0x17ea00fc07700dd) (w 0x1dac22680930a92 0x1f43c0898100aa 0x1e4095807b097e 0x1d414d80650332)))) (q (q (q (w 0x1e600c8077005e 0x33c06d827706f9 0xbc00f802100f2 0xc6a03fc0770032) (w 0xae403f84a1089a 0x7c0108079019e 0x1dc01780750536 0x72c59b401f8032)) (q (w 0x17ec39385fc80f3 0x1e0422686050bee 0x11bc25f807d00f2 0x9ec14d812f00f6) (w 0x1940c48075019e 0xbc24d807704c6 0x115a00fc019003e 0x4a40674079866e))) (q (q (w 0x1f600c82b902fa 0x7a03fc711003d 0xdf2044c07703ca 0x7fc15d408f80fe) (w 0x1543b589470f4a 0x12fc0478a511302 0x7c02e8057005a 0x640cc807700fa)) (q (w 0x63202ac02f00fe 0xc7c4a3407f80ee 0x27f411084ef0eae 0x7ac159815702de) (w 0x8404880610852 0x174044814f019e 0x123c24d826300fa 0x1dc017801900aa))))) (q (q (q (q (w 0x41a00fc07f003e 0xa6a02ac2130df2 0x1541c580ad088e 0x18600c801f01be) (w 0x1840398077030d 0x15600c801f00aa 0x53c13780f70821 0x37c03b814502d6)) (q (w 0x7e00c801f00aa 0x15620a855f0031 0x15602a84531205 0xa4a030c103003d) (w 0x11c441c816109b6 0x9741e281ed0842 0x1ec091840301a6 0x1c0088065091a))) (q (q (w 0x6403a806f0046 0x33421188c680f7 0x58400c814905da 0x9542a380cc80fb) (w 0x136c149807d0756 0x11644e8407d8032 0x51403e807f8052 0x1ec10b8991025e)) (q (w 0x12340118011000e 0x66400f8499092e 0x1dc03a806500de 0x24a2003c0550032) (w 0x1a011c02908b2 0x622003c0610e22 0x18c2030c00700ee 0x13c411388650442)))) (q (q (q (w 0xa8423881b705ea 0x52c0f583ab074e 0x34041816f0166 0x15c03b802d002a) (w 0x6424c8497091a 0xacc21e80210152 0x1c03080e500ba 0x6402a8199003e)) (q (w 0x40a003c01f092a 0x72407a814104ee 0x6406f801f02c6 0x53c067400d800e) (w 0x3d40a08145001a 0x37c06c81630392 0x5fc00c801f000e 0x4842538012800f))) (q (q (w 0xa0401283de801b 0x3600680ec802b 0x134406b80bd00e1 0x27143b38235099a) (w 0x7e17a83628033 0x8627784b91305 0x243c0a984531279 0x186246815e80ab)) (q (w 0x54032812f0759 0x18404c802d004a 0x7ac04f8368802b 0x1dec020831c80df) (w 0x13bc27884190eae 0x106c03782210b12 0xa9c334862b0cae 0x58a020c08d004a)))))) (q (q (q (q (q (w 0x1f82037c1cf01ba 0x1a7433f86310042 0x55425f80150082 0x234250802500de) (w 0x18e2010c05500c2 0x940aa8021033a 0x184250806f002a 0xe3a00ac055011a)) (q (w 0x5424b8021811a 0x3a4006404180aa 0xb543df81fb03fa 0x8e42a9874b0f8e) (w 0x9c0028018801b 0x12fa002c3150ece 0x3743d5815503fe 0x140d681a901a2))) (q (q (w 0x1774355800d006a 0xf340c884470d96 0x1045908025073a 0x5424b8491000e) (w 0x364ec800580aa 0x14006849705d1 0x3604689da800b 0x141c4848d02d1)) (q (w 0x9a2002c0050d6a 0x111c3e040158982 0x1b43b340198336 0x14bc14240278f56) (w 0x58c2188539035a 0x34400083bb01d6 0x154c20582a5004e 0xc6434a869d016e)))) (q (q (q (w 0x3415385d50d1e 0x361ce845d0322 0x4218834108e9 0x15ac5838027055a) (w 0x2c0c020c0b70aa6 0x19840c8865b0cb2 0x1744334808d0c56 0x34003845d073a)) (q (w 0x184002800700aa 0x1a4c1f38040801b 0x113c2eb869f0d72 0x344ed81910aba) (w 0x1c02a808d08ba 0x3600c8061000a 0x74405283a902c5 0x8c417a858705e2))) (q (q (w 0x6634b86a50012 0x8c400c80470b0d 0x1a5c15186a50012 0x11c1d482f08013) (w 0x58c2c38311014a 0x88c29781ad037a 0x2400184ef0442 0x1a9400380b70a56)) (q (w 0x18e436386630bb2 0x80c5908b23011a 0x2602a8061001a 0x429c8431165d) (w 0x102c15283bb01d6 0x22006c3e7004e 0x1540108019892e 0x124400686ca8043))))) (q (q (q (q (w 0x15ac35f85dd0d56 0x64400a84470aa6 0x1541ce80210336 0x640048005000e) (w 0x2c82002c0190d6a 0x27c40048005092e 0x59a004c495000b 0x360bd81fd01d2)) (q (w 0x148c11182210276 0x12f425c84d909de 0x1774046838f0322 0x123c22386cb0d56) (w 0xccc04c838c8033 0x99c0f5815c8043 0x93c012829700ca 0x15ac1ba82f505e2))) (q (q (w 0x8400a850d0a56 0x27404d803500ba 0xe3c22d80070032 0x111c365869b011a) (w 0x343df4019891e 0x12e429187c70e96 0xe3c0038191013a 0x1a6c35585dd011a)) (q (w 0x123c00484470d96 0x1e2006c055000a 0xa5c1b1850905ea 0x5c08d402184d6) (w 0xccc567838d065e 0xf3c23d40178d36 0xa7c2d581ff0fc6 0x8414b868b04ce)))) (q (q (q (w 0xdd417a82f1049e 0x1434365869b002e 0x5e00a856b0a56 0xb404d805f0d15) (w 0x3401a801700ba 0xe2c35f83c1118a 0xe3c34d86cb0032 0x24046844708b6)) (q (w 0x1c02a8005091e 0x66a002c0050936 0x2435a80050012 0x1400482e8800b) (w 0x5a2004c55f000b 0x114401480090712 0x18d2006c48d092a 0x113c04685db0abe))) (q (q (w 0xf9c0688ac8802f 0x19f433a85d3004e 0x1c00a85530abe 0x5c227845108ba) (w 0x114411d848d0716 0x125402a8005001a 0x160c18080008033 0x1a4c1258467055a)) (q (w 0xf9c01384970816 0x14ac2a9848d0d72 0x175c22e8191002a 0x5c359801b0d06) (w 0x113c003800d0aba 0x642fc800500aa 0x9fc0024001892a 0x600086b50002)))))))) (q (q (q (q (q (q (q (w 0x2652002c08d06e5 0x404080010012 0x260e881628003 0x1fd2006c14d0001) (w 0x21ca00ac90f02a6 0x11440b240178092 0x543fa8001002e 0x125400ac001009a)) (q (w 0x12540284019805e 0x1241614021802a 0x12424a845a804f 0x21cc00c80150002) (w 0x402680210002 0x3e007816c802b 0xf7a00cc1e1121d 0x51c00881891026))) (q (q (w 0x400684df004a 0x116a010c415002a 0x34024810b01f6 0x54000802102ee) (w 0x860da819a801b 0x60c013848f00de 0x4626f8011023a 0x6ac0d4881f0171)) (q (w 0x1eac35a80d10782 0x111c36585ab03fe 0x5dc00884970042 0x461c58049030a) (w 0x8624a84510685 0x44010801108b5 0x400a800d00aa 0x640034011800e)))) (q (q (q (w 0x1054008800d0716 0x105400b8000801b 0x282006c011001a 0x540c980ab001e) (w 0x134099800d0002 0x12c03140018002 0x424686d1001b 0x5ca007c48d0e6a)) (q (w 0x17408440118002 0x275c4e2831501fa 0x560038001012e 0x12cc0ad811701f1) (w 0x1bbc0008007002a 0x174060401593b6 0x404e809b006a 0x664058096802f))) (q (q (w 0x123c00884910029 0x11ba007c48d001e 0x47c0bd87cd058e 0x1d2c25e80b501fa) (w 0x404e87c705aa 0x12040878007073a 0x3401f8a7b13b6 0x1cd422e84950002)) (q (w 0x344208001001a 0x270c3b3400d8002 0x88c27784b9076e 0xe00180308023) (w 0x345aa801113b1 0x46000800b000e 0x2a00ac0450065 0x9b2010c0011392))))) (q (q (q (q (w 0x9e0038195129e 0x9c2b881b30b5d 0x4600680110042 0x17cc2bb803b15f1) (w 0x14ac00140218b66 0x17fc11180b709de 0x9b452b803b0b9a 0x5e400387bf05ce)) (q (w 0x170406a87668007 0xe00380030b5e 0x4400184950ab1 0x1c007800d0042) (w 0x2be2001c00d0aaa 0x1c2d985f30316 0x1efc0c5831a8023 0x134c00680030022))) (q (q (w 0x8424b85588043 0xe001800d0022 0x63c1d783f9019d 0x32c07c802501ba) (w 0x41c280bf01e6 0x46153800a801b 0x96c22a84950c5a 0x404b86310c6a)) (q (w 0x860078003001a 0x67a012c6e7002d 0x34410b813701fa 0x32c07c80c50186) (w 0x9e00380010146 0x136401381ad0049 0x34012c017097a 0x112c00e85c4805f)))) (q (q (q (w 0x760008097054e 0x16e433984950021 0x340008097003a 0xc010802f0b7a) (w 0x86412801d801e 0x1714017c2ab012d 0x94018c0010936 0x74007800d0042)) (q (w 0x125426740038006 0x1e9a007c6310f4a 0x1c2468197129e 0x274200ec00f091e) (w 0x119a010c007032e 0x182c2fd830308be 0x26040cb8573014e 0x8424a80590f4e))) (q (q (w 0x9e2010c0070002 0x8400740258096 0x4040ed4021803a 0x1efc16a8523037a) (w 0x15cc2fe809d0972 0x11642e685ff0bee 0xa401f88d108fa 0x1c001801d0042)) (q (w 0x4008401d801e 0x8601680248023 0xdc418e802b01cd 0x16ec304815108ce) (w 0x1d5c29382a30042 0x172c11184ef09ea 0xc0008781091a 0x6cc2de85b70b7e)))))) (q (q (q (q (q (w 0x742b8800f0b5e 0x1e92001c01d0ede 0x65c003400f892e 0x3c010c31b003b) (w 0x125c3c0400f8006 0xe001800f004b 0x3e04b89d7130d 0x4ec0d680d10195)) (q (w 0xae00080070446 0x12e426c84ef027e 0xce0018017097a 0xcc000800f0005) (w 0x18bc1998014801f 0x238c23383750b2a 0x133c24a863d0606 0x3c07186310aee))) (q (q (w 0x5c25c85230002 0x13bc01540158006 0x5c25e84d90972 0x5600180150067) (w 0x18b4225836f13b5 0x12e4277802b002a 0xc00b84bd09b2 0x40088096802b)) (q (w 0x24ea008c5bd092a 0x3e42f681eb0c12 0x12142a8858f033e 0x1cc00884b50b92) (w 0x16f42b8800101c6 0x1dfc24a8a768023 0x542d985bd0022 0x40018097001e)))) (q (q (q (w 0x126c017800a801f 0x7ac07c40118002 0x3c0088002802b 0x400c80028023) (w 0x443168127092a 0x3e24b800e8033 0xe00c80330005 0x44001800f0efd)) (q (w 0x3e000812c8007 0x1ddc00082ab0015 0x3fa008c49500fe 0xc0088019812a) (w 0x4c40014011892e 0x21436840118022 0xc00883168057 0x1340dd81088023))) (q (q (w 0xee400180f903d6 0xe00380010022 0x25c5aa40118abe 0xbe0008003052a) (w 0xc14a80970da1 0xfe008848d0002 0x25c01f848d0e69 0xfe0008003052a)) (q (w 0x414a80970045 0x1cca011c0030022 0x8c0008295012e 0x125400180110052) (w 0x6e00d80028023 0x295a011c011005d 0x414a80970116 0x14ac15681ae805f))))) (q (q (q (q (w 0x6043a582390a5e 0x17fc020c7bf037a 0x295c0fb802f0b9a 0x414a809705ce) (w 0x4c09c402f800e 0x19c376840b09a2 0x1d9c18a84ef0742 0x119c08940138446)) (q (w 0x14ac2a9801300a6 0x17342ff86030472 0xb9c52b80390076 0xa5404b802f05f2) (w 0xc1e6801b007e 0x4401180010016 0xa5404b84d3000e 0x1a009c0010006))) (q (q (w 0xbe2ff85cd0082 0x1f3420583a10ecd 0xee1f3822309e6 0x152c1e9839f0815) (w 0x1a426b86ed0a7a 0xec0de81b90386 0x180c0178039006e 0x7dc1f3808b0bfe)) (q (w 0x25c1f682e714ae 0x1c0008003052a 0x15540058013018e 0xc14a80970046) (w 0x6c008803f0002 0x25c141800b892a 0x1b440018001052a 0xc14a80970016)))) (q (q (q (w 0x2d34027400b8002 0x25c0058011862e 0x2e0008003052a 0x25c24a849700b5) (w 0x40058003052a 0xa5404b800b0da2 0xe08880010006 0x2e00082bd0175)) (q (w 0x1cd2007c48d001d 0x3c02d400b8016 0x294409a837e801f 0x400387350f4e) (w 0x3e00786d1001e 0x25c14a803313b5 0x25c14a89d90002 0x1254007c001001e))) (q (q (w 0x93c0fc81048027 0x1dac031803501c2 0xe1400980070e6a 0x41c288930002) (w 0x4c3c080130da2 0x6b411180048027 0x12e426c84ef004e 0x3424a8017097a)) (q (w 0x19cc009800f091e 0x4c2478495001a 0x3624b8005801e 0x14000802b0016) (w 0x1d2c337400b801a 0x32404381eb006a 0x4e409d80fd01a2 0xa5400b84bd09b2))))))) (q (q (q (q (w 0x1c000800d812e 0x25c002849b14ba 0x1db2002c0010016 0x18c424a84cf0abe) (w 0x2e1b6801d16aa 0x17143b7855f13c5 0x2c424a800b0b7a 0x1e92005c00b0b5e)) (q (w 0x3e0058007032e 0x17f439a855f1249 0x2c368800b001e 0x25a005c00b0f02) (w 0x2c01980010726 0x3f40168108801f 0xd4068813d0027 0x1cc00183dd0012))) (q (q (w 0x21a00dc001000e 0x1cc001804703be 0x5d431e401d8002 0x34400981368047) (w 0x8c11181ad0196 0x12e4277801b003a 0x400b84bd09b2 0xf40144013800e)) (q (w 0x12543e78ac50037 0x9c06e81eb0246 0x744004846901f2 0x12ec3bd80730006) (w 0x4c00b84bd09b2 0x2c000800f01c6 0x11c00f4009800a 0x8c233826b066e)))) (q (q (q (w 0x7e31886370c5e 0x6b402b85670449 0xc0238aa30182 0x19aa011c00100e6) (w 0x2400f80230036 0x148c00780e30026 0xc00b84b909de 0x40058097000a)) (q (w 0x7ac0dd80068013 0xb401e85ba801f 0x16e4071800f0212 0xc234848d01f2) (w 0x3e2d9800100e6 0x261a009c01d0efd 0x5e0008097054e 0x38c33c801500d5))) (q (q (w 0x3c2e48013002e 0x2c00485b30b7a 0x125c002c0050002 0x8400240098f4a) (w 0x2600280250012 0x126c0038001001a 0xc40044007800a 0x1fd2002c007000a)) (q (w 0x62003c0050022 0x1e0038005092a 0x125c003895300b6 0x1c00c8004800f) (w 0x10c02680c0800f 0xc0008005000e 0x222 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h6 h7 h8 h16 h24 h59 h69 h95 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1527,Z2800,Z4043⟩,⟨(R (R Z695 u6 6) u16 16),(R u69 Z1898 69),(R u128 Z3217 128),Z4126⟩,⟨Z1027,Z2236,Z3641,Z1027⟩,⟨(R u82 Z1316 82),Z2512,Z3933,(R u82 Z1316 82)⟩⟩,⟨⟨(R u69 Z341 69),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z2947,Z4060⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z2010 u111 111) u119 119),(R u128 Z3316 128),Z4142⟩,⟨(R u18 Z1083 18),(R (R Z2300 u47 47) u61 61),Z3756,(R u18 Z1083 18)⟩,⟨Z1375,(R u59 Z2603 59),Z3954,Z1375⟩⟩,⟨⟨Z531,(R u98 Z1735 98),Z2998,Z4079⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2114 u73 73) u97 97),Z3467,Z4161⟩,⟨Z1167,Z2341,Z3806,Z1167⟩,⟨Z1413,Z2680,Z3975,Z1413⟩⟩,⟨⟨Z622,(R u98 Z1828 98),(R u59 Z3074 59),Z4109⟩,⟨(R (R Z964 u67 67) u81 81),(R u59 Z2184 59),Z3582,(R (R Z964 u67 67) u81 81)⟩,⟨(R Z1234 u72 72),Z2371,Z3873,(R Z1234 u72 72)⟩,⟨Z1479,(R Z2751 u125 125),Z4020,Z1479⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z1533,Z2859,Z4047⟩,⟨Z713,(R u40 (R u34 Z1917 34) 40),Z3223,Z4130⟩,⟨(R Z1048 u5 5),Z2254,Z3680,(R Z1048 u5 5)⟩,⟨(R u82 Z1325 82),(R (R Z2538 u81 81) u97 97),Z3937,(R u82 Z1325 82)⟩⟩,⟨⟨(R u1 Z423 1),(R u128 Z1648 128),(R (R Z2961 u123 123) u125 125),Z4065⟩,⟨Z807,(R u40 (R u8 Z2020 8) 40),Z3328,Z4148⟩,⟨(R u82 Z1109 82),(R (R Z2323 u111 111) u125 125),Z3763,(R u82 Z1109 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2630,Z3958,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z557,(R u98 Z1740 98),(R u63 (R u59 Z3023 59) 63),Z4091⟩,⟨(R u82 Z910 82),(R u34 Z2126 34),Z3496,Z4165⟩,⟨(R (R Z1180 u95 95) u119 119),Z2357,Z3817,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1424,Z2697,Z3979,Z1424⟩⟩,⟨⟨Z634,Z1854,(R u128 Z3108 128),Z4113⟩,⟨(R u18 Z972 18),Z2205,Z3595,(R u18 Z972 18)⟩,⟨Z1262,Z2377,Z3878,Z1262⟩,⟨(R (R Z1499 u95 95) u125 125),Z2757,Z4028,(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z1538,(R u128 Z2903 128),Z4051⟩,⟨Z722,(R u98 Z1948 98),(R u128 (R u127 Z3293 127) 128),Z4134⟩,⟨(R u69 Z1057 69),Z2259,Z3716,(R u69 Z1057 69)⟩,⟨Z1341,(R u34 (R u18 Z2560 18) 34),Z3944,Z1341⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R Z1653 u95 95),Z2971,Z4070⟩,⟨(R Z827 u72 72),(R u40 (R u8 Z2031 8) 40),Z3341,Z4153⟩,⟨(R u82 Z1121 82),(R (R Z2328 u111 111) u125 125),Z3773,(R u82 Z1121 82)⟩,⟨Z1399,(R (R Z2645 u119 119) u123 123),Z3965,Z1399⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z1777,(R u63 (R u59 Z3030 59) 63),Z4099⟩,⟨Z917,(R u98 Z2151 98),Z3524,Z917⟩,⟨Z1213,Z2362,Z3830,Z1213⟩,⟨Z1430,(R (R Z2721 u55 55) u61 61),Z3993,Z1430⟩⟩,⟨⟨(R u69 Z652 69),Z1880,(R Z3121 u123 123),Z4117⟩,⟨(R u82 Z998 82),(R (R Z2221 u111 111) u123 123),Z3615,(R u82 Z998 82)⟩,⟨(R (R Z1282 u73 73) u81 81),Z2381,Z3919,(R (R Z1282 u73 73) u81 81)⟩,⟨Z1503,Z2776,Z4034,Z1503⟩⟩⟩,⟨⟨⟨(R u69 Z244 69),Z1606,(R u59 Z2915 59),Z4056⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1997,(R u128 (R u127 Z3297 127) 128),Z4138⟩,⟨(R u69 Z1065 69),Z2275,Z3735,(R u69 Z1065 69)⟩,⟨(R u59 Z1356 59),(R u98 (R u82 Z2586 82) 98),Z3949,(R u59 Z1356 59)⟩⟩,⟨⟨Z517,(R u34 (R u1 Z1669 1) 34),Z2992,Z4075⟩,⟨(R u18 (R u1 Z838 1) 18),Z2093,Z3460,Z4157⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),Z2333,Z3800,(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55)⟩,⟨Z1406,Z2665,Z3970,Z1406⟩⟩,⟨⟨(R Z616 u68 68),(R (R Z1794 u67 67) u97 97),(R u63 (R u59 Z3037 59) 63),Z4105⟩,⟨Z948,(R u98 Z2160 98),Z3540,Z948⟩,⟨Z1226,Z2367,Z3854,Z1226⟩,⟨(R (R Z1470 u31 31) u61 61),Z2736,Z4009,(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨(R u69 Z659 69),(R u69 Z1887 69),(R (R Z3200 u61 61) u64 64),Z4121⟩,⟨(R u82 Z1011 82),Z2229,Z3632,(R u82 Z1011 82)⟩,⟨(R u18 Z1297 18),(R u128 Z2477 128),Z3928,(R u18 Z1297 18)⟩,⟨Z1510,Z2783,Z4039,Z1510⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z1528,Z2801,Z4044⟩,⟨Z701,(R Z1899 u97 97),(R u128 Z3218 128),Z4127⟩,⟨Z1032,Z2242,Z3661,Z1032⟩,⟨(R u82 Z1319 82),Z2513,Z3934,(R u82 Z1319 82)⟩⟩,⟨⟨(R u69 Z342 69),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z2958,Z4061⟩,⟨(R (R Z775 u95 95) u111 111),(R u40 Z2013 40),Z3317,Z4144⟩,⟨(R u18 Z1094 18),(R (R Z2302 u47 47) u61 61),Z3758,(R u18 Z1094 18)⟩,⟨Z1381,(R u59 Z2609 59),Z3955,Z1381⟩⟩,⟨⟨Z544,(R u98 Z1736 98),Z3016,Z4081⟩,⟨(R u82 Z906 82),(R (R Z2115 u73 73) u97 97),Z3488,Z4162⟩,⟨(R Z1176 u95 95),Z2343,Z3808,(R Z1176 u95 95)⟩,⟨Z1418,Z2681,Z3976,Z1418⟩⟩,⟨⟨Z625,(R u98 Z1839 98),(R u59 Z3075 59),Z4110⟩,⟨(R (R Z966 u67 67) u81 81),(R u59 Z2186 59),Z3589,(R (R Z966 u67 67) u81 81)⟩,⟨Z1235,Z2374,Z3874,Z1235⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z2752 u119 119) u125 125),Z4022,(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z1534,(R (R (R Z2881 u24 24) u55 55) u64 64),Z4048⟩,⟨Z716,(R u34 Z1922 34),(R Z3228 u125 125),Z4131⟩,⟨Z1051,Z2255,Z3684,Z1051⟩,⟨(R u82 Z1328 82),(R (R Z2539 u81 81) u97 97),Z3938,(R u82 Z1328 82)⟩⟩,⟨⟨(R u1 Z424 1),(R u128 Z1650 128),(R (R Z2964 u123 123) u125 125),Z4067⟩,⟨Z810,(R u40 (R u8 Z2021 8) 40),Z3335,Z4149⟩,⟨(R u82 Z1113 82),(R Z2324 u111 111),Z3764,(R u82 Z1113 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2636,Z3959,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R u98 Z1742 98),(R u63 (R u59 Z3024 59) 63),Z4093⟩,⟨(R u82 Z912 82),(R u34 Z2131 34),Z3498,Z4167⟩,⟨(R (R Z1181 u95 95) u119 119),Z2358,Z3826,(R (R Z1181 u95 95) u119 119)⟩,⟨Z1425,Z2699,Z3980,Z1425⟩⟩,⟨⟨Z637,Z1866,(R u128 Z3110 128),Z4114⟩,⟨(R u18 Z974 18),Z2211,Z3596,(R u18 Z974 18)⟩,⟨Z1265,Z2378,Z3879,Z1265⟩,⟨Z1500,Z2762,Z4030,Z1500⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z1540,(R (R Z2908 u104 104) u119 119),Z4053⟩,⟨Z723,(R Z1955 u104 104),(R u128 (R u127 Z3294 127) 128),Z4135⟩,⟨Z1058,Z2265,Z3719,Z1058⟩,⟨(R u59 Z1345 59),(R u34 (R u18 Z2561 18) 34),Z3945,(R u59 Z1345 59)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u34 (R u1 Z1663 1) 34),Z2977,Z4072⟩,⟨(R Z829 u72 72),Z2064,Z3451,Z4154⟩,⟨Z1126,Z2329,Z3774,Z1126⟩,⟨Z1400,(R (R Z2646 u119 119) u123 123),Z3966,Z1400⟩⟩,⟨⟨Z575,Z1778,(R u63 (R u59 Z3031 59) 63),Z4101⟩,⟨Z922,(R u98 Z2152 98),Z3525,Z922⟩,⟨Z1215,Z2363,Z3832,Z1215⟩,⟨Z1446,(R (R Z2722 u55 55) u61 61),Z3995,Z1446⟩⟩,⟨⟨(R u69 Z653 69),Z1881,Z3177,Z4118⟩,⟨(R u82 Z1000 82),(R (R Z2222 u111 111) u123 123),Z3617,(R u82 Z1000 82)⟩,⟨(R (R Z1285 u73 73) u81 81),Z2435,Z3923,(R (R Z1285 u73 73) u81 81)⟩,⟨Z1504,Z2778,Z4035,Z1504⟩⟩⟩,⟨⟨⟨(R u69 Z281 69),(R (R (R Z1627 u16 16) u24 24) u31 31),Z2922,Z4057⟩,⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),(R (R (R Z2005 u104 104) u111 111) u119 119),(R u128 (R u127 Z3298 127) 128),Z4139⟩,⟨(R u69 Z1069 69),Z2276,Z3738,(R u69 Z1069 69)⟩,⟨(R u59 Z1361 59),(R u98 (R u82 Z2587 82) 98),Z3950,(R u59 Z1361 59)⟩⟩,⟨⟨Z518,(R u34 Z1715 34),Z2994,Z4076⟩,⟨(R u18 (R u1 Z840 1) 18),Z2096,Z3462,Z4158⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),Z2335,Z3801,(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55)⟩,⟨Z1407,(R Z2671 u36 36),Z3971,Z1407⟩⟩,⟨⟨(R Z617 u68 68),(R (R Z1795 u67 67) u97 97),(R u59 Z3042 59),Z4106⟩,⟨Z950,Z2170,Z3542,Z950⟩,⟨(R Z1231 u72 72),Z2368,Z3861,(R Z1231 u72 72)⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z2747 u119 119) u125 125),Z4011,(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨(R u69 Z664 69),Z1892,(R (R Z3201 u61 61) u64 64),Z4122⟩,⟨(R Z1021 u68 68),Z2230,Z3633,(R Z1021 u68 68)⟩,⟨(R u18 Z1299 18),(R u128 Z2480 128),Z3929,(R u18 Z1299 18)⟩,⟨Z1513,Z2787,Z4040,Z1513⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z1529,Z2804,Z4045⟩,⟨Z707,(R u34 Z1910 34),(R u128 Z3219 128),Z4128⟩,⟨Z1038,Z2250,Z3665,Z1038⟩,⟨(R u82 Z1322 82),Z2525,Z3935,(R u82 Z1322 82)⟩⟩,⟨⟨Z346,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z2959 u123 123) u125 125),Z4063⟩,⟨(R (R Z776 u95 95) u111 111),(R u40 Z2014 40),Z3325,Z4145⟩,⟨(R u82 Z1103 82),Z2307,Z3759,(R u82 Z1103 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2623,Z3956,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z545,(R u98 Z1737 98),Z3017,Z4083⟩,⟨(R u82 Z907 82),(R (R Z2116 u73 73) u97 97),Z3489,Z4163⟩,⟨(R (R Z1177 u95 95) u119 119),Z2345,Z3809,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1421,Z2682,Z3977,Z1421⟩⟩,⟨⟨Z628,(R (R Z1850 u68 68) u104 104),(R u59 Z3080 59),Z4111⟩,⟨(R (R Z967 u67 67) u81 81),(R Z2192 u47 47),Z3591,(R (R Z967 u67 67) u81 81)⟩,⟨Z1236,Z2375,Z3875,Z1236⟩,⟨(R (R Z1496 u95 95) u125 125),Z2753,Z4023,(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z1535,(R u128 Z2896 128),Z4049⟩,⟨Z718,(R u98 Z1936 98),(R u128 (R u127 Z3291 127) 128),Z4132⟩,⟨(R u69 Z1052 69),Z2256,Z3688,(R u69 Z1052 69)⟩,⟨(R u82 Z1329 82),(R u34 (R u18 Z2551 18) 34),Z3939,(R u82 Z1329 82)⟩⟩,⟨⟨(R u1 Z426 1),(R u128 Z1651 128),Z2965,Z4068⟩,⟨Z813,(R u40 Z2025 40),Z3337,Z4150⟩,⟨(R u82 Z1115 82),(R (R Z2325 u111 111) u125 125),Z3765,(R u82 Z1115 82)⟩,⟨Z1394,(R (R Z2641 u119 119) u123 123),Z3960,Z1394⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 (R u59 Z3025 59) 63),Z4095⟩,⟨(R u82 Z914 82),(R u98 Z2145 98),Z3505,(R u82 Z914 82)⟩,⟨Z1210,Z2359,Z3827,Z1210⟩,⟨Z1428,Z2700,Z3983,Z1428⟩⟩,⟨⟨(R u69 Z646 69),(R Z1874 u5 5),(R u128 Z3115 128),Z4115⟩,⟨(R u18 Z985 18),(R (R Z2217 u111 111) u123 123),Z3613,(R u18 Z985 18)⟩,⟨Z1268,Z2379,Z3881,Z1268⟩,⟨Z1501,Z2767,Z4031,Z1501⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z1548,Z2912,Z4054⟩,⟨Z724,Z1958,(R u128 (R u127 Z3295 127) 128),Z4136⟩,⟨(R u69 Z1063 69),Z2266,Z3724,(R u69 Z1063 69)⟩,⟨(R u59 Z1350 59),(R u98 (R u82 Z2577 82) 98),Z3946,(R u59 Z1350 59)⟩⟩,⟨⟨Z512,(R u34 (R u1 Z1666 1) 34),Z2978,Z4073⟩,⟨(R u18 (R u1 Z833 1) 18),Z2088,Z3452,Z4155⟩,⟨Z1129,Z2330,Z3793,Z1129⟩,⟨Z1401,Z2647,Z3967,Z1401⟩⟩,⟨⟨(R Z613 u68 68),Z1780,(R u63 (R u59 Z3035 59) 63),Z4103⟩,⟨Z935,(R u98 Z2154 98),Z3536,Z935⟩,⟨Z1217,Z2364,Z3848,Z1217⟩,⟨Z1447,(R (R Z2724 u55 55) u61 61),Z3999,Z1447⟩⟩,⟨⟨Z654,(R u69 Z1882 69),(R (R Z3198 u61 61) u64 64),Z4119⟩,⟨(R u82 Z1007 82),Z2223,Z3618,(R u82 Z1007 82)⟩,⟨(R (R Z1286 u73 73) u81 81),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3924,(R (R Z1286 u73 73) u81 81)⟩,⟨Z1507,Z2781,Z4036,Z1507⟩⟩⟩,⟨⟨⟨(R u69 Z282 69),(R (R (R Z1628 u24 24) u31 31) u64 64),(R u59 Z2926 59),Z4058⟩,⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),(R (R (R Z2008 u104 104) u111 111) u119 119),(R u128 (R u127 Z3299 127) 128),Z4140⟩,⟨Z1076,(R (R Z2297 u47 47) u61 61),Z3739,Z1076⟩,⟨Z1369,Z2594,Z3951,Z1369⟩⟩,⟨⟨Z519,(R u34 Z1716 34),Z2995,Z4077⟩,⟨(R u18 Z890 18),Z2102,Z3464,Z4159⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),Z2337,Z3803,(R (R (R Z1155 u7 7) u31 31) u55 55)⟩,⟨Z1411,Z2678,Z3972,Z1411⟩⟩,⟨⟨Z618,(R (R Z1796 u67 67) u97 97),Z3071,Z4107⟩,⟨Z952,(R u59 Z2173 59),Z3543,Z952⟩,⟨(R Z1232 u72 72),Z2369,Z3866,(R Z1232 u72 72)⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R Z2748 u119 119) u125 125),Z4013,(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨(R Z667 u73 73),(R u69 Z1893 69),(R u128 Z3214 128),Z4123⟩,⟨Z1023,Z2233,Z3635,Z1023⟩,⟨(R u18 Z1303 18),Z2488,Z3930,(R u18 Z1303 18)⟩,⟨Z1515,Z2788,Z4041,Z1515⟩⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z1532,Z2805,Z4046⟩,⟨Z711,(R u40 (R u34 Z1916 34) 40),Z3222,Z4129⟩,⟨(R Z1046 u5 5),Z2252,Z3668,(R Z1046 u5 5)⟩,⟨(R u82 Z1323 82),(R (R Z2537 u81 81) u97 97),Z3936,(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z417 1),(R u128 Z1647 128),(R (R Z2960 u123 123) u125 125),Z4064⟩,⟨Z804,(R u40 Z2019 40),Z3327,Z4146⟩,⟨(R u82 Z1107 82),Z2311,Z3762,(R u82 Z1107 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2624,Z3957,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z548,(R u98 Z1739 98),(R u63 (R u59 Z3019 59) 63),Z4085⟩,⟨(R u82 Z909 82),(R u34 Z2119 34),Z3495,Z4164⟩,⟨(R (R Z1179 u95 95) u119 119),Z2356,Z3816,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1423,Z2696,Z3978,Z1423⟩⟩,⟨⟨Z631,Z1852,(R u59 Z3081 59),Z4112⟩,⟨Z970,Z2200,Z3594,Z970⟩,⟨Z1259,Z2376,Z3877,Z1259⟩,⟨(R (R Z1497 u95 95) u125 125),Z2755,Z4025,(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z1536,(R u128 Z2900 128),Z4050⟩,⟨Z720,(R u98 Z1937 98),(R u128 (R u127 Z3292 127) 128),Z4133⟩,⟨Z1053,Z2257,Z3697,Z1053⟩,⟨(R u82 Z1332 82),(R u34 (R u18 Z2557 18) 34),Z3940,(R u82 Z1332 82)⟩⟩,⟨⟨Z460,(R u128 Z1652 128),Z2966,Z4069⟩,⟨Z816,(R u40 (R u8 Z2026 8) 40),Z3339,Z4152⟩,⟨(R u82 Z1120 82),(R (R Z2326 u111 111) u125 125),Z3767,(R u82 Z1120 82)⟩,⟨Z1395,(R (R Z2642 u119 119) u123 123),Z3964,Z1395⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z1746,(R u63 (R u59 Z3029 59) 63),Z4097⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z2148 98),Z3517,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨Z1212,Z2361,Z3829,Z1212⟩,⟨Z1429,Z2710,Z3985,Z1429⟩⟩,⟨⟨Z647,(R Z1875 u5 5),(R u128 Z3116 128),Z4116⟩,⟨(R u82 Z997 82),(R (R Z2219 u111 111) u123 123),Z3614,(R u82 Z997 82)⟩,⟨Z1274,Z2380,Z3918,Z1274⟩,⟨Z1502,Z2768,Z4032,Z1502⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z1552,(R u59 Z2914 59),Z4055⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),(R (R (R Z1984 u7 7) u47 47) u55 55),(R u128 (R u127 Z3296 127) 128),Z4137⟩,⟨Z1064,Z2269,Z3733,Z1064⟩,⟨(R u59 Z1351 59),(R u98 (R u82 Z2583 82) 98),Z3947,(R u59 Z1351 59)⟩⟩,⟨⟨Z513,(R u34 (R u1 Z1668 1) 34),Z2989,Z4074⟩,⟨(R u18 (R u1 Z836 1) 18),Z2091,Z3456,Z4156⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),Z2332,Z3794,(R (R (R Z1151 u24 24) u31 31) u55 55)⟩,⟨Z1404,Z2652,Z3969,Z1404⟩⟩,⟨⟨Z614,Z1789,(R u63 (R u59 Z3036 59) 63),Z4104⟩,⟨Z941,(R u98 Z2157 98),Z3538,Z941⟩,⟨Z1223,Z2365,Z3852,Z1223⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R Z2726 u55 55) u61 61),Z4005,(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨(R u69 Z658 69),Z1886,(R (R Z3199 u61 61) u64 64),Z4120⟩,⟨(R u82 Z1009 82),Z2224,Z3619,(R u82 Z1009 82)⟩,⟨Z1288,(R u128 Z2473 128),Z3925,Z1288⟩,⟨Z1509,Z2782,Z4038,Z1509⟩⟩⟩,⟨⟨⟨(R u69 Z340 69),(R (R (R Z1629 u16 16) u31 31) u64 64),(R u59 Z2927 59),Z4059⟩,⟨(R (R Z773 u95 95) u111 111),(R (R (R Z2009 u104 104) u111 111) u119 119),(R u128 (R u127 Z3300 127) 128),Z4141⟩,⟨(R u18 Z1081 18),(R (R Z2299 u47 47) u61 61),Z3741,(R u18 Z1081 18)⟩,⟨Z1370,(R u59 Z2596 59),Z3952,Z1370⟩⟩,⟨⟨Z522,(R (R u34 (R Z1729 u2 2) 34) u36 36),Z2997,Z4078⟩,⟨(R u18 Z894 18),(R (R Z2112 u73 73) u97 97),Z3465,Z4160⟩,⟨Z1161,Z2339,Z3805,Z1161⟩,⟨Z1412,Z2679,Z3973,Z1412⟩⟩,⟨⟨Z621,(R u98 Z1827 98),(R u59 Z3073 59),Z4108⟩,⟨Z961,(R u59 Z2180 59),Z3553,Z961⟩,⟨(R Z1233 u72 72),Z2370,Z3868,(R Z1233 u72 72)⟩,⟨Z1478,(R (R Z2750 u119 119) u125 125),Z4019,Z1478⟩⟩,⟨⟨(R Z694 u16 16),(R u69 Z1894 69),(R u128 Z3216 128),Z4124⟩,⟨Z1025,Z2235,Z3639,Z1025⟩,⟨(R u18 Z1306 18),Z2511,Z3931,(R u18 Z1306 18)⟩,⟨Z1516,Z2795,Z4042,Z1516⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
